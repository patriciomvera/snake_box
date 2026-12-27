import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s38033 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 1153002877058121748) (lf 57349)) (node (lf 95119098552453) (lf 7084261378811794538524) (lf 95119098552453) (lf 95119098552453)) (node (lf 9298023808194401697948) (lf 9371954901322555981888) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13282196226605658472488) (lf 140749501890668) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 7379454317793767399558) (lf 3359091) (lf 7305757426680649449520) (lf 7379454317793767399558)) (node (lf 7315234853) (lf 9372026939125384740892) (lf 7315234853) (lf 7315234853)) (node (lf 1646665) (lf 9372026979807314968678) (lf 1646665) (lf 1646665)) (node (lf 2056419) (lf 846751503984590856) (lf 2056419) (lf 2056419))) (node (node (lf 7822122132367603810436) (lf 783718703803252776) (lf 1071965570348187718) (lf 7822122132367603810436)) (node (lf 132503030849681) (lf 9298059825442386935848) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430150809) (lf 806241099852414990) (lf 14430150809) (lf 14430150809)) (node (lf 140754468946108) (lf 1071946878649925644) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 33537050976269) (lf 1080989264559079524) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416622761) (lf 9371981911925203976236) (lf 12416622761) (lf 12416622761)) (node (lf 6510338141) (lf 1153019922709741616) (lf 6510338141) (lf 6510338141)) (node (lf 3514795) (lf 846754802519474190) (lf 3514795) (lf 3514795)))) (node (node (node (lf 89070240841860) (lf 3342661) (lf 84668569911322) (lf 89070240841860)) (node (lf 11745435815) (lf 6420241642551826022428) (lf 11745435815) (lf 11745435815)) (node (lf 17114325179) (lf 8855446071655795523656) (lf 17114325179) (lf 17114325179)) (node (lf 13429788193594314358828) (lf 1152996279987568648) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 86871083442310) (lf 3416479) (lf 96764271755312) (lf 86871083442310)) (node (lf 12617908397) (lf 8855220868584682405918) (lf 12617908397) (lf 12617908397)) (node (lf 6375989319) (lf 135798813392904) (lf 6375989319) (lf 6375989319)) (node (lf 16980582645) (lf 1071931485487595528) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429708439) (lf 963864887921655852) (lf 14429708439) (lf 14429708439)) (node (lf 417827) (lf 9150666016837537234984) (lf 417827) (lf 417827)) (node (lf 16711753881) (lf 98416223354900) (lf 16711753881) (lf 16711753881)) (node (lf 9445881521099734106334) (lf 1153024867290284044) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 87421577519247) (lf 8264843990133075312664) (lf 87421577519247) (lf 87421577519247)) (node (lf 105016045559963) (lf 9150485876150976970798) (lf 105016045559963) (lf 105016045559963)) (node (lf 6778806341) (lf 108859637678148) (lf 6778806341) (lf 6778806341)) (node (lf 3211535) (lf 1152999578523107342) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3359063) (lf 6936768495413189017636) (lf 1105927)) (node (lf 31339370061833) (lf 8855274910680699322396) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197728441) (lf 9372062992111659581512) (lf 141300197728441) (lf 141300197728441)) (node (lf 131957436235950) (lf 666607517815701512) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10134659219) (lf 756688309945958424) (lf 9445624781828193304636) (lf 10134659219)) (node (lf 131403519221927) (lf 9298239963929923944478) (lf 131403519221927) (lf 131403519221927)) (node (lf 131956429357200) (lf 98416222961676) (lf 131956429357200) (lf 131956429357200)) (node (lf 2089207) (lf 999877188910170124) (lf 2089207) (lf 2089207))) (node (node (lf 828746454143238280) (lf 864790094165835828) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716973625493) (lf 8855247897879028072492) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718605853) (lf 135800021680154) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889590897) (lf 122053039210508) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 6509813785) (lf 6420241640352802766872) (lf 6509813785) (lf 6509813785)) (node (lf 35738221977629) (lf 8412580087702768582708) (lf 35738221977629) (lf 35738221977629)) (node (lf 61029808136231) (lf 140746079264836) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293467) (lf 6936768486617095995412) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 1071946878650187812) (lf 13356032135)) (node (lf 828759099802157192) (lf 8412670146501176623132) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 11953868501719538221060) (lf 9298194964217533874272) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 141303419363505) (lf 7305649318299359805448) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516071190675) (lf 1026906486611935260) (lf 7248511044) (lf 99516071190675)) (node (lf 35737416605737) (lf 8486285992607378423848) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916693) (lf 135802974158860) (lf 14295916693) (lf 14295916693)) (node (lf 17114816699) (lf 792718200033984524) (lf 17114816699) (lf 17114816699))) (node (node (lf 1286173) (lf 963880281084444744) (lf 1286173) (lf 1286173)) (node (lf 1466535) (lf 9298059827641410191404) (lf 1466535) (lf 1466535)) (node (lf 69825364353055) (lf 1153019921904435236) (lf 69825364353055) (lf 69825364353055)) (node (lf 141304358969537) (lf 693632414114856974) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15235063971) (lf 9298023787849274884120) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021045) (lf 8265042170506912530496) (lf 139100906021045) (lf 139100906021045)) (node (lf 8121016393) (lf 122057803939932) (lf 8121016393) (lf 8121016393)) (node (lf 3178801) (lf 81371108769812) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286727) (lf 3309885) (lf 8781388854094412939290) (lf 286727)) (node (lf 125906229502117) (lf 8412426952121298173980) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 9150620994035402981440) (lf 1564735) (lf 1564735)) (node (lf 893035) (lf 639585914816921608) (lf 893035) (lf 893035))) (node (node (lf 147337511141389) (lf 3506547) (lf 891809487940780080) (lf 147337511141389)) (node (lf 33538393350181) (lf 6346436652957855711262) (lf 33538393350181) (lf 33538393350181)) (node (lf 4899512329) (lf 9372081032898448162936) (lf 4899512329) (lf 4899512329)) (node (lf 1859763) (lf 74772965261320) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957885309060) (lf 1026913083681701928) (lf 1071978764487606364) (lf 7822230220957885309060)) (node (lf 132503030833297) (lf 8486511172588747358248) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711868617) (lf 135799216046094) (lf 16711868617) (lf 16711868617)) (node (lf 70927023726687) (lf 891809487940616204) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10537353364) (lf 1080990364070707302) (lf 10537353364) (lf 10537353364)) (node (lf 12953526425) (lf 9298276000423524368428) (lf 12953526425) (lf 12953526425)) (node (lf 1843423) (lf 891816092325429308) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 999877188910612494) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 1153006175592677402) (lf 2483101701)) (node (lf 15503515811) (lf 8412490002516081475612) (lf 15503515811) (lf 15503515811)) (node (lf 1581121) (lf 8486529204579442917448) (lf 1581121) (lf 1581121)) (node (lf 69826572574767) (lf 6936615357632695353352) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 97316511015049) (lf 3408255) (lf 8781650074967428808752) (lf 97316511015049)) (node (lf 3288719399) (lf 8265006123018195828766) (lf 3288719399) (lf 3288719399)) (node (lf 6375989263) (lf 999873890375589896) (lf 6375989263) (lf 6375989263)) (node (lf 16980549861) (lf 9445732839631948070920) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910037) (lf 1080958478233501740) (lf 1677910037) (lf 1677910037)) (node (lf 1466531) (lf 9372062974519473537064) (lf 1466531) (lf 1466531)) (node (lf 1117015867253129368) (lf 98416223682580) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 9408965512754617893054) (lf 7248314380) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122608365592731) (lf 6641539518842936737816) (lf 122608365592731) (lf 122608365592731)) (node (lf 9224227824150620029082) (lf 9150593962542034059310) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693605) (lf 7986708548) (lf 7315693605) (lf 7315693605)) (node (lf 3326223) (lf 1152999578523238414) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764803079) (lf 3195229) (lf 792723701618835492) (lf 4764803079)) (node (lf 97318121824421) (lf 8412580074508629049372) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933595545776) (lf 9298167936022699835476) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1974385) (lf 9445399573259522048008) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 900803498022076440) (lf 1153024867290546236) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 7379472340983537303592) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 135800692178956) (lf 14295916691) (lf 14295916691)) (node (lf 13872528070710259515448) (lf 693635708220506124) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10404368998033204142098) (lf 1135006071808557108) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 6936804533563976614036) (lf 7379562415175108132908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 68725718556701) (lf 1153057304628690970) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889525313) (lf 140746079174668) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 6510092317) (lf 8855211858086892765208) (lf 6510092317) (lf 6510092317)) (node (lf 68723839311901) (lf 9371846808334429126708) (lf 68723839311901) (lf 68723839311901)) (node (lf 1108016365720846534) (lf 108859637858374) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3277089) (lf 8191147083631627206676) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740061028098481635332) (lf 3244397) (lf 8781541981979301953572) (lf 9740061028098481635332)) (node (lf 7181131823) (lf 9150593952646429409308) (lf 7181131823) (lf 7181131823)) (node (lf 56630687899719) (lf 9372026976508780085344) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007699) (lf 6936768480020026228744) (lf 1007699) (lf 1007699))) (node (node (lf 117110136283283) (lf 1134992877669023772) (lf 1071978764487606340) (lf 117110136283283)) (node (lf 11215908654132681343016) (lf 7822284270745919422504) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 52232641470535) (lf 135804584968204) (lf 52232641470535) (lf 52232641470535)) (node (lf 68727732019293) (lf 84668569567244) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6241361947) (lf 1117002668415320136) (lf 6241361947) (lf 6241361947)) (node (lf 2023615) (lf 8486511174787770613804) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664121374) (lf 98418102403120) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141303956119745) (lf 738668410388643854) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 29140078370853) (lf 8412670144302153367576) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557138605) (lf 9150485886046581620800) (lf 106115557138605) (lf 106115557138605)) (node (lf 7584129097) (lf 130853897093212) (lf 7584129097) (lf 7584129097)) (node (lf 3309873) (lf 8191246162823429537812) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3440961) (lf 792718202986954778) (lf 548899)) (node (lf 8412526037914533249156) (lf 6420223628153316507676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228341791) (lf 9298276011418640646208) (lf 4228341791) (lf 4228341791)) (node (lf 1007723) (lf 792708304429219848) (lf 1007723) (lf 1007723))) (node (node (lf 1216014782356905990) (lf 3408249) (lf 1071953475719954480) (lf 1216014782356905990)) (node (lf 59927477755949) (lf 8264898036627138740254) (lf 59927477755949) (lf 59927477755949)) (node (lf 13490512009) (lf 806222407751811080) (lf 13490512009) (lf 13490512009)) (node (lf 8121131109) (lf 1152996279988027400) (lf 8121131109) (lf 8121131109))) (node (node (lf 5838675991) (lf 1134999474738790440) (lf 1071978764487721054) (lf 5838675991)) (node (lf 7084346957107568115856) (lf 9371954888128416448552) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16711950549) (lf 78072573747214) (lf 16711950549) (lf 16711950549)) (node (lf 115457138711701987074490430) (lf 1071953475719790604) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 2080595983) (lf 1135039057157390448) (lf 2080595983) (lf 2080595983)) (node (lf 16711622809) (lf 8855247898978539700270) (lf 16711622809) (lf 16711622809)) (node (lf 1859683) (lf 1112511166368432188) (lf 1859683) (lf 1859683)) (node (lf 3326217) (lf 891790797719519246) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 8781541976481743814682) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 7084333436405832597532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8657575997) (lf 9371972920119112007752) (lf 8657575997) (lf 8657575997)) (node (lf 110620845065368920025317422) (lf 8190993954647226564616) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 96766755192968) (lf 85771571191836) (lf 891816085010546748) (lf 96766755192968)) (node (lf 26941189316623) (lf 8855337962174994251806) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646737) (lf 98415418376200) (lf 1646737) (lf 1646737)) (node (lf 16443547829) (lf 666610811518697484) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330428896601853558792) (lf 864786795630952494) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538661720085) (lf 7379481350381815316524) (lf 33538661720085) (lf 33538661720085)) (node (lf 8255152219) (lf 1153057304226037780) (lf 8255152219) (lf 8255152219)) (node (lf 70927023841377) (lf 999907975236206604) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 999886538786652302) (lf 8855148807692109463576) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738222026797) (lf 9150620984139798331438) (lf 35738222026797) (lf 35738222026797)) (node (lf 16376439010) (lf 135804584968260) (lf 16376439010) (lf 16376439010)) (node (lf 3227925) (lf 6493992585651732906004) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9597689991) (lf 3342685) (lf 8191201135623248773156) (lf 9597689991)) (node (lf 97318121808009) (lf 9298023790048298139676) (lf 97318121808009) (lf 97318121808009)) (node (lf 1153027620096901296) (lf 9372081013107238862932) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8657969263) (lf 7305604282303086018568) (lf 8657969263) (lf 8657969263))) (node (node (lf 46732801155093) (lf 711654512695427100) (lf 1071960072790048828) (lf 46732801155093)) (node (lf 8781505959783715618958) (lf 8855211866882985787432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995625029) (lf 135801497583628) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315284664) (lf 81368424022028) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 102815008792731) (lf 900825488254632000) (lf 102815008792731) (lf 102815008792731)) (node (lf 516119) (lf 9150449846254446313516) (lf 516119) (lf 516119)) (node (lf 12839492372788973043740) (lf 891811143516471332) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926620958785) (lf 666610814739972110) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1297089473536049180) (lf 9371729699350954491928) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 95507501207548606221221916) (lf 9371954894725486215220) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9076870067985174806694) (lf 108863664521286) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 846758098370002964) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152083657170950) (lf 3162479) (lf 1071946878650384420) (lf 9740205152083657170950)) (node (lf 1342130966965354530) (lf 9150611967044938924060) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 98531217821732469624815622) (lf 8855473108646722584676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056437) (lf 8191147077034557440008) (lf 2056437) (lf 2056437))) (node (node (lf 99516071190661) (lf 864777999537930270) (lf 1153052355081388100) (lf 99516071190661)) (node (lf 11216124835161333661736) (lf 9150449844055423057960) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14430134471) (lf 16576774156) (lf 14430134471) (lf 14430134471)) (node (lf 68727329366109) (lf 1153006175592333324) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237069837) (lf 1144031962760986710) (lf 51129237069837) (lf 51129237069837)) (node (lf 9076653869361316282518) (lf 9371954890327439704108) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699579551) (lf 98418102599728) (lf 140202699579551) (lf 140202699579551)) (node (lf 9482770506746634698944) (lf 7305703364793423233038) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 88255274414891845003001860) (lf 8486529178191163850776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139101174472877) (lf 9298113881832055013440) (lf 139101174472877) (lf 139101174472877)) (node (lf 6778593321) (lf 122057804054622) (lf 6778593321) (lf 6778593321)) (node (lf 3424565) (lf 999880487445692436) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 9445525683944693301274) (lf 1335429)) (node (lf 6912548903) (lf 8412471988117571960860) (lf 6912548903) (lf 6912548903)) (node (lf 12953575583) (lf 9371900862525073948744) (lf 12953575583) (lf 12953575583)) (node (lf 13429788193594314408036) (lf 74772964802568) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 87420906365063) (lf 3187075) (lf 891809490490933296) (lf 87420906365063)) (node (lf 59926403915789) (lf 8412490003615593103390) (lf 59926403915789) (lf 59926403915789)) (node (lf 745539) (lf 806241099449761800) (lf 745539) (lf 745539)) (node (lf 8389566549) (lf 8781541966586139164680) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429659287) (lf 837764098355052588) (lf 14429659287) (lf 14429659287)) (node (lf 8855301943827497287824) (lf 9371972902526925963304) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711852185) (lf 1071955127135223822) (lf 16711852185) (lf 16711852185)) (node (lf 141304358756543) (lf 103360267517964) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 4228112399) (lf 1144052853481914492) (lf 4228112399) (lf 4228112399)) (node (lf 8254890043) (lf 8265042160611307880494) (lf 8254890043) (lf 8254890043)) (node (lf 15504007331) (lf 1071960077420576828) (lf 15504007331) (lf 15504007331)) (node (lf 3260685) (lf 9445624756539425865742) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 999883786920116250) (lf 10000343173)) (node (lf 2751782921) (lf 9371729701549977747484) (lf 2751782921) (lf 2751782921)) (node (lf 106115691421873) (lf 9150666034429723279432) (lf 106115691421873) (lf 106115691421873)) (node (lf 132507192058031) (lf 6051198663690790535176) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5570207763) (lf 1008916274136809539) (lf 1153024867290349628) (lf 5570207763)) (node (lf 61026184060943) (lf 9150593953745941037086) (lf 61026184060943) (lf 61026184060943)) (node (lf 16175079625) (lf 1071955126732570632) (lf 16175079625) (lf 16175079625)) (node (lf 1040503) (lf 846754799297871884) (lf 1040503) (lf 1040503))) (node (node (lf 101715094446217) (lf 1035923581471342638) (lf 101715094446217) (lf 101715094446217)) (node (lf 93091568007182266614972436) (lf 9150368781461153497132) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8255135771) (lf 891811142845382682) (lf 8255135771) (lf 8255135771)) (node (lf 70927023808577) (lf 122052099670028) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 2080612377) (lf 8264898033328603856920) (lf 2080612377) (lf 2080612377)) (node (lf 68723570860085) (lf 7084387492795500675124) (lf 68723570860085) (lf 68723570860085)) (node (lf 134155788370084) (lf 130853897093188) (lf 134155788370084) (lf 134155788370084)) (node (lf 3490073) (lf 8191093040436098662420) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134610055) (lf 3293535) (lf 891802890871013412) (lf 10134610055)) (node (lf 828759099802173604) (lf 8855337961075482624028) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 811075) (lf 9298185957018279116896) (lf 811075) (lf 811075)) (node (lf 7584194609) (lf 8781343808202534502408) (lf 7584194609) (lf 7584194609))) (node (node (lf 83418980840616371656237074) (lf 864776900026302492) (lf 108858899480644) (lf 83418980840616371656237074)) (node (lf 62125695688749) (lf 7084333443002902364200) (lf 62125695688749) (lf 62125695688749)) (node (lf 51132995510293) (lf 12013043724) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 81371108376588) (lf 8389615675) (lf 8389615675))) (node (node (lf 86871888846994) (lf 1116998270368809024) (lf 86871888846994) (lf 86871888846994)) (node (lf 1515687) (lf 8412616112101741101100) (lf 1515687) (lf 1515687)) (node (lf 53332690001951) (lf 90167201652772) (lf 53332690001951) (lf 53332690001951)) (node (lf 116061638510494949099438144) (lf 666610817424326670) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 303139) (lf 7379562404179991855128) (lf 303139) (lf 303139)) (node (lf 106115557187741) (lf 9371846811632964010042) (lf 106115557187741) (lf 106115557187741)) (node (lf 6913040425) (lf 1071965574978715718) (lf 6913040425) (lf 6913040425)) (node (lf 3244331) (lf 9445579723841686962196) (lf 3244331) (lf 3244331)))) (node (node (node (lf 6198790635083801870468) (lf 3285391) (lf 9445732855025110859812) (lf 6198790635083801870468)) (node (lf 3288702989) (lf 9298194926834138529820) (lf 3288702989) (lf 3288702989)) (node (lf 126458200129735) (lf 9298276031209849946212) (lf 126458200129735) (lf 126458200129735)) (node (lf 2056439) (lf 846751501300236296) (lf 2056439) (lf 2056439))) (node (node (lf 117108525670533) (lf 1026907586123563038) (lf 1153030364848685126) (lf 117108525670533)) (node (lf 106114751783081) (lf 8412616109902717845544) (lf 106114751783081) (lf 106114751783081)) (node (lf 9076798001593970114710) (lf 140749501890572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224768189) (lf 891802890870751244) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6241361941) (lf 1117015862554853472) (lf 6241361941) (lf 6241361941)) (node (lf 4362543129) (lf 9298185928430976794668) (lf 4362543129) (lf 4362543129)) (node (lf 1144037465621446814) (lf 98418102730800) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3195139) (lf 8781442890692871716878) (lf 3195139) (lf 3195139))) (node (node (lf 99517145063587) (lf 9298239960631389061144) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905971869) (lf 8486511185782886891584) (lf 139100905971869) (lf 139100905971869)) (node (lf 8120770601) (lf 1153043562411065438) (lf 8120770601) (lf 8120770601)) (node (lf 3408183) (lf 999880488385232916) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 9445804903823055896596) (lf 155653)) (node (lf 125905692598437) (lf 7379409283991684235292) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401632412) (lf 8855464081656258527296) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7449976939) (lf 140754065293420) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454317793767399556) (lf 3391859) (lf 846773493143404592) (lf 7379454317793767399556)) (node (lf 4094009357) (lf 9298275991627431346204) (lf 4094009357) (lf 4094009357)) (node (lf 4899528773) (lf 9298276037806919712880) (lf 4899528773) (lf 4899528773)) (node (lf 2056403) (lf 8781496930589865377800) (lf 2056403) (lf 2056403))) (node (node (lf 7822230220957885309074) (lf 864783497096069160) (lf 1153030364848816198) (lf 7822230220957885309074)) (node (lf 97318390276241) (lf 9371846801737359360040) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101255881) (lf 78069889392654) (lf 15101255881) (lf 15101255881)) (node (lf 139105000128700) (lf 1153011673150554124) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 51129237020685) (lf 1117018061578109028) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416622745) (lf 9150666019036560490540) (lf 12416622745) (lf 12416622745)) (node (lf 8657838175) (lf 1153018270221000752) (lf 8657838175) (lf 8657838175)) (node (lf 3547567) (lf 9445579720543152078862) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3162439) (lf 999883785980379162) (lf 1089541)) (node (lf 11342766215) (lf 6862963500321660567580) (lf 11342766215) (lf 11342766215)) (node (lf 12819226783) (lf 9150593976835685220424) (lf 12819226783) (lf 12819226783)) (node (lf 1957999) (lf 5460875831733246869512) (lf 1957999) (lf 1957999))) (node (node (lf 95667176464518) (lf 3539325) (lf 1071953475720151088) (lf 95667176464518)) (node (lf 12617883812) (lf 8264952079822667284510) (lf 12617883812) (lf 12617883812)) (node (lf 7449731143) (lf 891811141637423112) (lf 7449731143) (lf 7449731143)) (node (lf 16712114405) (lf 1152996279988224008) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642887) (lf 1008900884195442732) (lf 14429642887) (lf 14429642887)) (node (lf 417811) (lf 9298239969427482083368) (lf 417811) (lf 417811)) (node (lf 1117015867253227720) (lf 81371846967316) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 9445881521099734106302) (lf 108856349327372) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122606218076311) (lf 8855139800492854706200) (lf 122606218076311) (lf 122606218076311)) (node (lf 138001394393243) (lf 9371846805035894243374) (lf 138001394393243) (lf 138001394393243)) (node (lf 6778806309) (lf 135802974158916) (lf 6778806309) (lf 6778806309)) (node (lf 3244303) (lf 999877189850349582) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 792723698934480932) (lf 1006706695)) (node (lf 3825606697) (lf 7379562406379015110684) (lf 3825606697) (lf 3825606697)) (node (lf 141300197728433) (lf 9372081006510169096264) (lf 141300197728433) (lf 141300197728433)) (node (lf 139654084812974) (lf 8191020976244990836744) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 10403094675) (lf 774702708455473176) (lf 999902477678247996) (lf 10403094675)) (node (lf 105015240155279) (lf 9372026940224896368670) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 98416625664012) (lf 5839167571) (lf 5839167571)) (node (lf 2023655) (lf 78072573444108) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 900818891184865332) (lf 1269787) (lf 1269787)) (node (lf 103915996881045) (lf 9297969755648862617644) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725987057749) (lf 1071941381091909658) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889590881) (lf 1071978764487606284) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 6510092319) (lf 7084324427007554584600) (lf 6510092319) (lf 6510092319)) (node (lf 68723839311925) (lf 9298023803242437673012) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407143526599) (lf 140754065293380) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326235) (lf 792714902841458708) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122313) (lf 3309929) (lf 1153011673150816292) (lf 1122313)) (node (lf 3959808045) (lf 8486457122796149047324) (lf 3959808045) (lf 3959808045)) (node (lf 11953940559313576148996) (lf 9371981940512506298464) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175194289) (lf 738665111853760520) (lf 16175194289) (lf 16175194289))) (node (node (lf 117108257235091) (lf 1035913685866692636) (lf 130849266434116) (lf 117108257235091)) (node (lf 62125695672361) (lf 8855220874082240544808) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443416725) (lf 12013240332) (lf 16443416725) (lf 16443416725)) (node (lf 139654890217658) (lf 846761396367736844) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 1946378261) (lf 1008916277358231624) (lf 1946378261) (lf 1946378261)) (node (lf 1466519) (lf 9371846803936382615596) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664186958) (lf 846775148047990832) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224751857) (lf 693632415188598798) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15235080355) (lf 8265042148516679974936) (lf 15235080355) (lf 15235080355)) (node (lf 103916399599773) (lf 8412616123096857378880) (lf 103916399599773) (lf 103916399599773)) (node (lf 8121016361) (lf 12013371484) (lf 8121016361) (lf 8121016361)) (node (lf 3211569) (lf 1071938082557165588) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548871) (lf 3326269) (lf 6936768489915630878746) (lf 548871)) (node (lf 6641602578041397330052) (lf 8855148809891132719132) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592315) (lf 9150666030031676768320) (lf 4362592315) (lf 4362592315)) (node (lf 7449960547) (lf 666607512983797768) (lf 7449960547) (lf 7449960547))) (node (node (lf 1206988891270258692) (lf 3539315) (lf 96763197816880) (lf 1206988891270258692)) (node (lf 26941055082509) (lf 6420223629252828135454) (lf 26941055082509) (lf 26941055082509)) (node (lf 1477220814650114056) (lf 12013461572) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1728691) (lf 999873890375729160) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1035920282936459304) (lf 1153043558988234844) (lf 1237015)) (node (lf 132504104607913) (lf 8855446054063609479208) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430052505) (lf 891811142040076302) (lf 14430052505) (lf 14430052505)) (node (lf 70927023595583) (lf 96763197653004) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 12617752730) (lf 1117019161089736806) (lf 12617752730) (lf 12617752730)) (node (lf 16711688377) (lf 9372062976718496792620) (lf 16711688377) (lf 16711688377)) (node (lf 17248821471) (lf 103366106251324) (lf 17248821471) (lf 17248821471)) (node (lf 3227913) (lf 78072573886478) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 891797394789285914) (lf 4630585349)) (node (lf 11745419399) (lf 8486276978811053899804) (lf 11745419399) (lf 11745419399)) (node (lf 4362592305) (lf 8855464086054305038408) (lf 4362592305) (lf 4362592305)) (node (lf 69826438291503) (lf 639585918440816648) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731956873) (lf 3441023) (lf 9445732861622180626480) (lf 9731956873)) (node (lf 4228259887) (lf 8855301933377975222302) (lf 4228259887) (lf 4228259887)) (node (lf 7449731087) (lf 999897532694511624) (lf 7449731087) (lf 7449731087)) (node (lf 16980549845) (lf 1071931485487726600) (lf 16980549845) (lf 16980549845))) (node (node (lf 1677910025) (lf 1116987275252531244) (lf 1677910025) (lf 1677910025)) (node (lf 1466515) (lf 9372080988917983051816) (lf 1466515) (lf 1466515)) (node (lf 1117015867118911640) (lf 135799619026964) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2105473) (lf 130849266237452) (lf 2105473) (lf 2105473))) (node (node (lf 122606218043535) (lf 7084261376612771282968) (lf 122606218043535) (lf 122606218043535)) (node (lf 1126004372998078618) (lf 9371954891426951331886) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852564549) (lf 16576643140) (lf 7852564549) (lf 7852564549)) (node (lf 3391763) (lf 9445804900524521013262) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1543626759) (lf 3244381) (lf 9445525689442251440164) (lf 1543626759)) (node (lf 92919941079177) (lf 8486367050803601473564) (lf 92919941079177) (lf 92919941079177)) (node (lf 1153027620231151800) (lf 9298185950421209350228) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584211053) (lf 6493947543058389352456) (lf 7584211053) (lf 7584211053))) (node (node (lf 1220629) (lf 1008889889079164952) (lf 999902478617788476) (lf 1220629)) (node (lf 131404458745999) (lf 8264916056523206393896) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 96760446189580) (lf 14430134419) (lf 14430134419)) (node (lf 17249018101) (lf 738671705165299724) (lf 17249018101) (lf 17249018101))) (node (node (lf 10404369013426501156891) (lf 864793392700719162) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9002857885867424759972) (lf 8265006130714777223212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492374438441861204) (lf 806241101328810020) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889394241) (lf 1153052355081388044) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6510092313) (lf 6641611576436974796824) (lf 6510092313) (lf 6510092313)) (node (lf 68723570810925) (lf 8412724202890844700724) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108016365720846502) (lf 135802974339142) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178789) (lf 792714905525813268) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205143286557491204) (lf 3260781) (lf 9445624768634053771300) (lf 9740205143286557491204)) (node (lf 1342104577880981538) (lf 9298167905236374257692) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 98531217821735768226848834) (lf 9298276029010826690656) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1007667) (lf 792708305771692040) (lf 1007667) (lf 1007667))) (node (node (lf 86321931657349) (lf 1144000076923781148) (lf 1153043558988234820) (lf 86321931657349)) (node (lf 11216124826914795126824) (lf 8265006128515753967656) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 52232641372183) (lf 7248175116) (lf 52232641372183) (lf 52232641372183)) (node (lf 70926889492573) (lf 999883785980035084) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15944730714125) (lf 1135017066924834888) (lf 15944730714125) (lf 15944730714125)) (node (lf 1368215) (lf 8855446056262632734764) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424395685918) (lf 96765009756208) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9482770506747171700960) (lf 738668411462385678) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 55528894341157) (lf 8855446045267516456984) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557138589) (lf 9298059838636526469184) (lf 106115557138589) (lf 106115557138589)) (node (lf 7584129065) (lf 130849870561372) (lf 7584129065) (lf 7584129065)) (node (lf 3326257) (lf 891794097328144404) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 9518817198302440767492) (lf 3522881) (lf 8191147086930162090010) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 7084306414808068325404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 9372062987713613070400) (lf 4228243487) (lf 4228243487)) (node (lf 68727060930667) (lf 846751500762972168) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1216014783430647814) (lf 3424633) (lf 1153018270220582960) (lf 1216014783430647814)) (node (lf 59926672416781) (lf 8855193846986918133790) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646729) (lf 1112467182413004808) (lf 1646729) (lf 1646729)) (node (lf 8121131093) (lf 891787499184635912) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838725143) (lf 1144006673993547816) (lf 1153043558988349534) (lf 5838725143)) (node (lf 8855301943827497320616) (lf 8486529186987256873000) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101239449) (lf 98415821029390) (lf 15101239449) (lf 15101239449)) (node (lf 141304358985951) (lf 1153018270220419084) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 6375596059) (lf 1144046256412147824) (lf 6375596059) (lf 6375596059)) (node (lf 9150449853405299277976) (lf 7379562416274619760686) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 7181475939) (lf 103366106382396) (lf 7181475939) (lf 7181475939)) (node (lf 3178765) (lf 8191246159524894654478) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 9445624763136495632410) (lf 2483200005)) (node (lf 1384489) (lf 8264925057125391384604) (lf 1384489) (lf 1384489)) (node (lf 4362543153) (lf 8855473093253559795784) (lf 4362543153) (lf 4362543153)) (node (lf 110621361578709332567638062) (lf 639585921125171208) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1204243) (lf 123154966773827) (lf 103360267583548) (lf 1204243)) (node (lf 61026184060967) (lf 9371846796239801221150) (lf 61026184060967) (lf 61026184060967)) (node (lf 1974497) (lf 74774777528328) (lf 1974497) (lf 1974497)) (node (lf 16443416757) (lf 693632409685573644) (lf 16443416757) (lf 16443416757))) (node (node (lf 84122774184073) (lf 900815592649981998) (lf 84122774184073) (lf 84122774184073)) (node (lf 93089501971846011145191444) (lf 8264925065921484406828) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6241869851) (lf 806241100657721370) (lf 6241869851) (lf 6241869851)) (node (lf 70927023841345) (lf 108858899480588) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 999903581552459926) (lf 9150296712871999160344) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738222026781) (lf 9371981913024715604014) (lf 35738222026781) (lf 35738222026781)) (node (lf 134155788370084) (lf 12013371460) (lf 134155788370084) (lf 134155788370084)) (node (lf 3277077) (lf 738671707312914452) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3162463) (lf 846766897147379748) (lf 10134560903)) (node (lf 101716168319113) (lf 9371810766343270563868) (lf 101716168319113) (lf 101716168319113)) (node (lf 565315) (lf 8855446079352376918102) (lf 565315) (lf 565315)) (node (lf 7584210993) (lf 693629115579973640) (lf 7584210993) (lf 7584210993))) (node (node (lf 46732801187861) (lf 756690508969213980) (lf 1153024867290677308) (lf 46732801187861)) (node (lf 1450033) (lf 9150359772062875484200) (lf 1450033) (lf 1450033)) (node (lf 51132995624981) (lf 103366105989132) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 891794094777597964) (lf 2056315) (lf 2056315))) (node (node (lf 102814874558611) (lf 1008911879311720512) (lf 102814874558611) (lf 102814874558611)) (node (lf 93696104730989123072213014) (lf 9298023798844391161900) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441811996) (lf 90166127910948) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926084087873) (lf 7305577264003856629774) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1297089473536032792) (lf 7084360455804573614104) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 95509714830349899919622172) (lf 9298185932829023305780) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7584145509) (lf 108859637989446) (lf 7584145509) (lf 7584145509)) (node (lf 3326245) (lf 846758099980615700) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152083657170948) (lf 3211631) (lf 1153011673151012900) (lf 9740205152083657170948)) (node (lf 1417261) (lf 9298185919634883772444) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768159698950) (lf 9150621013826612281444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007267) (lf 792708308456046600) (lf 2007267) (lf 2007267))) (node (node (lf 117108257235077) (lf 900806796556959774) (lf 999907975236386886) (lf 117108257235077)) (node (lf 97318524526761) (lf 9298023796645367906344) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967038151) (lf 130849266098188) (lf 14967038151) (lf 14967038151)) (node (lf 68726792364093) (lf 792723697592205324) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569883) (lf 1026943870007279712) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543157) (lf 8486529189186280128556) (lf 4362543157) (lf 4362543157)) (node (lf 139653010940118) (lf 96765009952816) (lf 139653010940118) (lf 139653010940118)) (node (lf 9482770504547611443392) (lf 792711605917188110) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 88255274414894044026257412) (lf 8855464059666025971736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472861) (lf 9371900858127027437632) (lf 139101174472861) (lf 139101174472861)) (node (lf 8121098313) (lf 135804585082974) (lf 8121098313) (lf 8121098313)) (node (lf 3506485) (lf 81371108966420) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 846761398515499034) (lf 1204359)) (node (lf 3154436131) (lf 8486258964412544385052) (lf 3154436131) (lf 3154436131)) (node (lf 17114341567) (lf 9371909869724328706120) (lf 17114341567) (lf 17114341567)) (node (lf 13429734148749317144620) (lf 999873890375270408) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 96216999387271) (lf 3219847) (lf 8781541988576371720240) (lf 96216999387271)) (node (lf 59927477723149) (lf 8855211861385427648542) (lf 59927477723149) (lf 59927477723149)) (node (lf 876611) (lf 1112485874110955528) (lf 876611) (lf 876611)) (node (lf 8389566517) (lf 9445624753240890982408) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546515) (lf 864785696119324716) (lf 10671546515) (lf 10671546515)) (node (lf 8855301943827363070096) (lf 8855473075661373751336) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711950537) (lf 1153019920428040206) (lf 16711950537) (lf 16711950537)) (node (lf 140204578824415) (lf 999902477677985804) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6375596047) (lf 5829873772398985314328) (lf 6375596047) (lf 6375596047)) (node (lf 4228341787) (lf 8412616113201252728878) (lf 4228341787) (lf 4228341787)) (node (lf 126459139874978) (lf 1153024870713393212) (lf 126459139874978) (lf 126459139874978)) (node (lf 3293453) (lf 999877188910809102) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 8781650062872800903194) (lf 11074084997)) (node (lf 26940786647049) (lf 7084360458003596869660) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744829) (lf 9298239987019668127816) (lf 141300197744829) (lf 141300197744829)) (node (lf 140203907735727) (lf 6493920521460625080328) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1812127763) (lf 1080987063388209219) (lf 891816086486958140) (lf 1812127763)) (node (lf 7449468943) (lf 9371954882630858309662) (lf 7449468943) (lf 7449468943)) (node (lf 15101141137) (lf 1112519958971924488) (lf 15101141137) (lf 15101141137)) (node (lf 974951) (lf 78069889089548) (lf 974951) (lf 974951))) (node (node (lf 10268876937) (lf 1080959577745129518) (lf 10268876937) (lf 10268876937)) (node (lf 103916265447589) (lf 6862999537914772619308) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725987057755) (lf 98416626204698) (lf 68725987057755) (lf 68725987057755)) (node (lf 70927023743073) (lf 7248510988) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 4362330141) (lf 8412471985918548705304) (lf 4362330141) (lf 4362330141)) (node (lf 68723570860077) (lf 9297996781644673400884) (lf 68723570860077) (lf 68723570860077)) (node (lf 16376438948) (lf 135805658841156) (lf 16376438948) (lf 16376438948)) (node (lf 3162395) (lf 738671709997269012) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 90166128050212) (lf 11208351879)) (node (lf 792726454291169416) (lf 9150485866255372320796) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 55531042054213) (lf 9371972933313251541088) (lf 55531042054213) (lf 55531042054213)) (node (lf 70926084186161) (lf 9445426594857286320136) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 83418980840616371454885892) (lf 900805697045331996) (lf 1071965570347876420) (lf 83418980840616371454885892)) (node (lf 35737416622121) (lf 7379481348182792060968) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135043605) (lf 7986511884) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523833451) (lf 1071938082556772364) (lf 8523833451) (lf 8523833451))) (node (node (lf 102265185861787) (lf 1135012668878323776) (lf 102265185861787) (lf 102265185861787)) (node (lf 1515671) (lf 8486403088396713525292) (lf 1515671) (lf 1515671)) (node (lf 69825498701855) (lf 98417297424420) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304359002361) (lf 8781316789903305113614) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6644080675) (lf 7822284261949826400280) (lf 6644080675) (lf 6644080675)) (node (lf 139101174472891) (lf 9298185936127558189114) (lf 139101174472891) (lf 139101174472891)) (node (lf 8121098343) (lf 1153030368271532102) (lf 8121098343) (lf 8121098343)) (node (lf 3309867) (lf 891794094777991188) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7379382255801213173892) (lf 3309935) (lf 1071946878650515492) (lf 7379382255801213173892)) (node (lf 7315267629) (lf 9371981903129110954012) (lf 7315267629) (lf 7315267629)) (node (lf 117661167575174) (lf 9372063007504822370404) (lf 117661167575174) (lf 117661167575174)) (node (lf 2023651) (lf 7305757404690416893960) (lf 2023651) (lf 2023651))) (node (node (lf 117110136348821) (lf 1080950781652107294) (lf 999907976175927366) (lf 117110136348821)) (node (lf 132503030849705) (lf 8486403086197690269736) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101255893) (lf 140754065293324) (lf 15101255893) (lf 15101255893)) (node (lf 141304224719037) (lf 90166127788044) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4093878285) (lf 1135030261064368224) (lf 4093878285) (lf 4093878285)) (node (lf 8120705081) (lf 9371972904725949218860) (lf 8120705081) (lf 8120705081)) (node (lf 139652943757470) (lf 135801498075184) (lf 139652943757470) (lf 139652943757470)) (node (lf 3227907) (lf 9445525677347623534606) (lf 3227907) (lf 3227907))) (node (node (lf 99517413499043) (lf 9298275989428408090648) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905906333) (lf 8855446067257749012544) (lf 139100905906333) (lf 139100905906333)) (node (lf 13282196226605658701896) (lf 1153057309192093790) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3424567) (lf 8781650059574266019860) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3178813) (lf 738675005847797786) (lf 286725)) (node (lf 125906229469349) (lf 7822131141761518780444) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298010295745849426076) (lf 9298185939426093072448) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7315742819) (lf 1153052358504087662) (lf 7315742819) (lf 7315742819))) (node (node (lf 147336437276676) (lf 3424627) (lf 8191201142220318539824) (lf 147336437276676)) (node (lf 7315365933) (lf 9372062967922403770396) (lf 7315365933) (lf 7315365933)) (node (lf 40136939708425) (lf 9372063014101892137072) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056371) (lf 9445579717244617195528) (lf 2056371) (lf 2056371))) (node (node (lf 7822230218758660702340) (lf 900812294115098664) (lf 9445804931310846591046) (lf 7822230218758660702340)) (node (lf 132503030833321) (lf 8855401018067335692328) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711950551) (lf 98415820701710) (lf 16711950551) (lf 16711950551)) (node (lf 140754468896956) (lf 846773490995822604) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 51131384569869) (lf 1135032460087623780) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622837) (lf 9298239971626505338924) (lf 16711622837) (lf 16711622837)) (node (lf 8657838173) (lf 1153057306105086000) (lf 8657838173) (lf 8657838173)) (node (lf 3383707) (lf 891790796243107854) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3211591) (lf 84669643653146) (lf 872488965)) (node (lf 15503532199) (lf 7379472334386467536924) (lf 15503532199) (lf 15503532199)) (node (lf 17114325167) (lf 9298167929425630068808) (lf 17114325167) (lf 17114325167)) (node (lf 69826572574823) (lf 5682236760618164142088) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95668115996815) (lf 3359103) (lf 1153018270220779568) (lf 95668115996815)) (node (lf 103365905588388) (lf 8412526032412612132894) (lf 103365905588388) (lf 103365905588388)) (node (lf 5302181903) (lf 1112497968739041288) (lf 5302181903) (lf 5302181903)) (node (lf 16712114389) (lf 999873891315466248) (lf 16712114389) (lf 16712114389))) (node (node (lf 7895918115861830975622) (lf 1026915282704957484) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482931) (lf 9372026945722454507560) (lf 1482931) (lf 1482931)) (node (lf 1008923978503880856) (lf 98416223551508) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 9445881521099733975230) (lf 6174572556) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014032031887) (lf 6198817661073102192664) (lf 105014032031887) (lf 105014032031887)) (node (lf 855787295844221082) (lf 8486511175887282241582) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7852630117) (lf 6174572595) (lf 7852630117) (lf 7852630117)) (node (lf 3260687) (lf 9445732842930482954254) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1543577607) (lf 3490135) (lf 7305703376888051138596) (lf 1543577607)) (node (lf 3288670217) (lf 7822284264148849655836) (lf 3288670217) (lf 3288670217)) (node (lf 141300197695665) (lf 8412724220483030745172) (lf 141300197695665) (lf 141300197695665)) (node (lf 1144046262788341934) (lf 666607518889443336) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14161191059) (lf 810731505474502680) (lf 103361341521980) (lf 14161191059)) (node (lf 131404458762415) (lf 6420241649148895789096) (lf 131404458762415) (lf 131404458762415)) (node (lf 5704933395) (lf 135800021008396) (lf 5704933395) (lf 5704933395)) (node (lf 2023639) (lf 1071934784021839884) (lf 2023639) (lf 2023639))) (node (node (lf 50031738724379) (lf 1008905282241953844) (lf 50031738724379) (lf 50031738724379)) (node (lf 134702859460757) (lf 7084387488397454164012) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332555767837) (lf 1071955127940530202) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889590849) (lf 1153043558988234764) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 4362313753) (lf 8264916047727113371672) (lf 4362313753) (lf 4362313753)) (node (lf 35738221912093) (lf 8265042163909842763828) (lf 35738221912093) (lf 35738221912093)) (node (lf 127008828350631) (lf 108857825738803) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178785) (lf 7305703368091958116372) (lf 3178785) (lf 3178785)))) (node (node (node (lf 22541666164743) (lf 3178861) (lf 891802892347424804) (lf 22541666164743)) (node (lf 7181033517) (lf 8412724189696705167388) (lf 7181033517) (lf 7181033517)) (node (lf 11953940565910645915652) (lf 9150666047623862812768) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17248952497) (lf 8191093033839028895752) (lf 17248952497) (lf 17248952497))) (node (node (lf 99516339626131) (lf 1080949682140479516) (lf 140746079043652) (lf 99516339626131)) (node (lf 62126769446957) (lf 8264952085320225423400) (lf 62126769446957) (lf 62126769446957)) (node (lf 134154714497172) (lf 16576643084) (lf 134154714497172) (lf 134154714497172)) (node (lf 2072701) (lf 84666958954508) (lf 2072701) (lf 2072701))) (node (node (lf 1946378253) (lf 1035937875122503752) (lf 1946378253) (lf 1946378253)) (node (lf 1564839) (lf 8855392013067104190508) (lf 1564839) (lf 1564839)) (node (lf 105784551419033653416149022) (lf 1112492473865175088) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224751809) (lf 738668408778031118) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1017911383462019235) (lf 8855337958876459368472) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100906021037) (lf 8486403099391829803072) (lf 139100906021037) (lf 139100906021037)) (node (lf 6912811049) (lf 16576774236) (lf 6912811049) (lf 6912811049)) (node (lf 3244337) (lf 1153002877057794068) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 792718201376342042) (lf 286739)) (node (lf 8412526040113757855906) (lf 9297870667660967264284) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592303) (lf 9298239982621621616704) (lf 4362592303) (lf 4362592303)) (node (lf 909419) (lf 693629111150673928) (lf 909419) (lf 909419))) (node (node (lf 1171471) (lf 3252619) (lf 999895880608284720) (lf 1171471)) (node (lf 59926672416805) (lf 7084306415907579953182) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646791) (lf 98415417589768) (lf 1646791) (lf 1646791)) (node (lf 9224480056518695862450) (lf 74774039003144) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2080579607) (lf 1080956279210246184) (lf 130849266565212) (lf 2080579607)) (node (lf 132503030800529) (lf 9150593959243499175976) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711868569) (lf 98415820898318) (lf 16711868569) (lf 16711868569)) (node (lf 115457138711704186634747966) (lf 999895880608120844) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12617752724) (lf 1135033559599251558) (lf 12617752724) (lf 12617752724)) (node (lf 12416524441) (lf 9372080991117006307372) (lf 12416524441) (lf 12416524441)) (node (lf 17248821471) (lf 135802303250492) (lf 17248821471) (lf 17248821471)) (node (lf 3260681) (lf 1071934784022282254) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 8191246166121964421146) (lf 1409392645)) (node (lf 15503581351) (lf 8855211860285916020764) (lf 15503581351) (lf 15503581351)) (node (lf 4362575921) (lf 9150611991234194735176) (lf 4362575921) (lf 4362575921)) (node (lf 110621361578709332567834702) (lf 7305550239107557474312) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 11879456911) (lf 3178881) (lf 1071953475720282160) (lf 11879456911)) (node (lf 3288719375) (lf 9150449838557864919070) (lf 3288719375) (lf 3288719375)) (node (lf 1843401) (lf 999873892053663752) (lf 1843401) (lf 1843401)) (node (lf 16980549813) (lf 1152996279988355080) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677893641) (lf 1135001673762045996) (lf 1677893641) (lf 1677893641)) (node (lf 1482805) (lf 6641611587432091074604) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 1071938082557026324) (lf 6376104027) (lf 6376104027)) (node (lf 70927023841401) (lf 140746078846988) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122608365592719) (lf 7379409281792660979736) (lf 122608365592719) (lf 122608365592719)) (node (lf 1548349) (lf 8486529190285791756334) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 122057803939908) (lf 6778560549) (lf 6778560549)) (node (lf 3522835) (lf 693635712649740308) (lf 3522835) (lf 3522835)))) (node (node (node (lf 2617368583) (lf 3277149) (lf 7305757420083579682852) (lf 2617368583)) (node (lf 97318121824393) (lf 8855301932278463594524) (lf 97318121824393) (lf 97318121824393)) (node (lf 1153027620231151792) (lf 9298239993616737894484) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 70926084202605) (lf 6936669400828223897608) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 29139004497941) (lf 1080947483117223960) (lf 8781650081564498575420) (lf 29139004497941)) (node (lf 855780697969049742) (lf 8412490009113151242280) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 117661972979858) (lf 98418102239244) (lf 117661972979858) (lf 117661972979858)) (node (lf 16712114361) (lf 792714901499052044) (lf 16712114361) (lf 16712114361))) (node (node (lf 10404369013426366930962) (lf 1008908580776837178) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9002857885867424759956) (lf 8412580083304722071596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12839366271999406669852) (lf 98417297096740) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926621089889) (lf 6493920524759159963662) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1297071879068287000) (lf 8855220865286147522584) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 68723570810909) (lf 8486511179185817124916) (lf 68723570810909) (lf 68723570810909)) (node (lf 1108012517094375590) (lf 999907980940656710) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3195173) (lf 8781442893991406600212) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205152082650513412) (lf 3309933) (lf 999889283538714660) (lf 9740205152082650513412)) (node (lf 1342130966160048162) (lf 9371954881531346681884) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 98530627489893313900199942) (lf 9372063005305799114848) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 111830139851395718072385586) (lf 7305703361494888349704) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 99516339658901) (lf 756691608480841758) (lf 130849266565188) (lf 99516339658901)) (node (lf 11216124835161333678124) (lf 8412580081105698816040) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12618104422856248672278) (lf 12013371404) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889492541) (lf 84669643309068) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51129237069845) (lf 1144024266179592264) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023591) (lf 9150593961442522431532) (lf 2023591) (lf 2023591)) (node (lf 123710025162911) (lf 135801497747504) (lf 123710025162911) (lf 123710025162911)) (node (lf 9482770506747171700928) (lf 6936768483318561112078) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 88255274414894044227608610) (lf 9150593950447406153752) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139101174472885) (lf 9371846814931498893376) (lf 139101174472885) (lf 139101174472885)) (node (lf 8121000009) (lf 140749501890652) (lf 8121000009) (lf 8121000009)) (node (lf 3375413) (lf 8781541973183208931348) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 792718204060696602) (lf 1106053)) (node (lf 8412526040113757855876) (lf 7379454319987958022172) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575611) (lf 9372081002112122585152) (lf 12953575611) (lf 12953575611)) (node (lf 68727060930661) (lf 74771354189832) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1216014783430770703) (lf 3449251) (lf 891809489417191472) (lf 1216014783430770703)) (node (lf 33538124849165) (lf 7379472335485979164702) (lf 33538124849165) (lf 33538124849165)) (node (lf 745551) (lf 806229004821676040) (lf 745551) (lf 745551)) (node (lf 8121131061) (lf 8191246156226359771144) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671562903) (lf 783720902826508332) (lf 1153052355081388140) (lf 10671562903)) (node (lf 8855234388183685070992) (lf 8855464068462118993960) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711852233) (lf 78073312411662) (lf 16711852233) (lf 16711852233)) (node (lf 141304358887647) (lf 103358656905228) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2080563215) (lf 1135043455203901560) (lf 2080563215) (lf 2080563215)) (node (lf 1531963) (lf 8265006131814288850990) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 103362079850556) (lf 7181492323) (lf 7181492323)) (node (lf 3195149) (lf 891790798793261070) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3260747) (lf 999883785980575770) (lf 4630683653)) (node (lf 26940786663433) (lf 8855220867485170778140) (lf 26940786663433) (lf 26940786663433)) (node (lf 8657575985) (lf 9150620998433449492552) (lf 8657575985) (lf 8657575985)) (node (lf 110621361578709332299202606) (lf 8781289765007005958152) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1543675923) (lf 131951059927107) (lf 999902477678051388) (lf 1543675923)) (node (lf 34637904994319) (lf 8412724190796216795166) (lf 34637904994319) (lf 34637904994319)) (node (lf 1843345) (lf 135798813720584) (lf 1843345) (lf 1843345)) (node (lf 9298276040562678857908) (lf 738668406630367244) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10268893333) (lf 1008901983707070510) (lf 10268893333) (lf 10268893333)) (node (lf 93091568025198314593337380) (lf 8412499018511429255212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376087579) (lf 98416626008090) (lf 6376087579) (lf 6376087579)) (node (lf 70927023808625) (lf 1071965570347876364) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 999903581552459918) (lf 6346436649659320827928) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 68723839311931) (lf 9150666020136072118318) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369781412) (lf 16576774212) (lf 15369781412) (lf 15369781412)) (node (lf 3375385) (lf 7305649324896429572116) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3211615) (lf 8781496945983028166692) (lf 11208302727)) (node (lf 101716705222793) (lf 8265042150715703230492) (lf 101716705222793) (lf 101716705222793)) (node (lf 581699) (lf 8855464099248444571744) (lf 581699) (lf 581699)) (node (lf 70926084202545) (lf 8191047997842755108872) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 83417800140907063963435012) (lf 774704907478728732) (lf 108857825738820) (lf 83417800140907063963435012)) (node (lf 26941189365801) (lf 9297933724652820332584) (lf 26941189365801) (lf 26941189365801)) (node (lf 46734814781461) (lf 135802302988300) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523849851) (lf 81370034634764) (lf 8523849851) (lf 8523849851))) (node (node (lf 102815008776339) (lf 1035933477075992640) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515699) (lf 9371810775139363586092) (lf 1515699) (lf 1515699)) (node (lf 1826911) (lf 90167940186148) (lf 1826911) (lf 1826911)) (node (lf 116061638510497148659695712) (lf 666610816350584846) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 1335331) (lf 8264952076524132401176) (lf 1335331) (lf 1335331)) (node (lf 95509714830349899516968988) (lf 7379562422871689527354) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8121016421) (lf 135802974470214) (lf 8121016421) (lf 8121016421)) (node (lf 3162411) (lf 8191201126827155750932) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110512261111941) (lf 3244399) (lf 999889284478255140) (lf 110512261111941)) (node (lf 3288703013) (lf 8855473069064303984668) (lf 3288703013) (lf 3288703013)) (node (lf 127008023060679) (lf 9150666049822886068324) (lf 127008023060679) (lf 127008023060679)) (node (lf 2007251) (lf 8781442887394336833544) (lf 2007251) (lf 2007251))) (node (node (lf 117110136316053) (lf 963857191340261406) (lf 108858899660870) (lf 117110136316053)) (node (lf 97318524526737) (lf 9371810772940340330536) (lf 97318524526737) (lf 97318524526737)) (node (lf 14967038103) (lf 130853897093132) (lf 14967038103) (lf 14967038103)) (node (lf 114852675792889672658419772) (lf 846766893925957644) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1946329101) (lf 1035951069262037088) (lf 1946329101) (lf 1946329101)) (node (lf 3825639465) (lf 8855464070661142249516) (lf 3825639465) (lf 3825639465)) (node (lf 123160269340830) (lf 135801497944112) (lf 123160269340830) (lf 123160269340830)) (node (lf 9482761497348356702400) (lf 8191147080333092323342) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 88255274414894044227608580) (lf 8855473066865280729112) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 103915996946589) (lf 8855401031261475225664) (lf 103915996946589) (lf 103915996946589)) (node (lf 8121098281) (lf 1071978769118249054) (lf 8121098281) (lf 8121098281)) (node (lf 3522869) (lf 1071938082557362196) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 846761399589240858) (lf 1335431)) (node (lf 6912598055) (lf 8855193845887406506012) (lf 6912598055) (lf 6912598055)) (node (lf 12819325103) (lf 8412724213885960978504) (lf 12819325103) (lf 12819325103)) (node (lf 13429788193594314407980) (lf 74774038544392) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 96217938927759) (lf 3375485) (lf 9445624775231123537968) (lf 96217938927759)) (node (lf 103915728511141) (lf 7084333437505344225310) (lf 103915728511141) (lf 103915728511141)) (node (lf 876635) (lf 846775145363636232) (lf 876635) (lf 876635)) (node (lf 7852564533) (lf 999873890375925768) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429642899) (lf 900814493138354220) (lf 14429642899) (lf 14429642899)) (node (lf 434227) (lf 9150620980841263448104) (lf 434227) (lf 434227)) (node (lf 15101141145) (lf 806241100255068180) (lf 15101141145) (lf 15101141145)) (node (lf 140204578824383) (lf 103361341259788) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 6375858207) (lf 6198808653873847435288) (lf 6375858207) (lf 6375858207)) (node (lf 8254873627) (lf 8486403089496225153070) (lf 8254873627) (lf 8254873627)) (node (lf 1876069) (lf 1153057306910392380) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 78072574083086) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 1071941381092376602) (lf 11074183301)) (node (lf 3288670245) (lf 8264952078723155656732) (lf 3288670245) (lf 3288670245)) (node (lf 141300197744817) (lf 9372026963314640552008) (lf 141300197744817) (lf 141300197744817)) (node (lf 140203773452463) (lf 666607516205088776) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5570256915) (lf 1144037459110920259) (lf 8191246184813662093372) (lf 5570256915)) (node (lf 91277957943850287122137102) (lf 8855464062964560855070) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174882961) (lf 98415820259340) (lf 16174882961) (lf 16174882961)) (node (lf 974935) (lf 891790796242665484) (lf 974935) (lf 974935))) (node (node (lf 12416393365) (lf 1116988374764159022) (lf 12416393365) (lf 12416393365)) (node (lf 103916265447573) (lf 7084360466799689891884) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718605909) (lf 999897533902471194) (lf 68725718605909) (lf 68725718605909)) (node (lf 70927023743041) (lf 130849266434060) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 6509813789) (lf 8486258962213521129496) (lf 6509813789) (lf 6509813789)) (node (lf 68723570860061) (lf 7379562419573154644020) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 140746078847027) (lf 1892455) (lf 1892455)) (node (lf 3195163) (lf 8781388850795878055956) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13355835527) (lf 3342687) (lf 999889283538518052) (lf 13355835527)) (node (lf 828755251310133384) (lf 9298059818845317169180) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 46734143692805) (lf 8855473106447699329120) (lf 46734143692805) (lf 46734143692805)) (node (lf 8657969201) (lf 6493992579054663139336) (lf 8657969201) (lf 8657969201))) (node (node (lf 83418980840616371656237060) (lf 963856091828633628) (lf 1153030364848504900) (lf 83418980840616371656237060)) (node (lf 62125695688745) (lf 8264925063722461151272) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544308438262509879316) (lf 16576446476) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114833147) (lf 1153002877057400844) (lf 17114833147) (lf 17114833147))) (node (node (lf 102265051635858) (lf 1144019868133081152) (lf 102265051635858) (lf 102265051635858)) (node (lf 2023609) (lf 8855337969871575646252) (lf 2023609) (lf 2023609)) (node (lf 52232641437727) (lf 135800692768804) (lf 52232641437727) (lf 52232641437727)) (node (lf 141304359002305) (lf 9445399576558056931342) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 811043) (lf 8265006119719660945432) (lf 811043) (lf 811043)) (node (lf 103916399665325) (lf 7822320312737077985344) (lf 103916399665325) (lf 103916399665325)) (node (lf 7584145481) (lf 1153030364848906310) (lf 7584145481) (lf 7584145481)) (node (lf 3326251) (lf 81370035027988) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7379454313395251101828) (lf 3342703) (lf 1153011673151143972) (lf 7379454313395251101828)) (node (lf 4094009381) (lf 9150666010240467468316) (lf 4094009381) (lf 4094009381)) (node (lf 126457260597382) (lf 9372081021903331885156) (lf 126457260597382) (lf 126457260597382)) (node (lf 2023635) (lf 846751502910849032) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283269) (lf 1144001176435408926) (lf 8781650087062056714310) (lf 117110136283269)) (node (lf 106114751783057) (lf 8855337967672552390696) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430150857) (lf 806229005224329230) (lf 14430150857) (lf 14430150857)) (node (lf 140754468946164) (lf 999889283538255884) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 6241361933) (lf 1144037460319125600) (lf 6241361933) (lf 6241361933)) (node (lf 3825541145) (lf 9150620983040286703660) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 1071955129416925232) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 846754799835119630) (lf 3252619) (lf 3252619))) (node (node (lf 125905692565667) (lf 6198817663272125448220) (lf 125905692565667) (lf 125905692565667)) (node (lf 7084401006900703232156) (lf 9150593972437638709312) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13282196226605658701864) (lf 130853897093228) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3506487) (lf 9445732846229017837588) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155655) (lf 3277117) (lf 738675008532152346) (lf 155655)) (node (lf 99517413499013) (lf 8264852999531353325596) (lf 99517413499013) (lf 99517413499013)) (node (lf 9298023808193998979228) (lf 8855473088855513284672) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8255283307) (lf 1153057310265835630) (lf 8255283307) (lf 8255283307))) (node (node (lf 147337511018500) (lf 3473779) (lf 846773494217146416) (lf 147337511018500)) (node (lf 7315234829) (lf 9372080982320913285148) (lf 7315234829) (lf 7315234829)) (node (lf 4899528713) (lf 9372081028500401651824) (lf 4899528713) (lf 4899528713)) (node (lf 1859795) (lf 891787497708224520) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957683957892) (lf 1008898685172187176) (lf 122053039210588) (lf 7822230220957683957892)) (node (lf 132504104607917) (lf 8412724196293774934056) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101255833) (lf 78073312083982) (lf 15101255833) (lf 15101255833)) (node (lf 2089087) (lf 96761587040268) (lf 2089087) (lf 2089087))) (node (node (lf 103914386186389) (lf 1144039659342381156) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526441) (lf 9372026947921477763116) (lf 12953526441) (lf 12953526441)) (node (lf 1585337444088922204) (lf 103366106054716) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3178761) (lf 78071500144654) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 1071941381092048922) (lf 1409359877)) (node (lf 11745419427) (lf 8264916049926136627228) (lf 11745419427) (lf 11745419427)) (node (lf 17114325151) (lf 9371954905720602493000) (lf 17114325151) (lf 17114325151)) (node (lf 62129856897071) (lf 6493893499862860808200) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 95668115988614) (lf 3383707) (lf 999895881548021808) (lf 95668115988614)) (node (lf 1433647) (lf 7379562407478526738462) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 98415418245128) (lf 7449862223) (lf 7449862223)) (node (lf 16712114357) (lf 8781650052977196253192) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253401) (lf 1035922481959714860) (lf 1253401) (lf 1253401)) (node (lf 1532083) (lf 9298275998224501112872) (lf 1532083) (lf 1532083)) (node (lf 1117015867253227672) (lf 999897533499818004) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9445881518900173848766) (lf 122052099473420) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 122606218076303) (lf 6346391613663047041048) (lf 122606218076303) (lf 122606218076303)) (node (lf 1126004373065261234) (lf 8855446057362144362542) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7315693637) (lf 12013240388) (lf 7315693637) (lf 7315693637)) (node (lf 3293455) (lf 1071934784022609934) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617319431) (lf 3178845) (lf 792723700545093668) (lf 2617319431)) (node (lf 3825541129) (lf 8265006121918684200988) (lf 3825541129) (lf 3825541129)) (node (lf 869299194305118384) (lf 8855446078252865290324) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 139654017630382) (lf 8781316786604770230280) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14161240211) (lf 864774701003046936) (lf 1071960072789917756) (lf 14161240211)) (node (lf 131403519221903) (lf 7084324435803647606824) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 98417296834572) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 1152999578522468364) (lf 2039929) (lf 2039929))) (node (node (lf 10404224882845128286226) (lf 1035926880006225972) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 134702322458773) (lf 9297996777246626889772) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725987057693) (lf 1112519960179884058) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889525345) (lf 130849266565132) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 6509797401) (lf 8412490000317058220056) (lf 6509797401) (lf 6509797401)) (node (lf 68723839311917) (lf 8855337974269622157364) (lf 68723839311917) (lf 68723839311917)) (node (lf 131407143297191) (lf 108863664390214) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211553) (lf 792714904452071444) (lf 3211553) (lf 3211553)))) (node (node (node (lf 40134926082057) (lf 3195245) (lf 891802893421166628) (lf 40134926082057)) (node (lf 3959808035) (lf 8855446047466539712540) (lf 3959808035) (lf 3959808035)) (node (lf 1630279) (lf 9298240000213807661152) (lf 1630279) (lf 1630279)) (node (lf 140753663541424) (lf 738665112927502344) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 117108525670547) (lf 1116978479159509020) (lf 122053039210564) (lf 117108525670547)) (node (lf 62126769446953) (lf 7379562412976084877352) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 122057803939852) (lf 1761367) (lf 1761367)) (node (lf 70926889607261) (lf 891797393312530444) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 4093878299) (lf 1080973871396290632) (lf 4093878299) (lf 4093878299)) (node (lf 1564823) (lf 8412724198492798189612) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664186910) (lf 96761587064880) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 141304224686305) (lf 7305649321597894688782) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1351717) (lf 9371846792941266337816) (lf 1351717) (lf 1351717)) (node (lf 139100906021021) (lf 8855337980866691924032) (lf 139100906021021) (lf 139100906021021)) (node (lf 8121098341) (lf 130849266434099) (lf 8121098341) (lf 8121098341)) (node (lf 3260721) (lf 891794096254402580) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548883) (lf 3408193) (lf 7305703371390492999706) (lf 548883)) (node (lf 8412490009117514285188) (lf 6346436651858344083484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523358271) (lf 9372026958916594040896) (lf 8523358271) (lf 8523358271)) (node (lf 876643) (lf 738665108095467528) (lf 876643) (lf 876643))) (node (node (lf 1215997190170861574) (lf 3375481) (lf 96764271558704) (lf 1215997190170861574)) (node (lf 33538393350157) (lf 7379454321087469649950) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512009) (lf 135798812934152) (lf 13490512009) (lf 13490512009)) (node (lf 8389599349) (lf 1071931485487398920) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677910023) (lf 1116985076229275688) (lf 140746079174748) (lf 1677910023)) (node (lf 132504104607889) (lf 9298167911833444024360) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101239497) (lf 999897533097164814) (lf 15101239497) (lf 15101239497)) (node (lf 115457138711704186634616894) (lf 96764271394828) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1302559) (lf 1117024658647875696) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 8264952088618760306734) (lf 16711622825) (lf 16711622825)) (node (lf 2105569) (lf 999902483382517820) (lf 2105569) (lf 2105569)) (node (lf 3293449) (lf 1152999578522910734) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 891797395863027738) (lf 2483134469)) (node (lf 15503515783) (lf 6641611578635998052380) (lf 15503515783) (lf 15503515783)) (node (lf 70922862567473) (lf 9298185943824139583560) (lf 70922862567473) (lf 70922862567473)) (node (lf 110621361578709332567834670) (lf 639585920051429384) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11879456905) (lf 3309953) (lf 1153018270220910640) (lf 11879456905)) (node (lf 7449485359) (lf 8265042151815214858270) (lf 7449485359) (lf 7449485359)) (node (lf 1974473) (lf 1112511162878771208) (lf 1974473) (lf 1974473)) (node (lf 16443547861) (lf 9445804897225986129928) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825410057) (lf 1144008873016803372) (lf 3825410057) (lf 3825410057)) (node (lf 33538930286629) (lf 7084333445201925619756) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241869907) (lf 1071955127537877012) (lf 6241869907) (lf 6241869907)) (node (lf 70927023841393) (lf 108857825738764) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 855771350710796430) (lf 8264852997332330070040) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738222026805) (lf 9150611976940543574062) (lf 35738222026805) (lf 35738222026805)) (node (lf 59930162274341) (lf 122053777408068) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195157) (lf 693635713723482132) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764852231) (lf 3293533) (lf 846766896073637924) (lf 4764852231)) (node (lf 101716705222821) (lf 9150449837458353291292) (lf 101716705222821) (lf 101716705222821)) (node (lf 1153027620231119024) (lf 9372026969911710318676) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129856946225) (lf 693629113969360904) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46731190542357) (lf 1116976280136253464) (lf 9445732868219250393148) (lf 46731190542357)) (node (lf 1071961176731410598) (lf 8486276985408123666472) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1744981) (lf 96765009592332) (lf 1744981) (lf 1744981)) (node (lf 17249018041) (lf 846758097832804364) (lf 17249018041) (lf 17249018041))) (node (node (lf 87421711769747) (lf 1135009370343440442) (lf 87421711769747) (lf 87421711769747)) (node (lf 9002839869819446395028) (lf 8855301941074556616748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12839492374438441861148) (lf 135800692441124) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926621089857) (lf 6936642382528994508814) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 1297089471254331416) (lf 9150368770466037219352) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 68723570745373) (lf 8855446060660679245876) (lf 68723570745373) (lf 68723570745373)) (node (lf 1108016365720617126) (lf 108858899480627) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227941) (lf 9445525680646158417940) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605869319544422404) (lf 3342701) (lf 90167201988644) (lf 79791760605869319544422404)) (node (lf 1342130966965370924) (lf 8855464061865049227292) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 98531217785703672605851654) (lf 9372081019704308629600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023669) (lf 792708307382304776) (lf 2023669) (lf 2023669))) (node (node (lf 117108525703317) (lf 774706006990356510) (lf 140746079174724) (lf 117108525703317)) (node (lf 11216124835161333678120) (lf 8855301938875533361192) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14967038163) (lf 7986839564) (lf 14967038163) (lf 14967038163)) (node (lf 70926889361469) (lf 1071941381091704844) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 33537051025421) (lf 1008923973939626070) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023575) (lf 9298167914032467279916) (lf 2023575) (lf 2023575)) (node (lf 140202833862815) (lf 891811144321777712) (lf 140202833862815) (lf 140202833862815)) (node (lf 9482770506747171569856) (lf 792711604306575374) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 88255274378863047984037892) (lf 9298167903037351002136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557073053) (lf 8855392024062220468288) (lf 106115557073053) (lf 106115557073053)) (node (lf 8120999977) (lf 140754065293404) (lf 8120999977) (lf 8120999977)) (node (lf 3391797) (lf 9445624759837960749076) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 8781442897289941483546) (lf 1204357)) (node (lf 1368103) (lf 8264898035527627112476) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 8412670170690432434248) (lf 12953575599) (lf 12953575599)) (node (lf 68726792429613) (lf 891787497707765768) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961593105864873598982) (lf 3539321) (lf 8191246178216592326704) (lf 9961593105864873598982)) (node (lf 59927477723173) (lf 8264916051025648255006) (lf 59927477723173) (lf 59927477723173)) (node (lf 876623) (lf 806234502379896840) (lf 876623) (lf 876623)) (node (lf 8389566565) (lf 891787500258377736) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893319) (lf 810742500590780460) (lf 10268893319) (lf 10268893319)) (node (lf 8855301943827497320592) (lf 9150611973642008690728) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295834777) (lf 135799216373774) (lf 14295834777) (lf 14295834777)) (node (lf 141304358887615) (lf 891816085010481164) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6375596055) (lf 1144050654458658936) (lf 6375596055) (lf 6375596055)) (node (lf 4094124059) (lf 8486367060699206123566) (lf 4094124059) (lf 4094124059)) (node (lf 15504023779) (lf 135802303381564) (lf 15504023779) (lf 15504023779)) (node (lf 3244301) (lf 8781541969884674048014) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3293515) (lf 84669643849754) (lf 4630814725)) (node (lf 3288670247) (lf 9150368772665060474908) (lf 3288670247) (lf 3288670247)) (node (lf 96718788228421268288241712) (lf 9371981927318366765128) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140203907735783) (lf 9445372551661757775880) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1812111379) (lf 139647641436227) (lf 103361341325372) (lf 1812111379)) (node (lf 61027123601455) (lf 8855446048566051340318) (lf 61027123601455) (lf 61027123601455)) (node (lf 1974417) (lf 1071931485487259656) (lf 1974417) (lf 1974417)) (node (lf 991351) (lf 792711602964119564) (lf 991351) (lf 991351))) (node (node (lf 10268893321) (lf 1026916382216585262) (lf 10268893321) (lf 10268893321)) (node (lf 93091568025198314593337364) (lf 8855220876281263800364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107586587) (lf 135800021352474) (lf 6107586587) (lf 6107586587)) (node (lf 70927023808609) (lf 1153030364848504844) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 999903581552427150) (lf 7084306412609045069848) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 33539064504365) (lf 9372080992216517935150) (lf 33539064504365) (lf 33539064504365)) (node (lf 134155788370084) (lf 130849266237491) (lf 134155788370084) (lf 134155788370084)) (node (lf 3408153) (lf 738671708923527188) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3277151) (lf 9445579732637779984420) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 8412616103305648078876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 680003) (lf 9150612004428334268512) (lf 680003) (lf 680003)) (node (lf 8657969261) (lf 693629116653715464) (lf 8657969261) (lf 8657969261))) (node (node (lf 83418980732527781374738436) (lf 837755302262030364) (lf 999907975236206660) (lf 83418980732527781374738436)) (node (lf 35737416622125) (lf 9371720700947792756776) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327672045637) (lf 4563820556) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615723) (lf 999880487445102604) (lf 8389615723) (lf 8389615723))) (node (node (lf 837756402579759250) (lf 1080969473349779520) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564857) (lf 8265042159511796252716) (lf 1564857) (lf 1564857)) (node (lf 69825498701911) (lf 999897534573559844) (lf 69825498701911) (lf 69825498701911)) (node (lf 116061638510497148122693696) (lf 8191020979543525720078) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 2617548835) (lf 8855247886883911794712) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187757) (lf 9298023806540972556346) (lf 106115557187757) (lf 106115557187757)) (node (lf 6913040457) (lf 1071965570347876403) (lf 6913040457) (lf 6913040457)) (node (lf 3195179) (lf 846758101054357524) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92919001391241) (lf 3260783) (lf 8781650068370359042084) (lf 92919001391241)) (node (lf 4094042157) (lf 9150620974244193681436) (lf 4094042157) (lf 4094042157)) (node (lf 127008023044231) (lf 9298240002412830916708) (lf 127008023044231) (lf 127008023044231)) (node (lf 2007219) (lf 9445525674049088651272) (lf 2007219) (lf 2007219))) (node (node (lf 99516339626117) (lf 1008893187614048286) (lf 1071965570348056646) (lf 99516339626117)) (node (lf 132503030849709) (lf 8265042157312772997160) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430036119) (lf 135805658841100) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672658288700) (lf 90164517175308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4093878293) (lf 1080987065535823968) (lf 4093878293) (lf 4093878293)) (node (lf 8120639541) (lf 9150611975841031946284) (lf 8120639541) (lf 8120639541)) (node (lf 139653010940062) (lf 999897535378866224) (lf 139653010940062) (lf 139653010940062)) (node (lf 3162371) (lf 792711606990929934) (lf 3162371) (lf 3162371))) (node (node (lf 95119098552483) (lf 9150666008041444212760) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905971885) (lf 8412724209487914467392) (lf 139100905971885) (lf 139100905971885)) (node (lf 7583899689) (lf 1071978765091717214) (lf 7583899689) (lf 7583899689)) (node (lf 3359031) (lf 1153002877057990676) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335443) (lf 3293509) (lf 891797393312874522) (lf 1335443)) (node (lf 11342766243) (lf 9150341751067296202780) (lf 11342766243) (lf 11342766243)) (node (lf 12819325087) (lf 8486511190180933402696) (lf 12819325087) (lf 12819325087)) (node (lf 13429788191944845590572) (lf 1071931485486940168) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 96217938911367) (lf 3391869) (lf 999895880608481328) (lf 96217938911367)) (node (lf 11812577444) (lf 8264925058224903012382) (lf 11812577444) (lf 11812577444)) (node (lf 1486246157188972610) (lf 98415418048520) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 7852433461) (lf 74774039199752) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546503) (lf 954857688666898476) (lf 10671546503) (lf 10671546503)) (node (lf 483379) (lf 9371981909726180720680) (lf 483379) (lf 483379)) (node (lf 16711950489) (lf 81368424275988) (lf 16711950489) (lf 16711950489)) (node (lf 140203773386943) (lf 1071960072789655564) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 52228882915343) (lf 7084252369413516525592) (lf 52228882915343) (lf 52228882915343)) (node (lf 94905178124558541550665754) (lf 8855337970971087274030) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693667) (lf 108863664209988) (lf 7315693667) (lf 7315693667)) (node (lf 3162383) (lf 1071934784022478862) (lf 3162383) (lf 3162383)))) (node (node (node (lf 90169886703749) (lf 3490133) (lf 1153006175593005082) (lf 90169886703749)) (node (lf 2751766537) (lf 8855247889082935050268) (lf 2751766537) (lf 2751766537)) (node (lf 106115557171377) (lf 9298276015816687157320) (lf 106115557171377) (lf 106115557171377)) (node (lf 139654084813030) (lf 7305577260705321746440) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 82814444134824463330082835) (lf 702645114417414168) (lf 891816087560699964) (lf 82814444134824463330082835)) (node (lf 97318524477583) (lf 8855473070163815612446) (lf 97318524477583) (lf 97318524477583)) (node (lf 16175079569) (lf 135799215603724) (lf 16175079569) (lf 16175079569)) (node (lf 2040055) (lf 78071499702284) (lf 2040055) (lf 2040055))) (node (node (lf 12416393353) (lf 837768496401563700) (lf 12416393353) (lf 12416393353)) (node (lf 134702859493557) (lf 8264952087519248678956) (lf 134702859493557) (lf 134702859493557)) (node (lf 51133398294557) (lf 98416626335770) (lf 51133398294557) (lf 51133398294557)) (node (lf 70927023611969) (lf 140746079043596) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 4362330137) (lf 8855193843688383250456) (lf 4362330137) (lf 4362330137)) (node (lf 35738221977645) (lf 7822284277342989189172) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449927751) (lf 140749501890628) (lf 7449927751) (lf 7449927751)) (node (lf 3277083) (lf 9445471637450629873684) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 90167201792036) (lf 13355901063)) (node (lf 828759099802173576) (lf 9371846795140289593372) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 11953940565910847266882) (lf 9150621011627589025888) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 17248952559) (lf 738665110243147784) (lf 17248952559) (lf 17248952559))) (node (node (lf 86321931657363) (lf 1008892088102420508) (lf 122052099670084) (lf 86321931657363)) (node (lf 62126769446959) (lf 8412499016312405999656) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308434414017740820) (lf 108863664209932) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980598971) (lf 738675003700232204) (lf 16980598971) (lf 16980598971))) (node (node (lf 102265185853586) (lf 954873081829687368) (lf 102265185853586) (lf 102265185853586)) (node (lf 1564851) (lf 9150485875051465343020) (lf 1564851) (lf 1564851)) (node (lf 69825364418591) (lf 1071955128611618852) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358969585) (lf 693632412504244238) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11208532131) (lf 8855301930079440338968) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665309) (lf 7896107289032050409536) (lf 103916399665309) (lf 103916399665309)) (node (lf 7584145449) (lf 1153057307581481030) (lf 7584145449) (lf 7584145449)) (node (lf 3440943) (lf 999880487445495828) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7379454317793297612932) (lf 3482023) (lf 846773491532791856) (lf 7379454317793297612932)) (node (lf 3020201997) (lf 9298239962830412316700) (lf 3020201997) (lf 3020201997)) (node (lf 126458200121478) (lf 9150666050922397696102) (lf 126458200121478) (lf 126458200121478)) (node (lf 2023603) (lf 8191201120230085984264) (lf 2023603) (lf 2023603))) (node (node (lf 6641530511650192507012) (lf 774711504548495400) (lf 9445732873716808532038) (lf 6641530511650192507012)) (node (lf 132504104607919) (lf 9150485872852442087464) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711868629) (lf 806234502782550030) (lf 16711868629) (lf 16711868629)) (node (lf 1153060609606975676) (lf 90167201529868) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6241624093) (lf 1035953268285292644) (lf 6241624093) (lf 6241624093)) (node (lf 12953526453) (lf 9298194935630231552044) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329693) (lf 1153018270220443696) (lf 70925010329693) (lf 70925010329693)) (node (lf 3318163) (lf 846754801445732366) (lf 3318163) (lf 3318163))) (node (node (lf 99517413531813) (lf 6641539521041959993372) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697964) (lf 9298167925027583557696) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13282160192310947151912) (lf 135805658841196) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3522871) (lf 1071938082557493268) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p38033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49743ea5297a2d20bb294ac70105422e12949c051007201e2948c7170596190a1d4c327083e0ea2947c4bf18194a360bd816702fe3ba2945c5090ae54a26379895aa50f1a042e68646a50b25744a9873712b14a0e37283d2a503029431d8576a4ff1254377927d8b0a153a93dc327075149e61968104a4ef0d64167527580563caa3f5c80d0fd549b600a926ca4e709148a44883910619b2938c14d001a09c2937c01d041d49b600e820aa4d700c42d3877ca4d325dc2588c20a4cf1c6c3465265a4ca12fc25c8950a4cb255c25d8be6a47f1dc491f86428f5f1e24039c89b0f5d01c6039800100e1498e1b384468f170bc43c5888d0fc948d60219234a4c31e643e481d281b7036c3d8c88d0f61497e01680351e451eee3dd925d9132205a92dc221059d0e9e19383a6a4b3014405580a0a4671c549195257885a074292ac03124aa021a41ec21106820dc23dbc7b7107949563cd885b10da457a929c27b0c3949460938100a49f19cc3408702a49b197c8b9524b8dbe0e9a924c2ad05d9491e1c48446a48b15fc2a7524386820412920d16310c948fe153842905d9201e43583d310f2201a91ec291051e3cca3cec80d0f391f2643c87c8a4771f8c17652398faa22643f052379136212291ac24500d948ce2c58576a46305fc2a7522f848a0bc2916c43505d948ae0618158a453009404352278d8a1b042b952258b4e16b483d522386c21a242e552218d821b3c8cf521f805616b411f85ff8bfe118a90ec0850f261e5444c889b0f761e240a4800700d9486e1968210a433009403647bf90f21efa90bc6610c85485627985728df31be437d868ca2df08f48b752138d9e14a28ecc86510da226442d87bb0f364762904d209010d4846379829b030a18748948088a41f47fc427520d86560ca4010520b810a4826894861ca40f0a4c8b6c025048a45b2902c127039601fc11982f08fd3216c3f451cd80624732901c02d02ea0212900c02d011644a430d51ff90b621b28cdc6c10842466a392c6c10e4947f61c7825ea3f70c94076838306990e9619383a4a3f3076489351f78f3a182440688399072127a1d2c41f0749112620d8448a3eb1e5c8f9c06d23e322343c551ef859a08b431f51ed8f42219e44d8866901f203c19b51eb81de06228f4c13b0161479e35286d0a3cb0d6422751e382fa40421cfc31f073d229e1ad8357035d229645388a4a3c314d40cf8148a3bf0d9c22751dd816e05228edd1cb010d476604280030291475e3d08819913620628eac82310c9474e3c98084a3a305248e7d12f0f254736042846123971e744068820a3931154252804f08de02448e3c827111a1e8a8e2c287238712940278089238344c404848139026205445151bf827601ea3f8c8950fe146f606883369003229c40051bb88460b328dcc3fb031546de2798574a36b106422751978d7e0e3c8cb51b3884a19028d8c36506ae097a368c6bf071e1b423fac6bf0da11e0e3c187f4866f0c7419b51af8d821b74390519d8d864672449c3270dc20eaa408c811112a224a0dac7ef112106c60d88367036946b60e791ab8f2a46a644d87c6a34f1aa42d891a58d021bf28d1c783102546862cb85b091031afc35383850da11ede45087b68f0b1e14440866ca33f0d641ab87230d02172a8cec5970b99203e40787ef91421fba8cdc6e10e490dd61ba831d047e08e489e83388fef1e143fb8352a33308b431c85cea32f1a8436851958d0a0dc23dcc6dd0df91e063c087b8a23f0c9c88f434b864a0d2a1a7c325069d464e1a18210a32304ec03f518f84fe0a04787511f8dc2447a8c6d049050e3bca8c5c2872313182430e4841914e21028c3c6dd0e4546160ef82308f672074382c8790f650d2619283488e031c143388700a3071aa438186810b6516ee19383a48b6b1b0c11485990b9511462da86730b751136228835708992bd657a8aeb0e6e2bc28c0cc0118d21d3c636517f86ae0d9412e517d9816320c3998c84a2f71abc2d85179871a097a8bbc445087a0dc28bac4f308f5218e8b085a70bff207c2ff877f8efe218a40dc8690fbf223440d42bd857a0d4c3ef88950ff545ce38a864284c308942e7425b84b60d641305171845a165c2e5516f805e0a2c8b6c08722d70bac8b4c79511361f8a8b3c0a1014601f403d812108460e348905149890e45228b2c65922bd458e44c87d4a2c3114c2d3802b08c51df604387970efa206c231515f8b4e186a8aec0890a9e456e3cc915990f221328abc4530b5e118a3edc77f0fb5455601b845308c607cc8a9c81f0fa3216c3e847d791361f5a8a8c04f229f0ae4049514d812644ae89587d6a24f00bc8938086a2971bcc30f5149809201b28a3c60d055e09b28a2c037047a16b40f748438712113a276c4ed0cda210c8a1c8a11105208e44c8822a283193c30d513f8c12186a89ec3530fda229c3fb513b84a201f289cc12d039d44de3ea88990f2544d60278092a267125c13651318f261e7e44c879ea25f22643dd512d8f7a44ae44d87a0a25321b442d879aa24f07bc892c7970f9f22343e751238a861a6437b40eb898613b206fc0df01d60082890c6c3044a0dc288fc4210755447688e8c7f0bd62c7288ec5d30bb22c8288dc5d30bae30e288cc2250b95046627c81190a55445e1b983af086d2ed617282d7176908060fb82010041) (ReplayFast.packedGroup 6 0x4efe11f9148a77b010c03553bb8062169c9dcd3a501094ede096806aa76b15fc2a5439b87360e7410a53b3a3964bea9d8c7050f314ebe1458086a75b0e1c12c419f8952067c04a53ab81fe1acc08053a980620a2c9d3c5ad010e4e968e58462a71700c4156938b22694e8e07f81010d660d2a9d0c46f054e16f4320539f84fe4c1e30681d9260d4e7613c860d24524e6e3ce8838a73317b450f53978ffa21529cac60d0ff94e169c292a0a683128c9a053938d1a133c27884cca72308cc036538f89124e1a8e3c4a50b7e0aec084c46f238e44d2081c109002e040a9c6d2a924314e2e3d08795271309e40435387804a08fc9a192d524314e163c4879527014e0e20e8814a6fb4df4950538184f248a29bfd2a901094df69549228a6f7060c26c91cca6f347c4035537789b2035a9bac48326c94dce8989134a6e31e54045536f8c6221cc43a87d7104e451c9b6c00908dd227e3cd87930fb61e7c44f536b8012024a9b4c02f03b2022c9b3d137228d4d962d68462a6c71364230489b91361e849b0c79501114d7e3c9808aa6bb1dd43b9935b8dba1ca29acc4210dc21ca29abc2af26ab194c8b653538b2e172a96dc4ab25b54bc625192f0a6a31f3c3cb808aa69f1b942a8530b89564c2a9a6c245091201b496a8460a69714b42a6534990424d1e3ce8084a68316b42419340a68b208c40b53438b5a1224231534188c616fc40b882308dd21b64368824a67f1f7c99453138012023a264c0352625032626480c8a65300d4994533d80ae01ea99dc7150ae54ce605b816d02914cde1b8811b023e008299ac79f01214cce3df87a501214cc604b912b04d94cbe375865b0c414cb600d807aa657076413653298b4e4bea993c6af0b654c9602b8020a6471bac32d861ca63f09ec98f532189e611e298fc2ad263a1e84049531d8fae182415687fd002209b298dc6090ff94c66156914d24d54c5e3fc8864a61b4c341365315908e1532989c61b10364bea988c7f9261f21948b2530d8fba20e2985c043229d4c262f485eb00d94c1e15d826ca60b16fc318530389ce11ca980c52d10714bfe0c1802d01154bf624e854ea5f7136423252f98b2e16ca97bc7150ee14bd643d8630a5e744bc2998149001e1fe2978c5bf08dd4bbe23792ed8c624bae43d8828a5cf00ec97352e98b7a1c1c31652e784a201e2972c02501094b8e30487f8a5c314d40b552df8086024296ec29324514b6e02192d98576024a96bc04301254a1e02e80a6a4ff030c080526b8c120ab4137524b8aee488e3708421074d487e15c9134a33f067c8f09167800e024288dc009012d445e126825506e122be02e80a09143010c3c9879f0125227e049800904d9226e156913491330ab404945ff88a617fa44ac05122cd223633c92869117122490f477d80621df208cc6c5023105ae016816a9113114c93548638912218a443c17f24fd221613a918e90ff1b048cf446188a61182232c45308c9117e229845e88c7114c23140eb8d7a03aa364c6b70d911c3e35c870e8e231ae4388470d8d721c32239c45508e511ae22a846a88e31154238446f88aa11ba430c5d522350cce18e8332866b0c7419a4339863a0ce2236c45508d920ce2059116902b0c9c92540bf902a02fa406c89510651eb644a87ac9017203440547dd901a1f723e9c80d0fa51f0e40687c28f5320343d447fd91361ff2009c89b00251f3644d87cc908b2184422483f90c220fa416c87f1059220e45088828ef322843bc48719142227a401c8a11005216e42d88ae9013216c404477b911a1dea413c88d104d1fe644c87f88eef22643bb4853913221c241bc89910a519b6445866c906b22243364833910a19b2418c8870cd9127e41a849e905f20cc24f47fd9062127a3fdc837093d1fe6417849e86a71ff41a947ad8ff60d4a3d5c7f906a502fe3d680be8ef31eac05f40138ef2004a3bdc77b00251dde3bb8012a3a3114c24485a700564afa89ac4a52269461e3609186a3331b0c8cc51718d8645c2130c6c304c1458624491608e431b0439043ab864e0eaa394c6c10e511c8e36087228e4f1b0439340c9865603221a6c3250699173636185cc8ba31b0c2e845c98d86172288cc6c32231172e36185ca8b9f1b0c2e741e58652079227cc6c509f119fe33f9222a32f1d8c8cb48798c6615a443bc87710af21e442b416b82d602dc8e8808aa5ab20643c452c988a64b22969c2bf06e121ee42d887aa5a31674900c609050e4802967c7090c654b361638640a597115424292c9850e49aa962c05325894b1e1438086a58b01541b852c38c0618ca960c28701154afe23192bd9036186a95dc4cf25751e464068790a577139c093852490db1e540424083810a1e6c42d886d050e1882040c081002a020a95cc6f30a9d4ade0249218a287162c3b9421586a619b48a187f8841b085400c820ca56b016c16480a2a5671aa438152b183420dc2957c7db0f811ffe1a988150ffd1ef644d87bca55b007c08251a9870e111a424d1a910914a7e0d3929e9dc7406c77181691e31406e0b2817d20354aae1228070a5531e243cac89b0f294a9e21a86eb12b54a96267852aa54742cc37590b8a5430094939484d909a21e440e529f82b24a7600d80a08a17142c260529b8de6187294cc025048a021c8b482f0a43b009490e525d964e2c3c39b8b2a8fab)) (q (ReplayFast.packedGroup 6 0xed41e18b3aaa9303d4aa455538062021aaa8c23d1629553e1499546aa9b205c230519fa25e1e7c254919ea6e308f419881f4a25b472c045419f833e44b43d0800326e1552e96a9148a77300c49dc411d823a0082445c45311155526359834eaa5f54bc7825547aa8e421c14a9048aa8f0a3c1459052aa8b54ec78e82891dfd550e08d8020aa83010c047553f8aae03aaa94cc1d15ee17ac6105525aa525492a9ec245047a399aa9dc293051a0a4477a4a758bc629d2a9cc5f50bbe30d2a9bc5dd0be617dc58e55358062476c23055338d861b0431f5531808601b2a97c2971de554b601e80fea69b00ac9a6477d88a61df28f0c5a70b523532896c19f225a4782a95cd13226a3742a44c03d020604041929488aa5354a4a9585f70bd22c5aa95d529164217c463a55298be617e42f68b14aa4f4b1403f5525aa4a549c61585ef1871549e2f585f51859549657e8aff0bce2be2a91c4a11f45548627c84750a55547ea29917500ba02c28e0c0432381485e38a9216aa3b069c92c551b8526193c30e5519831e15d2a8bd167029154560b885330291544e0c194e92a23456c2a6550f90324d8aa83c58b2a0d543602b847aaa17013c237550988460b3aa83c4f326754c4e13d82ad05da1f8c3f087d70f3e4c4ca2c550585da1f8c3f087950f3e021c000808eaa0705941498088a9db05f40e787c70f8a1e543cf94ed0109047e08f811500f50ea636f83a8aa0300c4a5b54ff80f601f41109410a9fb45642a954fb8e1215a2a7cc79d10f953de1c6825c88db013c23653398a664ce2a7ac84d0aa1202e4058850a9e71184426854ca9e304e4a77c33d01fd53b60008090a9d7182413854e9805a060c04254e7809211b2a72c17129c700c404254e184664862a6fc49100fe143423d54dd8c7208b42e554db84420962a6cc021241a089c1b854d7802a007410954d5855e09baa51c02f0b52528aa69c6990a921bdaa68c05d0145533e36a870ca3f7015c23d850700f50fe61fc91fa875305441d454cda99a2bfc57d85d515f15336a6685ef0bc630a2a66cc350bb230b2a65c6dd0e4949162969244a99300bca63c299010d53160008084a987021c004938ca98316a489354a988aa52a2a5fc4270e5152f63fc88650c3950cea19922aa97701648bb53b7804e4edaa5cc025296f05f40425335a66a1e1aa5ac49f296745642a5477b8ef61e5aa58c2a7014952be89892daa95b063c2bb54ab832202423e9c7d310dd52a6978860328d51de63bc87aaa3f309fc8fc54a780924dfe012937ea94b219c30d54a38c3652868948086a93f2094a4ec5330ff9526e0168086a9331e7c3f054978952066c04a5495806e1f548ab549383b200dc2d6914522a6118a95fc4530b4e196495f5491803601fa90dc59d243549ae13d804324d60ab43ed87a7011d4c6613d84a52631523e2548535279a1ea441c51d78056129424292df23ae118aa46c1a7245551863589460a91707640f7548981820dc2a43d2f50ff5520e3049482a7eb0a9c9fa5485a72e1592a28c2af28a1520e32c91d0a4f71b7c93d5481824e0412a28c60910721f0c3ee9450a8ff454c0f7547d80420394109547b84f650129cac4a3272951e63c8806ca62309ec9885477a5a651d60d580a0a8e7001c0345451a8a20522a38c60904f64c5e98b861aa8df00dc2d78464a8db013c2528090a8d7209c417546990324582a33c4f708f54946015846100d6133c928546590ce1f1aa31c58103a15186104834aa8bf1594273847aa8bb4b8c423545b85720252a2cc60904f609b2a2bc2ad28ab1824136544da89a118244ac05708fa225423d545380ae12448ba5451801a09b28a7c4ab229d513e26c9363289b21349a5544b8572512689a94478f46209c97854458dd616142a954438f3e510615d9134a87f0dac167543d906e211aa1dc81d10421c143c8943b01ad50d601a8049090a50d2a1dc00700d550e637084210e4550de0218035286b4edc96a9362a867107c0ae5363806a4d8aa18c60d0c6150be03085cb08f14f5e0cd858127ad50ae0248027090e50aaa16d159093d50ae9db94298f0e509e41192f0a84b219c8a05423a6964f343d48850a84318c4a0fc87b0f4d50760c892dea83701a4196823304155066114859903c9505e2d79140a827014405492d3222e504aa0ac371282704e494951418c064502a08c13f026e0dc2a07c79524055036304861ea817480c3cd91ff280950260fc8104a80f129c3fc54058c124592969c0a125a6028aa01c383069950069d2808aa7ff0b241658370a5cf04ec02880a925cd4ff60d581ad06e14b4e21192d2a7f700ec02880a922754d2e2c0934aa7f30b6c56553f78f121e5497253f5831e029a9f9c02502fa02149f8c79727df1f7c8b053ed8c96180c143861aa7d71fb419a53e986ae06ca9f3c1930a6a05229bfc17526fe4eda921c13d24854f96306826ca563016402d83708a73069495845378a6e14e426e883f10694cce2998191266605229f1c13925894f8600e8210a7bf04f409a8370a7bb44ac04a53db807a0d2a9ecc18f01214f5e9e681cf27ab1f243d253d38f3e4f3293fc13b24fd464601c9190a7a301841b853cd89524f329e7c0b701ad4f360cd8090a797107c1d344cd89de13329e4c175278f120c9dd53c5809e12940c88165278702449e0d1310109) (q (ReplayFast.packedGroup 6 0x11e400a80610b96165c107905f057608fc56e46338956066c38495cb279917ee877858521c10c3e09b8e8d0cc643b433290ef0c920bfc18786330e0e1c24873857309e60c3c4b986630cca43bc32481eb026e3a3417f83070c66436424385fb0e6e258a2fdd0ed21b2121c2df92ed10521dfc60486010bf63e2c11f859d0146417c567c01524dd18ce3198acf21b118ce87694d11f1612ac96d860d05761e9c43d863297f300742da847c959f43b424384a30b7e4bb4414887b18bd25ce09b8e8d0cc643b43248481091a436425185bf25da20a443d897318bd2aee01493be92e707ac331866521de12e425e8abb091a43b486c85bf0e6e241c2f789752b9e25ca2e4d0ed21b216fc976882910f6128c306862d0e6e1ce45758bf90bde17242cb8bf69577198c8768acf0b7e2aea976c4a32b412b3e09b8e8d159e3e2c2408663091a302687684ab21b2568441587a925b52b3e25e84b9090204dc746866321da199487781eb0c922b3c05194d1002a0074020805b21b2173c97884a3105221ec3bf86010bf608fc2ce905f0422083c44083071812317e306862c959f120409b8e8d0cc643b432482a70c1a24cc55dc48d21b124ce25192ed2b4104de24980af1266198c87695c90cca43bc0f58db31b6a02045678137027e317c8cc822d29ba015ca2994110d024b4c23d90e70e42108c7c585070b06066c3848aba98bf25942fc890a959f02bc0f5808112660bdc794866321da5724332813f18be25944c588810fea1a8c106905f04fe2b3c2f88b7298bf04fc87690ef2332537402b94530ce61a0423d90e70e421fd428385830e1231b2499c66321da02bc49e8f8b057624ca604cc090e7e317a499c0af127a3e2c0f5866321da3ca44998081091e43640278481289121f63ee887cab9316f42df90d929db123c4c1c05708f924ce057893d1f16198c876866503d6260c24982bb1265260e870812721da24f47c584ab21de161409f94ed0336439cae48589130617e448355c98fea147c35189730be2241a4c1c48121da572486c85bf121e17c44c589832b9f165c2e455c980ae11ec283897892ab21743d480908f5f1e6c3ed939e82d709fc0b5406f80de1ebc06a49478a6606440a5493784fe021a0f5c30b060a0bec18682330c92199433190ef21da24dc86c82610b7e255449395c91d1a094482f845112fe07ac4a3888113161d442f6897509722592ae4d429004a3ca2ae3cf8b127b01440514937a9a23e2c87695c71d1a0944247805708a211f488c86730da20aec49989370bda24f2ae3d4d11f1608cc02195c92b8e3ca2ae6c79f25b1572602190ed095643bc24095c921ce4f342c187090336572e3d387a510f6215c2b4856b093a139c31685bd08f15726279858908f215d42b99119084e1a0439155c7a1da48643c395c58f3e4b6aa14c049090e50a48a455c3a2d602223e0c6ef07a5126e13c8f2889331264007849b2b820e5c3e087db04e157061cb8173029956fe1c08348ab7b05fc92b55bb8686082aadcc187291956de0b88148ab6b456c04455758c1a55d243cc0a10146063c1538878ab671bcc301920aab630fc438055af83362d12ad6c19925bd4e8602e85c308f9455e25295a2a2ab013c3cf88232742024a3dfc609050a0e5c24f87fb0f7e1f6c0a6800d29d5101601b9157103e1f6c8ff85af03b20a04304915529d6187c19683950dca1012ad5c53302d20522ad4c17f0b0214b495c55a782f6022aa58d12f22c6052c135818f296156960188460a8bf14b441b879f0b024f340cd804128bd568e411879f009e11b404884e72a314e1e2448043270d5686024846eab3f0ab48b6559d8526021aacdc461109a152aaccc81f2b2f47fc30c4fbd9f7a3fb47fa8edb1fc63ffcac9c17d278d3ef67fa84971a5e56347fd84a91eb6564c24780ab112a008c01d8fe31db63ef40be8fff053216bc045879b23fe187c30d86eb0c92400cacac58f0981564e7238ff51db652e43cb87df1fc645847ff559182fa4d1e2a7934710a15636279848d22ea11e4030958d0b96563e343867309c95636246917500be13cc2c494532b1728ec292958987220502ac3c05d22e9561621f824f0635560e0be9581aa220222075c11301d555fe1bb86c8a7a3017c9e853db8206030c353838527b60402abec74d169d55ee03b838d2af20dac12f557980ee0e340a049dbaaf210bc4ed55798862421aabbc1a702bd55d6384862caae712247405571892604ec2954a3b891a28ea08cc1190a4555be024848500d555b602387f6aad716b49dc52ad803e00640824bbf807a4ab41094a3b89e6148a4edc435210d274e51d89d3019e03345df49d3933e274c06989daaad30594a71556780ba11ea522ca43148a116c52455658712112aa91c4a52a4521fe43f8572a7c300549f04339836a0ce2ab1c191028d55863cb87df268700dc9a1555f807a0414aaec01f0421556e0c892df092a0522aacc3b11281555e252846caaab0ae4175554f851e10b415682e89477267c51d80d11489551634986c8aa731aac37e4b5f884e1c9a079c0f31eca169c7b540f38b5a16a47c540e381e6038c0104b47aa722bfc2ed8afa968b010c99a806c96872d745ac85e716bd2cf659e954f2a892cf659e8287050a3c1259ed5471e1d2cee59d8b5316860ebc5a34b3b96762d141dc8b3c9677) (ReplayFast.packedGroup 6 0x4ecca7450c986420c7401781f281b7060c06d8796a183114c8e650b9aac6350a82bc323063a3f6609680d49f07196430d4f21851a505a742c179289d18d631a90b89b3b02acaf94d9b8b0214b4a8946359e4218d4a8090c88c6b3c8401887970fbe18d4860848308c6169c86947d9815e44ea31ac7930c6a3e0c3ec96171d0a514c86784a928be432231ac7d91e4200c4b0b8e851b3a366c055805124b224f431a803b0072415c7ec85ad2c5e1e5c3ef92fb219158be79096171d0a01443ec8d9b1b3a4964055893d0c6a00e49018fd8a897013ca25562d807644eab15c0ab24b2542449e53038b7a4c0c2ba5629831a2352b13d1cb25fd5896a08807eac4700c49c447d9ac2e124c74247cf8f9e1f62070c0e10041588602193ccac2f3c84b0b90d2ac3f14b42a7561d855e45b244ec785113a1bdab0dc4892c330a4c4445617a1725856015828727e2021ab08c4892c2148d62449234ac271764ad05611848a51e48b0560f8f9244e2b06c04124a1582e3c2889ca79f058c9e753d3810e4ba69e987928af313cc99092e90af1582601292a125525672b03c4550a5a12843fc5605890e52a2b01c4a928bd58060668070a8ff51fc231446d890a11b24aac19b095216042968954abff12342798524abfb12a40485133855a44cc44c5479a8f22082afdc52d280d57e624392f0abef180c325861aabeb0144054830eabe7014492c863512794e0e1f29382abe3030c0ab55ef89ea15d2af6c6d90ded500e34b86d90c2a1bd2771d28d1dc51ace35980f5280557ae031825ca24b4494a455137a26e5152408c695102157a620e82ccabcf1a6c19b55e58d5a0d2aaf1c115035d55fe34a957e841f094410755e184a20a8a1cfc6d9073d577e21287268dab1b5438755dd883a0eaaae4c3f70e014f7620e864290232044abf51c1a3fe462a135d1c125c905368b1912f04de09ac24e800d02994c1e25593dd260d531e01894c7239651baae3d12503e556de21294caa39f14ccadb91cf01114fde012804327ee01b2ae0c3810d6208141a754b18bd64ee2a23d22f02910d3620c844a821f0e141a640bb821e02eaa18c3850d4e0d2a8aac4a522a902ee08680bb245f125404851518016024a44dc279113511261c587610891307e24684c0826f36cc6da922f1d1a307c7c5805124b202ac49e8137092618d621194fe826f3ca49178e8d183e3e2c055893d054e04dc847863521de10d43248023007200ec7f0905f02ea0a2c17691690115307e7948137211e0ab431a90ef086a192413c950505da063c0c887e3204a1e54044816102ea48ac7f046358cbe43b409b908f245e3a3431a80ab1f160ae4a5895c90c9250c486c8c1f22a150c632f90ed026e423c9178e8d0c6a02ac7c582b9296212f4ae486492a3e439c0cd8095183f1e9c43d94308c6b197c876922f1d1a04dc8478635054e0ae4ae34635a45e3a3431a8f8b0926511c873922f1d1a014405081a7204a307c49e91990cbe43b4ae48f2902ca238c0c491bf807246fa31ad44721ce163432f90ed245e3a34ae48137211e1924a58945321b2454402787a70f4621ec413863508e6543638384e70ae5511ea23858121c1511e32f90ed245e3a34ae494471f16307c49e91990b1e25d2a23d5c10cbe43b49178e8d2b921924a23819b012a1e9c3d2887b10ae18c424e856509ce5774a8690d8abbb197c876922f1d1a5724233858f126a46644ba55db85e245a40445447895648bc7468137211e120424790d922a2013ca2355d78d461b42ae0d22f1d1a12a425095d6a77f18d443b856292ab25542b2485d8f522172957c533072e570495793beabb30fbc2265499812a526417655d79f16307c86c55d382fa02229d7c1d9228d4e0601793aea45f04dc8479381055e48bcae990eca70304dc847824527023ca4324827905d5575603381c117c148be9c08137211e3ca413c922e817702ec0868148aadb0114ab655d38cbe10d487755d1808a04ac03453818fc61e5409b908f27023ca2ae5c4f70b8e0dc2ad3c2ad29ab2264a4c82eaa96312ac32f90eca89314cc1cb95c1001a52c289cc17922711f0621787c0a77f1834a6a522f826e423c324922ea66b0e3412b52ed80ba22bc23d818f09ce159262fc2ad05d5307e055805d026e36cc6da94d1115e108c248847b08fa225427b84f10c7208b401c83712822020488c838f0cce19cc2c78c5e90fb18340ec827f0c6221f41364c09809e4bc24b9c5332b81065616394d08097012c0ca80908c0304ec04045fba66a01aa2e4c27306210c3e16380a283d73ca414190b6826f12cc4b981371d1a198c876866521de07ac324830f0bf6436424384a30b7e4bb441288290f2a21ec3bf8c09183e0c442e482730c0208fc82f829d1e5242dc937c0252b4d307e33190ed026e3a342fd90d9090e16fc976882b0f5202b496d8f8a9813192415391990c6a2f9439f8c1e8bf725cc09b8e8d0cc643b433281eb1b6636d45fc85fb05ee0c0479490e118123e2c457805d08f611f4090917129ba4b4c343867324de417c11f827f11fd49be107820d007a22041c18c5f89ca14aa604c2a709564b5c3d08795297117ee09b8e8d0cc643b42fd8273061253447c58f290c6752bc91445fb861e25cc09b8e8d0cc643b433290ef03d6192418880ad1f16010c2fd863321ce2fe487684f322ea)))) (q (q (ReplayFast.packedGroup 6 0x1df2b89c43503a55c460f08020ae1f0c94082522d8cb648b2b86c0312e175674b47d68f0f355c262f78a6eae0f08b42e7570582ca4f9ab81c4c709f145ae8b5959cae030dfc1b856ff8f2e1f7c9b256fd80ba11f4a68822d2a1159262539648adf70a845ae554b80564584122954aadf3138c1a38104adef180ca4356f5a41e1882b79c4e7031e375a0b6c53309b205b42a656f18682040ab77c39711ad5bb61539494a57f182413d92beadd70a443798620add3114c2d39470adcf1ff443956e58de605cc2a756e38eba461ab70c6bf0a515b7e20b82ceadbb4fbc42556db88c6206c30f56d98c0657eaa34d4690f1150ee30184a30ff1211630184a30ff903ae42280ea89db135c26884eca6ef00ac096936309b205e4a1d47b3a6c61ecc9bb531188a6182498856d788361c9ab6ac06b00da049c119955ead9b1384b66544982e65122b69c81722c153f6a7e881cada3064c29a8568ad9f030c0d956cd818a1332b65c78910324d0ab64c88305555b1e0f0859aa4a7182492948078b7a11f2277c23304210bbe277933a84cb0994177442f885e201ab62c6030c395b0e108801f020d5b06083801f04255afe1a0955ead7b04ac3d55481839e02cca4052f589464bd2b5dd691103d5256a4a96a0ad3b1964b4e56b98a6a4e5cb3c52f58b7e169c327860308c64af42ff881f05aa4bd2a49c275292550fe1b3943ead6f47fc31056b5a2c65162b59c7d728a95ac6192832904215abe00195aa869307fc1c083f50691450e38a9142a6cb00dc9b256ad931e178c4c456ab864a0ca433b86890b620842b54c5bf2cd55a9e1b281b284a7094c125837085570aa415587aaad4b061c0ae56a385c20b5c56e4133822a0dc2092c13301820492b50c60905024caab4ec5a70c1209ecb4e800525795a7e43d966a836b06d4abf569da8f64904a2c566b8c1a59aab3ec03b04a659f2b4dc2cb250d5a6621284170edd5a5e2d79691851a47fc3049691227d4dde0b4802b025a02dc9bb569585224a6ab49c1a7253b4a740af513f84f644fa8eec16323b95a463ed87d129160b74995568fa3fe51eab44c5332d115a3615394d0acef196c21a9677265d201e148865b0dda201c30e568b86860ffab44c1690a995a1e16581ad014d5a1621a858303a15a0e061818702015a06b03967f908e56a298ac52d0b0205e426c9314a30b14e404e9184acfb0d04105567ba3fe187ab3cc1930a6a1592b3bc2f12ceb219c3f147bf82ce1efab37c1792cdd59ce3848c0eace3030c0c3952cacdf13649a554858a5a1604a42566d8b5e0a3430d5509915e5424a68566b855e18c2b34c419088d599e21a82f0accb1614b31c43103a15986028803b2419597e16180a508320c5a7d6c17502ca05f47d65391849e0d04106528d80824e44567501ba51a406ab2ec18d0d62062ab2dc03102e2595cb2cd15b011551d602c9474acaf14cc0b8854eacab016c969565385860292b28c6c30d8a017423f564f8116472c230505584fe0a0c82a564d80ea0202b13c5330a5a39523ddd3630f764ce2aa1d62726c506ae02c81ab09ea030409a8124a52716b4890c1d928fd04e603a80a929a20b0c15f88af00a200e4aea9293241a04e4a099631112b1b0c23f40758152534416188af2bea014412a889500ea11f423d867f0242448244ac2550152534416182bf115e57d4028920d112a58c423f86c30b6a550a9f2c1d927c9592e0be934aac9314d43fc564786862efc1068127046601c2b22c20d29ae0c34b21c2fb0145501e296860d280d035609693b7000e0352b09c79723e21e4c41184a12c264adab20c04924fd58d61279634a8ef01440549476ac7f0cac193815cac7b02840d092d2ac77190c3838568a6a300c41459351228958e60618187007a0d0c08356378b7e24cab1ac33b04191ac6061815e86971ac41a5563380b6028ab18c6c502420dc2b17c3ff02a2101ab0bc315062e0e1c12e52cf894e4b3aaf9c48308c532062df86510e123202aa1c051222e01d4aa155d582664a4aaddc343041951fe01b947eab6706fcaea55af853656ca9b8c03326e14cce0b49332a63b09ec98e530785764c1a957c277255d473e0b891ceaaeb12a4ad75537894e55d2a6fc05729bd47ee24891faa9470a64a515319809e4c629a0c03726814da613c9368a0af009c82b446d894a11b24a3c169128d126600884989477162451d548384f6520a5a3d537168d53c601c94f0a6eb00dc9ba537b88a64dea05fc323017d4bee01a92faaa171294a8552bda57a118aab1c1ad084a029a49ec0ab127955261c1954887f31ab41fc54fb932e25743a28998a89f1204260527f89064bc28d9c057091e1f62864c115036d42e632786309bcf219430f4dd78a5a15926dbc27f2619350e2bf94fa9a5b0a648644cf3827a53ba3ecc03b0fb11dee01c927e86430c8c19080310ef6538a65bd1b30c7d083e01d820e81b733cc191831f1b6e350ca718793225e42e46db845319e600c419183211a86538c3c98777009e375c0218cb7091e01046f380db2a2634b26a1ccf31b6e00c422983230642513c6968d430eee1e4ca808de69a8733cc020804f0086375c65b848f1a86544e01c80c317f20082a27c17519e5505e2cb91189a8705946a153b38f26540289dc4912321036e0188323063a53a426c80daa1a700f4add50cf8062) (q (ReplayFast.packedGroup 6 0x1c60f8829d00f24b24018807104a25cb47ac817501161e5c3ef84630b3a4732038c1f1053a01e496480311c66021ca9a8797099e47c43d887df08c61674b2380711eb107c603c803103e24e9c96480af2a6a133c837954302fa3eec01c813b092646fc48e88db0036459e1fa810483e301e4964803103e2021ca9a87930f2e1e7c41191f10fbe4d946accd591ccd07c603c92c9006238cc7b580f3047e530ca3f40d585065eca03cc07904e603548b393b90b5a1674964960126f607c48375601a59207c47dd51cd959e5e62107c27f1f7507c6107801d2f31035603c8273259207c406a91cd2ad75f049c3c031010a1e5c8f8879310461e7c9dc859d2592010c9fb928d0bb2542c9bf80431fd64f34b608ff8a39b01e48b3d2c9200f05d429bc17d1fe503560f8807904e64b240188f5901aa38ca124c24f04920dc20f8c079259207c429b8e6708da55aa29bd38700864dfc7dd446d82ea39120f8c0311eb238cc7b580f3047e4d949c793b9103e208400487d10f2258040f84079a00e00f413992c908da094429b93b90b3a083c567820d03c2077c05791b300f2173407688d30bb2238a29bc27302c25f34bc1446da00e11b413992c92b765e1429b97be9b2b06448b395aa8a6f00c4042879723e21e4c411879f2772167422991cd04e64b2402193bd251a0c840758283008642fc9e6848d22ea432a1cdcd95203a064429b839b02955e16139846d200e56ec964978382f605f486255bba59200c422983432b764ee404291cd0b3a1e4c3cb84cf29ae47c4b1c97831cae4f148cf8e971d4a5b062469174ab770d0c01e92c900620584add97850f122064affc46308c2167426796c0ab7705f474f5007a00e09fcadd4d59899e35640188043277a4f3409380eb20ea57fc8335007a00e4d94410879d25925f46a8097aca00f4b2423697d300625f440578493237e236c02b818720ce4f1480357d1a5925f42be9c27f0062114c73380432fa24ee404291cd27ee1e4c3cb84cf0bb21e7c41191f12a164f349de906720ea049caff57d182fa41babd2c5ad20dd56ee964828320a511b69648f9d2f4a05f49dc859d2fa238cc12895bb08d95f469648f9d08a605f48e684cf27721674a80879723e25e94139964708d95f3e1288600af9b0944b9457cb80ae123c23d57c989261302be3d41101015f16a6c822b06e15f0e7eb81851fe55f06722937b1d3d5efe1418e8088db0a0c7c0437d82e2467a1a9c5310a9d03ae018953106fa010c252846d2b4251b489a86bd022208642098353279a03aabdec495092e49c2bddc6ef24895dfebbf8526af73105418c57458c1a5d12a0ec589236d1de6a0e95ad0ef15ede610874917c117ee25485faaf6b059481b57b384fe414abd8c27f1ab95ebe0c895aaaf5b09fc83757ab827659c2bd4c27f20cd5e9e13f9006af0b00c4bc282332a615e9613f8f6aaf4709440578600a277015c89d53e3807201f49f18080af43106c321579585825e52b87c32b2e1d5cb614e80312e5256ec0b0972caf3f061c915443988724b12ba2c0312e895e76192832904155e6e0d380a0af33124c3ec57978cca5652300c4930c015e561628370af2705f40ba8e40af2305ec0be8e7caf1f0644bbd578d8b1215d2bc5c05b0632106441e578999e614e241ec03d2d62007402c883caf0f162426055ff8b1257fab06c4f322ea1494076960cae030c94b805785806256ec1a190d30b3a007c231952d1042049c3c893bcaf070a74b23407182ea04b403857818b164ceab94c03d068656ec869801f03c245ec08340d582ea04b490193b90f2e16748f887b100e301c4b9480d4aeff139c238577da3560212bbdc39729d600340a3431388860c4abbcc707250a1ce439f8978a4835a849209726aeef16bcb5087cf29155dd630185a70c964af29afd407030a4d7a3eac7d527c95dce24993faaee31734bb7c6810e495db6246847cac6b0a74b1a576b8ff2211c92257698b5e5b6a8e5d2ff23964beabb3c2bb259d5d2eba58620aecb316463c87511809351e6a28d4706e15d8e25487f8a96b129ca5a57618dd65b12382c81d0e0a0372b5bd6b70f35127e24f91590aa152d6375860308a615fc29695fb296a219422d975aaebf1a0c37e575d8d521bf2badc6030c9a1862bacc6030c9618622fdc0430bf55d5e3608644aeab007c00c8106aea71f5c13656c58c9a5b12ba8d22925524ef2addc29d2b755d3e35f86c10ee54956301864b24a95d361439228ae9700c4a5055cb8eea1dc4367871727a211ecae5847cae934f448ba5747850e1df2ba2c4ab2e870aec44fc89f010d4dae043879b0f261f6c3cf936b28a95d0630496daab5f0614ad7414d872e05bc0a6935eae7f0a9c0c7808eae7b04f4271852aae7705f493e573982ca5a160c99684ae6f5a84832527d8dd649f2a40d70503265202b9ac6b90d7618b2b99c0391b395cc6b28805d007248346ce5671868659c2b97c7190ee5372eb288dcaae5b022c2ce93a4ac1b006cb065679894e59e2b0fc5812c3d5cae38a923eae5308cc196820cae4f180c325915e8a6f14cc29b55f38062169caf957258c060a4c8b256cf81825b3a40ac41507b62052b91c53d0a6d5c860c1971f8dd6482ab8ec485256d490e01e9242ae370914a14571989025a72b8bc86f0f3a5672b4fd69f0f355c5614985a70906) (ReplayFast.packedGroup 6 0x9fc5155415a5e6211a9fdc60d0f361e4c3ed882327f5504e2f485f729154fee136800925e14b9e14092e6a4a34944140813925cf0a1c77b5251827211449738075127a0a9c17d82f324a2192c2d48b74a5cf02a449e82bf05864a3624997c6a4a3221c3018ef71f6641643258175094616fc04594f90c613ebe2d487d4910f0cc476880331ded0cc6017802d1f6506060c083312b8e022a09cc88725ce04e26aec81f0fa233de140948a92e714f422f420f806e494209cc887041e57d409c8cf719ea25cc240973292e757d41078139015201447808f472dda028a09cc88700a202a44b98139090246fa09cc887027257d449e82bf0b9e114416182a7041e02a4a4a8cc9198e3be47d785bf0b4e192c17d8c7092e7221c09c95f5127a0afc2e78451041e02a477f928d1e65221e4438d5d09024fec1078cc9198e24f415f82c3090625cc77c4d5d80a25e646ae53b790e621d440c882708c600049784d5d927a0b0c443820f015233246638d5d28ea51dc88b813f092602029d3c2852ef54e1e6958d2906e14a362df85ad12fd221e10795f5110e33d467b8f47127a0a9c15f82c3292a50449c3525185025dd2443c93d054e0afc1619251251a221c9c3c4810152020411992d3806e0a04bbb4887927a0b0c15f95f525a6221ca7652d3927a0afc161928d0c0616bc10784830c960a0476984c91e5d4a361078ced19e2120c7998973a82225ca928c93d054e083c969928d2a3a4944a4a9259031e3b643dd8f3aa5a7525476c8e851e754a36a4a8f40a4a352547765241998a330c1b851cd80765e728cac27d1e2d40763ef84649abb3b2c77d8e851df9249e2df892692e702a4248964c8fab2dcc56685e316ed083e0289799041e24f41618973259202a43ea94751aba3564bd894129abb25cc964893d0faa54741cd80a928ea083c16180311ab91f564b992c9041e1f546ac97b11f77124cb9947d5a4b224f4161820f2d9e25cc9648039006202a43ea81a11f76357604596ff1ab63574a094fbb80a202a40b0978302fa53c46f18de525a51f560d98493023d0e6e0be97b4841f24f4153897325920144afa9799041e3eec3ea839a841f49640c7820f2f5a3a143dd97a72a3a09fc83a4fbb9ffe550c8864fb59bfa37fc1b84fafabaa50527bfc16502ea3eba6acc27f1ab5345e43d862c96af04540d948878d86221a3eac7d526c92d0e1f2815c92e7120449e82c3057e0a9c05493fb00a257d48df89732ca2593444394ec92e7120c29b89731fd63fb49208fb492e714dc018817501161e6c3ed897320ce4f9488049738b4e472cb9b48878cfe50423bcc175240114de14397a888ef19e48ca40d5850e0352181c5ad239507c60be817b1efd01e61a18078829705f40b28e52828f2d1c61c8c330bc62bf2067c8e511b21cf44754079807a57fa038c07900e2033c05d40eb828e052c006849d04e1033e05792c90062021c3cb87df08c6124c48e978306060634af08600817707c40388079259200c404395350f261e5c41191f10fbe118c05d97c100865d44a9885d92a16033c0c68303091a03aa067c0cf2f850e6e7dd954320dd03ae9bf8fea817700c404387932a6a133c964853701763a7c0758e570186490cba28eab0cc60e6c8aa8e96873732c465a848d099a099eb018ea481d74b2429b80bb2f0600c404387970fbe118c0a193c5031625cc74b40bba5925e0c01e80cb0062021c3cb87df08c616ac2d0859d0f3245648f88793104644bc3cf9535099e114c02197512a625b5419080eb048e08e4192832d068202ec1cd8b43279a11dc87d90f51ba63754ba284d12202099c4439103246649340d1979484cf04ac02187930f3e1e6c404803108a64b5c96f8779037e1ddc13383d088ef030c01880870f2e1f7c231859d007a47c4a9882332a6a133c02196d50bb25d44093930925921234ba28b572222198ca928b5d186622040fd858f004211dc2924b57891a1624b064b43831640bc4b9c48d06050e6e021814303164944059955a8177010c6cb90bf01764f3426690ca8177407405d955b098a0e6a29bc031010e1e5c3ef936523e21e4c411879f2a6a4b246ac446d80864eda181c8db144a0c241818a590bd628520f8c07100f24b240188f8103e202bc7ce9543030a3d6404587970fbe118cbe780f2868f0104bcc41f1a59201c47c08079006238cc043817b0f261e5c3cc93b9104647c48ac8f9d03e23e5402492b72c82584c2ec8fa71f4656842388589110e139c99d8fa883e30d1c96480792a6a3e74aa18f59099e01c47c0817b277203cc7198031010e1e4c897879723e21f7c01e81f11ec6030c921859d0f32456468b8d1308a612342368663099a3e8c2c097bb1f52163c4b183032a511336246941d22ea06a49e8446d891a345c6898fa717f24d7c0108fa327a206a4a0e4347a59201e47ce95431eb201c47c08e330062021c3c9912f0f2e47c43ef817b277203cc01e81f11ec6030ca9a85a10b3a208c2678d111a2e3454689928d2e2211b47ca8049256e584c03596d50bb23e8c095834708e2133434686d309d911b6246802108f645d45fc8fa30cc616045a1850516ad07c60a18973031602cc003925080e301e40f8829d00e202bc249891c80e301c40f8829d00f24b2401895bb2a6a14dc236956a8a6f4b247228537270d11b623680cf2ea1))) (q (ReplayFast.packedGroup 6 0x18dc2b955a38b121e7c85b9827031e507485f84832b45609e96f946d1d02514c85f545f8f3e12a40cd945f28da42fac12c48300e1608e2479732b04346aca7154c5a8be25543c994c4b03f4314c0ed4b91e39605e45790beaee7430c0435717892246fa084c04f0e2a190c31f82a70b7a0422a8dc4a90f3e1fe400593cca9771974932543b8c06129c85c523f88aa50ea899c48d2b0d43360b884ab03224bcc3c994b70002432e0019332a1870a1c13c9086a17b00040029132a16b0c3c95a94baa10b194cbb950518b7e0abc4994fd589f6559a78dc65d1cff10d494c4d91886a18d26c7c6032a35112632e9666817702ec16990c31b22363c78d90b5219600c414985a70cb2472c7ea9051265e45043108635219a1b9432f959d11121e6c3cb84810912120c3f487df1cfe42f4232858f2b96133c91f84492ae1414605d8f1b219642d401897168177421482880ad015e3c6c73f90b5091202ea828d0512195510ea218792a0a342d478d92c920a2120c85e5051b02e414478d92c92366122473f5817b02e199478d90b52592606e2409594b02f0a0486186350dd61c040f39816b033213c8ff86570c39605e151892caf6b0a6432686032f6960566278816a8b712aca2d52ab89124aaaba1c63922e14cb605680a298a30a1cba14c4f904649fa4b9c5a70c06114c43388190ffa25ccbac4c4d9fd6196c7e24bf3802e4cb25f8cc4d17e22fcc3a48c5097e31cbc39e8bf0989b31345f78733189d604e7a48f130c9e3d2ac08c4d90306544497f580fb01e43bc32e908eb01f196432b9092b01b00bc043512dabe60a4c896580bac324252975d1570f25302660492eb3013192c2df8603094618c2c03c4250e45601635491a50b71600ebd982ceb0035fec8be97ffaff65ffabfed80122fa5fecbfe58018e6a1cf43978c10afff1d2464457fb8e9e1ce4bfd57fd8e6a1cb460657fb8e8a321abfcc72d0e6e2ffabfbc7350e7a2d4280ecf23009e3aea602c03120392f065e08c05077e2f4a5e0c3c707962f0280ed01d01155fd614c829320854d26018934908c95fce2d48ef6afe3169c2d68efeafdf2dcc5ac85e116ed536e17d94daafdb05e49eb540f833657f4a0787a0afd715ac43b862cafd3592c0be942310a20004bf3c79d296d5f9627c8526a6d70a4c156936aafc700448a357e1acba056abefc79f229d5f7601884530a661fe43c997b0ad2b180c3279694afb7010418757d9834e15dabebc2932ba61e6c3cc91ff22b24c8c24e973aafab09ec15693232cea48b2be9c43526255f3e2429534af9b00940454599845216642e657c7832251b297ec0890f361e648ff915925fa187abe1d7c32f8e2ff439e8c6caf8f1cec3a98c12af871d3c3a6873518015f0601e83430425045e08a811701415efe396895a81cf5de44be40c98236053c07380c8ad675acc3d057b58dd64822bd9c0a308460282bd8c17101095c4e2c29712abfb010cafe4901921a240c16f8900a4e309e4ae947dd8f861f7493857ad80ba11f2bd4c015061d5e9e0029146a28b00248a2579d86520c9401e8210aeef08fcbbb578584f25d12bbdc23d192d5dde11e8c98aee7451c1579239a4720baabb0c6092945330e65e819119855d6e13c8cec8fe31fc44554941855e2502ba8c2af1be9362e1578de8933f05f46c54941855a34620dcc941038206e4523494193ba06f44cf43b99282252c1dc895aae6f09cc8e68d59050e356a6acc2991ab15cb62218702ae1f0c9c195815f1a7d330e0c783270656057c6614d35864e0cac0c7819102be34d28e6c251239912661428498a64b0ca41959324adff0ca419580392649203e1b983af101e20cab76c03902765c3ab52c2871af15a8605b9332ad1704041c18106a6bf0a0c9af564d82ca40aab24c5a90b4e3bda9f3c16527cd591e018808b0f3647fcb9353e7a25e592400793e6ac83030c1d196a4ac7b57ec3c94301860222bab06c29d2d150c061809286906317c4900482d905a20c2b02c1cf1bae20dc3e2560182f23c92956d3df2559509ebba97270002509c43255ff805e397a941c429250557e6061818aabeb05948104d179a2e20a2ae3d5c701095786ae3926eabab11143ba501da03a1e5aa15d42b1da1571e3c988232b770124afc556b872a057aaadc87b2a6d54a624294a6a987069c0ac548b834e1ac2a3bc0c32d494f96299816924f94db629993458092128cb02528daec243aa928c029047e50a28eac04924fe3dfe9a291609b771bacbad4db789064b2243ec049268121d614080490c06121c2d4864b25e2475430d47bfa80e211cb0f41398c06128c318887310ea1f5c413936d28a901d6bb980750f7e57d409c8dba8f7f01d409c96511b4624f41538d4f19ba16fc251887d0c9636d203ac1392bea01d46dc8075027257d43df8fbb1fc51efeafa813900ea3cacafa813900ea41840ba95f5027224f413f82a70066022c3cd87db2d4243b203ac07500a21efc01c920c9457501c3c947bf827234846a68cd9027224f4153827f27ca1f6c3cd92ff1b4d126629984990f7d01d67dd8074857f18340ec8db68153124c6ce407582724944794813924a2417c9288a2b027224f416182bf24b202a409b845121b201d424795672c9a54941c89630945724f416182bf24a2014405495f508ce173c946825505e658f47bf81890b7e) (q (ReplayFast.packedGroup 6 0x17a42f68c7e98f72b2c2f78b6c98f331ec63c873118ad3596825911d18ea41446394cd595f633546b28b1b0bae2bf26b2c5d90be230ca66acafb162a30ac2f28c7095f72bec66a85df0bee30a266acafb15f217745894afb8ba617ac2f48afa81e303c4672817f19a903c60be817b1b19038607880e08447088c852416ba10605ac7b6853f20fe564c7824d6389063a120b5cf0502d639a4a5c87970fbe50320b5c16b297602ec6b28d631b3a5ccc83f802300763f0482084d92cde212c3ef85ad08c905ae0b58f04a01718ec167416ba0fe4fc46b28d630902122473492591b3a5474b99818f0076402c7e090410a6605aaad1d7e710a156162c4955b8906455aaa3c179284551fe3759244a10316b411f947e9edb42047b6848d210641fc782950127e21e4cb0180bb28a61224734540da81a41faa8cc04312a953163cf9519012152ee83f848127e23c12949c23f09124a4a2fdc19b0bf54f4e01893d2a8b7538ca2cd613277104262528108a7e3420c0be93f0a81b458429f53f1a77614fa414c65110514e9601593a524514986a5c817d24c1463e3eb931b055e0044a2c50af8336516a855c1ff231d1a4634886c8a14b087c01041f588a6501a0f6c1f5000a07b284ed09d208e0914731509d847a08fc7375093806e5da2828c5df162d412e8259051162a175458d50518bde178c638504b8bea176c2f38b12a03316ec20e97b89f9f177c4c84f7b8a5a12a4021931e9cef010c6c2c02b2c21360e3068d828fbb1f744374d838ca641423e9ccf70fa644fa6c0c7dd10a1065e8528d81213a065c85594531cee360c84993f1215d36060cb90ab0b1240647bd8f1302fa424c018940d1f9e36046c280850f261e5c41191f10fbe120c9ba846308c2412c267803d297602a473b54bb8b3a012490c806b2daa176409388812efd40660cb90ab1e26424c018940d1f9e360c3c9879f0b124f14a3690192953063ca53c6b12f3e492a6c1cf1302fa538c849486d804a21b4a85480d8c8618fc11685cc832f065c84e848d214a50347e78d811b0a203473b8057304611ec7bd8f131aff139c41ac4a902fa5312406d093215e42949f98f128f03580c2e0c793297116560b2919f0f2655a210cc19302ca46b4ab44197832e3c4a0cec52d247e59fa0cbd0a5212600c42508d831afe05f4a8087930f2e1e6441188372c0e47c43e491592c3e592c34c86d709a217040c7819b033a065c7bd92591cee012424295a12e3a01ac0978595043208522e0c6d70b0214b4250940d1b0635fc6eb8569039e0744275840f06f2183c41a880d11061e0445587ab0262533c24285c12b415036a069092a697211c9a5547d890e529aa19c48926ed50368528f1326f651f4a0690ab28a650caa3ecf13214a366e26c8d9aa867120c84e5427857618c2a06c4891ced500e16580a6a75f5b2ca9853958de650328bdc6af09ca1a1c8bd535b859214e2409c749076a10dc4099402a31f0e04af2518d864a0e041b8517d884a4d6a5dcc1ff28610f2e39e8c6e87770f2c1dd8bb89777463c8c643b187620f1c1df8bba9deb43448be97fb181d035629f80d505023bd27e9c17d02ea3f4a861c2832185434638397fca18b1ce4bfc50bf8906509a85bc6cd2e79421e01e96f8a0a7123cb984fd7853a56127c0c45527293c7613a93ae9d03030ca19499f82f6267a198c03106610496029812490f3129c43c406f804e01ba6cbc4a32951364e01e947c93b71834a3595ba905356ec2df955b105114fe6c984af1b2642dc229848d217e12047c089db210e01d474095a3218a365c86895bb104a1e5440c84611e3a538c29f93949b2f364c85b8f8113b6421c03a80ad091a431474090bf00921204ad18d97061e0b1c0528f1d271e4deca5d90531fae1e5c8f887df2e3a118c119859d2f1553fe139823f252552ee8628f8113b6421c03a94b91d014efe8f887df2612118a6c9cf8113b6421c03a8e812b4602b48628d930982163c85b8f1d0c6a54043cb91f10fbe122423189670ca24c24bed90d09b273e044ed9087015a431403a8e810c92198c33290d10c6a4efc85f95bb104a1e54c0e49db9b26276a9dfd1332ace5eb4a6880bb09ce16f415384a70a5a1c242bf93be9b2752ec8688493091a42dc74090bf00565c6a4edd0c51f023c744ed80ab1d0252e43cd887b2b4652ec8688f812e36194c85f91332f5a02ec2de84a72cd5276e78e9783218a52ec86882d31f02365c6c994ff1d02568ca5c87990f9242dc4ed858f09125c6c4b190bf0b0244cc05d49db9f0218d422689db0b0a07444a8818f090a605aa7fd7832e6636740c6803b054a551c46a54bb85a63e046cb8d9329763a040288493127a02ac8df82cb1fae53fc862817900760a9459e9628aae75edc61254bbaae652ec24490b6aae70914ad182d31f0255cc85f9133091a5eb405d85c7216e122478e95a300c64314bc18581289a2bdc26791fd22f214aaad1c02b216d52ee169858f0c6a11344ed94baaae709148a487890f2a607a7c0cf1d1f0242dc2498e810056123485f848100e2421c95087890f2a5dcaa2fc48900e13e068628f1d216e3e04bc194e30f261e7ca2f80bb2b4601c4ab99827031e5074c1290beaae7129485f94532ae5568e8628f1d216e5e0ca71879328be02ec2c495a3094a12ac85f90d109e64c84a8f9829983e) (ReplayFast.packedGroup 6 0x542430483271abe32e464a8ca719465a4c93884552c7a32aa6afc3612a1218241af82cf06aa0d8c19392dd0f361e4c8ff87e9227e167448a8d8b055e351cb498dd92c0e5d4248ac329064a245417584ef053d330e65184550946514263cc8fd198618346be4c7398e631e2661c77d11fa0d841af8cc3059e24f2661cc990c92330a6a6c48d2f59330e95e8d789283009499580868efb23f44a08d7d1a021df464c863319992b862ec95308efb23f466188fd128234043be836106be0b443248d7d1af2180c33f94ed1ade5554604980915c217c4a52887292830d841af88fd06aa0d8c6a68fb51a9a23f43be8f21297653b44a0836106be0b446e885bf15c208f4a828d5a9a9b192447e877d1e4252eca769425128235346af49398b7e24e26a6c6890cee567cb9385b11b3e47b42df8d4cab3f219443788532fbe1e74c048001010e337a6afc36106be0b446af91ed0b3a57d467a4d5f8d1219dc2d98d5f047a16a456f54259e4252eca76877d06c20d7c47e82d11a16250447e8d190b7e2b8411e8cff23da16746899809284a21caa5dd4bb1a2652ec1b0835f11fa19241aa83632b3e091402194d51f69567e65894bb91fa1924a5d959f1972533464686030c362194437879f0f3a453c0008086ab3f091402194d519ea25048b654bb9a323244a5d8cbd245244a48a04f2191fa19fa6a6c8fd0c92353467a8d5f1b7216bcacf4d4d857212ac301863110e61e544338d4d198e3c8466c559f91fa1924afa8dfd2e8a04daaaacd7d0b7e35ba661c9411afa0aec680477d8c9223f4119835506c2097c33f94ed0efa35f46b48d79217e35ba3bec77d1986567cb9390bf10de342c3f595548efb0d841af835506c63ed46dc8dd90b4e120c3be8cf4abcb341485f8d0aa9ab0ae425594d4998734146618d9eab3f344c6618dd0a6574aa4b8e51ed80765ac285ec3fb1595330e02784a5057253524a7c435158d242e89f91ed113123f632486630cbe23f40cb8ccd1af2253c304890a929f00c46b4490ba4121bac6b848fd8cbe23f4324932b121608cc661894f055a0bac3f187e10f2a1f5c3cf90bc929f346cbeb8d0c9217253c485950580765aaa661ccf9197a330cbe9490b8c9223f432f932b121633fc66391e12be9242e32488fd0cbe4cac33b86890b66198c11e890a9a9b5674c0680311a994cae6768d131c020ab421a9505031e0644b87494f91fa19244a7932b19da32c4acf8d12a6574cacaf28c8d192257d689f886510de1e7c8b1879d217b42f4ace55e5abca32f496e879b23fe44faaf2c2452a3b0ab489f967505d54caea5d932b299b169c64f54bb8b4e3412995c5a72b3e33624a7c6631af233344a792290f2e1f7c8b08d6891fb192447e86631af2333430494a31a9659844a792bda3a235a273fc7e30fae4caa47ece7f05a61a2433b836106aa16c447e94bb04be5aac95e54bb91fa014490648fd8cee1a242d88e7f05a623f4055803b053e478449248fd802a12dc47e52bda976242e8f0829f159923f61aa836105a6097c33b86890b62197c3fa80a30c72242c12288fd1919242e487890b0baa242273fc64919da197c70092bd1cfe32c295ec93d1b660a9c018938922de1e6c6ad87e900760bac11996aa91fb32c430483610c921a2433b8c9f0b62169c01892bd09022c5c47e863929a152ee122977a929f198c64c494992920ebc4a74413882604343fb4c5797ee1d1462b540d84f60a1c78351db8062476c23253f1892601f29f1c72d12252a163978a84a763105c17e844ea73309e413f9046a54759347974a79abea3c92531ca630a8629e23b0c41b0ec2113a382c03525f61364382511d82f23c2a852c04f24fd3b2682096011da1058e7d68ec91dd2058c76a4f139e261bac787508384f63cea828c6092fa915ee20c841b0af5312622d8c48a097412c8704ec982f205a47644bbb84f62eea825c5a920b541060be81751fb929860168a6091eb2b442f38ad28c5323d4314503584f22eea7e0c03b159e01f21b6c36d2ca93db6708823f1de529ee3a188e694e73ce40b2903494cb016c0504a61830653a49d880dc8c5329cc530854314c90ef61de95ec8c4f18a43138a7a9e0b05ac13d853e9cd323a4475872d11cd36362f78b0298ff2b5c2f78b7a943f286450f85e7143931f653e85eb14e1312e47388e50bce2382622c7430e622a12430c8610bf317e42f893988bf329c42fc8a18942b14fc13b8f0e92e3247449585ed124925be4c289950bda25aa47ec5cd1851218650a8a568bbb21842ee48f591ea15142a38c4a91eb31142a48c588ab325bc2ac88fd0aae23d22acc5590ab625c20a6c283029931d620c81b28457105c1159700950f1cdc5434a6d94d229ac3968a6c98a329d43a0872d150130d6255860318a12d1e88b93e292df25f44b7855f11ed2c6e35f86c10ed529de53b92a30a7d29de37786ed21c129d653f8a830e6a2a1a0a3cc35028e2d1c2f085f91635286e53b8a751436176c50e4a758bea29d253bca1f14fa177c53b4c738e6e1d0c63e498b8bbe262a61ac147168e31fc2f28b2090c321846c68c350bce30ca616c2851e29296e3968b10942b28542f78a5a9853533458bcb170bae17c42f68b1c962f30a42f085e5162d30a658985f918e5177661485dd18e217cc63945dd8bc2177463a4c29985a30a42ed8c2a9b1b))))) (q (q (q (ReplayFast.packedGroup 6 0x16e413f85070a0a25c41798080833f067c1b185b300ea0d7c0db8cd9197a114c2548b1c91e716cc1289504833f2c641b185b300ea0d7c0db83090d1219dc057819f1a0a367c0cd91b3091e23ec47985b70bd223e20cfc49306c601d41af81b7064e0cac0af819f1a3216546a2419f91a20a9cb9b819e91a302bc184868506be190caca8724833f02bc195832706c601d41af81b70612057c260819f23665bfc58f81630312234467f419f9a1634e46e38171033d2c7e1b1835f036e015c23d96ff0a0e058c0c4808111a208cc9698d1296330d8c2d9807506be06dc193832b163236b46878ce700624f140af8d3c963311541b185b300ea0d7c0db84a116322c761848327065602bc249959502be0d841af835506c633b46718cf92482182429686eb02d25daa58cc3630b6601d41af81b706120c9c1958b191a0a02bc24995951a1a346c2c0815f1a261bac67e82872cb52c66192832b009e4f343d08795163200e4b76813b099e03fcbf4816129c6369a58ccb191a4253a46d34b19aa02480c6924b178fea1772468c19b11a12c4e6f0819b1a192bee193832b2aed2bd62c5921495c31454287877491fb328c05694d08b672b8464c85b31a9600ec9928d6f1ad24834b308d71199a0104680817d00624f0447e4ae19ad216cc6a58ccd15c2005401e8d1d2a52480c6b78799091a45646b891752cde35da570c0630b66352c56fc36106aa097cb5548fd894a0c9c19580912f8e34cc0c7815e8fab4344c008c148efb17346b245b383ce0a7c0f386890cee0d841aa82591af216cc2d4877d2eee0a04566477d9af216a40f386770d1216cc1aa836104b20c243be8ccd0b9a0a642478b75159a17dc5ac477d8cee0d540f3836104b21a242d983091af216a42498ccd15f60a645ba43098faa1df418496a50faa0c24149975a8fab33b43be830904f633323bec3090efa1f541408cec8fab0c243be81e71ab11df633b86650d0a0c241398327064a1df46ad8ced11fa0c2c141853f0dfa0ffa3bec6650d0a19dc37e830904e60c9c19287d511fa0c2c1ff82870ef923f63448677064a16c410647d586120a1c663477d850a334a319c02b09124b6c3d087a3103247c4570846286130c24319877d11fa1a24342867706be0d5433280ad0cfe380439187f515ea2b7c02e94d108fa0bec17b85b109022c5c5bb85d50fa92bd63be83550cee19943fa835f0d0a23f43918b13061214fc700867f0c6601d46588cc30d12121c2df8b17060e0c1414e85b31ab630a411f84b915ea2c7c39c8b1c962f2d6c5c08b7d09721cdc5b44b138efa0c2431980751962330c58b8b1315be57846764b178c6602b43be4b13875a18cc3be8327064a534417f82f716761a1433b86650dfd2b7e6e8830986be1a1447e877d0cca1c8c3198b3506120bdca6883050cfe330c30180750c922c5c66f8ca31bb6009456f829d18f2362256fc6890cee16cc6a885a9047e2b7c589862b16312c5e3be8b3505ee18cc996804106aa19dc33287f5060a23f433f8cc30c0619243448b7b0b662c5c978882510ce478430d4b7b8efa2cd417b8633265a005418296aa966b1a2433b85b11669276e22a84a313b52cd61aa86770efa19943fa863311fa19fc03a8361064a591412e8b77166a3ebc6b04b7796ee2b4c2ec8b7c966b1df4319807506c20d54192964504ba0d7c34288fd0cca1c8c63f877d0c6601d41b08355064a591412e86770cca1fd447e867f0e6e2cd461484b918f52cd61aa86770fea1f52319ccc30efa23f434486850cee0d7c1aa86330cca19fc39187f529da2e5c8e685b3175a2ebc8f08b7316f62ddc3158739166a0bfc5a64bad9ba233b4c128136972f18cc47e877d0cfe53b41aa86770cca1fd41af86850e46330c17b8307175a344c7008dd10b7e0aec5cb8bb30e722ec25d6c63311fa19fca768cc3175a0aecaf24c57aeca31cc62b4baf9bb642fc6df4bad8efa0c1417b863311fa19fc33295050d1219dc2d991e115bf0d5433b87f515be2ebc2f18bac914322849144d8b897e25b2319c77d0c6604dc658945f19d918ce66186030c92362c8e88cd90c6634126c5c6770efa1a242d883550cca1fd447e867f193e32342d3807109022c5c18297ee998723f43be867f198653b46ec807519ea60946dc4cc391fa32e447e835f06c60d841aa8fb519ea58546dc4c798dda05ec9054915848a10d457a477d922a33b447e8dfd18f21df43248cc31ba235f4658893d054e59848b78d5a9afb0094b8d4cc3922a33b463c877d11fa192433f94ed2f5a32c425e968d22d924e62c08dd6922b31e43be88fd06c20d7c167893d122a12f449c8cf5055e32341b083550cfe097cbd6824519be121c56d49398efa245425e835f11fa0d84167893d0c1231e4324893919720abc33f94cd2f5a186c651886510a6602249cc77d122a12f447e8c790c9219fcbd6961d1e4124563be835f11fa0d84167893d18f21924a8480a3014a00540c789391afa330c6538d8b25ba1e6c8ff87e9227e167448a4cc38a6605c43be835f11fa0d84167893d18f247b46618cb8a3db31e447e92dd0f36473c3ed800d228e3c86b048dd89afb1df41af88fd06c20b3c49e8c8d19ea337c6718d5f8946115429989da927323f43be8c7906be0d84167893d2a12028c00a86890ba219246af8cf519be0abc49c4d5f86c2) (ReplayFast.packedGroup 6 0x2f24104838303d22d8c07a83ad28c230c41d48c430792297c07683491b190ea61c183ad28c230c48558d8c81eb07a45b18115179208241c18c4101ea42ac1fb91e1160503d60f48b63188204545e480f5112221c45f68c270ea2310c3b7868f0c6a0f741fa8bd914be151caf641e98412310408a8bc901ea225c8d1889110e22fb4613875106f60ea40f48c430ede1a3c31a81c914be0f7c5ec840b0db210dc13d86f483d30fe40f443a9878e0f1462183f914bd0826613820917d903d65f68c2701ea08260e589e681eb2fb41bd8c270ea2551460c86b301ea2c0c1048b630bde30c41bd86c90bea1a3c2f18c3d188630dc1f0974317b2098c5d140f597da0dec3a89545183203d4ae08691186104566208c2717da1d44abf8bed184e04540f4c1c914bd045644b91a31882072c4f383a90ea20dec0f491cd038610dc4198ba3156610245ec8115241907a6620837b0d2a0ea444887ef066e032c19a81e70396279c169896d2af62c0c0f4829f16c548360a881af013a25b21d4c3ad07820f0c1d78a5f18862f641d481c315650826aa285ef183230c410495488cd3054420f8668a1570fdc85551ed87c60d3a8f3c1ff2b7d4786a3085ef1861204e5f68c3d18862f6420591e12b820d246188b6305ca1444409837b188147866218bed17b20ed461e851118820e941ff85db0bce30dc618859704064c9a8e6c40d086d46662f78c40968b09145a2516fa562029a8b3c6c3045a0dc28a5c63f045a190a767c17902fe3b3a895c7150cc24cec2848772a2431664010503590ba15a27dad0ff0b2a40ca7d7c187205d3c8698582b90956508273fc42d02f6576a44cc293055a4dac3048005000209b48958898977724f4110962a910b2eec81a88851dfd37f624194929a730a147824b89971234e26edc52523ce14a26c4c6c52dc135e63cd9380826708840994d7780625672277c1d509dd35c66328c670e8a2fea6b7c4910b86260a6b4c6370edd35862e79199045e028a6aec709094e345e2df8d172b75250613c89409ab3121403844798d8a1b0c23c4d578dca363a6a8d2d52555352eace9131229d31b66368c6f0e8a30026a2c35b06ae06da69ec38d071e14a269dc3ff167605aa5c4cb8916a61cb45a84b898e721ccc5c44d39971a2d543a28b8a9a67459c0804d2986fe0e1c1084d258ce216c2690c483257d347624e86189a0314b437593b499ff39fc175469784fe4c1a2c9c6970dae164c3364cfd8a5a5d8a666c6092ec5331e37596f528fd330ea03934a96fb180c5be4cc185264504432886f0f3e1e748a780012b39327629693468c674b6c3d3887b0f460094021860d057612ac2448633277e18c264cc569054e1c1c3214c7f80ba16f4bb6411f823e06da63dc031294251ea63cd7b3036531ce156969c97b701842e3847c827316fc157813897a748fc29d8d8e97675a7c9c44bb1a4723c725d7c52d265e1bac2bf94b310d52eb60938a608e0b0cb43824b978c120a1494d4b8189ea06ba5bec64b29452dee2d78037047e35749a14b778366109c3214b5b84f25e9c9c44b35806205c429994f2963f1bcc9a343158146016418a965f04911b6e46988e505ce2362305c8a50db61e14305870c879b0f3406984dc963b0e2c3fa483f868600f4b6146938d26130c44147f3821e00f4a18476d88464cda099c42302651a9e34d83c306690e96214876d300218d2087c6a7021d0d3e0a883a482471a9c1c2834e823b048c08e46f7822204c2334c3e724f5137634c83370fe61e0c41f88a309ba19a437b499f820204141a1818a92cf0bd40be8da691e714b49a24839890a56822b6c60d094620e217ac2f519da23cc4cf85b30612259c246856d28bd259e2d982f5091200ac3448677064a16c40388dd115f60124a948967271e34a4a7190c11ab61e5c26791f12da923ce58e88f3091a12044cf82f51be23744a2d817d1bc52c7617a8cec91e7267c17a8ced0b660bd4479945e92cf05f40b28d3a91e70c2405688f31bc633b4244817d2772259c2f3896893d3580c3c9499f833e0bd465848fd91e654922b6c0ad115e559c2b684c085eb0bd496484810062067c24485a70906328c65388fd192254043c987972c061f7c6558465099e2c7247ec19f194616cc47e97ad058e19fa17ac6770d1216c417a85a7133e334c3428677064e0c9467187030de62de45e983b717b5267e2d386770d1216c417a85b306120c9c192899f07fe110c67c865718ee1bac671499f833e32342d3848900560bd433b835506521a2c1b186e50c125b6c1408cc72f8205046608ce309ca04b426c89e885eb1a2433b85b104e6267c8f082f52c2a331c244823f22412c7633b8355264213cc2c48a3b0cfe4cec3fa42f5833e0d841aa899f04ba09cc2d983090cee323496484830902328ca9287f511e6329c05682f52a0205f464887932c8e580c65c92171955267e139819f0b660a7458e8c8d193a00c44cf86090b4e022c3cd91ff2296329a58ed61500560a741398cd30c1212242d396db0de6338a58cc603095620e258bc16311c925c613f974491e70c2433b83552b2a1fd20cfc493033e188c184867f0d1219dc47985b706aa2c5c2d980af061256520cfc19f0b660c24468c0af0b73124cbc3419f8b660c2434486771632067c6e68df5015e015c8d9848f19ce355c468847b0982)) (q (ReplayFast.packedGroup 6 0x1d47b5536fade252229b5c6f30c6929de53b90e4a69711343da8950972b11345f342d585aa2e529a1ce8106e14cde239950d0c594cd62268be10f6b1ed40cb843102d54cae3998992a64f127493e5325893a1872918c6f324614c7ead4816a8bf704b42fd5307802e52426c8c43517f51ed62168d9088270b745974131899e508a086c413021a1ed40984349809e0d22189c29d06254be6321809d0aed4bbe0c7951496b71e543eb8b5a86930aec306834884ef09dc157860d26dd4ba600e967ca5cf029402c84270365153626c854ca57b16a411e92bca5ab21ccb3552d38d865d5a349c0290d251d7620d875d29954b3e38a8408a57f4ff48b752b9830a4ae295ec62103da0f0c1784b018e862c025d8c867172d2a76157823b04ea2ec2549c63d22f92a3630682af2dce4b3a545c225233926864d08a8d153a0b7455549a193422a2c16f8a9293430b6c1738aa0837306e40e181bf037626826c5c1671b153c86399873913290376301864f1e41036606e800301b14ace02784a52666000c9e2434b870208141a54d258d023492117c45b259108a6114822f00414ac621297c4828f54948ce8146a4f7163c32f8c54a4c706cc8b7524180824f0a8f1c16523c535a66b48774a4731234ab34b6996d22d9c2ec8acaa42b196494c51f5804a47d4be6520d820e145c07f51e7804a47860be883287bb1b141ee51df809e25528e6c6590c96428a8dec35b24c5468e1aa82f505a6111a8ccced904f63b328c1c35506be460a03bc07726694616a37881b2cd9460e17a82d3089d45ae1fd870084fb415413e8f008d2b14ec3fc43778062500219cc69506ee0ce4abf512d824213e288ecf150de63c920c0c0330301402e212900a8bc705942f14d83805655ba19bc731066d2eee03a8bba8adb11542b643c7890e360a1ddc3c7077530c639e8c30a0ff00c4231476187161d82094c6a10251417e20d96e29fb30594a404fd3ae9e572a767c099230936362c096049b170a14bc74cff8d325c8a14ad12f2891060614a8180990300b4b90483d80b620f261bc4872c250c86229832098631924bff4c2d804e3f62422c4551089306e0bf966485130a249b84c1982ba058a5ecc20308a12f261f1922297471a843dc449ba81a126c8474b63a5ce2d8a20ac4172f410d360c3844b069a1054b2e4b639e5209fc82f41eb83d60a1c61646a38d464682582c6ab09c90f7e1ef82bb055e3dba581d08b055a3e1a559c431086a41fa52fc36523c91a9e1b986a693cf03440da4897a11209e479148919e46223e2df8f2a90e30d5433b87f4908359642a7483383364f0a409c4a5113120463d087bd0fae4e9a3f7c39701d503d61c380f482db05b49e781c126711ede02793d28edf49bc95492b68ecf17dca584765854e091417446ff872a4c6237bd3f710da17649dc46d3852644c491446c98d5216c2359c0312259178e0068009225e1e7c2f14693847e12249d7469186b6477a048c4a1009e066c04893d524ad1a3e12880808bc70644a2345a384f24d5a289cf2b19023c8a21bcf3d19023cba205c52d0afe566a104c279032d05de104817b02fe05dc76a4409a296467431f43f989b253f497d43e1a9ea4bea1e6cb250aae2c121e4c3c9079a2dc439a8b6c87bf42441568f8c87bb1afc29143cd8e761d345c543c997062e1c39b8b6a878b0914aba43c18396258a1dec1051a6650c21d9c3650e2e172a1d4c057045e17321d2c4a90a5a4c7a1c1c64f0526535415c800122d50dee974920286a34a2c260434989464bba099c38d02650cde2ab88a510821b541a8953e85f310a432482e712010aa688e8ecc84133f4c7678f1883d3106420b80a4836b130c37b87b709bd03d620b80f482531d9458e4115a72e15a207ac2f9089d033662082091792033408a80f517da07a41fd8c430e8a04a48cc85f5186230f4408834882532fb41fd8c430e8a06d41f18bd907f6310c5818bed0d2a09cc1bd8335066e032c1c18c19102619243a286d908161a5418e837b0d6e144cabf89e7111e224444b812910e2468c3fb86f5086e0aa43048cfe87071a545f6837b066a0cdc01987450db2102c18e86b7237a279c283957f1836224444b88710d26468c37a85a3086e19643e941e9822a03d45f68d8b03d23102104c0cd022a03d45f68c4107ea362c0f4cc3d04120e92066c11501ea31045f681e9188603345e487450d1e0dec36487450d1e297c448887103762acc0e289e70a2630642a494d3077a1b4c5ec83dd2795033662080f5022a297c0f480cd18850d261bd85e3186e5d0c5d182db239903365f6874506f6033460c8549079903363a2868f2afe0dec44887ef066e033428989e683d331040f48c3d0413179c10486a9186108262fa85e70bb62c0c6188c3704064be20f4cd8b01e9045607a8bed18820eb408a8c4303d2297c1d983c117b22f2436f86ad041230f43b386fe84130f045e490ab0bea2c0a0f4cc4117da03d408a8c43075a07a41fc8bc9075e2f6436f92b3186208242f38c3c84131d9c38041e998822fb41d681151886279c0f48bd9075e2f2410481151886279c0f48bd9075e2f241d6818d21562c0c1a085ef230630c2104d0ab160647846204115875a0f241e183b514be2f245ec811513ce07a61d681bf069e2aca08ac38301da51848f38d8d186103d66208bed022a) (q (ReplayFast.packedGroup 6 0x4af2b02c4a90cb258062d3947b055a242e485886500125ad2afcc5a723b557d630386052a1d57b6000914ea92705e4a494c73890631ca988c4a90a5a4c42af2c52d2dd15786918920f2dd5554632c9550abb712a4aa455cb8f361fa462f4b1783122c5a95ec291257940c67f680c3206156d6ab396f3250d2a4e3ba8a930ee5317e13c8c5ea5ab1be47e9518f894e463c96a52b9830a56d495c55c1966e0b6c5a755518b525542adfc6032c795606296817d0b0256023bcc6590ef1095e1118256916b22d4afd4215856a0852ac8c0252b215686254852d074a0024005860904f60ab49865471894251c2acfc85d1bad53062548898823b007c08e52498b52169c82e443b888210ec7904cc1852608f4a6043838c9e180c15c84ab19820e0c2ec8630a0ab00c414996b72b391fae2168291172e21bc3f5924894db47fc92947d3847a1f4a094c73715de04a4590427d84fa415478f43cb94da0f2c5ff523b855e09e45ad923a8fdf0a0c3f75569ae7246acab453b383ea4ecaabfc0312b2149de9d8841724ed556613a8f00aaab11343da8bfaa2a7454c0bd9820951b14b42298655094e2a32aa2c28b2aa94f8e37793e298a731a455b855f18a532165c18739169d287ebe18a1f2a8a1d4439f8c84aa8b287cbe18c0f0e6e302a6b8cb050a5530f63508d70926330845f0873d184d24065f38c390e7230f217cc9012a8a0be4498554592ae0b6c49d551d987230f43968c3aa7032f9c3a58c3a85df162c17746e785964e02298c5310dcd53ee32996a89a2f128c68b427d875a09f209cc27b0271047600b811c95071d1c5414a6d8e9229b21b6c36106d905b601a816c933f00f44cf546784f65472276c6bd09d91bde24386f6a257162c8954e7f851e39fa09cc64f0271182e35c860a86a316241a85081891242021b6c36b06d931463638c5092630b7449853e3830a4d1a16ad6a305aa2baa9eec8bf27a3237c0e588d896e3100cb06818892d74f2ca9644cb96e22d2c3998b6e823b132c08e493f927e25aa08ec11d09f14cae4408b1d07610b3620a82cca50b09e47965181a1a23e240c89022a1a3066c0c98f5e932b015c1df849117b658924accbfb16d60b845854917922e25643a4874f132925664ac874112b52ff63a38bfc9897062462550c5805600d40188e0a9e432f6c594c47918d9265e92e87310e862ca2073d2852ef2039c3a889969deb23a446f874b11b135c644086d1041929ee53d88e898fb31a4633873317f531b69e8946706e131aeaa2897a988b255c9958990986312249d24993986223824c7c8d911ce1ce447543b98772263c3a7873d132d263e4c787391325245e4c8898f0e8a255a1dbc3b7122d30c62f388e694832f6cabf43af949a29041d78a3e98032f8416b8b9897fb1d343a98c1097af30fc3a68c3a9463108cb4d4a119422293450e82db1469284650882df05ba284a508ca1105ce28c25e1d22327ba16ea59dcd71167631ac3a78bfe96771d243a3874117f92a1e643873f18192a0e3a9873b182929b639787471801296ea7d8f212f7e2562487c91127c6243a4b4d25d14b62c324a5c0312c9d25265368c45150e2a0a49fc9690e5a25b244ac4e302051b160d29402878731b48628c6b0e662ff21dfc6c511290ede1df83b72ab10efe49f83bf12950ee64ab89590e6a2572166d14b059a190a1dac3b912920ed41e1893e8847109c2118642943f5f0c8c08c650e722fea1ddca1f18fa17d4b8443b187622cec1dd8bc3076e2f5a3ead0d10faa3bd461887411825566e612874118450ec621483b1167555feb1893d108f50a262d68288a92716b42a644fd89124d8a23fc489292511f623e84fd08fd55ee0bc854caaef04b402197ec874f488c9ee83a68a070174bd6850308fd55be0bf816a9233109ca654917922e24641d7891aaad71974486555d8e962bba218c6ef183610c40c7956b07a5454e0cd817b22a55556ab09228aa93010c8f3554592ee1d044bc521d8a66487263ccc790141545e00493d285130a2497d54998f8e1f143de879f2a2d506602b9716a4f300e4a69519580725064a694c05805e30140f984cf24f14136156819b293109fe13f8ef90506413213fc27f2329153697d884d0a990f8626c83e0aa7f088c12c51538b06598a405d7bb10161f02144d1530511468e1af91a28dcf1614373854eaa1f135426d8882aa1b10d42c281d0aa1305f49fb550589064deaa7ec4350b0a2fea9fac43505da4fd40e854f38d0619c427254d5a94a08f470754d381860082a66c4a1249a3d02a5dc23f2091262eb5685f5131552ce21a85850cba2fea0f0c1e1007a20f4b88821101c20394074936ea96300f408295f926dd08a61148640a94b09147b654a1847e51e6015947908c552461b2919d196d522614395d2a90309e4739546182fa226aa2dd7c522dd4dce9b99202a8a30a74b94544996b64b52a23c17d02ea3fd2a12d8030145500624d95d2911b05a4b4245ab8e3622322d2c6f10b4a1862121c24308660bc222fc5ab09ae117a9fed1570f0e49ca9eac4cf0a494f3e29996e4a797005caae5327aa1e20923abc6eb0eaa1d5c2ea81bb264e1862132c26505e14dc69b88e66a7831e4cae953bf9ed201d47315303a60619029dac43d2e5d481690281cca75f1e54a5b53a7830a5eea9cbc86724a54e0638f8642a6e3) (ReplayFast.packedGroup 6 0x433a21ecfd3088a10f45945491aff246cc7058e151c3a1824bfd8e1b09e6169cbc092fb1c42524440f57fb88a633f4994c81726515fe68d98e18afdf39dc78840cd819a240439e873517d11f3e11e87ceaf63443cbd8903eafdb0ab462f92010be22e82bafc6752ebd05be0c7816eafcf483c8c557dfa2b251fabeec4bf161929b6536884eacd70a34b3555a784f6569abedc6572fab18241439208afa7182414386eb0cae4822663c657198d5f1e73588131d0d5ee64098196abd357a48455457a9823a2a849c281212533de35491a08f9f0a340ec8cf70f9e515aacbc65f021154c601292dd048a4aa4a9854678cb2519a9c6d62300864e32a65c6eb0cae1862a48c6eb0cae565a9c6c2452719484601286f32c7a4842556c65719012aae5538aad0be62aaa500ca4f149a17cc521499b8372266cbdc8a0088131024a4894caaf8b3ef444c57c385b6241a99ec48f26795efe15389a1097e5efa8d6c17d23595efe55482db152128ce50884bf148e28cc16d8a16af7b44341498f3caf7740f4876859522215ee609381cb135d5ede0c8819b20755ed632c865d1d5911d632f858d08ea1302bd3c71f096e12d42118576a3771c7c06181a923761ffc2598642af43291c25f8a4cab7b066cb0187c52b795e3e0df891aa63338347108191204111d632f87150b1a11d431f526ba4d64c6470b4f7b9c2a3dec793578ba0724acc87d577fa0a23bc208fc1870072047cbcf502182d24f94424950c96070a4c169808d2042540c3cd87930fb6178c5819454a58b1f8c17548fb8c125272478c3330fe21c42476c8fb11da0b9c4784a07a58a54fc03f49af935e2aa40e28a06abd3204c86a51bba37657a40af573f8b1a1c54926973f0aed4fe69fc8f44aef7133c4cf57798cbe1c542c68770a35b46b40445777830e0a8a44ac8952c45544e24780572a255dce0be82a89cd339a425f8948a02340442ca909eaed705ec8e15769986a3f2aacfc4ab0336567c8575767a15e441abb1c64b13115d6e17a8c9eaeaf5404a748e3cad1305f453c55f7ab7643d2a55c089241744a4afb4fb382f60a6c376920a986b12ac15d8c35050e00140008fb2a26f0aec61a8287000a44dcae946978d2e437a925c97121c11a5e0cd86968f5f1ebc83347ffa4961ac20ccc1990ffd50560b48191282a5a22a4ed49d0f4252aaba8c04f302957b6af6908eacfb59f48465743ae7a00b471e50b98c0642e297ad7dd1c954b56ba792d48eaf16143ab46118c1e1842864c187219145462559150a31f193c8c75277805e5ed23f7c48325e90bf617e927682df05bc3f753b789064edaa7dc4a329f500a6015802886db0d641b647578cae1d5a218c17f0861078633d81e084ef128c13b416d89b205b294dc6030c960a6c94d528da51a439a8bec77322fa1dd2b9ece6b2cfa3a32b9bc2f519b12b6e5cf8adb05ce2e4aa0fc2b9243e507cc04573183360644775572f8c9638728c2c64f2309471e02791c6a76f169c9db53f99e7e59bc76e42d585aa4fe2b59c87b2d65049627a81a302495ca6b38902eae4706449e15451830e5142b90c5f11cfd5c6e7fd90cf221154460b59511032d5c5e0c98aaeae23458ca2a570fa9e254faa9dc5331dc954bea9d952eae13514c7fc5075a8a641d2b7fd4531f352d0e1fd8b42adf35bcc8324439887e10e27b4cf692de708f4b7950d3af82505c86951c1a3820222485c2ad121644fa9fcd3f916655bd603388beade7076413a9084a7f34fe45a5447588ea4ceab78cb5d00ce2722b73c22122dd31b68ba8061002a006c23c9477030e0e846798c6cadcb05a470652c3a83e4b0ab71c1f52629379e30492e31bcd5b868f194e2adab0e5c14297bcaa1f543c3d552b18d824ac2b65c397206d24de3048936ad870d1434656bb8a5a276ab5bc18f236d5ad601e94d2ad671834bb34fb3ad66024a408c7d729d5059e0b38191102252aa014c029004e3ecab53c36b2d4d5ac61858a5aa91f003ca47493782d214cc49b56af80ce2c2a8d2c67323491ef63ca87bd2d5e52da9ecc04127b145463cf82bb22a2501ab56c177031a23a2a4fd49f2b754dae375936aad4b0a6cb5252b985364ae22c5c4f30b16148ab55d5672cf7017427b84f318f1546e296951a9b031c045bc4937a79e0e5c1428d808f5f00bc3d78936a9eb2df482c451d8a3a141cab350c9a1925e7aa37c5af28de53d440f849d2cf553d6a7a946e8c231844b644f1d9e863c7477e56a9a5c61e4c96056a5a422127495c55118dda1bbc85041718a6605c4a8894e4ad4709cc5675685ad0a3e126bcd6911af15a7e14991daad1b1bbc8815685abda436ab3ec293112a021a91ed23d0a7e0a4c78b43498b7e120c1a456758b5a433a94bc28f252e0222b35c5a9265d1f4e2d487d2ab33566497d51c1a3821e6ab32d18d0801598e38096410df92c1658286ab2ebd0f862d383e0ac1b00dcb06554da2ae5532b2dc5a706ed596632c85a720a922561c1879a868b0d1444a55ed857212ac306827916b6227c3d095ecacab17a42f88c5eac9f45a4174564d902e51bab22c609290958f6984861eac574b8c40b562989424b8a8fbd1f729d1589632595aea9cf121ca7356138a5a0a1c2c092b8870721ec1c15611aca2368a4cac2531329432674090c92ce158362d796bb28dd46163019184823f3a0408f52bd8cb2)))) (q (q (ReplayFast.packedGroup 6 0x3b6476984930b725e5c2528ed71dba14b437585a70cae182497188650c310b0633180af092616e4bcb84c10afa0b047998f3b1ac63d02160c2c11e5e3cc40bc852d0b4e1532160d533006a0b4c0cf85a70906118c40b881d10464564a8593f90b7a195c3208cb718560b0422894110d1d0b367668ed918e63b4a144c6590fd5085630482852db50346166828901a208547468e3d1cbe3a2414c92ff0f261e648ac83be887b39ac72f8e8d08a2096cb3595510cbe3a421dfc79f091a0cc4745858922ea0104b9f91b71d22063c917973a86631234b01421581a20a2416682151c8a399cb3a8e9e842b0a2406882cd066208542d383bf1c7238ec21e8d76877f169c1df8299239635e4737443dad221e6a1dfce5d2402398a10ac2cd0512034424682151c723904bab94c70f26133cb018e4309e616248ba8a3b0a4a017cac4421581a20a241668215053216bc8e5843c842b111473140d185120b3424797cb09ce034410a945329bd0856be584e708a2123c19882152fea514c820965501161e6c8ff87e9077e3f7441a8fde877f0c0c7248dad21be492411e8659265e0bc431090eb08521b942c7865f1fa50c0e82e883520b50856be58057077e123c04682d3015e198c0cf84c128a613dcbcb91fb0a0e410400b808104aa445cbca84230c86466c0af91810312280c50485e914150346be584e7059a123c1448c4b01a2514c1d981db1ff220d47f941db83020a2c0ed8303220d076e14592030f361f448a2837a830341bc98a907481a30b341448c4b2f96139c228848f0662514c06885a70302531c0ed88871fe25f5cb2c86591ffa150c93d41db9f9220d47e341819f6e20d47dc40d1a8a6169ca7685bd042a531c26a84db0532472c0ba80d129921e6c3e88d2d0efe1fa48ff829926a23e0c95e9659047a19640ed8607089217f435b889c81a305d4a64879b0fa234b43cc87c923fe531c26a84db0532472c84f8d7303360dec0048181224e07cc3b380d12e96186c0e786050c0e160c44e42158b4e480c0ba879b0f26433c9a491ff0fd21e7c8238d531aaa41b426d84d505263e0c32c84a906f6525c30286070486012c0268214a4031364b4f4c4b80ae0efc22897cb091e0b4c0578663033e1304900945309ee5e5c8fd85070a0a005c0408255222e5e5421186432336057c1cd8c4aa403123c057866309820b4c0cf8057077e1144be585a728a613dcbcb91fb0a0e005c0408255222e5e5421186432336057c7d6818911c13926bff8cc0910f0a64a8b8cc08f9f195c900428d8532504c9004289859a0a2470a82cd0512387416682891c1e382c2d7828c8acb1364b06428d9c324bec40e915909b205e4b3794451c36541c71042898512221c7948ef70b52514c79384a903360a343e78f06851b514c79397cb09ce123c05797971e4a3b247968939287a51fa144c48f05123b64a298f41262a3cea144c4530512514c76b819b09525f2c27396451da90a262d394ed0b865f2c2738451091e3924a2984f128ae546c14685651e72339c97d8289047a196440f80bb2cee1fa47a282f10b1e197c21492d48acb12a4a2b828d0b4e2f6c046819b262a08f432c96050cbe3cfc2c184490fc61f8443388372cda12742b256058cb2554455e8d4504b1546eb028f0aa8af3bf498a8efa9c93169c02b83bf08a25f2c24782d3015e198c0cf84c128a613dcbcb850701022fcc12a91172f2a108c321919b02be06240b188e0932b066ca4242cd9c92546c16689951d1a38f4735848d005a56743c9879f28ae45d40208e892e7e572ebeb8e90932b26547398e451d3e433c9bd94e90bd217c4ae54995ae1a38ec2d390cf1cdd0b36a8d8e49091e5f2c27382cd28a6126c4ca94dfa1ce20d48704995af96514c273848f2caa5f2c27b945300ae0efc247803b11320ab42548fdf1b5a00b4a4d865902ea26543cd97d52402570c3f486e50bde08cc916807f29be43ac28396992fd95956846883521150b36a8d8e490062514c16683b32caa3fe41569389226344c4a4b56558766514c01882ad27121e4c3cf949700624e243cd87e904f2441caa1965523955ffe004837a8767514cbe584e7091e429c41a90a0859b5c34be584f728a6139c02b83bf091e00ec2d98995059a111441a8fc8859b3f1c2d994ed0b86123c0468287293605d42d386090f3648048ff86490cae187c0cb86e50b1e0ecc1668fd2aff3169c9a455f58f5657d49a4551b9c92546cbfc97ff1c294cfea22933f10955ffe7058e1d29223842bfed82926415fe67248e192a37546cbfc94531e0e3c9cad08f28aff3123cbfc94531db24c547a057f9a8a61326b02860904f64c442d3865909923b5ab02cf0d1d9a0aa42d3852d0b021532a8dcf3b1e4a514c78596051e715246304827b0b4e1964264484d909a511298ad60326293926a4891b32ff25e4c7248e8d1c7a00b4304828725822ab43c98e912a36541c7454e49aff252448d9848d05a65d6cbfe8e452eae169c304879b0f2647fc3cf951b2996390c724917500825cfabfec4d9091a11e48d98663088a480cbf487930f2e1e648678ea5225e1ec48ac859d0b1245d40b68c1f00be395cbd38249099a4f841c29524aff346cca48843d85a65d6c331848d17b63a7c7448e410c120a1c86285a7010e05d43cd920123fe195c30f8ea30dca163c21e44458b4e) (q (ReplayFast.packedGroup 6 0x152c0f980bf0b25221e67e88869553160c21a8aa89aa7120c7284849891a3a1a418c58120690e9e0b4950c81a30644a864035806a03441d38fe11e5204dc021846d21ce1624418879f077e43648db973f21c2063c87794e90b0a583c3cc48319e521e4ca7490e088db55dc87043a7806a11b40688ed1004a0e9c7ee94b70f2620c47ed9609077e198c7e14831806a11b40688ed1004a0e9c7ee94b70f3245643c9879f20821624021973f1fca46dcb9d818f092a09aa236c46d006a009c096804310611e3624393fc88db11b401a8027074e03440218f07025a091403487870f1a1f247648f252e262124796865f1aa517c62f8806888db0e9c06880350086337466c86630b123b2479288492d4211b4772849d0346354c026884724fa3cb2424c0d1074e00d424a84a51e4613cca0e9781031e3cb42c2927d109244e2236c6631e4a04b42c48cd919ba009c02196a11dca068c6a988650f0e11b403485f1299601347964d538b121e7c1df92df2d6e3c8a1d3c3a701a23f7c01a80d11da212a4aa48fdc874f00d40138043074e04b4418d37f02ea480c3cb91f100d217dc41848a7ac7a462a1d3c03501a20e9a426cf7b1e0d17eeb1090de874f3c9cabb8f2481a300d406885fb091202341d38ed9200e4fda2fdc0351406034401a8489286e3cea1d3c489048a3f2c0388ed881a300d4b0a808d006a17ec06884890b1200ac73b91610d263b3440b88211d96455c3c88ed3277a12342798127074e45ec292471b909a11821d3d175003613cc2c482d30cc60bd426097a7283a3c842b988a72c6a1c6c0c683a702b934b624684f32ff9034601a848901a134868ab96d28347068caf74c99890a360c8ab87868bf700d42fd8c992c2a3b5a64cc5fb006a58545568ed48bf700d4b0a85fa989739dc78645fb806a17eca198f38955b14b42548453155930962428f2e955b58ac8b045fb8bf600d2504c4892775280e021848926fd17ee01582ef891217ea068d46908d900d6068803505de3a3471e8e8714063a2c7448e152f8e3854331802d296e0efc3c94a0381a200d41778e871c7a129422a8e8d1d1214b48fb8e14910f2194a6542ef806a03441778e97110e39cc9c58e1c910f00d406882ef1d2e0234c128e1c85df0bbc018970b05de00d406888871c7e1114749488785de00d40468887304a38ea443c2cd1cde120c14395428cc35f5c75442ef85de00d406890c51c2e348470842ef806a034470b8e0b05de386c70c8663077e4ca2177ce190c125fea026c7150cc2190c8a5979522ee1b3c8a1403581a200d402681371fc24364252804f21c23ca401694e923c21e4c1df90e6809b034401a804d110e124c5018d9f1b4642247ed90d529d25f5c3c990dd0f3e20dc2c7865f2b2a136c17790d6940741040278a0314120a4c04487930f3e5cfcaf497d72f7128262c4804f094a41047e1908b29d200b43cd87930f324f0c8ff885b0f3e208c8ac818f2e7e15d42bb819709ce1c1c3ab84729407013c40989559f860dec846489d8c1256842968cfd032e211c93e4887811a1fae791901d1e0e1adc7924759889a1c0452846b78cb21294ad090512b4e242c7938f2d0be2565a160c95527ae4aeca11404d81a200d40578663009a3f8486c85b9009e439c1bd8f28809b034401a804d0cc602bc24985b92f2e0b047ed90dd21aa497cbe942c1a082013c1608fdf0c33066c8e242c186f6437c87580958c120a1c556404d8cc602bc7918f251d92115425284930b725e5c7938f2d0a5a5174a3f403581a200d4026809505823facb868fc485df5e9c38a82ef24665e048a5963128221b3c6b8876a89b712a40cd85810a5a3264a4b42c185824e2c7e542c1ae2a564c7e34095811a01c42408663015e0b347f58fe72a0205f4bcb85b90f323fbcbef8fe8809b034401a84db240605d43c987990f3e456430c804d2132374424990f509b259bc87d85890582440c32f95950e2a48ccbc097a7031e49348a582a72c6202543678495269e1daa160d2030f3245640ba879b0f9243d4b3790fb0b12433c9bd885b2a1a161421a818f0aee1c1c2f485ed0eb10136249804d0b120b0432f95950e2a0bbc91397a70aee452c321880d0c7e15cc09086890ce6459ca0884e50a990b06901879922b21e6c8ff817528f642541608196809b1adc222829324061e4c3cf879b0fd247fc0ba90f31b8a3724254837b292e19642d3915f0486012c02682b52be91ade84a909709b25fa230cc03501a2136c9e492030f265614027837b2716429a1dfc589077d136e04680710cc602bc901879922b20b3426d90f52cde16e487d44dba4061e648ac81750cc602bc24097970b72136c87f82c121e5136e901879922b21e6c3e8817500620decb3780412f32169c1469064859b0234c1242c189b2511201ac0d1058200d416644c9983a469c6124035806a13247998f3b009e1364aa38f410b12120caa644c9806a0b0426d84d902f213242c486190cbe1adc99f8f368d6f169c24192fb0d1f455c40b4619858200d426d861929223c2230cc2c1006a136c2648589077e205c24193628a9b1b3c29544db9e5e013c2d3848308c6205c3cf8823279a51b4aab8f39031e139cbc644d582f2136497d957b103a14b48ac94451e890efe02784a50f3e208ca369135031e0a9c98142c18cc602bc22982c11daa) (ReplayFast.packedGroup 6 0x23403180b106260a2424284a5005602fc7768f0f03222d1205fc08d00c602c418980bf05110c4e2c48d2c817f1214acb80be84a7018cbf8845104b6242403194a48497004c2c4922702620564031802b006a00f456f81f309120a24690878d1e1d056609880130496056470e8eed1e1e514c0c88f3328da120c3d295970f923d241d38f3a82b3004c098824b0626514c12981590627023470c8e1101624c6432c85a70cbe11d4967898084a7197c12980bf88a61294027831307625dfc0c88533017d0ec647d8ee0862731cc78541598926514c04685b92f4e0564131d781170248ca0acc15904a73cbc79b90511e1105662c484a5009e0efc432881704a6169c241815908c6432c7784253a8f63c2a125c131002600d41258e1d1e761624a2984931e66120c8ab9597102e3d249b285851dfe5eac99a424b811a00d400981310b12092cbf8845104a654bc15282630cbe11343da8b4c84c716245b3808d124a02c4a29813b138e07040e58a99169a1134b34838b0e2a1dac927880c84a7061c14f888514522d9c0e3892523d2271a125c013011a00d42c4922702620c4c131865f0e0211341258e191c2202c49538e2084970c242c49227034612dc300824b2376094a131c035002604c40468589244e0c4c1d882630162307c70b43b1802604c401a8589244e0c4c1d883bf10ca098c7088e130b4e1964b7542638b12489c0d180c3092604ec2dc90872f4e0a842308325064e098a230c13b007a094c8c892e92a4d0ec670c8f0b1e32514c2498659085a3cbc241959717290c4e01e80c328ee061cbcf97ab19e60c9c1ca818f1c22133493542638d0a334c8d1870307610856b6a849882b3161432b8c208263004c01a81590262023433181af0b1200ac02182151e663cec7768489094a0efc64c86932666205c0938eff01665dec23042158cc6010c10a8ee704c606448b085a709121a4c40f881728f23be43ed879f225e08cc6c595411e2e0b161538312835f16242468c1f22ea5e9c02f81af2839098e7738f2f1e6e5b749f241318026056401a82d305ea1624331922703e61224015804302623ccc79d83bf2b2e1e1c40b8f4908c616149849268826300d416982f50b12198c91381f30346098c026813083e71624b66848d03e504c67978f370b4e04c2131c663042b0efcb6941f389e613349908573216e170c93341598026162433188d11c3a169c0ac8e191c3a38842c286570dd631548d38c6682b3198c468871515ea385c24195968263161432b86eb18aa319c3549662822b00ac91a90a0802704c4009811502b2312c7a04159802604c408a802b2c421e843d1881923e213aa08ac1151e8202ec0158f390de6169c2448214822b58843d288570f46209c3d08819033612a416982f50056114c046866303e614b42c085690e0e190c31f914b058a16f441c8115091a2ca46a284892aea118c2f58ab08263004c046815903625cc40988f411dd63ce462591610b4e1224349881723ae3bf43cf912f1e620a74aa08947091a098c54a413182b25cc4009802b2c421e843d1881923e204c4275454b88a64c02098c2d305ea198cb1087a510ae1e8c41387a1103212a40218453006a54cc0f995190a5a160427385690e0e190c31f914b058a16f49ef8839022a123423d8b290036005419e8cf3020a05840984159802605647a08c4b1e82010c01a85a709121a4ca3c8efd046651420acc013005658843d087a3103247c40ac84eba46a13a68b08f0e85833c2c73b8f3a85133c2473b8f3282b3023401a8663002658843d288570f46209c3d0819b0952061cb1f80c308a60a2429685810ad21c1c321863f058a16f441c8115091a3c846a281588513004cb1087a1103207ce8b08f3a822b4c6c79940918e0211343da86350dd6196c9478bfe802704540098e1d1c363844ad08e188027124c009973101223cec7878eed1e8233b42c0852d02d212a48cf9499108e54340e8961f1e9210a4372865f0b1e3f4c160804f1e6502460099731006a02447758f0d1e7214cc22980bf094a3cc489d82330b4e519a048c0132e620244ad080350276124c2298ee102d216042548609113a5214a0a858f09ce4f52048c4a900265cc42298ee903e63c2a009c493006a0a2479d8f0f1e821604009853f02fe56f40488f32802712a4787852d0b0233bc6758ced19e2030c0a1813b0072114c0659671030e590477f80ff2756040401b832d099e1384442868d055a07646b79497261a004c7994289806a13a42758f3901760a2478644eb806a13a422984eb0a5a12a4ad092e32cfe05aa275c03509d23c2c78c842d052212a432c904c89d3030c09d80392ce2061c08084cf09d213ac786960d1df913ae29684a908a65684971964d1de513a6785960d1df504562298035011a198c2748e1d1c363864254819b0b0214b466688472b52384c27581b11c1a05a49f2961f1c421b942c78443156e1dc43098707022913ae2968581033612a433184530c124c6c971885510ca211c2b487070b4e532c710858f08861dc4372854b0c3e133c14096391c1d13a616982f50cc600d4249813b015e565404091bf049a095412880532a660dc4bca97f108a2108c20a8643062e466c15194772e6223e20f9c535017f182413d82ad263a4c343d0911a80271e8402791df246e1f3400984eb09d2))) (q (ReplayFast.packedGroup 6 0x3a1c24c981b2a610efe00982932c123a24ae98793077e0ec474544618026422c8448e6b094a52e4aa48793077e4232202c26300a6004c20290d921c251848474405811a004c029849304c6101484490d509320a4cae995950f261e7c41b84db21ae0e96bd383a4880b004c0298263080a1864131801300a60a4c32c849308c21bdcb7d8659052605f4ae991c30f36066c8ff80bb2e425baa37bd0df2166066cbb54461802602340298263006a068c8c084608c33004c02982630c3210161df84048c33004c845817d0c324232131c05304c601e21bed6151cd901e6009837d00f2184e1268e97271a426203cc013011a02c40188035078a16241df84c10f26205c24094e32aa60584bc1827300f254049cc43c5894a10c4241804f094a00c41e2817d23c21bdc75243c5a20e0f1474f4431a14e4284aa48e7286fb02340588db70b4e0df42c484c109024ee40be980a86fb0df473b8d771d2a3a4c1d8879286fb425473695db212d0d360be86f684c700d401c801300a602341a6837d21ea4264a80817d0f361e4c3cc88090f3e0ec43e490fb0b725e9c309923d0a7e10b4218818b04c65a343ac4431818610c488187152e7e18fc02091208c27162484c808d074a440c2c2865d2a1a299c0c88fae86fb0d34249808d06fa16242dc97a7074a10e62d3813b007210e4a80817d0f264d2489784cf0a56220408280b301865ebc80797d7206510e6b869094874b1c548f7924c86fb124c09d8039011a0df406181a3050e169c8ed84cf0202058414395530f321f243c9879f0f361fa41d283b10176425c3799658876320dc3cf84da874b425487990bb0cb2066c9e6842d24ae0104902437d874e1e6c3c991ff0f3e44bc41b837d0526459424b83a509b6365481643a5a0561654879434d9b6e0d34bc194e30f26120c8aa434d9b6e04ec1a683bf0f26538caa9839b2ce25f421a6cdb7009e1294018808d03460e941cd88328347124c09d8039018643240c394f102ae54cc503411f830e59c4b8740538026014c0d1811f069a1e4c3cf83bf1d0e4364009802500864354be9973f21b90ea6221912a869b0d3474694b921c10d36a4482c1ae9a3a220d1c053002600d40468071023e0b34126825303460a1caa9879b23fe12242d393951cf5068e240858909825e9c018808d050e4b1c3cd91ff0fa2182491384890b4e457ca6594131d3639840d18262852f1bac2c292fc84a71224749411f91a2014e0098053023e0a5c25283a104a607ac16087930f3e51b40cd834d22a9094e00982970026094c86f8e8b069a52e48aa879284a7004c01a828704a50d362438e8a84a7013c046819b279a470c3d096890f2a4324309411f811a01c4241824d050e047a126c4891d2d047eaa987930f2e1e7c41b87df076243ec8b08e9480a700d401c813b023e124c05797a32f2e18048df8bf304aa014ca9993a32f2a0a8c0c5834d062d047e01a813b0072004c0468493015e047c26097970c0246fc5f98255049a014ca9983712f2a10e465b8643062e0ea438e82731a6619cc37e84cf0a221bfc1299689011a46048e146ff892602bcbcb808d304a245c7da46b7a01a4acc8454613a99202240be905a880b1e4c202437da12a403c1be90968b270234156952a89d7061cb1f4499a1124354beb90dc88c351b43d08795080b5004af443b1ac42136c74943a780625674b7043a5af16441a1d0d0e721c2552474642c1a4525e440444297a1ae4354aed8e8684a7435cbf490d482af0e84211815684972ab46254229a9aa3db20b3c29f1e123bcc242840482b30b0470c41099c360e9470840bf8b4e2612009c10900263ca478381671e2a10b40ac80bf1dc90566009810919b233747948159006a02340f987ea82cf004c0848f071e5205640468f2502ce3b940c890211e5a197c0d7901d0d6e3c8a0b3ccd919ba00d40f994770dfe3c8a0acc10900263c1c7938f292b423c92084c013011a198c794815911a2385402182291e2a059c009803502123bdc0ac866311a2385466c8cdd03e63c8c1df8787157508a600981590cc6234470a80431e52023479282291dca06bc7918455094a23ea114c013006a042477b815919b2337479481f3030e51dc9158f2316c60e540c7946d03b220443d041098026056433188d11c2a010c794808d04523c5408481679dca06bc0b384a51e45042600980351e52056411481eb1e2a1824331858919b233740f987ff1e4a4474791818f077e21943e28b970c3e306c79685e9021108a600980350c12198c4688e150086162466c8cdd011a068c77281af1e461154252949d1e49068e01e80c3030e068c6798e8106e25e54114415980263c9c0ac824b1e523bdc78a82970cc63c9488e95a9108e1e7cb108e15092602bcaca97f308a20a8c6c0424b80260564793819b1e52023412981b11dca0e9c70a80430c12092a1d3cf290cc6124c05795952fe6114479686571579094e009803502b23bdc793819b09523ca4331808d1e4a2d8c2c0852d0c12076408f8e150086588499887a5054e215cb1d411f892602bc08f4159802600d47938f290c12056477297a31c2a010c125c4a91e4a523c9994159802600d479486091e4e023479290c91e2a56a4b4088471e461e7c8d996211c2904c632c890a817f064432c9312802704c4009808d02b2018c05882530496) (q (ReplayFast.packedGroup 6 0x23c01a80cb011a0644246866308f206bc0f98db31916369c275829b1b0d06466508c9f0cc606420abc01300f2023c0ab90e709520e820abc013011e055c0298079011a02c40da848d03ae0664129908d2fae43aa0ebd08b0bf61b4c87041b59cd612340cc8e892b963a320abc013011e02340da815723025a2413584a921ce004c0da81d700a6023c33181572d1202348c0826b095200d46d69023092a0094a5b8793225e0524059879f2a820a9c6d7879922b2123423c80cb053649f405d90eb0b1e110c7e986410c861b9437d86dd0b864e4c2a8415783ae004c04781b50cc6014c01a80cb011a094c6d68daf02ae02ec873829ba9721e648ac879723e21e4c3cf879b101247fc0be802500860a6c3799211092e127413595ad00964ae42a881c303820f54034869f06e9094e00981d700a606d4246878082af12340ab41d7836a023c00980790bf61e843ca90df09520b041d041b5802601e40478053006a032c745848d03363a240be85812fd220d4b0187c5108e07440e7961f06f21a640da408f80f2014c0098035011a12340d1808f03ae094c018832f214e588c3cb91f124690cbe12984a9086209e415688a084a739cc74f8ea513d2588a0ebc01303ae0234a2f41d7806a014c04680130346023c03c8e9f091a540413387928347123423c83132a3e0b4c33182f5032307cc0d7408f80265854029848d00f2023404780b10332014c2468013032254043c996030cc239c20ccc65f2b2906460098e6f29823a72047c01300f2014c01a81992c2a0b4c17a8663091a2f6c23c814b29c61e4c3cc879f225e45640eb9627076249f472a8ea92f5e06442d3858f000e023c9a482a7099e068c32141d79d3a165472941a38e2e3c849ef854c8333004cb0a801305a60bd4029848d0cc64b240188079006a02340d1950102fa1e6c3c991ff0fa21e7c1d88cad1952169c9a484d709a2094c732829902ae02ec379861f2e96125c30286070bee012c336912703da00240eb832f03324f0a0abc0c308f2061cbcf81571a8a2902129d0c901760a1c9ca41a380260b4c17a8053091a11e433192c900f200d474e819b0b4e068c751825308a2398c14c94c927a61e4c004879f224e525c11985f7054e549455e86430d9e109c5204253891a0b4c17a85a71d3a12a4061866300620a1c304889f23b60a9c267864324861c5c79041a39d3a02348a986571cfa4324bb08e6281a31b2c2c5407981a201e402997cb09ce1244a29805329be004a068c07900a65f2c2738035227608cc248941928a6004c05781a300a600d4009849100f235bc5ed97cb09ce034401a80531ade1244be584f1283202bc27394530026094c41a8dad211a5f5c1d990ea84a72c0c84540d1a27608cca0c80570922514c93c80d1015e068e1298835211a068c05d4253a11642cc0d1c6591cfd034609d967103c901e601a805322765064be584910276514c00980af04a601e40c5901b011a06c4068865f0b1e266c20a91a881a302340d8844d0f6a266c25f8505140101e6009803100a600d4129807906fa52dc3cc87c92f9613c42738d6f0922514c41a817d034637c406883b38cbe163c1d3c43b25a9034681c80d122250df6a2991070b2a40da129c053006a50640098079015e44ec119813b0346047cb11879b0fd2553c29f411f818600e408f41a3a83202bc1d9407980265c3401a8053283212dc03c85b3006a004c02997cb09e212446b782530b1e068c8f185a72692133cab886cb0d9e16c4790841525aa062c14382a11451068e2d9808d00ae44ec09d803928a6030c0d19279050e05ac1be81850b4e4d242679571020a07e4a18437daaa61e6c3e881d50b4e05ec9a48c05099e5024823425380f216cc01a801300a6023424889830b7a44ec119813b28a6065c12981a3074e478c3cd87990cae169c3bf91590bfa4d2436384cf0a5615f480886eb248a595c8094253832e1c0422695110f6a195c606407980a600d4057941880a7014c32f866300f204dc324801304a612641be83bf2c12572a1dfd6091d110df673581972116121ca5c817d0b0a0094375879b10da4fdc9a391ff0bb23472129c01300a601e409b86630cbe126412997b886574a2431a4253806a004c0298079026e198c32f82530c92124c24c97d7027600e40cb86b702fa161406196a502d6061cb38834519e61144bfa87f52a7e0a7c2fc8a2484a7004c03c8053026e198caf4407980a6197c3318079002600d4195861306fa586473b82532fae3a6a195c6630cbe0cac881909921ea588c21a817d0b0a1e6c3cc88090f9207440c78191205e1ac4bcf8395247a1f0429f432b8cbe124c33184b30871098e93e849d299501e60298663002601e413185890656120c1df91570f26588a1dfce73069a4282195c4830d1e57ca131c0130cc636dc1e2407980a6004c03c80350cbe1624249866300264e2c01881971b6e428424193c502fa161452a9015030e4cd203cc6632716013c25280311b6e42848f090a680a7004c029826300f236cc6cf8c9f094a58244b38d3504d501e6131805305ea0b4c03c42638026014c192832b006a00e409d819f2dda03fc267816104c636cc6cf82931a6a470a131c19f2692538c3c9879f0b4e164a029c01304c6014c2028461077e3a3486c90e1090e0914a8443bf88c2023400980b1077e) (ReplayFast.packedGroup 6 0x2a6411995530f361fa4009804b0b2a20d4804901703fe1964b2c8449154a39fc12184dc82030ac400981e7244a0cc409d80390562004c02581012aa6476c893879b0f261e5c26780090bc61f443ef93d303da0cb408280c32076514c9ba9030820308cc198813b00720ac4aa991db0f361e5c26787d10fbe41fc2409307020205840ec8c0486630ac4009804b06625e14009804b2f8a3ffa198d7691f990ac61588c352bda0ac600982b121d2424487694531026436a158c3310562423a198c2b1002643b485787a10f2a49c487042b1895222641584303a276505ca7642b180260c0c15890910c064334845430380963f0a158c01321164034848852d00be5fa42c0802f099e4ae4821963902d50a363b992830ed503661588303051a036419890a7211e00d48504347830e5e7c7408d45036e0dac5944331851a0364255808d28be0e82181c0d909ae0a3215ac52d1a850a3614682b11d490a36158828d0062036402f8e9e856330d406c428d81b230d47464267811a10c4c128483289639ca01ac4ab0c1a00d496d40d98026099c87180d90026099c021910927a60a1c886426781b2010c13384a923cd099e0be8013222203640098a0921d103660098ea71d423a3c01884a9296e47843c9804f06623a6202fc4db296d012e06c8347091a004c02592030f26017c1338c351d42580c753426784ce3a7a02fc347091a004c02580cb09e616248ba805f08f61a1c33984e52b15036600983470196563406c41db884e0606246932109e611e433f847b2e92563c9108a3a81b311b40098043281e4dfc24490e88097004c025407f8b5a47e2025c0d90302076c06c834728a6012ca7692030f261e7c146907100fe17e43408597015e0dec837872120e6169c3848986851b480c3cb87df0f361f4406c8175005a0ac42d69365051a4432158c0d916fa492a0edc0d9068e514c025910920da2df488340d9868e514c02597cb09ce123c41a80d903b659d483b40d9805a52dc3cd91ff068e123cbe584e7106a514c02582b101b20c0a158d0cf0b4e59d483a4181868e514c025848f2f96139c181869703b503661a39453005a439c14c967d06f64a32025c013068e514c90187930f3e1e6c3f491ff01b2036c1a391b32f96139c24780cb03b606042548835292e012c6f5910d21464734bde82b1056a457c2d3965904861b5c302950f2d3d076e1a397cb09ce123c874883521c50606b8d85a7222103661a394530c4605d41a391b3005a023406c859309360f7c898808a81b30d1c8d992030f261e7c15d8c352f0a525c853407f868e12345fc81750bee480c3c987970f3e1ec43ef858b00ae53b488c8c350302076c01d807f024e0364bb390a081b3136497d921b01b1076e1a3848d0bee162c61a818103b517e683690af208d17a65478af703862b9a0edd2030f260d1c0ed90a12c06429a0c0c34700ae12343ec89710301162e2fb846d0c1a480c3cb87df0f261e7c2fc858b26f617a497d45f9a4061e5c3ef87930f3e1e6c43d84ab0b164dec97d85d7284d162e2c58e9c8bef11b461a85f688f750bc23d45f7868e123474697cb09ce537a236ca03186a11b487345f18b0a0f0a26dd1510f2511cea5a8070821f124cbcc82511f824f84614829d021d1116301888686f7124c0579796868f136c222834706f6004c016804f094a05d487194b723c24f0c3cd87930f3243a40c791ff10b6208c8ac858922ae15d42bb848109ce1c1c23985f1090e3a3a2f8c0af0b725e5c09b875721e10dee0168347009e11142f885f706f6437a2f8c347009e12942c492030f26531441185f88b2730d48734347888a435422284db005a52dc3c9879f0f361f6c00990db09560aec9cf92db012641641a38e8689b71114046801309b617c4222804f095605d401680cb0b2652dc9e18793031e1e7c411914f12aa16242ba85f989ce16fc23945938b26422a2fbd443296d17c6009844521b600b42f894b70f261e7c89a8013088a02341ef45f1802605d4851889b21ed164e15c93728aa341ac8818b7d220911160468445304a480c3c9879f088a154400985932882428a2c9d505088b15442c99095088a42622c9c0130b26136486785f10bee169c3d745f7a202531c83445f1811a01c4240859309b2433c2ce85f724061e5c8f88175005a17e4021812d0be117e6bfc8e968bef02bcb16825127c202041968bac8b27004c87a8c3521ed162e15d94968aa30ab4bc292030f261e7c3cd91ff226a004ca3d910089df57343c944eb89560aec8a6939e89b75a1484444d78086453c3d387e9048a194c62f44998c06192c6ae4191850e0642230c0131d5510e693f8483264d10c6ba895f284171674382820a880b203c169829e87c700bc1e243d5830a2c7a1e2c2990b52482c04543bfad2a483c91843b1851e49ba1bec3e32d260622197c2af0c9e47fc3f487db22820bac8a3859d09dd0c4e299856c85830914160800521090b061578653048a0bac84287e5001247ca14dc2af255e000c0a6428184f20094253852d273a4e24008936684a712a40cd88312c4107ce47283fb1321075e1408de6836b1e5c8f8879b23fe06be30488a68323182498b41578c1252f2047c12d086a498203cc4552d51014e14392e3278100d63d4854a8027014c046807902ae004c05883128027014c0ab801300f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd48b081da86070234ae282cd811a012c08482d32e6e00d40098f2b22c2122440b879f286e588476d8f43059a12941818f34859b012c0098035011a3cac8b088170f3e58847a1858909124b7c0c791b722ae3cd2158c3a110364582125c7f90ffa22b443983de83b700d402583831dc902360258e15191e004c70f810905a65cdc01a85a7011a16240ed85331c1a092c16688651046429470b848d09e64c8443f84cc8497076c025808d0b1200d470a85a70026387cb97860302120b4cb9b866504960e84acc88651c16208c8528e1715ea1c4c158424b8a66383470a85a70de614f42a0853b1c26311c5338c55030e45ea0edc04b011a162401a8e150026387cb9784530c0612ac21887fd1c2e1e84439848d22ea4f642bc408d806a012c70a84530026387c30184ab02120b4cb9b808d1c3614b4bfd854b19fa10c470587a90f86219470b83a1091a1bcc70983471b2a3832084c0350026012c0ed81091c3e384470a972f1c3612acaf241098086076c01a804b0212092c0ed803500962132144c289053e00f48c9428987fe100c07b80e50041076e144848d00261624279932108f619fc34091b70ae60ac40ed4289806a012c236849105123c8a248c03508da012c0098491111e4754bf744918096124479580dd1e0d12462528f7f107111b6009804b1c3e385c7088e152e5e12ac30193b705724c12166ce1f1b76388201ac04b1c3a3ca4025846d1e6612340098ced091250dc76c8035059a3d0201ac04b002600d47a3446d890a012c00991c71e8d118e299942d27c9118632a967288631154255946b2149055e3798285172e055c43280112e210f7e31685d50ea90e862d3975887070e8400584ab07060e8629986030956527458c80070f865eba1c1c00f26650d36096941b18590cc6242846284d7030c0c38cf32685099e23c974884c74fbc41741819abe3bb208ac483214a04064b98824812f0aec25592c3012d036e34082b103010366246932080bf02248948d8e8097036c080804b0086009402f930b1a961e8c8f880d9022a438206cc0db04d6012a02fc04b0202036c1318633211d012e08080db00be012c06c8e451c762254ba140d981b6017c06c8267000200c48a78e8d07061e9a133c0d90202036c02f97852e79036602f80d90202036c2558e6b0b6639cc73780310c06099cb128e6d02d6123463692f48203017c046810104c63a7ca2f90e0855b1c1ca5691c882930bd46d3410181b60ab461a805f011a3a340388101031e05f4240803100be036406d84ab0906093492091748203023402f8e8d00e2120406c80db095604040a58e57090609348ba80410291040602f804b1c8a040406c42ad81b609aea5794b884c730d406dc01301b50986a5c81eda356543206dc26104c609ac84d90db01b607b2135c08d00be098c05880d90b1207b4025848d09e64c8423c8c1f061250742b9818f084e5d249108529027a3ef4a23826a84c7017c06c82d304c60a5c1568303891a0b36279847b0d020ac6246917500c211e42798589283a15cc21387232e924f7c90942ad811a09840f6945f21b50a5e17a8db884c7023402581ed28be3f8a130c05f01b216240f68025278a1294021804b011a09846ac8fe3204e438c0be94a9278509860f682632c12017c06c858903da424424282612145098e876910d069a07b602f81ed08c10986975950083db017c0258e471d1e03642c48cbb1972169c6db8e99091a13cc8ba80611d4254040be879b0f324d248ff9159099e098c2928eaf27be1c6457a40db9cee440203fc4e729cd017e06d80af0926004c025805f03da01fca2994192f9635fc7fd407f83da017c009804b00fe3f8c7de94471fda00c4a71804f23c21e4cac28ffa82035e7c080407f81b602bc30082332f46017c009826121b601fc834426181b65e8c0f6805f06f6004c046982521da4184878817d053216a414b41ed80be036c0578013009602348718ff52832609487b405f8096036c057805f03da124c1308fe72f4646fc832804109d50986057941923663fcc5be8fb683db017c00980db009602340f698251fb907b62df8467015e124cbd1860104c22594241905b16fa438202fc0db015e004c046805f28a623442c481ed2f4618041308305055a609406d837b015e004c29b89230b0a1542156c13716c6249ca7a41ed81b6017ca29804b03da0b3489b8fe083db012c89b8fea80bf012c02f82ad1fbe54043c9882301b6012c8528fe9236607b4b8442ad81b6017c1bd97a3055a43ac82e927721cd0ab624980db015e46fc02084ab09de540202fc0db06f6012c02f8001006200bc1568fe52f46418a156c4ab03364f3442e82b483db2df47dc414980625c8a080c5890ffd036e08082870292036c15880312142017ca8090a70f26514c3cf94412131052606d978505610406158974501b7036c13c801301b60a1c85640db8562036c0f695530f2e1f7c0098149020107b6aa987930f3e004c3db9497055a426a0a4c0db05621624aa9879300260524aad91008293554c3cb87df0f3647fc00995f3280a426a080d0fd2be6444206dc2b12aa61e4c89781010026036c19880390096023489d80570922514ca7683032f960894273951317f2172cbdd81b12f6e16442d391db004202cc0f690a91bee40ecb2c816519fe05220f6c5a723b6) (ReplayFast.packedGroup 6 0x162e0098ec08af3004c7bc456b80263eaa2a8c0131f3d15060098f7c8a7b004c7c7453780263e32277c0131c5513ae0098f6e89b7004c7c944d780263dd2266c0131c6113260098f888957004c7cd44a980263e8a252c0131f4912460098f7088f7004c7c2446d80263e62233c0131f4d11160098e228873004c75a443180263daa1efc0131ecd0e0e0098fa88693004c71b434780263e1a195c01319210c0e0098d0c85df004c68142cd802632f2162c0131a350aee0098d1885731604b3c42ada25249c2137c17d26d1076e48d8769125506a632c87d281ff006c00a80fe833716f48c74159858e485a0a2c1a7294d035e01380d6821f0a4cb23405f8026180c91f87f908a63e1202ac29300bd00d61439646800b00d4002805500263dcc6ba819f092602a4b99803b1f8e3c2c823817507c6428202ac013000a01d47ce8013000a01d41bd8fa1092602bc31186030c9a0514bd187d923663afc7aa805502ea173c968810e828b004c03a93bf1d7e004c7c38013005e0a642d7861b10d221bc3ef879d08ca022ca4d84cf02c205947aa877b1ec1001674f8005009f3a4c7448db71c31001674f80131c5e00d473780ad0c1a534415381591d3a129c027887310f61e543eb8e19050e09b4137800500220e5496087fb02c20514729815d01865e4a0acc013226638ba027c0131c5e00d473780ad0c1a534415384a71d12192c31885bd2f5a12049648e18806b013c0ac80350352066c01d862300a202ac5dd93f08353004c1578ebf16b621cca7d8f9129da16f4a1d96fe8337004c7b4805105a6188c055893d2f660b3c11694ed08a25be485f85bf209625fa0acc04f006a0564b79906e82b3037449e82a71bca43846f1803b1b3a120424790f527f6554c79d40dd80263e72027ce191d3e00d4027879b23fe45042d38e88809f35dc744404b8d7e039a01ac2792105004e0ac804f0352004c01a804b1e723cf406e94530335037601a804f00963ce40d480131e7a056470c80dd0b7a03640cdd41f1e5d0566009803500963cf401a804b1e1600d402581591c3206a415d819b03b63cba0cdc1a9009600d432582bb02b238640278f390c0612ac06c85bd28424b5a0acc0350096013c79c80af0b72514c3248f2f06923c92027c04f006a012c792404f8336013cafe87a1103245840d4404f82b2013c25481a9002600d40258f0b1e7a3864792837b015e3cfca0c864b0e12094c797415985a605620edc4871811013e0278159806a012c0ed8f2f0352004c79e8f0b057212a485787a710f63c9485c85bd29da05620edc1a9002600d40258f3d283e3c2a027c04f03b600d40258e19004e00d402582ef1e49013e0d48013006a012c79e860309520dec79f819b0b061934384804f1e5e53b4be585bd09ce5faa04bc8770ad5013e02580350352004c79e837b1e7e1c24326819b009e025a129c60304a509de2df862c84a716fc9db862c83b700d40258ed483af123423c41a9809600d479d4125890616fc13b411588a61efa06bc12d01ad0426301864b1a2d04061698701089a1ed4953832a8127120c080927e811b1c242bf8b251226010e25f8b10806b02340258013006a024c08485a7022a0dec05781a90c96180c25582d32e6e114c24981d719c23cdc375844508c656647988ee71da61624092804283af012c0098035011a024c08485a7022a0dec05781a908a6514ca0c81d71dae111476e41d7811a012c0098035012604242d3811506f602bc0d4864b0c0612ac22992fb2b32135434a881683533cd47a594532832161426a8eda822b0424049808d006a004c02581151e6a3c44a2993111e850456046860309560424229803500960454a2997cb09ce06a44ca8f0c8353023432584ab2c02042208ac08d0c9612ac08485a70126012c4858f088213024c04680350026012c7918f2b28a65f2c2558f2709ce16040cd959f1bae3c1c42a837b2366219c79697f31b75024e046804b0126042408a941f1e0d04560848467011a00d4249801300960dec0578f2d022a1674bf997a32c5a043c02a85ce822b0424025808d0126180c22a84a50b7e192c02784451b763c9c43285891046214c99b41098126129408a808c8127023401a84930026012c79585a70906024c7a1858902120dec7a581318b0a1bac26441098096004c795808d0b4e12940988f108127012c0098f2b011a024c9888f10812700d402580131e56120c7428edb0a5a02342d384a508aa0decbd18f4b1e021bac0eb408d80963ca40258035011a3d04a298f33009e004c7a390a508724d044158ed91dfe1ea4bd1921f1e1d023602580131e8e12ac01a819b011a3c3c1bd8f490ca20ad4b598858811b012c01a858100263d1c857959f0f46139c41397cb1e66013c93f8f2880872d1c0d494a6806b076c01a82cd0c0612ac04680430096024c793852d02121ff43d092d88213012c0ed80931e4e0b3401a864b0212094c796858f0cca160445d42538096076c793852d059a023438482528127076c01a82cd0c0612ac04680430212012c22991610b4e122434982b1102e51e437586f30f3e57ec1198f450176024c77e86650589076e01a82cd0c060234025810905a65cdc00985890606205c0ed80db0c96458479185bf090e0ab468b40db8b12123427991b708f615cc0d480da83b70c0c40b82cd011a)) (q (ReplayFast.packedGroup 6 0x163c02b857d0e42164401b85f90b2e114c2c4858b0a5a169c32b84d50f3e00f40988663097e17dc08f85fb23f651c4347411f8262198c2fb811f04ee165a098c0370b22015c2c4857d0b2e1c842d384d50f3e17e432b811f0dd604c40d884890bf646cc89d85f7046609ecb3b41b19876469c61541318b2217e432b85970b4e015c2c4811f0e421bac347848318761024615411f8b2e114c02b87210b221624249848d0b1617ec347852d01a34584250962a80af165c09885fb092616442d381310bf61c8401b80d109061a3c8d9805728a617dc2c586590a5a1604abd95e10f3e1a4c09d9191023e1a5c0d8827b03262ad45ec8a96826304c4347848900561c842c885a722c2034440f8817104247fc3c892730bee198c30494cb2c0e17e42c5871508725b6c14283a90d2510e62c887210dca1bcc3b884430d2504c624485910b4e1234068c5910e4203443958130859b09ec5d7427784ee164201bc59709ea00dc3008663059a1a3c21c85fb09260dec2fc80f308a2164432b8483185510e6166868f090a012421c80f3294100de27a8439006e0b3434787210a7617ec1bd85f90a9e1e7c241817909b21c6c2c8454f89ea14ec2fd80af09260b343478439237e01049a0453b859a1a3c43e843889eb17dc21c82cd1bfa1a3a166c439059a17ec2cb8b7b0b210e960c38102801f003cb6c42cd8b2e0b343cf83a5087217dc01981a90b2113ce296858129250e9621c82cd0b5a1e7c2c880af091e514cbcb858b0e42160426a42cd80ae123c4c191950d2e514c2c581b103261c84a0c80af0bee123c4c1913b044a514c2c58597087216049d682590b5a0e3c16685f9086a2aa425f8aaa859b163c55a90b7234109de32c82451b0a552c4318041100e1a3a068c5f90cbe130402985910e4203442c585811d0a30843cf8277015e17ec2d39161183a207422891592b521a4c864869703625c5a13bc6590bed034632f84c100a61c548a5863f04ee17ec05785f70b22169c32c8c2b2342467435780d084ef4cec38a85770242197c26082cd0bc6018c02680b084cf1bac2c2865b29fa299c1f98c6680ff12dc1d24053868e165c0be80530b2e0d1c25884b500fe16142c0853d099209dc27780b129721e4c41184f50e2a099c29b86cf2b7614a4279847a89eb1e8438b857315ea13d423d804d2b7614da24ac6cf2ba909de1a3807f0b0213242c2853d0b2e1da425b84b5015e514c275847b052602243cd87930fd2196413b86e50a7648fcb95853684ef02bc27587690cb2165c14991c080ff014c2cb83470ed212dc25884b500fe1b9437586f10de614f42a08495015e13ac14980890f361e4c3cc87e910f620dc8ac829300c619644f58a6716d6090c1f783f50ee22fec5e78707037e153c26494530e2a11ec29b84a30c0609da2a7c52d2c96279c2b344958e2e165c27780b12972110c3c987990ee21dd4411883722b21c1c3678267099214b4b2584cf0a4a139c2b184a1094e11ec7e9853684cf1c5c38c871504ce14dcadd847a80ff014c2cb83470ed212c425a807f09de0094a5c93470f261e6424a852d104645642648553099e149427384f329ce11ea03fc0af09d60a4c044879b0f3247fc8ac854f093a196430e40538b2e0d1c03f84c90a5a05f42c08053268e009401684ef02761652029c34700fe132429687690b2e12d425b8581257215040be81270dca1bac29e80530eea10a422181d309d61f1c149936080a71da41a3807f099214b42cb84b10b024ae42a0850d07221f1427797cb08f6115425080528f8b16040be81270e2e018ca5c87990f92073c0c790d12f3e16540a0836706d62ca4a3e847a80ff049c2cb83470ed212d40be87cd0a7a1bac3e2858509de0094a5c93470f261e6424a88230f92073c0c791b70aea01fc23d47cd8b2e0d1c3b487cd0fd648cc3ee85368fd710a40be8127031e07343e3879529111f763e684290b2e1da425a91b70aee11ec38387dd015e13ac327923a8fbb042427747cd8b2e0d1c3b484b7096212d43e684eb015e13bca5c87930fd64ed43b991430e0e14dc3ee86b12bc614cc8db923f08f51f763b4853709de1c5c06d87dc8fd71c5c28683910aea15cc99d84270e0e14dc13387dd821211ea3e6c597068e05f40938769096e12c425a82d30526547c044847b0f361e4c8ff87cd0a1a15d499d818f0a6e2f4c8d647cda2861f323e9c29326fa11ea3e6c7751aae14da3e2c0af2fae13aa3e0d5a32c951efe01792c08f6f5584a7147af8c122e5c29987dc8f530214458939a8027004c9b841f1802607c2079c01301e50af600982bc8f4f004c68a47a5802634423d1c0131a251e860098d088f3f004c758478d8026343a3c0c0131c651dee0098e348ed7004c7ca476980263e2a3acc0131eed1d5e0098f728eab004c713472180263afa38ec0131a0d1c5e0098d048e0b004c7ae46ff80263d6237dc0131ea91bde0098f568daf004c7a646d380263d3a35bc0131f2d1ac60098f5e8d2f004c759469580263892349c0131d711a3e0098ebc8cc3004c7a946338026342a316c0131c59186e0098f908c33004c7174613802638a2303c013192518160098f648c03004c76245fb802638222fcc0131d8d17de0098eb68bc7004c65f45d580263d8a2dcc0131f41165e0098eba8b2b004c7a8459380263d6a2c8c0131d85) (q (ReplayFast.packedGroup 6 0x199489985cf1d0e16fcbb1424b89de055c8998e87094611542778623015a055c12584611c9e3a44746860308c60012230d69328725f62125c58902ad067638486490c06129c296857f0dd622f4637824b234e316a0abce8b000a14b474686031c2a129c27780ad02fa1604230819d1d0e0174a6882a7050e192c1f1887902ae397c3848e79053a3a443328b6a833b11840028e8b0b0238540be852d1d1a129c27780ad0c4621140ce923f10aa39e4423973b2c3e3a44372866508861dc438393592da215a4727818f253911860028e151d1614b4746853b1d0e48fc423973b08c114ee74584a709de02b42be94d1115e0a9c0c7860d095a385474680052ace0a1c29684e725da521442a80112ea511a60d6965288c3163c74843cd834e48ca1dfc723035a14ea1b0ca7f181a57645c24303aba6456cb0f42f5827a5afa162c01f03be0a5e9218370836f128c2f14149836e067c2c483090d120d8416285b305ea5d6cb9b814929720efc38b8793183e208c2e68d9f2b764b3414b42c5836e0b142348036858b0d841aa81b705a6097c18182c50cee1a240cf85b10b1244cc2e683090cb2359466a850909024cec2b987070b6e0f3423045b799ea336466f84a304a50f36149817d2cb6327cb048d9e860706dc0cf87a31b6633b46588de322662bec17a8489048a374469f92b725525392162c6770d120c240cf85b1036e16241b0835510e20c0c16982c504be16dc3d143038cee1a1437e83090b660bd40a483bf1b7e161463542c58cee1a1437e8689033e16c40db836106aa0b4c12f82c5079a0c0c671913308c10b1643886770d120c240cf85b106c20b142dbd1330ef90f361b0835505a6097c43883090cb61bac5918c770bde320a1dfc2d3015a0bd438b42d18e2a4be20dbc19f0b120c24a2983bf006e1c5c18187a302fa4f1c319419f8d1219dc0cf85b105a2124c0db85b7079906de168819f06121c5c0db858f077d0f36169830906c20d543d180ab2cc20f322dbc6590b4e0c244c084b5015631543c6858106050b46168819f0b6e327cb868cb08b6f067c1b0835505a6097c33b86890b620b440cf8309048a16dc6d681b71b4e36cc2c785810cb22c2a2dbc36106be0d541b184892c324ea46f18d5b28665e749c3446986561c5cb0d87a288c3378c6e39609194d0b4601b819f05a60c24344867706c20d5416880ab2cc2124c2db83cd84b223f2168c19f191a3364a418cec84ef14b422a84a1004a5aa20dbcda71b6636fcbeb8cd8833f067c34483610b660bd438b80ad058e53442e685b3033e0bd438b83092599067e1848277036e0a5c2d982f5033e1c5c6d68c9f015a307c6d98d9f11e605220dbc30904ee06dc1df867f1a9a0b446ec8cb919ea4a843c487952c4636e2168c36105a60d7c16782d0877f02acbe442d18cfe06dc169827706be1a14394830906c20d5449e825f05a20f341df82dd175618945d243cd96162c243128b1085a306dc33f8d4d127a0b446738cab1afa3732168c1b7127a1a2c1b1867f1a9a13e41af86850e52129c1b0835505a6097c1848653079a091464685e319450aee2d88cd4836f0b4c13b835f0d0a1ca4184836106c61e3415d82d1036e19fc23086530b022c4c5508abf0c562b0a230c2d306be0d8416882bb061219fc32983bf98ba31a43158ba684ef0d7c34287290b1e0efc3c682bb058a1c2413b8716877f163c2be835f0d0a1ca423484611b7e37b429683bf2afe33e21dfc58f06be1a14394846908c236fc17a8e05094e37b429691830afa0c9c19286e51c020efc3018635080205842e88cf88bf705f42e8d4e30f3a152a230c461052e16cc17a819f02921c240568c9f19b252e445b8a2a88c3163c2be830906c20d7c1aa8363064a0b4c21a844f08c236e46f4852d0ba217ec26c8d2f2dda32e40158cf52ad249849f18d47024e0e946cc45fb86121a1433b86fd17e1174618486850a2254e43ea44698b1e0d7c342872906121a241b08dad1bea37e417a91830caa10d42fd8bef09f61444287956717ea24042e88dcd08d2301a2fdc58f1b5a460c6fc82f51bea195421a85fb099e5bb4655848924c917ee6d68de1061219dc34584e51a4e13645f745f9825a498213bc30905ea460c21a82768bef123427587d309dd178e2df94488997132c5a9873f1719165e33183188b230e5c3d7458b9c2614fc78f8f1723aa3c522b1d43f013e31e4a12814f044e00822a7d5dd0756107c053453b884a029227acb2516421cb459144d5800a3a8221cc24512b22b2c1728aea881327645f081c1154d015e2428056875309cc84042778caa303a105c489058104e600e820b159d00ce019823b025a51cc06b411f9aa24582030c049005610b43c5806c80af0124a3c4037806e018434784830b2d00de08f85fb0926015c30080610d1e128c3908591006e04e42fb87d90082024c2cb413980c21a3c02b86010272164208fc59700c21a3c02b860123aa1642030c59700c2047c2c54061891a015c30085910c96180c01b80d928a645d42de85fb00c2218c8e8935304665a8a08fc45300ae18043908591023e17ec098d1612db2205a08fc11f0e423a143cf858100ae180425384530b22180cbe5951309ce5ae434b411f823e17ec2448596823f12042c880570c021c8401b91b31306514c2fb85bd0b1614b48c7405780ae) (ReplayFast.packedGroup 6 0x1b94240862d0c3205f42c786f32c8e184c3bd84431fa508be00184cd006e10bc30c817d1939013600184cd006e0d2430c86eb0afe0044217822e8007013401b828700061dec92a8010809b013405683a100224b2424097868743013400186490cca0a1c008842f09aa05f419b96471d5d0136056836d08d251d46478c8d06e2013471086650b1a0e842e8c591253e5a4c1f38494874302b46478c8d009a3884332858d09820044240947506da000c26a816f1c3e11a41b880550a660e8415394951c1e09247eb90191c26062cb7743a1815a4cb4a6880411b2e385a026c00309aa1bac39580031c3e02b400883a110d645649f2858908c23832001c663009a178c05682c7256a11a405292d3031e069c02a80030ba238622f1c04d006e1864008842f0dd61614117c17d0c120a1c960879b0f3247fc8ac822e809b178c1a4858d0e2a0cac30385772676048402645e3815a0b1c052924d1c4217463318643002215bca2792c8800718240b4858527ca24dc427884710a247fc897879d2b56000c9608c8d1c264afc7eb8e0f0b52532a2abc4bd097e309a147c6ef051e155a2c8c1a72fb2488cbf04417969e2cdc20b91e52dbd161e2c48b0a82df00dc0bc816f1c15155e2c2853b82fa45720b7c16102d25234706414d8062022c0a6879b0f260a9c3ed912f02de0292284c4d9002108be2a9822f0c3d10ee13c82af087513be84486531e46225cb0e448f847e0914822447580825b02222c5a722c24bec222443da906165221dcb5b258910be018802500210faeb73837087a742ec8638875209d0f3612294ba866f1824b8f432f8d421bf214ac5430aae0cdc42f8586851b16a42d690ee849b538c95492aa84973d141258ea922265854875424ba22612946fd90eb00ea065c1258ffd1bf2093487f848f1b3a3d1401d829320f216bc8e5910a849b1294875893d054e01d40cb84832d39092e2528dfb1bf2444c1258ea900ea24f4b998197054e1204b4e90ea84973d14889824b21fe4b2c875424ba21612948298ea91e8a52e43cb87df222612948298ea922c243aa105c279041507be1a1832e82af055c3c084832d5609320abc0551ce6055c32f8e1d0f023aac0b294e30f3621ecb7e94fb1d2d055e3c08e7300aa3874756815702ca10d49dc88db269625442ce83eb07de07a422783870419055e12d84512a7a399c2d68af880ab38340ab80110d2a015472580ad1cae4b2434a96ab1aa5055e24080111cae4b2470640559ca6395cbeb8e5b0022052ca71879b23fe055c02a865f1cb25c9472b41578cb2395a02ac14b29c61e6c8ff8e570b1e1a5464a829311125c9c2d384811aa63964b75923909e24e841d38e4c80233a3470a828703de393c70a81651d1a015474585350496055c0088e8f09de0a3405682c7032a0c3c0528e8700b231d422a84a1062e5aa414e95fe851b385474480551d1607bc727819325c238f42c081650a6a00447479581235a47648e784cf024e02cc4cf843c83df3a3470a828d050e1824125815700aa3a2c0088e8f09de328464f80ad058e0db40ca80a50a723a1c21f8fd70632397c119802f03b216a474481ef2c0e1f2a146ce8d1c2a0a1c304824b02ae015474580111d1e327c7358e8902fa574cbeb83030f263a4437296071d0e163c246843b1fa5092e73c8e151d1a3a2402a96131d15055e74480111d1e198c735865f1d22174409b40559d1213bc02a80ad1cd63a3470a80111d1e5f5c74887150b1a15dc27780111d1e3a3402a80ad1cd63854beb8e91013a493202ac0111d1e13bc74480551d22197c0ac83cd0e2a163472785771c2a126c2608475267618fc0c791cf09023a1c27385bd0f7a001c412847080ab3a3464f8ca109de004474780551cf23a24a3a92b50dd6055c33182c708d202941b881a7087e1824727831727ca09ccc0c405580223a3c02a865f1d22198c0abce6b1d1a3854beb8e8880ab0eb474680111d1e13bc14280551c9e2f0c1cb8157015a0a8470a817b02e7062c511415780aa393c1cb8e8d050a004474784ef1d121bcc14a81730b22201442383d3279e15f43a984c11d221c5499d85090519015674682850c120eb40088e8f09de069c1e68e9100aa029494f9693058e05841ca842f1cd501567488e8d09de02b473582a11566113432d8b4e8023001470a81571cd63a3414995d30f3647fc8a087db10f61e4cbeb8e9102fa0154372864f0c06092c15791472476570c00884292db23a2c2f187710e0e1764317424b82ae39ac1578e8d1c2a00140ab8e6b0526574c3c986030c921e6c3ed853b2db23a2c43d817d2956570c2ec862f0e0e092a29dc1572fc639aa125c24b000a13bc70a8e8d02ae39ac14995d30f2612fc25e97d91c9e14cc91f95871d0d092e00281571cd63a34125853b1d1638542f785b7852616042db45ef82ae39ac14980051d1614b4253860309de15f4ae98793106e581c9768e868a77385474681570c4613bc2f1853b1c9e001429981571cd63a3431184ef2a061e4c91f96fd1d0d178e00281571cd61634ae5424b895a092a2e8d7d71c29092e0028e8d02ae39ac1258e8b0b02385414985b7aba622ccadf424b82ae3a3431184ef0a76393c1258e148a775a4c0d397d90842029453282ce8497001429981571cd6540c3c9923f1091055e31184ef015a0db40ab8e8d0496)))) (q (q (ReplayFast.packedGroup 6 0x581c987404d9c3a004422986090006384413d80011c36004ca3d85a710ca21acb6c960722b2387c70b848d2eda4e8414b8e21198e15fc02694dd29a2029c0c7902102fe0244b3b8e0d2c7208a2026c0011c3638740018e1104f600442d38e21198e1bac32c804d002606c422e81a91c1e4a54b1c96e4852f12349d0923909e2000470d8c8d1c3a197c2c783a72b52384a148c4530002000c3cd879323fe5b6473896950175061600184d51d06387c73a82910de60614217808b0f3647fc2d386590c41004e0098010821f129c6a695b50b7a0a9c85c40138026135415a84cf0002043c7558ea71c3e0a4cac0410f821e3874049801309aa00040878ea51c3a133cac0410f856a0afc0878297002613540008e1b2dc6382a14bc2bf099e004c26a82970002386c2298cc2852f0afc15a864f099e461400984d5000200c414982972b5e022c73280bb0f3600f40f742bf8026135400082bf02fa386a15fc4a70026135429682b50c9e5ba215ac013099e00040018e711c2239cc73a84d5002205f414bc52d094e180c22980310a965b6424f879d102e022c30b846484a70d6cb818d3c8027004c04984cf036e57e400841b780023a94ac08e9e82df196cb33409380060a1ca4040138022000c7088e1d0cb2004a026ce1d000638440008e1b1c4234043758a6c8027000470d8e190a5a387422980031c2200dc26785a7009a004c710865f0b02315435791a11a9a51c470b404d8b1e3884009c0031c22000470d82cd1c3900060268e19009a00dc8998e1702de387c0018e110026004425187ef0002024a0b7c04d0026000c708816f0b120ad471084350dd616141298297096e16140db425384a6040215ac04d006e000c7088013045e0044240969d054e493214bc003009a384432c801284a7237c4a983f312f506de1339554809b004c143804c83231bac32b932524f9055e32d9208809b00440ab804d0026000c0db9133032239b42d3848306ee0584a46814a845f197c0278198836f004c001875503465864241862c82af055c0088191ae1a004a0abc01300061d5471d9133293639b43cb87df2be60042026c0130006013473a8755226639b485f8010809b004c026877b226608ba026c013009a1e6c8ff9727002101360098d770021004e00984b7009a3aac0018e730ca638743c09133036e3a5a027c58d05a1013600980031ce61e042c4913300223a5c24182d109623a7cbda8ead0b0a3082009c0031ce6387465a8cb10f0251d489980111d2e004c74f848302fa588c9d4950521821e4c7338e45099e44bc411804d256a1b9c1b89243003602cc06180a125de395a026ce97000639cc3c08eab0ca616fc978898900825c1c05140138f0244cc74b80110b12000c7398e1d095e055c0d3979b2c464a040208793189e3aaa001c0031d3e000c3c0804d1d4a004c8998e968027000c3c080ad06da01347529475196a32c423483711c3a05f402788250f2a2064008842f09064dd4045907f26c6004c139859d27223912027c003009a3a9470e8781015a0044241804f1d5649fc020800701425e6c0c78e570a6654543e1856c809f000c3c080ad00220db4a3a8cb5196211a41b88e1d0cc60564163830f1d5a029400d80150b0a063c0d38e570f762cd472284cf27be490cb4581052c2e0fd4151404d80061e04056804d1d56198c0ca830f1d2e010425080110906013c412846f0b7a4b32027c0031c3a1e04056804d1d56065474b801109060c3c02c801b058e0294331836d196a32c440c937526c656940098e45099e108c14b404d800638740268e970022120c21784550a5a1e04056836d196a32c47c0940726be209440b853f24fe4dd483f93632b4a0104009859d1c8a133cbd9829d2f820d0c956404d894e14b40018e1d0f0202b41b68cb100ba22bca6897b3031e0a9c3068011085e114c9af87fd057e14fc42a8013056a3ab43328fd72c6248e2001c003009a02b4027819529a2135415381911c36387c00884a70c9614b42298c7f2ded064602680ad009e0a1c0ca84d5000600440c88ea7041f05f4b234191809a02b40278195041e00442d384530c9213542968253094e0642129c6650c920134056804f032a13540be8eaf0dd65f9ca3f420f809a02b40278287032a135400180112592169c240817d0982591c2c78ea7198e3aba027c04f041e094c18a822f845e3a6218ac253041e0c541d0804d015a0db433182c72c2e09cc1a44253841e0c541d08253009a02b41b68e1f1c1e198c16385a92c2e09cc6638e21009a02b41b682c7191e323485a859704ba0e04a7b917f014a0c3c02c86632c2e383c00181b3099a382c2798010899b5ddc07f43a1809a02b41b6816102fa323c6468e1f058e0c3c052801b002a05fc0bc81691c26382cbc48e0c862b0c540be83a0862b094c107804d015a323c6468e171c3e198c1638315053a1824b408e1287430a1c1a4c01104a6013405692c91b6e169c2408cc72f2e3a6a129c00304a50cae143802f0b5244943df420f8006083c129ce1b1d2a08be6db8010841f001402680ad0022083c96494b509025e5c6db8e9a841f0b4cbad8011094e180c02680ad191e385cb9785bf09064edc85f82530c62083c1398709054e383c71086650629013600184cd009a160430c404d806e0a1c02686650656004411780711b6e) (q (ReplayFast.packedGroup 6 0x526c2c795810de21ba43c984d32db248fc22c88b9105a122a0edcd9b006d075625586f7099200dc0dbd0cf0b4e12a20d4c0250f810616beb86d682e75854000414ba8be00da098c60d27ce474a080c17d025a22fca5c87990f92009429685810f52237c89c85070aba237207bd3970fc503ae25287051b3614f206dc4eb0c0a09bc29b40d98a7a5f5c3b4409185b62bf2026c0050aa1000e01b800300260004a2f83468007004c00180010b461d5a009c091009a000401b96150026132205bc287066d004e001800101d600dc01294b70f26208cadd87970f6247c40be8013009a5854b1286050a8211ec14e871701b2123406d91750b6a434c35880150082165405b834c8027000401b804d0026585427540eb806e01345be800280a7014c26040bd8a5e115c01280690eee072c262958281670b6c21995d10f550246001804d0c0600dc0008025094e024496e82930c9e48243cd87930f2e1e7437886e910f657ec8f8854b2e6a1164005845705de0094441824526aa4a6403482b705660de4b5e40918002000c01b804d2972024427580370f26129c296805f091a02cc29e80532f2d02ce3cc915902fa51fa049c59d27d90246229813080ab07d42e0404d800200dc009875928be1da2009c037000609e40009357006d000e00180368023122401294b702fa5162001c00108ce585429b40018002186400080030f02182401b8755052649c43cd91ff22ca0042000c0130002000c026809303520a5c02a817d01121e648ac80911ce239cc080858128fe58e40c38197053e163c5134091836e0a5c0268003035201540be8093012202243cd87d1002600047528581016658e40c3829f1cce289c01784bb097e2894a098a2c81670a5c00181a900aa000475285810a5a01340be8093012202243cc87c90f361f6c06182a10a7e0a3c21692571d5a063c059809b01d600840ea80bd228e3aaa075c003035214fc2168297009a05f404980890f361fa415080011d4a14b41478ead0b021e643e49257031e02cc15382e9007a54f205ec003054214fc05981a900aa0a5c026817d012602243cc87c900023a942c081d3024e030c009810501d646f405e40eb85920b2c001814b052e013404980011d4a16041509701017b163c5a540b3835201540a58297009a05f404980890f321f240008ea50b02074c093852d0f3620243ce87930186004c94380a71d2e005402d80592c0e15b40828eab065a197c1e8929104d25c045974091852e01340d4805502fa024c00080b3030e04040488089014a1e640c787c9017a3a9429f858124ad02f60d480550166061c0808297009a05f407580f7017904060018297009a00047388e7302d614b42c0842f07a90246001809106ae0d6416782a703520154059818705420a5c026817d01260004044879b0fd203dc752853f0a5a1604147842d12463ab494b82e90bea076a07bc297009a000c0d48055012602cc0c382a10202197c32c892881230a5c0268003035201540a5817d0126024400a8023007a0284051808b00221e6c07b935b0b6632c4b4b8c9681ef02cc0d48055030e024400a80a1069e000cbd9844701ee0a8414b804d02fa0edc29f80eb1d05024600181a900aa02cc0c382a1029601340498001012205cc0c2805b00b214e41b881e911865e3c47741858142028c29c82c90ac505ce0a581a900aa030c08b8173003a5ecca6c80a282e706a402a814b022e02cc0c3809129a6016c1b88539014a1074b2e40b383520154061801301665a2c083832502e502ce14b804d000606a40be8093016505ce02a80130352052c0b981a503420a5c026800302fa030c049853900b6028ca6c80b3807a02ca0b9c0c301420294af8801500b20c9c20e968b28b5052e02682970002000c65a9651195e326c3048ca52c0e1e4c9384055809a0a5c0a580930002000c02a82a1030a39cc7528e570a7e0e5c14d880b1d563ab432f8bc302e5061602a804d052e052c3048093002210bc045879b23fe061437985a70c3d0616001947b02d503ae0268297012600442178291011502f60c2801081670a7c46a405580aa004400080031ce20a5c752804d2d1e49c202ac055075a0a5c0009627009a052c0d48093000616040c98219053e0afc93895810a761e6c3c98799239e1b9434c87db225e1f24059800d064602f4075973903a20e541ce842907fe100c19e80f704ae0b34a2a826d19661bd4307960a859b10a415382df05b60b5456884bf11fd0afe001829f052e160402680931ce639743df879922b251fc0cb801108a2169c2c78b66843301540268297029606a40098003007a0d0c15a8e7304321e4c21792c084330a5c2c08055009a06a4009912f2e0a02cc4cf8011024e086215ac58124e20ab63c98799225e1f247ec4297800639bc74f81b780225a3c02680110126554a0d4c011009a024c0d48e9f1c8a13640db41a983520134049949b0f3647fc02680930006169ca3d91cb1cdd06a602680930006390471d860903520ab48af41a98006196471d40918002067a026ce19012238840268e0b0002386c2c081a9052e387cb718010852f163c009865f0a12311a0d4ce1d000619647084091809a382c70e86090006384413d80011c363864375932310d645640bc9244809b387430480031c2209ec0008e1b00223864026805d1c2e) (ReplayFast.packedGroup 6 0x74c11b810c810702dc05880370cae169c02686eb006205f404140db8cae169c02686eb20a902de0588037006201fc029804d0706065c149817d2d1e022a058c07f09d600dc026805301b101fe029804d0006198c01b807f0ed214f432b8071016202dc07940b18006014c29e8769006e198c02680b1016f5e8c21780b681630134029815f0ed211443028c7714de0a6438083fb16e901fe001803700a60134a2f9825000202bc46897a32832136c07983df0ed611b414c817d198d01c601b817d0099014e029876900a60134038807f00260dec01b81f129c61e4c4118837009a004c249800308ce14fc3ac80db0ca61dac73f927f046601048c8407f80e20134029858f000614fc03f813b09260dec3ac803702fa5404216803104f21e6c3c987e9104602c43b5848327724304267852509ce049411985d9232201042384125885a197c73f82e90ba60a9c23591732a4502c6249804d0cbe00dc0be837b0eb2163c0a480032276514c11984a905d21f0418182a7099e1b9432195710ec23f4a03fc07f0002052c058407f80e2014c2c7807f0cbe066460f84930ed6000401b945f270a1d6203fc04d0b1e000c00980390276124c1bd933d0982192429f875908ce04943b5407180a601c4000849306f601fc0cc80ea80ff01c4000837b00a601fc075c0370eb2119cb11879b0f2621ec41b818301b7119c026800328a65f2ca8984a909ce0ae42ea407f8926163c0a4865f00fe120c3b58d6f2f9613c41d3407f809a00dc0be837b0eb2000c09d80392752430421884cf068659c403f85d5056a12a2038c03700a6052c02680630026197c2c78759270a1dac0588c1e80a701c41bd803700025854038837b0002163c026801300a6123423d8049006e10bc06d82870a8248a437981b481b701c41bd80010b1e01340098053091a11ec0248037085e199422194890f361e4c3cb8609050e47fc8f89607035e132437292f680e300dc0388493000600e4026858f01d613ac0be829301121e6c8ff805301b614dcb4a81ef0a81014e32f805281d70a1c2d3803100e2124c001813b0b1e01340a480871112476c3cd87990906133c8ff91590a4a5c9c63d85790922197c0d18d6f09e2135c1d3931e80e30134009865f0002163c14392290f2e1f7c038916100a503763b498250ed501c624088890bed017e4cd81b9135e071c0e489aa809b017c01b8003000204ec01c834701ba01340579825267a186a026c003068e169c02f803700620004026875705261964ace96192e961e6c24186e50fd21dfc30d913b29da08cc2de844905e217f42dc84290d8e163c6b4405f806e0d1c24480dd28be58643ab400380be000c37d807100020d1c24480372a52186c23a937e80e3000c1a380030df6017c01b817501ba514c9e3861a800701c4000849300e2000401b800300be1624a29805301d606dc37f40eb806e03ac9e385a7219e1982038c1390dfe04e42ca8063088a20843ce80708273017c0018027025a50cc2c480530902123423d804900d61e243ca8071a97200da001c0710006198c32f80010c9206140968179027250cc3b4853d02be5c4ca329252830b01c4001866300021bfc21e86d6827305e401384eb0eb2065c26c84890e3501c609c86650cbe01c437f86d70b2603ac01b82932c8e16520c1d4fb0ed501c602f86490272199432f818328a600dc0db80710cbe19940c285790d661ada0c2c0710069060e275853728a600dc23d802d0b7e128c5d941398272017c0c1815f030a067c3759453006e06dea82876a82bf057c3b4418580e24bec410879d29c600da0c1c185033e06dc0c18768836f161403884d90aa621443ce94e9006d067e1c185a70a7906160388649030a16141c1853d2b3212741f0418580e20fe43b4853d0307025401b413980be1bfc382859528a600dc3309825030903ae0be803680e3060c01b405f81d6132402f8071006e11ec25084550a5a165401681832d521da2075c0eb00e2076c37f8071006e03ac0ed817d00be4f1c33040eb8dee00dc0db807080bf00dc09c848d00e2017c0cf80eb000235bcbe584f103aa123409c80eb00025f2c278805f1ade01c40cf86f70b2a1b5c37f852d006216040be97d7163e1c141d986d283ab53a43cc915903aa433c2d38d9b0951075624684c909d61da406c95a90cbe163c1d3854081d701c402f80630162066407581d5030653a43cb87990fbe456427e84c928fe1da20eac5950dae586c37f4139833e017c09c8001091a017c01b80250cc601c4a2f84c900a61da4764852d0b02163c9a3815f8dd614f209cc48d006e198c23c97cb236602bc27b845101e6307c8fd8505002e549412a91172f2a108c321842102be06247d68a5714de17cc5384071868e1bec06e85a7006e01c4a2f800102ea0dec3e785b880e3169c3bc875680bf017c1a38071068e01342a8803704161d5a038c03728be013202fc1d503ea0864038803700260dec29e8537094e14b43b486032e76193464088470532017c8d9860480e300dc0c18013015e14b4038848104ae00ec12887d90102049c09c82730b02604212bc52d0b0203ccabd421983ea07542ca803700260dec382859308e61bfa0fac1d503ea16542c986ff094e180c2fd803683eb004c031852d0926076c38e82ef0a6e13ac3b4858102f200dc06c82930606))) (q (ReplayFast.packedGroup 6 0x92406c414d850a162a06cc98d1f9e2442058c2a3016207ac13e91d504fd02c62288b8516de2e345bc873b01b1019600180ad02be054c0bf80f3012e1c9c60f836d0b9e05241b881af00aa01d421f8fd70372019432b86eb150e31f2032c4510b9e000412580d9029a18a40c3803f03a60e3c1c881a30162019448441d38496173c6b2838d0a4e047427c868703ca008402080b10b02232a0a6c5cf0002133c0e98687018e13840f28029007e053401041d38d1a13942cd801904d506e600180ad1fae114421f84c1183e054c079817f012e1c9c0af8075000219d419f86cd09f21ad43ea84cf0a2e138c125839300521564b1782f3265a053602087c1029906bebaf86fd065e13e435586a90a4e0e346b24097800602b43318195012d05fe0018153029202b40af80f306da19942c7817f035e04520bfc66f0cf25d3cb968b1a82a7000c05681a72d261624bec80a50dc20b1c0a99806812f000c05680f306da0b1c321807f014a17340d3976e80ab000c07980ad06da01543318195058e02940d781a703a9015600180f300aa025c0a480ad02be0db46f2817f221e19940a9811482ff000c03a8001015a03cc02a809721c21224886872b03061c9c88385830e1220a4613848d21e9025e00180ad00ea00042be85890b1e441c88781b7221a19444148709094e43d46a69239115e16f4273818f012e54da02ac003029202b40af80f306da05fc332858f02a606bc02a8db5022906be001858f015a19940a4815f01e60db418782c72a66006c1b89177092a0c5c5a181ae82a7000c2c78665029202b40af81a72d265e6c94f97d90b2202940a983e7002a12549584055800605fc2c78665029202b40af80f306da04546ff80551be504561b891770d9e4d7202ac003022a01d402a800082ff000c08a80f3015a0db403a800102fa52e43cc87c902fe15f42c481b70e4e06e46a69239115e172c282818f0ce61a040e886fd0852296c0e9824a8373000c08a817f01e616240db8075000252e43c988230372076c00881efa76644020edd0d921da20a487741b7800602b41b681da82ff000c08a80f3015a05fc00180ad06da01d400081b703b7198c0ca82c703ab190cbb8807e836f52e43cc91590f921e4c4118727036e063c0ea911321ce06e42c28489091a258a0eac17d0b02587c459897d03a2501c3999114836f000ca5c8793104622bc0dc81b703a744549d990ee836f000c4578585116625f40db88f683734444add90fa836f208ca0385610abe539c880417f834e06e208ac003015a01d400081150c92199433181831e923d1c7a0858502fd060e001858908c105fe001860d0a5a1c24414887900ba3cca08ac003029202b40af836d036e04546789176822b000c0e980ad036e05240af80f306da01d40008f4919e23ca41b8970100561224742843f07123b6429f8183018605fc2058115099e3d1cbd4810483a7000c05681b71e82000cb49929f0b120f642c841b780060524056815f01e60db40db81d30b1e5d3c7a085d106e1074e00180ad1e82069c2c481b9814a0b1c23041b7800601d400081b71e52122474281b90cde1afc3608e031a56598c3ea41b9800601d400084891d0a02b40af836d029203cc1b881b71e923b6409e81b91fae061cb20833d1dfe0d1437e94ff080d06e600181830a7e06bc0bf82c7022a3d1a0dbc0030a5a0524056815f01e60db403a80012f2e163c240848d2e9e3ca479983711d0a276c76c8f47027a0c3c16381af036b005400d818729dd06be18c831704920a8a0d1c1af034626f42f589f0835f27d44df85d913e5068e2e985df1375036e29680da833f121cb1b418582ee06344a441838dde1bac29f415f800601640d080a0827304e479341259e62012409240b1825a02c47f2414d9e5a3c0c79b93411e95052e1258ddf1c0e5aec6f741398a263cb2092cf311e4e3d0c9a08efc821b092c7818f3f1e5a13cc76e40f3800602b416181a50149036e0128840816f000c0b1818908a2036c47080ab015a000412d8a19213a44cc05b40db81b2036c075d04b0b4e5e9206dc0032266058c0c480db01d603cc1b686650b9e2c5c2e988e281e7000c89980f3000224f4249970711b6175c47140f380c602dc12d88d281d7000c89980ab015a03ac00040dd853e037206dc0032266058c0c4822f0926000406d80ad01d70a7c12d80b701bb221450740db8cbe1c54228816303122c5c1a8899281b30364146907c81b3169c2d49062816f091411f848f1f6250d482140b1a0063efc9a08fee8107020c00140af8912121c8444083858e165a00ec00306da0b1c187866300fe0c6400a801d233a34a203fc003058e198c3204071919a231c17388c080a7430c69c8a14809b27144d381c3138500de8998002806b000c141814c802746c48bc936e80070134001807f0026020c01b8035015e5e8ca0c80530a6e609435b405380a601c41f1860480a70134018982507be05f41e2403580a601fc04180b1006e0134275857902fa00d2058c037009a0a4c058820f01b20132058c0370ad6036c29b4083806e013403f80130106000c3ac80af28320372041c04d00fe004c16980eb0ed101fe03f803701061d6413c80b700fe020c3ac865d0f4e1e9405880370062013400180cb02fa161421a808b25321e6c3cc87e90f92112412182ed2a1a) (q (ReplayFast.packedGroup 6 0x54c38080b101a603c437680970e4e13040a4836d00963624b568371216e02fc4408b1d028e4cb405280ff02a20ed20a3c6ed05ee0a1426540bf800602b40af836d029203cc6c483710982054c294852b098e13e402e94d117f20bfc17d94d301fa0e4a025d56500960dc49ef8391030902c600180b101e602b40af80550052054c380814906da06dc06984510e4e4d4c28180bf01e21bb4b5680c3210e16c433d83710492053c9218511028d053e0018149015a0db41b882490682490c0a585110725052e18381a281e3000c03a80012166585478c40b1800603cc05680550052054c38081b701a602c439380bfaaca147c52d40b1800602fc0b080ad01e6057c0a480550052054c05881b706da03c40a582491b56372c9e38ce48297000c0f085cb18521444440955e81e3000c02a8029015a03cc0af81530e02034c0a480b1018606dc393836d00ea000407580f102961afc288850511020dc40829239071600542e783d3014633545e086ed05ee2de2078c00300ea000412e8381071e0e1c3ea82fb060a53445c48bc107a502fe0018055005202b4079815f02a61c040698149016206dc393836d017e03c41b8814f029646341c380ff2c861f520a7c51127b5052e259952481a7000c03a800121ca585479f40bf80061c0403a800111c2036c0758249049e1afc6f7844b14b502c6380818d02ee5ab453b85a711c101962288c288053000c0bf80651a9a02b40ca836d0b9619cc34086fd29a245c42468bf9005248e4282850709f6057c0a480f32ca20dc4457805d00aa01d400080b10912034c05f8ec90129034e06a936b12dd02c6001817f00ca3534056819506da172c33986810dfa00a491c850709f6057c0a480f32ca20dc4246805500ea000405880c32486034c06ac33d0749034e9b582a302962d82058c00302fe01946a680ad032a0db42e586730d021bf4a689171091a2fe401492390a0e13ec457965100ba015403a8001017e025476485a70162152460b40bfa6d65ab204ac003015a057c1b6814901e60dc403a8001087e58d401f8021029e0554b3280da80cb00a42be817f02a601540798065036e1c9c0da851b0a22147c282838b071e0e1406a83a501a605840018075000206e437581d503a602fc13b80951fbd07560018075000258542d382b107f23b6a0e9c1b91fb6025479140d3800602b403a800101b6034c088c4891d91034e0018075000223244b08943120a257c4b689510d7a0444069869f081e0dd206dc8db2dea234a06ac00300ca06d41c286cd0052147c28880f302fe054c0db835d0afa0154056836d00ea00049b587012d5a030c9ed94b1020a058400a80a102a20a8c995858b0176035406d41b5805212cc00180ad06da03cc0bf8153036e173c393806500aa057c0da81b91aca0e1c1dc41b5800602b41b685cf06ba05242288fd704924dac38080d880cb000c056815f01e60db40a483710cde1afc33d86c3005201942d884ad0bb9019600180ad00aa054c0bf802902be0db40a480f306e211dc392866f0dfa06dc25c86bf0cf619bc36185b118525ac40dc4029800605fc0a98055029202b40af80f306da01d400080970e4e00a4032847706e219bc33d86bf2ca21bf42d881b90dd606d417f830b060e4cb492e8acf047e3324b0a8d4e836b1bac35f97650786169c2bf8db080cb000c01480ad02fe01940da8d4d29a24694a6e41b5800605fc0328701015a00a48d396352ebe1b940a9809700aa057c1b685cf037213e40da81d503a60fec17b83e5265a006c0ae41d5800601d400084532c2a458415881251e6a205c296962883a72d8c2c28b68836b000c38082fb071a04e499681b51609019600180290c92054c0bf8097015a015403a800100ca09cc17b94d103721bac8c4886910de1f7c3ce9161297202fe7918f2709323caa032c00306ba00a40a980f302fe025c39380ad00aa05240af836d017e4d4c2288d4d049206e40d18065029a0cecb17926d014105360018075000207acb0a814c8347000c056836d05fe5c04936932c817f000c1ae8727015a0db403a8001017e0bfc1859701087e0e2ca68820d26d6173c0dc925d02962dfc2ec8b78829707ac158827c817f000c39380ad06da02fc33986cd0b9635342f881b8817f000c39380ad017e534418881b90da217c205fc003015a0a9c0a581b900ca068c37580be8373000c03a8001049614b40ce9615035f3cdc8ea8f4a833b43749a290f08297000c32480750002353424685bd029658540ce8065034707acb1a8b62833b092c8788603094e18c4a7c94b8829719240a5824b1e963cb42968609094e114ca43414b8dd602c4793819d1e5502c624485a7185d019637584ca8053000c0a980f302fe025c39380ad00aa307c014866f0cf21bf400186bf00ea00040a586570dd6320c6338737190d00a600180ad02be0db40a480f306e205fc04b8c1f0b9e130424081530e4e015403286830ce21a0427c85b10162598c582802902730e341c785268053000c03a80010e023f5c014843f0dca359418d839104e60fec0d181392c2a41049e8413982725fc4ba040b1800602b4032815f06da0524079817f012e307c2e781530e4e015403a80010dc60e8c0584065800602b40af836d029203cc1b8817f012e307c2e781530e4e015403a8001035e0194058d36b0162) (ReplayFast.packedGroup 6 0x42c203fc003015a16242608481003a0db489985cf00ea00040588025005201fcb4480850f261e5c3cc91f122b24adc041902721c643b44c5853327ca1b3c0ce40838006208c03a95bb000101fe00180b1005236dc1cd801d00ea00040129529010a43049dc8797099e47c4b8e8233012616747ff82f5244900d6001801d016200a403a8001015a44cca3a846906da0dc401a8049010636dc2429529012640f47ff8165271e43049dc907b099e167403f82f48127000c03a8001016236dc01280290736571a041c003003a44cc01a800300ea000405880ad026e44cc6b0846928ea19942c480250052121c041902720524944a1481090b7e4014119870712ca052c94580e68107000c058813700ea0004332802502ca02143c9879910464564add90f127ca438a01ac003015a11a4a3a836d06e219943248075000202c40128029006a04dc86d901f21ba180c0b28fb32946021485890590f3658d48ff8092806b000c056846928ea0db41b880b1005201d4000804b091240bc0b293b90f6e16748339635006a14fa03fc003061a11a4124404b8006012c058401d80060b1c058802900ea02b40a485892266198c926947508d20db426081950b564b4c00e92bf09020eacb0b857300fe09cc15185cd087e19cc04187b9046646341c781390802025c2678161129643bc19590628163000c03a8001015a0db405880d10cc60b1c00e8eff1e5207641d49616829b198c0c2412598a229d45428a7c81a7092417a40d1800602c4056802901a206bc79940d181623d1c00180b1005201d400081811e7502c600180ad06da01d4000817f0292034c372814d01620b1c96981852c2e11a42c48159257e09cc151843f01060e3c04b8f2d25263c0a058c003029a034c3728029015a06bc0bf814901a20db403a800103425fc422885cf024a51d42348589244e0dc424a80b10cae1bac6388f2f0b7e3cf20a6c003015a05fc01481af003a182403a814d0002053c0018029015a06bc0bf8075003a034c37280010dd61bcc058858b0b1e110c14e87712cbe224c5b8414d800600a403a80011e563c8c7728f2508aa128ca4f40d3800600a405681af02fe0524068836d00ea0004069801d0c12173c0d1947508d21624260922709020dc41248fd703163b8c50d814d06a214543678ba311223c94531819e829b000c03a80010056169c0a696da83473c9c1588f42803b000c056830f00b20b1c9698029035e05241b6818508d24afc124801c81a7000c01480ad035e05fc0a4836d00ea068c16392d3061e006c00a9617030a065413982a308d216240ac92bf0b5610fc03f80830b9a0e3c09c8673099e563c37e8cf3012e05840698f2d28de3c0a0cac003015a0b1c05281850ae206520d7c0032cf648e20d1c00300ea00040d082b10c123cd47808485212506867958f2310ea3bda0cfc18b1dc61c049b58a6a832b06540014177800602b4014817681a3000c05680290aaa034402e88af18f2048491c4195858e190a068c55502fe06140688707033e068415381948343000c056802925ce4cb20cfc003005201d40008ee702123bba068c00302fe15540c2802900ea00040688ee71dde475477240d180061554056817f00ea0db40c285cf0052000429a80d1032a0a9c99680a500b206cc63a965f083e0c648bf81ff053a162c0c58ee30c4e0eba0cac0030a6a05fc03a8555030a00040688603094e0654791845304c506560018075000205fc2aa81850a6a0654068cf351e56115406841958c06192c0cf4185800602b401482c7061e029402c8b7682ff000c0bf91330006198c03a8001030a3cf479791d51e49061600181850dd602b40bf846928ea198c1848649005201d40008195198a3b9c7778875090e56ec2df86031dbe2094499824910ce0a9c0a585c92d890656000819527ca212c3ef91611e55065629986eb00024d141588f22830b000c3318665005201d40008ef11e963cfc9b68f3682ff000c3318665005201d40008609030a06540bf81a11de23d2c29a93448343000c2508455005201d400084991dde118c79e419580060c24056836d0052017418097b302a658c42579566830b000c331866500ea00041258f431e721bac1588f2682ff3b9c7978f35032605a430184a725e6211ca3f8f3682ef4cb418c80a500b231d20b9d2630005055628e800282a70d6c9f441518a5a56420a3c0030a1e3f52079d51d01e6310c39a8c3e81e71cbc3a08c40812f2cec5fe80970e961d0c605409797fa30343a88c82812b0f2c63e4055865e1b74321404b80ea05ca01fc00306b60d9c0d0916e805305fc0798153036e00a402a80f10006015401480ad028e034c0a980f3012e06dc393804b02920db403a805d2ca2353491c88af29a22fe459485cb26a613ec2838505087e19cc340963501aa1bf401f80950faa00840b082f702aa100a04bc003015a051c0a9804b005201540a480f306da025c26080d30e4e03c46a688af29a22ca42e5935305ee0bfc33986812c6a1bf4075962f1102315a0a3c147000503c600180750002034c0789615029f3cf48ea8f2e8097000c0258147891a12040148055015a03cc04b81830e4e12bc00180ad06da173c03a800101a6051c96480f0828f10dc79c40f1a1aa437c24c90e2817f51f486e40b1835e3cb2025c00300aa00a405680f302be))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc057806a83231a642c0852d227215a46eb840f0e66130c26f860b107503562c0800f0292017414c829f035e1234bb682cd031e09a41168b292272073cad48237024e03540b5400f8752090c12480ab04ba00040be94b90f361e5c3cc91ff0f62456413481910c062df4325929b033a16940b583ab049e1604b25961f001e4f9cafd84cf0dd2083c22c84572c721e1411b87ed0bf21a9c61643ab8752208c0c880ab075600021d7c0370369064610c83af04d209740be80ab000252e43cd91ff0f3245643cb91f1036a2aec0ce83170322065c32f8025229208cca3e823707521824b0381e1049d0ebe10c826904ba02ac00094b90f3245640be8149006e0c8c246824f09e20a6cad4947f02d60ecc0cb43ab806e56ec0da41e1851e4934967871503e2078440643a98f26008c00094b904b9008e12b814906da02a411b802302f209a4960825c86330c6412a816904110e9620184010686012a1d1c05d074616d401043a380ba11f21d0c42d04f2593c1d8439d8b1e065a1cbc09901bd0e560c782a281bb4b748b4816e803b007406e40af803a02ba029c01d00a5004e00e801280070efc001410f821e000a1c1c01d082d0df61f5800286c300741b0437b803a509400143799a9a000a027c04f00050dde2a78002845f08bc00143758b22000a1b7c01d09dd05160a2800286db3eec0014289803a0a221b3d4c30005059e00e816686a30074274434f86fa000a1a6c01d23690d2600e9334868f0074bb943458d8a000a19fd69b00050cde5188002865b5a1c001432b98f2000a0f0c1e100050c9e9fa8002864b00743da4323a472000a18dd2bf00050c6600e91e2862f007424d4315803a466203bc01d00ed0c4e00e900a8623007492d40a98152000a187c01d0d210c3600e88848617007469d4309a2de000a0f4c1e900050c1e00e8842860b00743b0430194ca000a17fc01d281908a600e822885f7007478242f7803a3c4a0b5c01d02d50bce00e9246832f00740cb42ef803a3132169c01d301d0b46a018002822f045c00142cfaf5a000a166d7b300050b2ea458002859351d400142c7ab72000a161d79b00050afe41e80028573559c00142b7a7fe000a15ac01d2dfa000a154cecf00050a9629c8002835706ac00142a3a50e000a150d56300050a7ea688002853b0074aec429ba742000a14cc8af00050a5e95a800285234a04001428fa522000a146d29f00050a1692c8002850700748fe41a5834a000a13fc01d2159029e053800284fb00746674277803a332a04dc09b0005016e02d800280b30164001426f803a3c3a136c01d1f9509ae00e90a084d300748474263803a426212fc01d214d097600e8f0684b700746684259803a35ea12bc01d1ad9095600e8f0a84a300747e3424f803a4232124c01d1acd090e00e8d6a847f00748454237803a3f0a10cc01d2121083e00e900c8417007480a4209803a3b820fac2cb000507c61648002813f027c00141ef803a111a0edc01d0899076600e844e83ab007415041d3803a0a920dcc01d212906de00e8fc4836b007484441ad803a09620d3c01d04bd02ae055800280a3014400141a3803a096a0d0c01d1de5067e00e9048833b007482140a5814a000a050c0a10005028e0518002832b069c0014185835a000a04cc0990005027604e800283030074786417f803a3c420bbc01d1d99056600e8f0880bb0174001414f918e25440338902829b0074333414b84e658bc08d413980065c1cb1985ce826300741e6411b803a2cf208ac003003a08449f081df28490426001805b0442028a06cc8f51599034e00e956f1e1503462c08f188163007452f40ada21e06a47a4409390c212e41dd408395962b543a18ad280f300741044075878601d43a187370ea2305203ac0750e7e1d2c644407598221cc4609404b803a0a7a01ac01d055100a6c09801d8006007401480ad035e01d4000814d006a120424484872f2e034486c4035800602b41b68029035e00740a685cf006a052403a80010162009402580930cca163c04287930f2e208c8f88079058604541ad8059022e028408d80832c2a034c06c95bb0c06192c86b88b521a90366874858121c5034e00180b100ea0004b0a802512ee25d432585df2292436a041c003031e0b0c03a80010162009404287990f921e4c411879d003a163c05697970cca1cac1b68029035e05342e7808301a6110c8be851527ba0624065899f04ba0c6c8f683f507f6036407887c10b021a640e8894d080a2512078d5f72219034e01485bb031614fc46b88df0b025b2a049c003005202b40d7804b003a05340688093000601d400080b103b6538c9dc8c3703de43d2049d11121f6024c87340d1800601d400080b1004a03c4be981b8810740e48889107062643ea03fd0f7090a438a03cc003015a02c403a8001014605dc02094e0809702c4014817d2d120e6c6db92a2806b000c00e802900ea00040588025006a36d46d88d372c22128429a816500f100d600e8003015a0dbc01483690366029416380b100ea0004012804b1bfe35046f9839b026100760a48589244e000c01a801d016200a403a8001015a1624899947508d20db42608371090201fc04192c9205e0e6c87a87b721824ee43d99067099e16740698fea8107000c03a80010162009486d90d921aa2df4b1290591fae) (ReplayFast.packedGroup 6 0x1dd43b9801305ca2cc40638a8b04c7179c5cd412187f60752063c0ab049e089425a84b100ba0ae415181210ae2109c0d9807b034607dc100838d2d6a031c6b8425f81560b7c009425d812e1dd40cb425797ce072c4f2409195b6095c0488be684af0b7416f8ae684a34e043a9874717d5093e112838f034509364f0806715e50926577874b1645091eb5789ea848708fc3a48c4918b108fe4ee806715d508e614f863906f108de0af829706e1077eb5a967103be4f7a118c4a71e5508aeb0c9006845327244e182e71369069e02880ab0145050603e81330001018e03181408347018c0d3407b80c6068a000c07b000101f603e80008103020400042198926000209dc13b000104fe09f8000807300e400040ab8156000201dc03b000101460288000821f1234087421585360e9a030c48500c1084e19482c4831b0d3c0c641259cd20492108cf1d0301083e0be83028417093400942098582004a0f0d285001d073e0eb8a4083734d3400941b7a532004a08fd16d0025030e08f8012815f030c057404f8cbe013a0dad37d002505ae32c816a83634aac00941a1aa96004a0cfc0d32851067606988628327034c8a4403f86c600fa0c8c75b174505fe1e3801282f758240094177a906004a0bad2a10025059e02d823080f7014403d407d80a201f20acc19502b505160eb8dd481e7075c6ef40d3848a004a066c41b01530e1c0ec4093ac721404b3840138026008c04983790b7a003c244802300ba123405480f3029a16d40a280d3019902a6011832309e205840eb805d0292170c2e380a906320d1401a964127be5b0a01ac035068e05d412840938026008c0a4832306f21234278858f0126170c32f83a70151024e011801306f2003c24480f301260516325826f02fa09aa079c00f04fe4b240bf40938026008c02e800f0b7a16d404980d382ca05d444580d3033e082cb5a826c81a7585400740938b6a16f400784890056018c13797750562218c13983cf045205ac86980348027003c2448023002600dc2468181012605fc06982550b0209bc066864b0b1e3082069c4b7003d024e01183790b7a007c01b8181091a09dc13e800f0912188c0498649097e197c31c8637032e09bc1a882a30b06218c40e818f0aae2e6412382390f92073c385812b0579024e011801f006e06040078489005609549bb944d0b0205dc26784b5012503360cb8255001e09bc17b85a70cae06c2049c02306f2171c19184f709e2123401b800f0912075c0a48c2104de195c19b81971e424f7c36795208027034c009801f001e538c3cc915909124eec0118063006e0c8c1bc848d09ee171c135825f26ee587c2c0826d012612d49dc8c210ece179c57b82831845024e00f8023097e197c31c86370aae0d240cb82a30e66061c63a8be08027034c00784892182133c9dc859d2776008c0eb8063006e0c8c1bc848d0b8e0334135825f26ee16041368a550026141404940d3801e1edc24493bb033e538c3c98837004609fc01b832306f2097c27385b504d6008c02e800f26ee160413696792d6a082a066c00f0b4e033200fc01f00460a7c031832306f212340a286390346114460f85052a4903362d6819e8153034c0bd816a803f008c02e82cd053e05240a2832306f2123479086390b8618f40cc84c1032e14140d780a901e6056438086c9002e007c19d82131a5203320acc19701e61c040ac815d102a0ee20acc0f307e60ee20a2c023091a0ad206ac21106860752060c5150a420ef2057c01b01820caa054c489001d008e00780a9004602bc0dc93f304c502be0078485015e09ac2d39747001d02be0078011001e52e43cb91f11b0604acb8e8233090a05f49dc859d2182133c3cc91590fbe1e4c411804906420524af9927f015e04c412f825904fe14c417a81ab056e49340cb40238152008c00781b704a209b42428347277502bea718793104612149dc90c1009216842ec8c3709da11c2054c0af02b201240078485005602a40368d83024e008c0bb825500c609bc06a8145102e0d420a2c145041214cc137823302b248fc0bf865f04521824b0381e103010516b38822881ab02bc0ac8049001e121401580a900da08cc6c18127004605dc12a819701aa0cc440e915927ca08240c3967102cd035612a800f0b3a16bc0d083432ce2557c18c84cf0e3502be007802302ee0d4413780d302d6095440f8817103a1f6c89791592b5206040578215041102a63c48819015102be2c4814481530d440074023804606e4011800f2a520952035cb5f2bbe0292011d433001f08fc00783af001e0ea40118195041e14cc0358219247e09a2035c3a9225e003c0c78195041e56ac006853323ba08dc8b1825702920db4000826900d6065c92682a705fe5152035c269001e065410785330b0a1bacac8825c8047003c1428001004609a412e802524665f4c0cb4023850a00041d488232b760862007c24f04ba1604007825702fa008c00094b9035201ac3cc84cf24c217e43e49159024e08dc0e8818f03260294050820f0036005402c9683020a05ac11593a7073a254a011c17d001e095c0a48493015200ec0ce80d5032e02bc428879d004503560cc826907c60862057c52d2e7609a2035c17d0b0214b41d48837049252e401281a92b221e5c3cc84cf23e21f248ac80d5036a0124b0384a10322)) (q (ReplayFast.packedGroup 6 0xa340b188d911be1cfc3a888eb0322239a00bc2ff05060f941fd83f10e560ad415e8017003e018c06783b902c60cbc0af815b034a04740aec0d32ad50476084838f08ed018e39582b5057a005c58284b3095e039c142832f0d02047408b839100c5047606d85250276006c08e80a329ba0de200bc14900a2069c10c80a1059a050400b813b02ba263c5ab828501010bfe0ea828285ef162477a42f5822e0e3403142e38e56254c158895b00d618ec3a3895685b3311448882e712b50b2662287490e5e2572162c435029d0b0600f84350c92245c164814912b61cbc3a3895d12a615bc25680a1014a006c00a92b107220e3c0a7400387ee0fec16481490d821b7400186fd052e1c7c35586a906e2012c081838d107d0af633786790df90ade21381f501490ad6adb891901490ac6158895d12b61cc44a942b1856226643a5897c85631ccc39f897a853723ac46c873311d104ee0b08c18800304ec01c8000850f5fdc64242858212052435f838f0226038c0d64283850a24bc143891b0e7a1ccc39f8739125224b4491892b232e147c25c8282850f0a14497872b038e02a41c4838b050624ac39a8737125212e449142858e560a1449484af050e246c06681c707120a0a143c285125212cc49187510e960a1a142c28512361d3c3a482879256064449642858e560c1406681c7071224ac141874d095a248a141c8c311fe24740338080811f161404741f392ae07cc3a5897685030d741b481d884ff09fc04a874b0e7e321a094cb2516161cfc094427f812a303c3988c0c84fb1974011427b87e6076a13bc245129d09b60bd836f21b509a600786590a7d098e1318f3684cb04b406142638b7a0de212fc69f27d5096e149921482af180c0ab416582ca5df4b9c42598152034c46042519246230c0e5891a8483538c3cb91f1025a06c2110c2a7053d054e5ab81530002020401d94da843b3c8ca158f2a842727744f582e7137107fe3a089ec83fb0c3c17e8c75014d07de11081a283af0524184864706ca17320e3c1e903b102a60f480a8837353740a6958f0a9906aeb4e825482ab0a9c02080a2828f05dc79d414382ee3d02089c109034504461aa835f03b1014e0298279061a014c143814904b2004c0714053862e044479d8cf10292014c186827301c6034c2448113006e3ccc9bb817f0092015c18a8f47037216741a181ab099e5f04a6b832d0425044e088831704de3cec7a081131e922a347a3857f0cba14b4186814919e2038c24480d30056114c029827326ee10d418a834302423ccc1bc848d0b8e16f42ff81350b3a051c0aa8bbe826b2bdc5f083870345048606984a103261e243c787fd0fd20992089c1111e760c5c186814919e2038c24480d300a609cc089848d1e6605fc0248f470cbe4ddc02b81b9062a167426783432f8208345df821f051e4f7a089c58f0e5604447a08317061a052467880e30912034c79d81e700a616049bb8af7062a0d0c5e2833918460e3c0d1805b06d60d941be81df0365044613d825b02920c5c186817701c7014405581a7043200ec0a080a080fb014405581a7043200ec1bd822100f9031e048809d15b20b6456380c70242284a063c0290156031c0e389b6818f026408881d507ee0f940b094770096031c0718ae90a8a122453c40c7aeaa07f457685ed0a322bc2048c0d3015500a606384b1096e02ac01480d315f900a606384b5096212dc0558143005209740488135013a07dc2f4825104820b9c11a823b05c62f845538b4917d606f41368a430eea2f24b2e83f50a1a2f541d68bbd17be0c7c208869b066a1af4089913c8053031c25a84b1096e02ac0148771002604d6048809d0bd20b9c1718be1154e2d240de8257148500a625b84b1096a050c09a80c70156065c877910f1e9200a4048802b2972440c04e8797009208749bc4135926207fc2c2826a8053075c0a180c7096a12c425b80ab032e43bc8878e0101224ddc04e900104a215dc09a813d056e00a20a1c0ab096e12c425a80c70286097600980aa8287196c048809d0bd2094412082e704760b8c5f08aa7169206f4521825717d609745e4965d17aa0eb41fa86d908222ef434d83350fda1e0c40088a3073e448c0a191eb17b909765538be10aee2fb43b8855b0495095e9c183fb2cb9031e06384b5013a12c4055825104420e340d14251843a10244d681c313c508760938409039606fc5574029849600a48878281222907fe21a89310e762fb20fbc2512ae5042e1c081ff2bd5031e25a84b1096e02ac0638c2117ce2e7c08581f705ae004a0fbcb5d0392048452c410b97ce2e7c2068c2104ae30e412782cf1866008c35d821d05ae2d740258c3b17ce079c0ff81f7178e0c741b986a70fda1fdc085812b038607244f28ab114b20e5cabc425798422e7c5f386c704ba0b5c5ae8257044a01ec10185dc84af068c1c68256818f12d425884b70156031c5f08b9304c62fa43a6826904ba1dd45f582d9169209b430a825e84db43bc8878f490a8654d2134c4b1018e02ac1318be90bb62f9467b85e717c5098e5c9824f059e2f9401182d91692174c12fcbd917c5031e25880ab04be031c1678b9d00460b94598804b05ca2cc410185d31735031e25884b504be2e643a980ab049e2e84063807b032e0b94598820304c5031e12f84b10156093c5d084b5096e) (q (ReplayFast.packedGroup 6 0x4640258eff0476020c5698ad5097e1d0456841199e521d943f187e7246e1f24b378ed903be22347764011822a52e43cc87c90f361fa42bf81a9099e05f4009808f004a0594beb872b03b6014c08b8119002258e40c38131003900467f080111fd5046681780112049045e02e865d064d03be0018017022a1cac077802305fa0a8a077c72b2dae076c03181170cb6195488890ed1e8e4434ab4817d01de40f40c38124822f1cac0a6811500c61cacb6b80d309e904560558002802f000c04e8017034d039e08280e70151041679484851e65039e0be8260802f039c069801681ff2f5c3a387431871005e031801701fe0414084c4b1000504160318aff16022bda07fc72b08320d341c4830f03b6120407f819523361c94a3b94f30a5503fe24081b30ae214a2067ca5d14861d2c52a409587160d32048c09504fd018e03180b10122000c05580e701a6033a073c4b50005033e1248b0a816312dc001406380c6000c395838b060a02941a693b1067e0e2c35f8b1d0ce6075a054d0f5090a4382048c65d00d709740014063800602ac25b84b1096a014c07f809101620414067806b0052018c007802305720b3c28686a30485018e00180ab0cb61954876910d1e8e10d403192612b662baa035c0030962014c08284b501561cac17e838b060a0d3414e806b0aee0a8c05393e10046006c00a859d0cb6195408380ef0151033e058800301561cac39d8747019e0bf41c58305069a2edc59582a305ba008a067c7470ea6000c25880ab0052093428682b90046196c32a8585221902c600184b5096e02c458580e716460c14aae40b1800612dc25884b500a602440ea80ab0e5602c46338c2100ce27ac1c8850d0a320ae462380231b220c14052834d053a0f5c2bd8c5302b6299c2a48a728163000c25b84b1096a014c04880ab01621d2c057850d0572033a058c00300a612dc39580b106c230341c5834d037a2b02058c003096212dc055872b0e620424014806713be143428c82b917de008c2a180b082130e2c182834d053a2b0c0de8a80812304240488002820b000c05584cf09fe0ae4011865b0caa43b488097cf1e8d03fe0298003096a12c425b80ab00960424082851909fe5bc415c8023047603fa084cacb15a21d1c56a4105800602ac00980030096014c055872b047603fc5c28b6516d6150c3a59071055e0e0a07fc65b0caa41ea077cfff222243b46cd8f4681cf2c9459187311615036e001827d015502c603f80b1090a48ec79740cf886a008a04ac64915060252058d23b1e4902be4fc8c3b00ce2c8a054cf3d21c601fc9d240a587160762051d75d0419018e0be81ed29c5000e0298002802f265c4b4400380c6005c000872b000602a400f84af02b9000e0528063002e0a0c39580a300061c041fd8081241a02bc2c480e70a2a148408140a3802e018c05282830146145429080cf015e02c2067c063002e0004051851b095e145405285210206058414182ff058207ca052c06305061cac440806b2b92028e257891680d70fa40ed4063802e0a0c3958063019e01ac05180af014a045c28f851905621a848b595c92cc6041c00a832a8163020408240a5802e000400f80630e56033c0a740a3802e0a0c3958589056245acae4857309fe1434081406b8e56018c067801700020a0c035858905fe0a1408e80a30a1a06142ba40a3850a1afc0a493df052e1c8c0258d25068600f408a406b8d7e0524057806b052e0adc9ef872503aa012cb20899f0a2213fc2608ddb1a4a18ec15f80a280c7005c14181490e56018c3608003016202bc0358297056e4f7c39281d500961a0cb208343035e54b414e8917096618ec294912d014902c603186c1002e0a0c0a4872b0b120bfc06d829d03d202c41f493df01fe14a42b880a081b7005c395806305fe0b1c2c484c10506000c88f83a501b615c429480ef0a45036e18083130149000e15a80030e01018e141872b00c656c407384b30771020601e804a80c7005c00081490e5624fc52d81e901620a0405493df0212243a000c219000101660e380a90712020200bc063002e0a0c17f81490e5601640d286c100d6466c15b804b0e4a038c34186710d0253cc06d8917095e08e4259811881b70a7418781c701520fa41c480db091a12b4bf240db81b604ec2d893ca834b016400b872b14b6071c0548389121e034c085c21901010426033825880b3005c39586bf019e0694085805905620a6c28f851b02120b34028801f029f0a1416241098312057c0a483710212020408ec14f086a007a02cc10b034a1cac06786bf00c6005c14182ff029201ac14b82b7009608dc1b8818900b2047405180a1040e07ec3b6410b834a1afc03181490e56058c085806b056e08da085c1a50e56033c35f801702920ac428f851b0216038c04081090359042e14182ff02c6057c0b081a50e56033c35f801702920b24084810b054a0dc4200841d01490b2600f872b019e005c158851b0a3e0b120d2c391071e1cac0678017034a0ac428d8081003e12cc16482d8834b0e14366838f06ae1cac06786bf00c6005c141814900d61c94340804b0b62038c9f080a30c7618f40d284ad19a9069600f843505c50476395840123360a6a067c38b038d018e00b82830e5616240c6828d02c60bdc46f81c7071629ea00bc28305fe0fc41fd80170b12) (ReplayFast.packedGroup 6 0x43947f294e90f321f242c09139031e1e4c87786092c0e437415182a705a6047a00ac00321ca00440bc88d5000643946e1814921de012c304810101c500460f0800380221cac3808003006a09cc0558015003a01dc78d826a803b000c0558015004a004437297da802b0054008872b00861bf435486ab006a0fec00e800300aa01ac12a8f250cae10d452684bd148901ae00180ab0b0a004c00184350cb65e8202ac01500221cac02186fd0d521aac01a83fb003a000c1378f3b1e5210d42c28a450976291a00ac0110e56010c37e86ab002a01540358f3b02d205e477696391db101ae32b8015006a004439580430dfa1aa435583fb04e61b94035883f2c7208cc18c80f702dd01ae00180ab02ee3b2202ac0110e56010c37e86ab0006005405586e5004a5f6c80396390735010e0358003006a004425b84b50dba0fec00e84350086291c526873b14a5010e03b806b086a00d4001801d002200a425884b50dba010c05583fb07ee09cc02a80750572021427f850d13a6017c081823f1daa3fd4063923a80eb0044372808300fe03fc03a4055800600d400884b7096a007436e804302920f941fd872b057a01548a5809d03ea017c0ad93df02c501de0358003003a12dc25a94b28087000c25a84b7143d00d60298015006a01dc008872b187a010a03bc053000600740088191096a12dc035843516a255f45a5403580220374364401d8e56004400a800307e60fb41f883db003a00d403b86a9096a12dc029815b0aee0f2404b95d724da07f203bd4d7041a03d4053403580220fc41f680150e561b7406680a2803b00441f883ed0e5600541a68095070e014c10686a90dfa1b740214015802a01ac08a80110e56012c03d8245003a09ec054401b80a6005e00d80352b810056025805302c2023400a8077002e02c40218003022a004439580dd0dfa015436f8029013607c431f83fd00d60794127812301c2041203bc01500221cac3dc403585ce104a00dcad1158a0b7c5634015811a05840018017022a004439586710d561ab435083fd002a02948cd8367058e065400d8035014e16240f8805f00ee02a2052c003022a029425f807b122a01aa052c28716aa2e2c3a78b86802b05840b1801506ed02360b0801700220fb40468163012e1aac0818389019e005600d8015020d025e395800300221bf436e84b700861054052408d8e5600441ed8161011a02540ad408d80220f6c0b081590eba010e00184b5096e0f2200bc0030156004c06980db0022005c32e808d086a042417887e30f2a044402194b9012d010e00b80af01a61974073801101b6023421a810905e21f8c3ca811100861f5c1084111822212247954111aaa652e4871408d8cba034c00b80af01ce044413c82750119010e00185830085023677d808d1df9010e38480431649044607380110dca556414581110b0641da088c28b20ee0544838410995ce0fc456440db802e02bc00184bd0976004c1228109091a036a084c1290021041602580530452019c5638ad70e7a2b42067c0cf000503fe012815681cf1cac0089805002e053401b802301b6091458a80eb0b0a161a067c72b019d0376008872b2349033e1a693b1014d02be025872b0022461c8d782a100ba008c82f80170153014c13b4097aaa62a7482d401780f60452008c011002e0e1c39581d900c60452048c05305d5023e06780a6810b093c1bc4017800602ac008872b096a12dc2588029012e575c12782cf0046005c041865b086a300c2eb8c06810704140be80a8802f000c05584b1002212d425b8097049e0b3c011872b2bae00a400b8233086a020c0738105031e0094042879b0f2e1fa48f880910caa02a42c2808f17ee02bc8768641019f0a9c02982e8815f121422d82ef02e25e7c8174091800602ac011843517f653f40e090f51b064382041c003015612c400884b5096e025c12782cf004608cc01484350e56575c00b82670cb63034601861701ba01d66128f24802f000c395801703163b8c25a8325000602ac008872b148e29443a18747149e2934aeb824f097a292452585d7019d005e00184b5002d00fe0d183650611005e1ba80170022000c39580ab007e12dc04b406386ca0d5c0d1403f871e1b440d1867106ca1c9200bc01100061cac03a80910d7e0e3c36886750d4a02ac25e824f03ee01ec0d182cf007e016c10f84f92d6a55e42924011800602ac00880630006034c00b8083164e1d443a78b0f097e2c8a041c0030e8a1d243a597dd1641005e031800315e22bcc3a0874315de12fc57540118106004400b85890aed020e058811500c6000c395841b060e042425a80af010603fc08880672b3504460318b0f0e822c3207fc1ff13dd02be03180ff015e1d343a38b2700ce27ea057c06301fe02bc3a18b2100ce27da041c2471841004608a80110106021e0a38f248107004400b805308520454009808321c2554c3cd87e9036a43d415182a70cba0bb2041c42904b5004608a80130022020c0128053010e1e643e4879b0fd21614beb817d01de045c87d40ef80a606d2041c1431e4d0046077805308520454009852d0022020c02e81111e523ccc229802b0cba0482088c11502221f8c069816e82231bac32d9396810710a400b81150e56076c02981110502029c16882a70106196c37580f72459020e029800300c6)))) (q (q (ReplayFast.packedGroup 6 0x84b5380c50e261a34b6382050406447c1ff853f1dc6062c0b58a2c804f1f7c0138f3322c23c8a013c82723e2064cadd92748033006c2c784290eea1b2c3b8974f000e052400c96cd0e260c6c34681e302cd0066214800d034e008c00b82f9003605242c7974f06120064154804a80330524214858f2e9e0c2400396cf001a069c01182f90132005c00d87750d961dc45ab8027003200d432087290d020aea01ac42915c2267c0604027800e0204010401b8852163c00681a700461dd412785990036009c1b5919d048a005401a8016803700340d380230852163c3ba824f0b321dc438a95cf003600d6003804b007a0352013c4290b1e5d3c0a48309001a069c0118775049e0be404c8599000e05ccb5a8245002a012c00b401585ae0b94571400d8b1e001c0a4842900ba12341bc8323006e307c27b84f10156003436586cf049e46840088bf9002a1dc49ac80270546109c0d9805305125ad4a1881d5002e0c2a013c42522cd00562148149000e163c2468379006e0c8c278800d0d9e00445fc86cb2342307c055824f0a1a13dcba7801506ca009c04e805f00a6095c009804d039610e2013c3790b96493c003842900a6004c00b83f707f625ac025401580ba001c0a4842906e2459c2e281730df25ad40ea811b002e004a008c28f1e4100363b9877515261b741518427297e073c10a90b70e05001e00a8011006a003c219842d000e3ca47688027025a3c5479280d31d92003c32c800d06f20c8c2468037009216f427380431e4e01a4795852d094e363400580792ded01263c388370f1e21ec792800f091a00dc02180339e4e3cac2c0810e801b003c32c8ed1004e04b479280d31d920874791865f08aa064c02484870f121e3c3c3886700e61fa4019800d00de035c34f84d300d6079c2d4807b08a22c52035ccd719b63c9400783350f06494c0ee86e90cd900ce007865919ae336c792831705d61824929913f0eee1694374859f017202d4b644007802a034c01a800f085610b42198ec9004a00cc03594b70f2e47c43d8819300ee3f6c6d0812d00d2001c86c406ba1aa05ec8704033802a00940698035001e10ac21684331d9200cc7ee8da51b5204b497290e10f2e47c43d88069000f0024003956d198230b412f80d68067005401a800f085a00cc008806b01a6003c2c78323091a00dc09b8fe10a7e13dc02190e7025a43b42c08653161655e44f5406b802a00d47648025296e1e5c3d880770f321f2400782930cb201ac08f807500f30a9c1ca4077a0ae347a03acd23006e44e42c08dae80d700d40078293002a196408f82a70546063c0698025296e1e5c8f8842d002201940238069243204b42408fd100863f8a023c293004a52dc3cb91f10f361f6c8ff842b085a00240038047239e02cc401918b073e53aa032c2930cb2587202ac6e906a5010e19184f10b1e052432f8214806b00cc00a8429091200a2019c0110b1e004400a8033006a005400f80550086099479d40558912586411582411fe500d60088015003e00cca1980d30912010c4a09619006a3faa021c01509123b6406181a1078212347694035802201741bc848d053e08b40cc837a8067163c0168ec9003e034c0198ed11e5204b432c8035043a197c48682f5119900d6191848d053200dc2738199031e3c9c1188d8c8067007c01292e50f361e5c3f491f1032600cc1498137183e4362019c0250326034c00f803321b23f6c32c812d05d605540344033853e307c1538649023d00b600f8f2521c20a4c32c817b023e088486a4015800600b400a80ab00a2028416681a7002210a42c78219098206640a980310066143428c81230ec61d7c0a5804b12462484497891f052a24b2019c1a7015608640088051059a028400a858f0982054c0af8149005a0664018813f22ce536c03240318156086426081a70216536c1c781b90a560de4129402d802200760a4858f0432038c337867d09ca0f7200ac011000602ac02882c3043202dc117807c8023000c0a48011002a00b402880ab19f600740018f3f19f63b7405580510142069c0a4824b1d0a12040a0803b021900b600180151dba004400a800328663cfa00ac0030022065c00a824b005a54043cc91590f2e1f7c3d88793225e05f4215842d086601e401a803122c24002018c003032e54043cb87b123e205f4018905709b2472c09695290066035c5308007016a1a740348335046a1fb43fb80371bb900d6001824b0292014405582c303122354025803502da352407140358006052469880e2805b000c0a48ff71bde00dc87c952900a202ac00ec0e3058602da00ac003002200548878003032e0a4ca058ff6802b000c0cb8d9b2a0240043cd829323fe45940018609200100460018f2d0022005412581e1006900560018fe5002202ac7968037017d004600180111e5a06242148015049606340c181950b1201e42ba82910a16094200ac00321ca3f94796819729d21e6c3f48dc30292160400a8051034e038c05082a720c6063c14591ad024e042c11982d305d5005600190e50b023f94796819729d21e643e4879723e200b40969139031e0284020806905c20072008c0031e5a000c7f290e529d21e4c89780110496162401b90dd002a000c872817911be0a340e1933920510056a3e80aa8023000c7f28011002a00d6055801d8006) (q (ReplayFast.packedGroup 6 0x30c136401981a6006400d90e908763c9a00dc02b0362030c3c493af1e81006686f80c3220d002e0038001001a197c00980150c92034c00b800b08763c940618f3a8017001c000800d0cbe004c00a858f002e12f42148581001600642448c010411006629680010026005c79493451e46066c1bc400b81a60094a5b817d0f261e5c10591f1026e01a400596d8802f0064012801b296e05f400b87970416063c8f882a302ea436a00dd0e30186443200bc581002d006679580c31e8d005e0be820b235a0a4c8764015802e06fc0e281cb000e0004095812f024e00342c780cb029210a4216842b003612f400c8d89003e068c031807b002a093c02d8217043e0c240f3803d0ec61d7c01096cf0aaa00d416b803f009201343f68333178a2cfc5ec85d71795013600188a50fee0c74335870f17a101260018c6318c22f34af387f10da900fe35c86bb18c500d65c78ba5063a0ccc35d913c803f10a4003858f001a049c0e581c5037e005c21680010036006425e8a33003e2b740338b98803f003425e842b085a06fc0e58007000204ac09781270cbe163c065842905b65efc57b8ae50132007c2958b0d019203e41d185e122422c2200fc003063a1d8c3af8b0f1622579c35c87ed114a1fdc15994ce803724d408997c28033000425e80190a56006c1a1807b05aa0fd4519401ba8621fcc00d82d5146607ec072802101325efc54f401ba862068c5dc834b03f2016c6c982fb144d006607e80e901f628cc11181a2802f072c093858f000e000421486cf002e0e4c19e83410026074c16a40178d9e0d5c1ad800d0cbe001c000838100f600f400a801f004612f402e803717f20a8ca6981b2802b0034003800100f606fc0e281cb024e163c065801b097a14ac00a8073175229a455c82d7019202641008b6c802b06fc0e281cb154628f45c7809901920b5c1008b3e801b163c0038001019610a40068023002e04f4367877500320b7c01a8015070200fc0e58ba900e62e3a01fc9cf00e6272a01ac00700020034011801905ce0b942c78429002e1b3c3ba813d085a5d3c0658035007e07240e1804d00922674035822880930e040398048809b26cc04e88ce809326a404e88c4807f00d4003813d06ae0004065804913da0e0403989d4806b0d5c00380010196072c0df80490702006c04e8ab900e62a8a00dc97900e6251200cc007002e04f42c780190036072c0df805e803727ac46681c3013a26c200cc58f0852005c3678775000e04f4000800d0046032c00a80770702072c4eb807313ed005e0038001001a008c214858f2e9e052400c8017009a00d43b9824f00c6068c03d805b06d6087cb5a81730aaa00fc00d82d700e201bc0e581c516d646e4533406f80de27ac0e489a280e314342b9406f81be062c1fd89c880372e9c0e481cb003500fe0f3842b085a10cc06582e505be00fc0e481cb00e201bc03a80df138101be16f81e7085610b421980cb215601e4199806f01be272a03cc0030fda2294329871080e328e406f89d0807f000c5d58b33174a42ac31288f1171d00d60038017009a0064000800d004610b42c780cb0eb600fc038807905ca0b7c01a8ba9166601cc8558b8e806b001c00080cb039600d459c89c100e603b45964079800e032c0008071085a01dc0e5803500f20b5c5da89cd00e603b45c8407981962e0c4e4807301da2d0201ac66902c200d203bcc65174e01cc16b8bcf21562daa038c071215601d403b81c9174e0b5c5b54077946a0b5c516407585ca0b7c51081c9166501c603882df00de01cc5d481c9146d01c60388073179e072451f407380060ce40f3807a807f10a40038017009a00042c7974f029200fa038ca7d03923192037cb8f039228ba026c1f70001005e00c80070002003401184290b1e5d3c0a480170ee6005421280490392070c0e5804d00de027404f807300e101be0e481c3009a001c0a4842911da01bc04d807381be089c9ef406ba70600d2026c4290db6027450582e713f900d601a8000802b001c000800d004610b42c78429002900d61fd806a802f00640038001001a008c216858f0852013400ac0350392070c0e58a11134219a403583fb002e0b8400a406b83160b2c05d858101a2082c859404d800e000400680230b1e10a4039806b039606fc02640738032001c000800d004610b42c78429013a01cc02681bb00a600a4244807505ce09a485e8a1680eb2dac12b8a6680e7027400c80070002003401184290392070c0298029091201cc54d8257141501ce21682e704d227f41fd8a8880df072c0e180728033001c000800d004600640fb84290b1e1dc421287752e9e001c0a48433085a01240e481c3039601ac04d809d00de01ce4d882e7134901be00180cb27be146411380e101be28144ff8a0d0a861372035d5950a4201c2000c0ab00010126024804d809a0b9c02fc977013a2ada026ca91013a241a024c007029210a40df81bb04264f7c02d822701be285c1738a668033163c2148771001a069c0118019084e018c4d081c3006b00d417382df15b900d65d382db1615006600681a70046163c214974f000e0524184801905ae0b84172893b002a2e9c04c81a30392072c10f801b946a037c4e6401980360524214858f2e9e0c2400681a7004610b43ba86cb0ee2001c00c81a300f6016c10f803d2d6a) (ReplayFast.packedGroup 6 0x5600680132b2a002a006c007043100262c7800a80030004009815e800700040ca801a8003004c01180070032006c00582190002565400e800302a50016004800700260014161800d007600e4001400d800e001410c800b0032001c00d80130b1a489c02a4005801a00cc003801b0032004c0c08f271e8233a4002971900a90016003800d1e823c9c0c08005007600e477e85651dad00360058013000e006c00c8005001a003c66e8f290b1e0864000804f033200c4b248ef708a2012411e8581160d0036005800700220074005804b00a600142c784512fe216045b340058016004c00380051e7a197cc0d80331e4a06ac79d400b800e00040058017001a011c0228015007a1594014400b800e005c005804e802f001c0068011003e013c00b80352a0a009a00fc013000e086402c80130096014c01f4011800e0002006c00d000e00ac00f804f0021007e01b80330026001c0168047005e0a2c045879b0f321fa43e48025003e049c119810a805b05f40164037831e006a019c2a70031008e00480130599006e00480130141006600381a68027001c055400980a2001e00d801300460024003800d0342006200dc0430066004c791801b0cbe015a00dc013008600cc79180570026008c0048033062e182400d80370026008c004804300661964791805b0fc61f8443396070c3a3c9c37297788037016c2c780430066034c00980230012196402e8317008218247918441034607dc112801b0c8a1f8438a96071e4d01065858ad100820fc41f78b230a8e287202ec03303d6010c78a8013004600dc00980230012196402d8bb10fc5010e009805f004500ce0bb8008802700cc00940378012034c32c801a8067014c02e804300be016c0048379006e16f4069819d00361f8441b88530065017e003800880870024003800900ba016c2468379006e16f4069819d0036003479387e3008614b42c0923724623c5202ec6590011016e0048013000e021a02bc17f1e55001e003825a80ab05240a0404f8292038a001c003016d01360a491668093052409940478006065a022c0031e9101060038aee807f001c48d403d80063cfa01ac0031bdd00b600190e48057000c6e1402980063b72013c0031a61009600381cc8043001c176401f800e0ba200dc00705e100660018f36802f000c079401580063c0a008c00320c500360018f2c8017000c67d4009801603bc00180070022440c005800d21ea008cb11879723e21e6c3f4817d028a12240698009275250cc10593b9218248648338feb024e1674267804100a606dc17486490ca60a9caca9101014e013c00b80288023001c0058013002200543298053036d004600180070016004c00680d300ba0044887962302fa1e6c3cc87e90f9200dc047824b031e518a008c00b001a12240084017882a5b3c00b9671133d005e13c81ef06b20e1c1c5837f01b252c402540118292197c2c7848d183e010c0149783066e004486082f307164a9200ac0030016003424480d3221a44540be820b2182163c2468379006e049c26791110a5616041278af6801b001c005800f21c2034c00690d900ba00dc87394b902fa16043cd87990fd21f240e8818f011d003600583170369002e006826f1e52002c0018007002a0de42468f490b1e3cec7a0858101a62bdc1128134802b1224794400d84de3ca401b800b9e66034c02b80530006001c794802b1e92034c0c9819f0f1e1e1c7a387e910460bc417485d30015002600380d30046120401280ef21b243d4b1193a9286605f43cd879720ce3fac10587e923e2049c036804100a60bc41748653054e4404053818f00124874b94853e8013000c003802301a600247948f491e6600ac02b819300c2174c3c787870fd2208c174800b90720a9ca66400981a6008cbe683a10ede47d43cd879721b2373c87a8dd3001201143ed87df1862082cad2845f0b4204bc26882ab0c2209c41cc8882800f000c003800100160c940068015007a0d0c00b8323006e024c1258019004a443c05697b1207e160426782ac8033000c005800d1e91005e001800b001a3d24003800b001a00040128017296e1e5c8f881930006440a00bc003001a002c8874015801a001c00580030002005478180031e5a11fc0cb4015800643bc001801502fa41f43db8000802b000c0cb800121ca5514839400d8006001c0058197000219640068f2d0342098c0ce400d8006002c0cb8659000e0004069842b0866009414992dd02f6481c3cd87930f2e1e6415391ff106e47c43ef91592ba245848728dc11b7a43740be8323006e0a8c273824b031e160429687c1041e24e403280550ace1a6424b80470e1a3e0c45488ab0b3e220c3d6821b0179002e00a80070002034c00582a7001a197c0098649240e02443f187e10fca2064429802722c20de401b8f2b0b7a50ec793401580160a9c0038001001a197c324858f026e0054029811e802b0004244802b01a63d1c79d819f1e66123401b8f410b022bdc03183108017001c000800d0cbe004c216858f002a002c14f81390c92007c061801b005a006401085b7002d0086061801b112200642c089748017001c000800d0cbe004c00a842d0c92002c00c80370036007e09b802b03621e243c38795104603c4a5b8f47033e3cca00dc0c300363cac7928f151e460b1ca9d93448037))) (q (ReplayFast.packedGroup 2 0x660be8004800300040048b72802700dc0098024802f002c02540158066005c010400781120012001c00300160064a6d80148003000c0118001009a0062001c003000e04fa009c1270005002600584508007002c0038003002600240088030802f192400a400b8022001c00e800a8027003400981990015) (q (ReplayFast.packedGroup 1 0x600b8053001200042f28002800f014c007800d000e1e6c3f480148017002c075400d80223b22002d50100090026004800d16b1000e00180091599) (ReplayFast.packedGroup 0 0x380010016001400c91ab0025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38033 : (runProg 6 (evenMask 217) (s38033,get4 s38033 0) p38033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h80 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38033 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R Z7291 u118 118),(R u1 Z3 1)⟩,⟨Z921,Z5062,Z921,Z921⟩,⟨Z1549,Z5737,Z1549,Z1549⟩,⟨(R u52 Z2672 52),(R Z6706 u118 118),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z192,Z3833,Z7634,Z192⟩,⟨(R u21 Z1102 21),Z5189,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1818,Z5865,Z1818,Z1818⟩,⟨(R u121 Z2939 121),(R Z6836 u118 118),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z507,(R Z4785 u8 8),(R Z7794 u118 118),Z507⟩,⟨Z1237,Z5380,Z1237,Z1237⟩,⟨(R u108 Z2253 108),Z6122,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z6957 u70 70),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z688,(R Z4890 u8 8),Z688,Z688⟩,⟨(R u91 Z1422 91),Z5502,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u16 Z2439 16),Z6490,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3337,(R Z7125 u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3641,(R (R Z7356 u98 98) u110 110),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z967 91),Z5088,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1592 91),Z5770,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2779 u38 38),(R Z6730 u70 70),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3875,(R (R Z7675 u110 110) u118 118),(R (R Z348 u69 69) u103 103)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z5231,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u37 Z1969 37),(R Z5992 u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2973 121),(R Z6872 u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4805 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5412,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2269 108),(R Z6194 u98 98),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3258,(R Z6991 u70 70),Z3258,Z3258⟩⟩,⟨⟨Z761,Z4914,Z761,Z761⟩,⟨Z1476,Z5548,Z1476,Z1476⟩,⟨(R u52 Z2544 52),(R Z6535 u98 98),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3384,(R Z7162 u110 110),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z7501,Z88⟩,⟨Z1006,Z5134,Z1006,Z1006⟩,⟨Z1645,Z5787,Z1645,Z1645⟩,⟨(R (R Z2855 u103 103) u117 117),(R Z6758 u110 110),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4735 u8 8),Z7704,(R u65 Z434 65)⟩,⟨Z1181,Z5308,Z1181,Z1181⟩,⟨(R u104 (R Z2062 u103 103) 104),(R Z6034 u70 70),(R u104 (R Z2062 u103 103) 104),(R u104 (R Z2062 u103 103) 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6896 u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4827 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1347,Z5439,Z1347,Z1347⟩,⟨Z2339,(R Z6284 u118 118),Z2339,Z2339⟩,⟨Z3275,(R (R Z7028 u70 70) u118 118),Z3275,Z3275⟩⟩,⟨⟨(R u16 Z784 16),Z4952,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1512,Z5602,Z1512,Z1512⟩,⟨Z2613,(R Z6567 u98 98),Z2613,Z2613⟩,⟨Z3447,Z7227,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R Z7529 u98 98),(R u65 Z130 65)⟩,⟨(R Z1041 u116 116),Z5159,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1734 u38 38),Z5845,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2894,Z6797,Z2894,Z2894⟩⟩,⟨⟨Z488,(R Z4762 u8 8),(R (R (R Z7756 u98 98) u110 110) u118 118),Z488⟩,⟨Z1212,Z5335,Z1212,Z1212⟩,⟨(R u108 Z2147 108),(R Z6068 u70 70),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z3144 121),(R Z6920 u70 70),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z671,(R Z4860 u8 8),Z671,Z671⟩,⟨(R u91 Z1384 91),Z5471,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2402,Z6398,Z2402,Z2402⟩,⟨Z3297,(R Z7062 u110 110),Z3297,Z3297⟩⟩,⟨⟨(R u65 Z866 65),Z5010,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1533,Z5710,Z1533,Z1533⟩,⟨(R u52 Z2655 52),(R Z6654 u110 110),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3545,(R (R Z7254 u98 98) u118 118),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3603,Z7318,(R u1 Z10 1)⟩,⟨Z927,Z5067,Z927,Z927⟩,⟨Z1553,Z5744,Z1553,Z1553⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6713 u70 70),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3840,(R Z7643 u98 98),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1106,Z5193,Z1106,Z1106⟩,⟨(R u52 Z1834 52),Z5872,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2943 121),(R (R Z6842 u98 98) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z511,(R Z4793 u8 8),(R Z7835 u110 110),Z511⟩,⟨Z1243,Z5398,Z1243,Z1243⟩,⟨(R u108 Z2257 108),(R Z6132 u98 98),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3219,(R Z6973 u70 70),Z3219,Z3219⟩⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),(R Z4894 u8 8),(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨(R u91 Z1426 91),Z5506,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6498,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3352,(R Z7132 u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R Z7361 u98 98),(R u1 Z38 1)⟩,⟨(R u91 Z977 91),Z5096,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1606,Z5774,Z1606,Z1606⟩,⟨Z2815,Z6737,Z2815,Z2815⟩⟩,⟨⟨Z385,Z3882,Z7680,Z385⟩,⟨(R u21 Z1149 21),Z5261,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1973 37),Z6009,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2977 121),Z6877,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4809 u8 8),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5416,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2274 108),(R Z6222 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3263,(R (R (R Z6998 u70 70) u98 98) u118 118),Z3263,Z3263⟩⟩,⟨⟨Z766,Z4924,Z766,Z766⟩,⟨Z1496,Z5569,Z1496,Z1496⟩,⟨(R u52 Z2554 52),(R (R Z6547 u98 98) u110 110),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3390,(R Z7171 u118 118),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3743,(R Z7509 u118 118),(R u1 Z92 1)⟩,⟨Z1016,Z5142,Z1016,Z1016⟩,⟨Z1654,Z5800,Z1654,Z1654⟩,⟨Z2859,Z6763,Z2859,Z2859⟩⟩,⟨⟨Z455,(R Z4741 u8 8),(R Z7722 u110 110),Z455⟩,⟨Z1193,Z5317,Z1193,Z1193⟩,⟨(R u121 Z2100 121),(R Z6048 u70 70),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z3075 u44 44),(R Z6901 u70 70),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4836 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1354,Z5454,Z1354,Z1354⟩,⟨Z2348,Z6292,Z2348,Z2348⟩,⟨Z3279,(R (R Z7035 u70 70) u118 118),Z3279,Z3279⟩⟩,⟨⟨(R u16 Z793 16),Z4962,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1516,Z5616,Z1516,Z1516⟩,⟨(R Z2641 u116 116),(R Z6579 u110 110),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3472,Z7233,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3813,Z7537,(R Z162 u8 8)⟩,⟨(R u21 Z1057 21),Z5175,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1773,Z5849,Z1773,Z1773⟩,⟨(R u57 Z2924 57),Z6818,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z495,(R Z4766 u8 8),(R Z7761 u98 98),Z495⟩,⟨(R Z1222 u8 8),Z5364,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2181,(R Z6084 u70 70),Z2181,Z2181⟩,⟨Z3166,(R (R Z6926 u70 70) u110 110),Z3166,Z3166⟩⟩,⟨⟨(R u16 Z675 16),(R Z4865 u8 8),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1389 91),Z5489,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2406,(R Z6454 u98 98),Z2406,Z2406⟩,⟨Z3309,(R Z7089 u110 110),Z3309,Z3309⟩⟩,⟨⟨Z894,Z5023,Z894,Z894⟩,⟨Z1537,Z5714,Z1537,Z1537⟩,⟨(R u52 Z2659 52),(R Z6666 u110 110),(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3550,Z7260,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3616,(R Z7337 u110 110),(R u1 Z17 1)⟩,⟨Z933,Z5074,Z933,Z933⟩,⟨(R u27 Z1565 27),Z5750,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6719 u70 70),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3859,(R Z7650 u98 98),(R (R Z322 u5 5) u8 8)⟩,⟨Z1110,Z5201,Z1110,Z1110⟩,⟨(R u108 Z1853 108),Z5958,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2948 57),(R Z6847 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4797 u8 8),(R Z7846 u118 118),(R u27 Z522 27)⟩,⟨Z1248,Z5402,Z1248,Z1248⟩,⟨(R u108 Z2261 108),(R Z6157 u118 118),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3236,(R Z6980 u70 70),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z726 16),(R Z4899 u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1430 91),Z5517,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2488,Z6516,Z2488,Z2488⟩,⟨Z3359,(R Z7139 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,Z7368,(R u1 Z42 1)⟩,⟨Z985,Z5104,Z985,Z985⟩,⟨(R u16 Z1622 16),Z5778,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2829,Z6743,Z2829,Z2829⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z3979 u8 8),(R Z7688 u98 98),(R (R Z400 u70 70) u80 80)⟩,⟨Z1154,Z5273,Z1154,Z1154⟩,⟨(R u104 (R u102 Z2050 102) 104),(R Z6018 u118 118),(R u104 (R u102 Z2050 102) 104),(R u104 (R u102 Z2050 102) 104)⟩,⟨(R u121 Z2981 121),(R Z6884 u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4815 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1324,Z5421,Z1324,Z1324⟩,⟨(R u37 Z2284 37),Z6232,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3267,(R Z7004 u70 70),Z3267,Z3267⟩⟩,⟨⟨(R Z772 u80 80),Z4933,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1502,Z5578,Z1502,Z1502⟩,⟨(R (R (R Z2588 u98 98) u116 116) u118 118),(R Z6552 u98 98),(R (R (R Z2588 u98 98) u116 116) u118 118),(R (R (R Z2588 u98 98) u116 116) u118 118)⟩,⟨Z3415,Z7203,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3749,Z7517,(R u65 Z115 65)⟩,⟨Z1027,Z5146,Z1027,Z1027⟩,⟨(R Z1658 u80 80),Z5816,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u52 Z2864 52),Z6770,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z475,(R Z4751 u8 8),(R Z7730 u118 118),Z475⟩,⟨Z1199,Z5323,Z1199,Z1199⟩,⟨Z2122,(R Z6056 u70 70),Z2122,Z2122⟩,⟨(R Z3100 u116 116),(R (R Z6907 u70 70) u98 98),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z647,(R Z4849 u8 8),Z647,Z647⟩,⟨(R u27 Z1372 27),Z5461,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2354 u38 38),Z6366,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3283,(R Z7043 u98 98),Z3283,Z3283⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4978,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1521,Z5637,Z1521,Z1521⟩,⟨Z2646,(R Z6590 u118 118),Z2646,Z2646⟩,⟨Z3495,(R Z7238 u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3818,(R Z7555 u110 110),(R Z166 u8 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5180,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1789,Z5853,Z1789,Z1789⟩,⟨(R u121 Z2931 121),Z6824,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z499,(R Z4773 u8 8),(R Z7768 u98 98),Z499⟩,⟨(R Z1227 u8 8),Z5370,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2198 108),(R (R Z6092 u70 70) u118 118),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3175,(R Z6931 u70 70),Z3175,Z3175⟩⟩,⟨⟨Z680,(R Z4882 u8 8),Z680,Z680⟩,⟨(R u91 Z1393 91),Z5493,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2427,(R Z6470 u110 110),Z2427,Z2427⟩,⟨Z3314,Z7109,Z3314,Z3314⟩⟩,⟨⟨Z907,Z5042,Z907,Z907⟩,⟨Z1541,Z5723,Z1541,Z1541⟩,⟨(R u52 Z2663 52),(R Z6678 u118 118),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3566,(R Z7278 u110 110),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7342,(R u65 Z22 65)⟩,⟨(R u27 Z945 27),Z5082,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1585 91),Z5760,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2774 u38 38),(R (R Z6725 u70 70) u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z331,Z3866,(R Z7657 u118 118),Z331⟩,⟨Z1114,Z5216,Z1114,Z1114⟩,⟨(R u37 Z1882 37),Z5982,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 Z2952 57),Z6854,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4801 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1252,Z5407,Z1252,Z1252⟩,⟨(R u108 Z2265 108),Z6162,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3247,(R (R Z6986 u70 70) u110 110),Z3247,Z3247⟩⟩,⟨⟨(R u16 Z732 16),(R Z4903 u8 8),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u21 Z1456 21),Z5544,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u121 Z2529 121),Z6526,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3376,Z7144,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R Z7389 u118 118),(R u65 Z63 65)⟩,⟨(R u52 Z999 52),Z5114,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1634,Z5783,Z1634,Z1634⟩,⟨Z2839,Z6750,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z415 1),Z4563,(R Z7696 u98 98),(R u1 Z415 1)⟩,⟨Z1158,Z5295,Z1158,Z1158⟩,⟨(R u104 Z2054 104),Z6022,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6890 u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z605,(R Z4821 u8 8),Z605,Z605⟩,⟨Z1331,Z5428,Z1331,Z1331⟩,⟨(R u37 Z2296 37),Z6258,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3271,(R (R Z7022 u70 70) u110 110),Z3271,Z3271⟩⟩,⟨⟨(R u16 Z778 16),Z4945,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1507,Z5587,Z1507,Z1507⟩,⟨(R (R Z2592 u98 98) u118 118),(R Z6562 u98 98),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,⟨Z3437,Z7210,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3755,(R Z7522 u98 98),(R u65 Z125 65)⟩,⟨(R Z1037 u116 116),Z5153,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5841,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2872 52),Z6777,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z482,(R Z4757 u8 8),(R (R Z7738 u98 98) u118 118),Z482⟩,⟨Z1205,Z5329,Z1205,Z1205⟩,⟨Z2135,(R (R Z6062 u70 70) u98 98),Z2135,Z2135⟩,⟨(R u57 Z3112 57),(R (R Z6914 u70 70) u118 118),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z4856 u8 8),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1380 91),Z5467,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2389,(R Z6389 u118 118),Z2389,Z2389⟩,⟨Z3289,(R Z7050 u118 118),Z3289,Z3289⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5002,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1529,Z5671,Z1529,Z1529⟩,⟨(R u52 Z2651 52),Z6594,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3521,Z7247,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z188,Z3823,Z7560,Z188⟩,⟨(R u21 Z1098 21),Z5185,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5860,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u121 Z2935 121),(R Z6829 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z503,(R Z4778 u8 8),(R Z7786 u110 110),Z503⟩,⟨Z1232,Z5376,Z1232,Z1232⟩,⟨Z2222,(R Z6098 u70 70),Z2222,Z2222⟩,⟨Z3188,(R Z6950 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R u16 Z684 16),(R Z4886 u8 8),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u27 Z1400 27),Z5497,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2433 u103 103),(R Z6482 u118 118),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3319,Z7116,Z3319,Z3319⟩⟩,⟨⟨Z911,Z5052,Z911,Z911⟩,⟨Z1545,Z5733,Z1545,Z1545⟩,⟨(R u52 Z2667 52),Z6686,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3574,(R Z7284 u118 118),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,Z7292,(R u1 Z5 1)⟩,⟨Z922,Z5063,Z922,Z922⟩,⟨Z1550,Z5739,Z1550,Z1550⟩,⟨(R u37 Z2703 37),(R Z6708 u118 118),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z193,Z3835,(R Z7637 u110 110),Z193⟩,⟨(R u21 Z1103 21),Z5190,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u52 Z1821 52),Z5869,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2940 121),Z6837,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z508,(R Z4788 u8 8),(R Z7795 u118 118),Z508⟩,⟨Z1239,Z5381,Z1239,Z1239⟩,⟨(R u108 Z2254 108),(R Z6129 u98 98),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R (R Z3209 u110 110) u118 118),(R Z6958 u70 70),(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨Z689,(R Z4891 u8 8),Z689,Z689⟩,⟨(R u91 Z1423 91),Z5503,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u16 Z2445 16),Z6491,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3339,Z7127,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R Z7357 u98 98),Z35⟩,⟨(R u91 Z970 91),Z5090,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1596 91),Z5771,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2806,Z6731,Z2806,Z2806⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3879,(R Z7676 u110 110),(R (R Z349 u69 69) u103 103)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z5240,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R u37 Z1970 37),Z5994,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2974 121),(R Z6873 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4806 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5413,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2270 108),(R Z6195 u98 98),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3259,(R (R Z6992 u70 70) u98 98),Z3259,Z3259⟩⟩,⟨⟨Z763,Z4917,Z763,Z763⟩,⟨Z1483,Z5550,Z1483,Z1483⟩,⟨(R u52 Z2545 52),(R Z6536 u98 98),(R u52 Z2545 52),(R u52 Z2545 52)⟩,⟨Z3385,(R Z7164 u118 118),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R Z7502 u98 98),(R u1 Z89 1)⟩,⟨(R u52 Z1007 52),Z5138,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1647,Z5788,Z1647,Z1647⟩,⟨(R (R Z2856 u103 103) u117 117),Z6759,(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4736 u8 8),(R Z7718 u110 110),(R u65 Z437 65)⟩,⟨Z1182,Z5309,Z1182,Z1182⟩,⟨(R u57 Z2067 57),(R Z6038 u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6898 u70 70) u118 118),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z618,(R Z4828 u8 8),Z618,Z618⟩,⟨Z1350,Z5441,Z1350,Z1350⟩,⟨Z2341,Z6285,Z2341,Z2341⟩,⟨Z3276,(R Z7029 u70 70),Z3276,Z3276⟩⟩,⟨⟨(R u16 Z787 16),Z4955,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1513,Z5606,Z1513,Z1513⟩,⟨Z2632,(R Z6568 u98 98),Z2632,Z2632⟩,⟨Z3449,(R Z7228 u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z141,Z3799,(R Z7530 u98 98),Z141⟩,⟨(R u21 Z1044 21),Z5160,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1735 u38 38),Z5846,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u104 Z2895 104),(R Z6800 u110 110),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z489,(R Z4763 u8 8),(R (R Z7757 u98 98) u110 110),Z489⟩,⟨Z1214,Z5336,Z1214,Z1214⟩,⟨(R u108 Z2159 108),(R (R Z6078 u70 70) u110 110),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R (R Z3155 u109 109) u117 117),(R Z6921 u70 70),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R u16 Z672 16),(R Z4861 u8 8),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1385 91),Z5472,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2403,Z6450,Z2403,Z2403⟩,⟨Z3301,(R Z7065 u118 118),Z3301,Z3301⟩⟩,⟨⟨(R u65 Z872 65),Z5014,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1534,Z5711,Z1534,Z1534⟩,⟨(R u52 Z2656 52),(R (R Z6662 u110 110) u118 118),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3546,(R Z7255 u98 98),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3604,Z7332,(R u1 Z11 1)⟩,⟨Z930,Z5069,Z930,Z930⟩,⟨(R u27 Z1554 27),Z5747,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2712 37),(R Z6714 u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3841,(R (R Z7646 u98 98) u110 110),(R (R Z272 u5 5) u38 38)⟩,⟨Z1107,Z5194,Z1107,Z1107⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5915 u98 98),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u121 Z2944 121),(R Z6843 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z512,(R Z4794 u8 8),(R Z7836 u110 110),Z512⟩,⟨Z1245,Z5399,Z1245,Z1245⟩,⟨(R u108 Z2258 108),Z6134,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3221,(R (R Z6976 u70 70) u110 110),Z3221,Z3221⟩⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),(R Z4895 u8 8),(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨(R u91 Z1427 91),Z5507,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2467 108),(R Z6510 u110 110),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3353,(R (R Z7134 u98 98) u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R Z7364 u110 110),(R u1 Z39 1)⟩,⟨(R u91 Z979 91),Z5097,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u16 Z1614 16),Z5775,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2824,(R Z6738 u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u104 Z386 104),Z3883,Z7681,(R u104 Z386 104)⟩,⟨(R u21 Z1150 21),Z5264,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1974 37),Z6010,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2978 121),(R Z6881 u118 118),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4810 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5417,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2275 108),(R Z6224 u118 118),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3264,(R (R Z6999 u70 70) u98 98),Z3264,Z3264⟩⟩,⟨⟨Z768,Z4926,Z768,Z768⟩,⟨(R Z1499 u85 85),Z5571,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u52 Z2555 52),(R (R Z6548 u98 98) u110 110),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3403,Z7172,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3745,Z7511,(R u1 Z99 1)⟩,⟨Z1018,Z5143,Z1018,Z1018⟩,⟨(R Z1655 u80 80),Z5805,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2860 52),Z6767,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z459,(R Z4744 u8 8),(R Z7724 u118 118),Z459⟩,⟨Z1194,Z5320,Z1194,Z1194⟩,⟨(R u121 Z2106 121),(R Z6053 u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u108 Z3090 108),(R Z6903 u70 70),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4838 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1355,Z5457,Z1355,Z1355⟩,⟨(R Z2350 u38 38),Z6354,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3280,(R Z7036 u70 70),Z3280,Z3280⟩⟩,⟨⟨(R u16 Z796 16),Z4966,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1518,Z5632,Z1518,Z1518⟩,⟨(R Z2642 u116 116),(R Z6580 u110 110),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3488,(R Z7235 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3814,Z7538,(R Z163 u8 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5176,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1786,Z5850,Z1786,Z1786⟩,⟨(R u57 Z2925 57),(R Z6819 u98 98),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z496,(R Z4767 u8 8),(R Z7762 u98 98),Z496⟩,⟨(R Z1224 u8 8),Z5366,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2188,(R (R Z6089 u70 70) u118 118),Z2188,Z2188⟩,⟨Z3172,(R Z6927 u70 70),Z3172,Z3172⟩⟩,⟨⟨Z676,(R Z4866 u8 8),Z676,Z676⟩,⟨(R u91 Z1390 91),Z5490,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2407,(R Z6455 u98 98),Z2407,Z2407⟩,⟨Z3311,(R Z7092 u118 118),Z3311,Z3311⟩⟩,⟨⟨Z901,Z5038,Z901,Z901⟩,⟨Z1538,Z5715,Z1538,Z1538⟩,⟨(R u52 Z2660 52),(R Z6667 u110 110),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3551,(R Z7262 u118 118),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3619,Z7338,(R (R u1 Z18 1) u5 5)⟩,⟨Z934,Z5077,Z934,Z934⟩,⟨(R u27 Z1570 27),Z5751,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2755,(R Z6720 u70 70),Z2755,Z2755⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3860,(R Z7651 u98 98),(R (R Z323 u5 5) u8 8)⟩,⟨Z1111,Z5204,Z1111,Z1111⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5960,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u57 Z2949 57),(R Z6850 u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4798 u8 8),(R Z7847 u118 118),(R u27 Z531 27)⟩,⟨Z1249,Z5403,Z1249,Z1249⟩,⟨(R u108 Z2262 108),(R Z6158 u118 118),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3240,(R Z6981 u70 70),Z3240,Z3240⟩⟩,⟨⟨(R u16 Z728 16),(R Z4900 u8 8),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1446,Z5532,Z1446,Z1446⟩,⟨(R u57 Z2493 57),(R Z6522 u118 118),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3372,Z7140,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,Z7369,(R u1 Z43 1)⟩,⟨Z989,Z5108,Z989,Z989⟩,⟨(R u16 Z1623 16),Z5779,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2830,(R Z6745 u118 118),Z2830,Z2830⟩⟩,⟨⟨Z406,(R Z4023 u8 8),(R (R Z7691 u98 98) u110 110),Z406⟩,⟨Z1155,Z5276,Z1155,Z1155⟩,⟨(R u104 (R u102 Z2051 102) 104),(R Z6019 u118 118),(R u104 (R u102 Z2051 102) 104),(R u104 (R u102 Z2051 102) 104)⟩,⟨(R u121 Z2982 121),(R Z6885 u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z593,(R Z4816 u8 8),Z593,Z593⟩,⟨Z1328,Z5424,Z1328,Z1328⟩,⟨(R u37 Z2285 37),Z6246,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3268,(R (R Z7006 u70 70) u118 118),Z3268,Z3268⟩⟩,⟨⟨(R Z773 u80 80),Z4934,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1503,Z5580,Z1503,Z1503⟩,⟨(R (R Z2589 u116 116) u118 118),(R (R Z6558 u98 98) u118 118),(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩,⟨Z3417,(R Z7205 u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3750,(R Z7519 u118 118),(R u65 Z116 65)⟩,⟨Z1029,Z5147,Z1029,Z1029⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5819,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2866 52),(R Z6773 u110 110),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z478,(R Z4752 u8 8),(R Z7731 u118 118),Z478⟩,⟨Z1201,Z5324,Z1201,Z1201⟩,⟨Z2124,(R Z6058 u70 70),Z2124,Z2124⟩,⟨Z3105,(R Z6908 u70 70),Z3105,Z3105⟩⟩,⟨⟨Z650,(R Z4852 u8 8),Z650,Z650⟩,⟨(R u27 Z1377 27),Z5462,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2355 u38 38),(R Z6377 u110 110),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3284,Z7044,Z3284,Z3284⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4980,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1524,Z5641,Z1524,Z1524⟩,⟨(R u52 Z2648 52),(R Z6591 u118 118),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3496,(R Z7242 u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3820,(R Z7556 u110 110),(R Z167 u8 8)⟩,⟨Z1095,Z5181,Z1095,Z1095⟩,⟨Z1791,Z5854,Z1791,Z1791⟩,⟨(R u121 Z2932 121),(R Z6826 u118 118),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z500,(R Z4774 u8 8),(R Z7782 u110 110),Z500⟩,⟨Z1228,Z5371,Z1228,Z1228⟩,⟨(R u108 Z2201 108),(R Z6093 u70 70),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3178,(R Z6947 u70 70),Z3178,Z3178⟩⟩,⟨⟨Z681,(R Z4883 u8 8),Z681,Z681⟩,⟨(R u27 Z1395 27),Z5494,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2429 u103 103) u109 109),(R Z6471 u110 110),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3315,(R Z7112 u110 110),Z3315,Z3315⟩⟩,⟨⟨Z908,Z5043,Z908,Z908⟩,⟨Z1542,Z5724,Z1542,Z1542⟩,⟨(R u52 Z2664 52),(R Z6680 u118 118),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3569,(R (R Z7280 u110 110) u118 118),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R Z7347 u110 110),(R u65 Z25 65)⟩,⟨(R u27 Z947 27),Z5083,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1586 91),Z5767,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2776 u38 38),(R Z6726 u70 70),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z332,Z3868,Z7658,Z332⟩,⟨Z1115,Z5218,Z1115,Z1115⟩,⟨(R u37 Z1883 37),Z5984,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z2953 57),Z6855,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4802 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1253,Z5408,Z1253,Z1253⟩,⟨(R u108 Z2266 108),Z6166,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3251,(R Z6987 u70 70),Z3251,Z3251⟩⟩,⟨⟨(R u16 Z733 16),Z4904,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u21 Z1461 21),Z5545,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R Z2537 u97 97) u117 117),Z6530,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3378,(R Z7158 u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,Z7390,(R u65 Z64 65)⟩,⟨Z1001,Z5116,Z1001,Z1001⟩,⟨Z1636,Z5784,Z1636,Z1636⟩,⟨Z2841,Z6752,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z417 1),Z4659,(R Z7699 u110 110),(R u1 Z417 1)⟩,⟨(R u21 Z1164 21),Z5297,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u104 Z2055 104),Z6024,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6891 u70 70) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4822 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1344,Z5431,Z1344,Z1344⟩,⟨Z2332,(R Z6270 u110 110),Z2332,Z2332⟩,⟨Z3272,(R (R (R Z7024 u70 70) u110 110) u118 118),Z3272,Z3272⟩⟩,⟨⟨(R u16 Z780 16),Z4946,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1509,Z5596,Z1509,Z1509⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),(R Z6564 u98 98),(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩,⟨Z3441,(R Z7212 u118 118),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R (R Z7525 u98 98) u110 110),(R u65 Z126 65)⟩,⟨(R Z1038 u116 116),Z5154,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1726,Z5842,Z1726,Z1726⟩,⟨Z2874,Z6778,Z2874,Z2874⟩⟩,⟨⟨Z484,(R Z4758 u8 8),(R Z7739 u98 98),Z484⟩,⟨Z1206,Z5330,Z1206,Z1206⟩,⟨Z2137,(R (R Z6063 u70 70) u98 98),Z2137,Z2137⟩,⟨(R u57 Z3116 57),(R Z6915 u70 70),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z4857 u8 8),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1381 91),Z5468,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2392,(R Z6390 u118 118),Z2392,Z2392⟩,⟨Z3291,Z7051,Z3291,Z3291⟩⟩,⟨⟨(R u1 Z840 1),Z5003,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1530,Z5696,Z1530,Z1530⟩,⟨(R u52 Z2652 52),Z6598,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3524,(R Z7248 u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z189,Z3824,(R Z7564 u118 118),Z189⟩,⟨(R u21 Z1099 21),Z5186,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5861,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u121 Z2936 121),Z6830,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z504,(R Z4780 u8 8),(R Z7788 u118 118),Z504⟩,⟨Z1234,Z5377,Z1234,Z1234⟩,⟨(R u108 Z2250 108),(R Z6100 u70 70),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3197,(R (R Z6953 u70 70) u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u16 Z685 16),(R Z4887 u8 8),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1401 27),Z5498,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2434 u103 103) u109 109),(R Z6484 u118 118),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3321,Z7117,Z3321,Z3321⟩⟩,⟨⟨Z914,Z5054,Z914,Z914⟩,⟨Z1546,Z5734,Z1546,Z1546⟩,⟨(R u52 Z2668 52),Z6688,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3575,Z7285,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3598,(R Z7310 u98 98),(R u1 Z6 1)⟩,⟨Z924,Z5064,Z924,Z924⟩,⟨Z1551,Z5741,Z1551,Z1551⟩,⟨(R u37 Z2706 37),Z6710,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3837,Z7638,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1104 21),Z5191,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1822,Z5870,Z1822,Z1822⟩,⟨(R u121 Z2941 121),Z6838,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z509,(R Z4789 u8 8),Z7796,Z509⟩,⟨Z1240,Z5393,Z1240,Z1240⟩,⟨(R u108 Z2255 108),(R Z6130 u98 98),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z6971 u70 70),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z691,(R Z4892 u8 8),Z691,Z691⟩,⟨(R u91 Z1424 91),Z5504,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u16 Z2451 16),Z6492,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3341,(R Z7128 u98 98),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R (R Z7359 u98 98) u118 118),(R u1 Z36 1)⟩,⟨(R u91 Z971 91),Z5092,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1597 91),Z5772,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2811,Z6732,Z2811,Z2811⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3880,(R Z7677 u110 110),(R (R Z350 u69 69) u103 103)⟩,⟨(R (R Z1147 u70 70) u118 118),Z5241,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u37 Z1971 37),Z5996,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2975 121),(R Z6875 u118 118),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z560,(R Z4807 u8 8),Z560,Z560⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5414,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2271 108),(R Z6210 u110 110),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3260,(R (R (R Z6995 u70 70) u98 98) u110 110),Z3260,Z3260⟩⟩,⟨⟨Z764,Z4921,Z764,Z764⟩,⟨(R Z1494 u85 85),Z5567,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u52 Z2552 52),(R (R Z6545 u98 98) u110 110),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3386,Z7166,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,Z7503,(R u1 Z90 1)⟩,⟨(R u52 Z1008 52),Z5139,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1650,Z5796,Z1650,Z1650⟩,⟨(R Z2857 u103 103),(R Z6761 u118 118),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4738 u8 8),(R (R Z7720 u110 110) u118 118),(R u65 Z441 65)⟩,⟨Z1183,Z5313,Z1183,Z1183⟩,⟨(R u57 Z2074 57),(R Z6040 u70 70),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6899 u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z628,(R Z4831 u8 8),Z628,Z628⟩,⟨Z1352,Z5443,Z1352,Z1352⟩,⟨Z2342,Z6286,Z2342,Z2342⟩,⟨Z3277,(R Z7030 u70 70),Z3277,Z3277⟩⟩,⟨⟨(R u16 Z789 16),Z4959,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1514,Z5610,Z1514,Z1514⟩,⟨Z2636,(R Z6577 u110 110),Z2636,Z2636⟩,⟨Z3469,Z7229,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z149,Z3810,(R Z7533 u110 110),Z149⟩,⟨(R u21 Z1046 21),Z5172,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z1737 u38 38),Z5847,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u104 Z2905 104),Z6801,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z491,(R Z4764 u8 8),(R (R Z7758 u98 98) u110 110),Z491⟩,⟨Z1216,Z5345,Z1216,Z1216⟩,⟨(R (R Z2168 u98 98) u110 110),(R (R Z6080 u70 70) u110 110),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨Z3158,(R (R Z6922 u70 70) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z673 16),(R Z4863 u8 8),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1387 91),Z5477,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2404,Z6452,Z2404,Z2404⟩,⟨Z3303,(R Z7085 u98 98),Z3303,Z3303⟩⟩,⟨⟨(R Z878 u85 85),Z5017,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1535,Z5712,Z1535,Z1535⟩,⟨(R u52 Z2657 52),(R (R Z6664 u110 110) u118 118),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3547,(R Z7256 u98 98),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R Z7333 u98 98),(R u1 Z15 1)⟩,⟨Z931,Z5071,Z931,Z931⟩,⟨(R u27 Z1558 27),Z5748,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6715 u70 70),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z300,Z3854,(R Z7647 u98 98),Z300⟩,⟨Z1108,Z5197,Z1108,Z1108⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5954 u70 70),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u121 Z2945 121),(R (R Z6845 u98 98) u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4795 u8 8),(R (R Z7840 u110 110) u118 118),(R u27 Z518 27)⟩,⟨Z1246,Z5400,Z1246,Z1246⟩,⟨(R u108 Z2259 108),(R Z6146 u110 110),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3233,(R Z6977 u70 70),Z3233,Z3233⟩⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),(R Z4896 u8 8),(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨(R u91 Z1428 91),Z5508,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u104 Z2469 104),(R Z6512 u110 110),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3355,(R Z7135 u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,Z7365,(R u1 Z40 1)⟩,⟨(R u91 Z980 91),Z5098,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u16 Z1620 16),Z5776,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2827,Z6739,Z2827,Z2827⟩⟩,⟨⟨(R u104 Z389 104),Z3887,(R Z7685 u118 118),(R u104 Z389 104)⟩,⟨(R u21 Z1151 21),Z5265,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u104 (R u102 Z2048 102) 104),Z6011,(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,⟨(R u121 Z2979 121),(R Z6882 u118 118),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4811 u8 8),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1307,Z5418,Z1307,Z1307⟩,⟨(R u37 Z2278 37),Z6225,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3265,(R (R Z7000 u70 70) u98 98),Z3265,Z3265⟩⟩,⟨⟨Z770,Z4927,Z770,Z770⟩,⟨Z1500,Z5572,Z1500,Z1500⟩,⟨(R u52 Z2557 52),(R Z6550 u98 98),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3410,(R Z7182 u110 110),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3746,Z7513,(R u1 Z100 1)⟩,⟨Z1021,Z5144,Z1021,Z1021⟩,⟨(R Z1656 u80 80),Z5812,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2861,Z6768,Z2861,Z2861⟩⟩,⟨⟨Z471,(R Z4747 u8 8),Z7725,Z471⟩,⟨(R Z1195 u85 85),Z5321,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2112 u97 97) u109 109),(R Z6054 u70 70),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u108 Z3094 108),(R Z6905 u70 70),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4842 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1356,Z5458,Z1356,Z1356⟩,⟨(R Z2351 u38 38),(R Z6362 u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3281,Z7041,Z3281,Z3281⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4975,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1519,Z5633,Z1519,Z1519⟩,⟨(R Z2644 u116 116),Z6582,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3489,Z7236,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3816,(R Z7552 u110 110),(R Z164 u8 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5177,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1787,Z5851,Z1787,Z1787⟩,⟨(R u57 Z2929 57),Z6820,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z497,(R Z4768 u8 8),(R (R Z7766 u98 98) u118 118),Z497⟩,⟨(R Z1225 u8 8),Z5367,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2193 u44 44),(R (R Z6090 u70 70) u118 118),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3173,(R (R Z6929 u70 70) u118 118),Z3173,Z3173⟩⟩,⟨⟨Z678,(R Z4867 u8 8),Z678,Z678⟩,⟨(R u91 Z1391 91),Z5491,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2415,(R Z6456 u98 98),Z2415,Z2415⟩,⟨Z3312,Z7107,Z3312,Z3312⟩⟩,⟨⟨Z905,Z5039,Z905,Z905⟩,⟨Z1539,Z5716,Z1539,Z1539⟩,⟨(R u52 Z2661 52),(R Z6670 u110 110),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3563,Z7263,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7340 u118 118),(R u65 Z19 65)⟩,⟨Z935,Z5078,Z935,Z935⟩,⟨(R u91 Z1580 91),Z5752,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2764,(R (R Z6721 u70 70) u98 98),Z2764,Z2764⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3861,(R Z7654 u110 110),(R (R Z324 u5 5) u8 8)⟩,⟨Z1112,Z5212,Z1112,Z1112⟩,⟨(R u37 Z1879 37),Z5966,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2950 57),Z6851,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4799 u8 8),(R Z7852 u118 118),(R u91 Z544 91)⟩,⟨Z1250,Z5404,Z1250,Z1250⟩,⟨(R u108 Z2263 108),(R Z6159 u118 118),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3245,(R (R Z6982 u70 70) u98 98),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z729 16),(R Z4901 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1447,Z5535,Z1447,Z1447⟩,⟨(R u57 Z2499 57),(R Z6523 u118 118),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3373,(R Z7142 u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R Z7383 u110 110),(R u1 Z44 1)⟩,⟨Z995,Z5111,Z995,Z995⟩,⟨(R u16 Z1626 16),Z5780,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2831,Z6746,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z408 1),(R Z4035 u8 8),(R Z7692 u98 98),(R u1 Z408 1)⟩,⟨Z1156,Z5292,Z1156,Z1156⟩,⟨(R u104 (R u102 Z2052 102) 104),(R Z6020 u118 118),(R u104 (R u102 Z2052 102) 104),(R u104 (R u102 Z2052 102) 104)⟩,⟨Z2998,(R Z6887 u70 70),Z2998,Z2998⟩⟩,⟨⟨(R u108 Z595 108),(R Z4819 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1329,Z5425,Z1329,Z1329⟩,⟨(R u37 Z2291 37),(R Z6254 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3269,(R Z7007 u70 70),Z3269,Z3269⟩⟩,⟨⟨(R Z774 u80 80),Z4937,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1504,Z5581,Z1504,Z1504⟩,⟨(R (R (R Z2590 u98 98) u116 116) u118 118),(R (R Z6560 u98 98) u118 118),(R (R (R Z2590 u98 98) u116 116) u118 118),(R (R (R Z2590 u98 98) u116 116) u118 118)⟩,⟨Z3432,Z7206,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3752,Z7520,(R u65 Z117 65)⟩,⟨Z1032,Z5150,Z1032,Z1032⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5839,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2868,Z6774,Z2868,Z2868⟩⟩,⟨⟨Z480,(R Z4753 u8 8),(R (R Z7735 u98 98) u110 110),Z480⟩,⟨Z1202,Z5325,Z1202,Z1202⟩,⟨Z2126,(R Z6060 u70 70),Z2126,Z2126⟩,⟨(R u57 Z3106 57),(R (R Z6911 u70 70) u110 110),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z656,(R Z4854 u8 8),Z656,Z656⟩,⟨(R u91 Z1378 91),Z5463,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2382,(R Z6379 u110 110),Z2382,Z2382⟩,⟨Z3285,(R Z7047 u110 110),Z3285,Z3285⟩⟩,⟨⟨Z830,Z4984,Z830,Z830⟩,⟨Z1526,Z5653,Z1526,Z1526⟩,⟨(R u52 Z2649 52),(R Z6592 u118 118),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3517,Z7243,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z183,Z3821,(R Z7558 u118 118),Z183⟩,⟨(R u21 Z1096 21),Z5183,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1799,Z5857,Z1799,Z1799⟩,⟨(R u121 Z2933 121),Z6827,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z501,(R Z4776 u8 8),(R (R Z7784 u110 110) u118 118),Z501⟩,⟨Z1230,Z5372,Z1230,Z1230⟩,⟨(R u108 Z2203 108),(R Z6094 u70 70),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3180,(R Z6948 u70 70),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z682 16),(R Z4884 u8 8),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u27 Z1396 27),Z5495,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z6472 u110 110),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3316,Z7113,Z3316,Z3316⟩⟩,⟨⟨Z909,Z5047,Z909,Z909⟩,⟨Z1543,Z5728,Z1543,Z1543⟩,⟨(R u52 Z2665 52),Z6682,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3570,(R Z7281 u110 110),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,(R Z7350 u118 118),(R u65 Z26 65)⟩,⟨(R u27 Z954 27),Z5084,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1590 91),Z5768,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2777 u38 38),(R (R Z6728 u70 70) u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z334,Z3873,Z7659,Z334⟩,⟨Z1132,Z5224,Z1132,Z1132⟩,⟨(R u37 Z1885 37),Z5986,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2955 57),(R Z6869 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4803 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5409,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2267 108),Z6186,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3252,(R (R Z6989 u70 70) u118 118),Z3252,Z3252⟩⟩,⟨⟨(R u16 Z734 16),Z4905,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u21 Z1467 21),Z5546,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2541,Z6532,Z2541,Z2541⟩,⟨Z3380,(R (R Z7160 u110 110) u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R Z7395 u118 118),(R u65 Z69 65)⟩,⟨(R u52 Z1002 52),Z5120,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1641,Z5785,Z1641,Z1641⟩,⟨Z2850,(R Z6754 u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z424 1),Z4671,Z7700,(R u1 Z424 1)⟩,⟨Z1173,Z5299,Z1173,Z1173⟩,⟨(R u104 Z2056 104),(R Z6030 u70 70),(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6892 u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4823 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1345,Z5432,Z1345,Z1345⟩,⟨Z2335,Z6274,Z2335,Z2335⟩,⟨Z3273,(R (R Z7025 u70 70) u110 110),Z3273,Z3273⟩⟩,⟨⟨(R u16 Z781 16),Z4947,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1510,Z5598,Z1510,Z1510⟩,⟨Z2594,(R Z6565 u98 98),Z2594,Z2594⟩,⟨Z3443,Z7213,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3757,(R Z7526 u98 98),(R u65 Z127 65)⟩,⟨(R Z1039 u116 116),Z5155,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1727,Z5843,Z1727,Z1727⟩,⟨(R u52 Z2877 52),Z6794,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z485,(R Z4760 u8 8),(R Z7740 u98 98),Z485⟩,⟨Z1208,Z5333,Z1208,Z1208⟩,⟨(R Z2140 u44 44),(R (R Z6064 u70 70) u98 98),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z3132 121),(R Z6916 u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z4858 u8 8),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1382 91),Z5469,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2400,(R Z6392 u118 118),Z2400,Z2400⟩,⟨Z3294,Z7052,Z3294,Z3294⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5005,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1531,Z5708,Z1531,Z1531⟩,⟨(R u52 Z2653 52),Z6599,(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3525,(R (R Z7251 u98 98) u110 110),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z190,Z3825,(R Z7565 u118 118),Z190⟩,⟨(R u21 Z1100 21),Z5187,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5862,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u121 Z2937 121),(R Z6833 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z505,(R Z4783 u8 8),Z7789,Z505⟩,⟨Z1235,Z5378,Z1235,Z1235⟩,⟨(R u108 Z2251 108),Z6106,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z6954 u70 70),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4888 u8 8),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1402 27),Z5500,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2435,Z6486,Z2435,Z2435⟩,⟨Z3322,(R Z7118 u98 98),Z3322,Z3322⟩⟩,⟨⟨Z916,Z5057,Z916,Z916⟩,⟨Z1547,Z5735,Z1547,Z1547⟩,⟨(R u52 Z2669 52),(R Z6702 u118 118),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3578,Z7286,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3602,(R Z7317 u118 118),(R u1 Z9 1)⟩,⟨Z926,Z5066,Z926,Z926⟩,⟨Z1552,Z5743,Z1552,Z1552⟩,⟨(R u37 Z2708 37),Z6712,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3839,(R Z7640 u118 118),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1105 21),Z5192,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u52 Z1828 52),Z5871,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2942 121),(R Z6839 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z510,(R Z4792 u8 8),(R (R Z7834 u110 110) u118 118),Z510⟩,⟨Z1242,Z5397,Z1242,Z1242⟩,⟨(R u108 Z2256 108),(R Z6131 u98 98),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3211,(R (R Z6972 u70 70) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z703,(R Z4893 u8 8),Z703,Z703⟩,⟨(R u91 Z1425 91),Z5505,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2456 u40 40) u44 44),(R Z6494 u98 98),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3351,(R (R Z7131 u98 98) u110 110),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R Z7360 u98 98),(R u1 Z37 1)⟩,⟨(R u91 Z973 91),Z5095,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1598 91),Z5773,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2813,Z6736,Z2813,Z2813⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3881,(R Z7679 u118 118),(R (R Z352 u69 69) u103 103)⟩,⟨Z1148,Z5258,Z1148,Z1148⟩,⟨(R u37 Z1972 37),(R Z6006 u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2976 121),Z6876,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z565,(R Z4808 u8 8),Z565,Z565⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5415,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2272 108),Z6214,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3262,(R (R Z6996 u70 70) u98 98),Z3262,Z3262⟩⟩,⟨⟨Z765,Z4922,Z765,Z765⟩,⟨(R Z1495 u85 85),Z5568,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u52 Z2553 52),(R (R Z6546 u98 98) u110 110),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3388,(R Z7170 u118 118),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3742,(R Z7506 u110 110),(R u1 Z91 1)⟩,⟨(R u52 Z1009 52),Z5141,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R Z1653 u80 80),Z5798,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2858 u103 103) u117 117),Z6762,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4740 u8 8),(R Z7721 u110 110),(R u65 Z450 65)⟩,⟨Z1184,Z5316,Z1184,Z1184⟩,⟨(R u121 Z2093 121),(R Z6046 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3052,(R Z6900 u70 70),Z3052,Z3052⟩⟩,⟨⟨(R Z639 u5 5),(R Z4833 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1353,Z5452,Z1353,Z1353⟩,⟨Z2345,Z6288,Z2345,Z2345⟩,⟨Z3278,(R (R Z7034 u70 70) u118 118),Z3278,Z3278⟩⟩,⟨⟨(R u16 Z790 16),Z4960,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1515,Z5613,Z1515,Z1515⟩,⟨Z2639,(R Z6578 u110 110),Z2639,Z2639⟩,⟨Z3470,(R Z7232 u110 110),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z161,Z3811,(R Z7536 u118 118),Z161⟩,⟨(R u21 Z1053 21),Z5174,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1765,Z5848,Z1765,Z1765⟩,⟨(R (R Z2907 u116 116) u118 118),(R Z6803 u118 118),(R (R Z2907 u116 116) u118 118),(R (R Z2907 u116 116) u118 118)⟩⟩,⟨⟨Z492,(R Z4765 u8 8),(R (R Z7760 u98 98) u118 118),Z492⟩,⟨Z1219,Z5363,Z1219,Z1219⟩,⟨Z2170,(R Z6082 u70 70),Z2170,Z2170⟩,⟨Z3161,(R Z6923 u70 70),Z3161,Z3161⟩⟩,⟨⟨(R u16 Z674 16),(R Z4864 u8 8),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1388 91),Z5488,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2405,(R Z6453 u98 98),Z2405,Z2405⟩,⟨Z3304,Z7086,Z3304,Z3304⟩⟩,⟨⟨Z883,Z5020,Z883,Z883⟩,⟨Z1536,Z5713,Z1536,Z1536⟩,⟨(R u52 Z2658 52),(R Z6665 u110 110),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3548,(R Z7259 u110 110),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,Z7334,(R u1 Z16 1)⟩,⟨Z932,Z5073,Z932,Z932⟩,⟨(R u27 Z1560 27),Z5749,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6717 u70 70),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3858,(R (R Z7649 u98 98) u118 118),(R (R Z321 u5 5) u8 8)⟩,⟨Z1109,Z5198,Z1109,Z1109⟩,⟨(R u104 Z1851 104),(R Z5956 u70 70),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2947 57),(R Z6846 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z520 27),(R Z4796 u8 8),(R (R Z7841 u110 110) u118 118),(R u27 Z520 27)⟩,⟨Z1247,Z5401,Z1247,Z1247⟩,⟨(R u108 Z2260 108),Z6150,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3234,(R (R Z6979 u70 70) u118 118),Z3234,Z3234⟩⟩,⟨⟨Z724,(R Z4898 u8 8),Z724,Z724⟩,⟨(R u91 Z1429 91),Z5514,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 (R u104 Z2478 104) 108),Z6514,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3357,(R Z7136 u98 98),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R Z7367 u118 118),(R u1 Z41 1)⟩,⟨(R u91 Z982 91),Z5102,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1621,Z5777,Z1621,Z1621⟩,⟨Z2828,(R Z6742 u110 110),Z2828,Z2828⟩⟩,⟨⟨(R u104 Z398 104),Z3891,(R Z7686 u118 118),(R u104 Z398 104)⟩,⟨(R u21 Z1152 21),Z5270,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u104 (R u102 Z2049 102) 104),Z6012,(R u104 (R u102 Z2049 102) 104),(R u104 (R u102 Z2049 102) 104)⟩,⟨(R u121 Z2980 121),Z6883,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4812 u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1318,Z5420,Z1318,Z1318⟩,⟨(R u37 Z2281 37),Z6226,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3266,(R (R Z7003 u70 70) u110 110),Z3266,Z3266⟩⟩,⟨⟨(R Z771 u80 80),Z4930,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1501,Z5574,Z1501,Z1501⟩,⟨Z2560,(R Z6551 u98 98),Z2560,Z2560⟩,⟨Z3413,(R Z7185 u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3747,(R Z7516 u110 110),(R u1 Z101 1)⟩,⟨Z1026,Z5145,Z1026,Z1026⟩,⟨(R Z1657 u80 80),Z5813,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2863,(R Z6769 u98 98),Z2863,Z2863⟩⟩,⟨⟨Z472,(R Z4748 u8 8),Z7726,Z472⟩,⟨(R Z1196 u85 85),Z5322,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2117,(R Z6055 u70 70),Z2117,Z2117⟩,⟨(R u108 Z3097 108),(R Z6906 u70 70),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z645,(R Z4847 u8 8),Z645,Z645⟩,⟨Z1357,Z5460,Z1357,Z1357⟩,⟨(R Z2353 u38 38),(R Z6364 u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3282,Z7042,Z3282,Z3282⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4976,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1520,Z5634,Z1520,Z1520⟩,⟨(R Z2645 u116 116),(R Z6589 u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3491,Z7237,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z165,Z3817,(R (R Z7554 u110 110) u118 118),Z165⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5179,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1788,Z5852,Z1788,Z1788⟩,⟨(R u121 Z2930 121),(R Z6823 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z498,(R Z4769 u8 8),(R (R Z7767 u98 98) u118 118),Z498⟩,⟨(R Z1226 u8 8),Z5369,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2197 108),(R (R Z6091 u70 70) u118 118),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3174,(R Z6930 u70 70),Z3174,Z3174⟩⟩,⟨⟨Z679,(R Z4876 u8 8),Z679,Z679⟩,⟨(R u91 Z1392 91),Z5492,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2418,Z6458,Z2418,Z2418⟩,⟨Z3313,(R Z7108 u98 98),Z3313,Z3313⟩⟩,⟨⟨Z906,Z5040,Z906,Z906⟩,⟨Z1540,Z5721,Z1540,Z1540⟩,⟨(R u52 Z2662 52),(R Z6672 u110 110),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3564,Z7264,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7341,(R u65 Z21 65)⟩,⟨Z936,Z5081,Z936,Z936⟩,⟨(R u91 Z1584 91),Z5755,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2771,(R Z6722 u70 70),Z2771,Z2771⟩⟩,⟨⟨(R Z326 u5 5),Z3864,Z7655,(R Z326 u5 5)⟩,⟨Z1113,Z5215,Z1113,Z1113⟩,⟨(R u37 Z1880 37),Z5974,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2951 57),(R Z6853 u118 118),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4800 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1251,Z5405,Z1251,Z1251⟩,⟨(R u108 Z2264 108),(R Z6160 u118 118),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3246,(R Z6983 u70 70),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z731 16),(R Z4902 u8 8),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u21 Z1455 21),Z5537,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2516 121),(R Z6524 u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3375,Z7143,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,(R (R Z7385 u110 110) u118 118),(R u1 Z45 1)⟩,⟨(R u52 Z996 52),Z5112,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1628,Z5782,Z1628,Z1628⟩,⟨Z2837,Z6747,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z411 1),(R Z4047 u8 8),(R (R Z7694 u98 98) u118 118),(R u1 Z411 1)⟩,⟨Z1157,Z5294,Z1157,Z1157⟩,⟨(R u104 (R u102 Z2053 102) 104),Z6021,(R u104 (R u102 Z2053 102) 104),(R u104 (R u102 Z2053 102) 104)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6889 u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4820 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1330,Z5427,Z1330,Z1330⟩,⟨(R u37 Z2294 37),(R Z6256 u98 98),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3270,(R Z7008 u70 70),Z3270,Z3270⟩⟩,⟨⟨(R Z775 u80 80),Z4941,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1505,Z5586,Z1505,Z1505⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z6561 u98 98),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3433,(R Z7209 u110 110),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3754,Z7521,(R u65 Z118 65)⟩,⟨Z1036,Z5151,Z1036,Z1036⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5840,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2870 52),(R Z6776 u118 118),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z481,(R Z4756 u8 8),(R Z7736 u98 98),Z481⟩,⟨Z1203,Z5326,Z1203,Z1203⟩,⟨Z2134,(R (R Z6061 u70 70) u98 98),Z2134,Z2134⟩,⟨(R u57 Z3110 57),(R Z6912 u70 70),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4855 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1379 91),Z5466,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2388,Z6382,Z2388,Z2388⟩,⟨Z3288,Z7048,Z3288,Z3288⟩⟩,⟨⟨(R u1 Z833 1),Z4987,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1528,Z5661,Z1528,Z1528⟩,⟨(R u52 Z2650 52),Z6593,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3519,(R Z7245 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z184,Z3822,Z7559,Z184⟩,⟨(R u21 Z1097 21),Z5184,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1811,Z5858,Z1811,Z1811⟩,⟨(R u121 Z2934 121),Z6828,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z502,(R Z4777 u8 8),(R Z7785 u110 110),Z502⟩,⟨Z1231,Z5375,Z1231,Z1231⟩,⟨(R u108 Z2205 108),(R Z6096 u70 70),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3181,(R (R Z6949 u70 70) u98 98),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z683 16),(R Z4885 u8 8),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u27 Z1398 27),Z5496,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2432 u103 103) u109 109),Z6474,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3317,(R Z7115 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z910,Z5051,Z910,Z910⟩,⟨Z1544,Z5732,Z1544,Z1544⟩,⟨(R u52 Z2666 52),Z6683,(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3572,(R Z7282 u110 110),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3639,(R Z7353 u98 98),(R u65 Z31 65)⟩,⟨(R u91 Z964 91),Z5085,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1591 91),Z5769,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2778 u38 38),(R Z6729 u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z343,Z3874,(R Z7673 u110 110),Z343⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z5228,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5990 u98 98),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u57 Z2956 57),(R (R Z6871 u110 110) u118 118),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4804 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5411,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2268 108),(R Z6193 u98 98),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3257,(R Z6990 u70 70),Z3257,Z3257⟩⟩,⟨⟨Z739,Z4910,Z739,Z739⟩,⟨Z1470,Z5547,Z1470,Z1470⟩,⟨(R u52 Z2542 52),(R Z6534 u98 98),(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3382,(R Z7161 u110 110),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3713,(R Z7396 u118 118),(R (R Z87 u70 70) u98 98)⟩,⟨(R u52 Z1005 52),Z5123,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1643,Z5786,Z1643,Z1643⟩,⟨(R (R Z2853 u103 103) u117 117),Z6755,(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨Z429,(R Z4733 u8 8),(R Z7702 u118 118),Z429⟩,⟨Z1180,Z5303,Z1180,Z1180⟩,⟨(R u104 Z2057 104),(R Z6032 u70 70),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6895 u70 70) u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4826 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1346,Z5436,Z1346,Z1346⟩,⟨Z2336,(R Z6282 u118 118),Z2336,Z2336⟩,⟨Z3274,(R (R Z7026 u70 70) u110 110),Z3274,Z3274⟩⟩,⟨⟨(R u16 Z783 16),Z4948,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1511,Z5599,Z1511,Z1511⟩,⟨(R u52 Z2600 52),(R Z6566 u98 98),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3446,Z7214,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R (R Z7528 u98 98) u118 118),(R u65 Z129 65)⟩,⟨(R Z1040 u116 116),Z5156,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1733 u38 38),Z5844,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u104 Z2893 104),(R Z6796 u98 98),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z486,(R Z4761 u8 8),(R (R Z7754 u98 98) u110 110),Z486⟩,⟨Z1210,Z5334,Z1210,Z1210⟩,⟨(R Z2141 u44 44),(R Z6066 u70 70),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z3138 121),(R Z6918 u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z4859 u8 8),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1383 91),Z5470,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2401,Z6394,Z2401,Z2401⟩,⟨Z3295,(R Z7058 u98 98),Z3295,Z3295⟩⟩,⟨⟨(R u65 Z859 65),Z5008,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1532,Z5709,Z1532,Z1532⟩,⟨(R u52 Z2654 52),Z6600,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3539,(R Z7252 u98 98),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z191,Z3830,(R Z7633 u98 98),Z191⟩,⟨(R u21 Z1101 21),Z5188,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5863,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u121 Z2938 121),Z6834,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z506,(R Z4784 u8 8),Z7790,Z506⟩,⟨Z1236,Z5379,Z1236,Z1236⟩,⟨(R u108 Z2252 108),Z6114,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3206 u118 118),(R (R Z6956 u70 70) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u16 Z687 16),(R Z4889 u8 8),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1421 91),Z5501,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2438,Z6489,Z2438,Z2438⟩,⟨Z3326,(R Z7122 u110 110),Z3326,Z3326⟩⟩,⟨⟨Z920,Z5060,Z920,Z920⟩,⟨Z1548,Z5736,Z1548,Z1548⟩,⟨(R u52 Z2670 52),(R Z6704 u118 118),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3579,(R Z7290 u118 118),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38033 ok38033)
