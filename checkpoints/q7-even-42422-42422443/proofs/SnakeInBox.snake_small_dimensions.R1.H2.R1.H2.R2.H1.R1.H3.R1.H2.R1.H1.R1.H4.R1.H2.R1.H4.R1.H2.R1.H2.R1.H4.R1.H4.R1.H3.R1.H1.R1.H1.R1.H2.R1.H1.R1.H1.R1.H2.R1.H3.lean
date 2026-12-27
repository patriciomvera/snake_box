import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s38183 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523833403) (lf 122056797306916) (lf 57349)) (node (lf 1318945) (lf 3408255) (lf 1318945) (lf 1318945)) (node (lf 68723839311931) (lf 6641611578635998052380) (lf 68723839311931) (lf 68723839311931)) (node (lf 8255135771) (lf 7674566187574735667212) (lf 8255135771) (lf 8255135771))) (node (node (lf 1188972292462395396) (lf 16980582593) (lf 8707854091473201627184) (lf 1188972292462395396)) (node (lf 8412526037914533249156) (lf 783718703467708456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738221944865) (lf 9298113863140357341214) (lf 35738221944865) (lf 35738221944865)) (node (lf 15101321437) (lf 8191075022739054264334) (lf 15101321437) (lf 15101321437))) (node (node (lf 954862087519273092) (lf 3457321) (lf 130855843250256) (lf 954862087519273092)) (node (lf 846773498580074636) (lf 138548935098396) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 876623) (lf 9371954891426951331886) (lf 876623) (lf 876623)) (node (lf 7449976939) (lf 114359544709146) (lf 7449976939) (lf 7449976939))) (node (node (lf 51131384569883) (lf 3359063) (lf 51131384569883) (lf 51131384569883)) (node (lf 1387172460931514421) (lf 125358553464916) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 64327672045637) (lf 7674584199774221926408) (lf 64327672045637) (lf 64327672045637)) (node (lf 1974385) (lf 7231970441589584003104) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1597573) (lf 14020088513050675347516) (lf 1540156) (lf 1597573)) (node (lf 123705863954589) (lf 13087703092) (lf 123705863954589) (lf 123705863954589)) (node (lf 95509714816837451367415836) (lf 9150422815860589019164) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 51133398294557) (lf 120955675049996) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 1171595) (lf 3227907) (lf 8707854098070271393852) (lf 1171595)) (node (lf 15503515783) (lf 1026927929504596020) (lf 15503515783) (lf 15503515783)) (node (lf 12953559217) (lf 9150422822457658785832) (lf 12953559217) (lf 12953559217)) (node (lf 15101206689) (lf 1163278) (lf 15101206689) (lf 15101206689))) (node (node (lf 14429642887) (lf 3522869) (lf 14429642887) (lf 14429642887)) (node (lf 97318524477583) (lf 13423149096) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832771277) (lf 9150620990736868098106) (lf 14832771277) (lf 14832771277)) (node (lf 68727060930661) (lf 103364428267546) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10805813389) (lf 3514795) (lf 10805813389) (lf 10805813389)) (node (lf 1564857) (lf 6198808653873847435288) (lf 1564857) (lf 1564857)) (node (lf 134705007206597) (lf 8117360100739585015816) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919390896) (lf 8117504229121800667168) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 2483134469) (lf 139104664527069) (lf 122059750096976) (lf 2483134469)) (node (lf 1351717) (lf 16107266160) (lf 1351717) (lf 1351717)) (node (lf 139100905971885) (lf 9298122869240100470812) (lf 139100905971885) (lf 139100905971885)) (node (lf 9298154428528259072156) (lf 7305793435686459179020) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 9961593105864873598986) (lf 3162383) (lf 8781587035567761784900) (lf 9961593105864873598986)) (node (lf 101716705222821) (lf 1117015865977405536) (lf 101716705222821) (lf 101716705222821)) (node (lf 1459212463387459588) (lf 9372062974519473537064) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 59930162274341) (lf 107761669537806) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 12416458905) (lf 3375425) (lf 12416458905) (lf 12416458905)) (node (lf 62125695688749) (lf 136350985551916) (lf 62125695688749) (lf 62125695688749)) (node (lf 5302181903) (lf 9372081023002843512934) (lf 5302181903) (lf 5302181903)) (node (lf 130307497500845) (lf 8781587012478017601562) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 18144022421519) (lf 3260781) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120639529) (lf 6862900449926877265948) (lf 8120639529) (lf 8120639529)) (node (lf 999917328870719638) (lf 8191291192222633558024) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131093) (lf 107763145932836) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 4764803079) (lf 140204578824415) (lf 8117450194722365145136) (lf 4764803079)) (node (lf 99517413499043) (lf 756690508633669660) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341871) (lf 9298275991627431346204) (lf 8523341871) (lf 8523341871)) (node (lf 140202699612319) (lf 129751768203276) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 12147957907) (lf 3326235) (lf 120959567364166) (lf 12147957907)) (node (lf 59926672416781) (lf 136349643374616) (lf 59926672416781) (lf 59926672416781)) (node (lf 127007083520135) (lf 8855301941074556616748) (lf 127007083520135) (lf 127007083520135)) (node (lf 1099008066820014244) (lf 87971265249306) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 102815008792731) (lf 3162443) (lf 102815008792731) (lf 102815008792731)) (node (lf 106114751783081) (lf 125356808634426) (lf 106114751783081) (lf 106114751783081)) (node (lf 131955422757064) (lf 8190993954647226564616) (lf 131955422757064) (lf 131955422757064)) (node (lf 69826438324271) (lf 103364830920736) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 105014166282383) (lf 3408249) (lf 105014166282383) (lf 105014166282383)) (node (lf 1414197357364871227) (lf 8486258964412544385052) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 15101141145) (lf 8707502790911056789516) (lf 15101141145) (lf 15101141145)) (node (lf 16443547829) (lf 7231970443788607258660) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 90119) (lf 16980599003) (lf 103365904662576) (lf 90119)) (node (lf 35736342749209) (lf 3539327) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860077) (lf 8264925057125391384604) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853147) (lf 8781370831999322030092) (lf 14832853147) (lf 14832853147))) (node (node (lf 110512261111941) (lf 16712081633) (lf 8781650074967428808752) (lf 110512261111941)) (node (lf 2751782947) (lf 878304193461829676) (lf 2751782947) (lf 2751782947)) (node (lf 11806208975238779502624) (lf 9372080983420424912926) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1843423) (lf 6936714440123032567822) (lf 1843423) (lf 1843423))) (node (node (lf 5838675991) (lf 3408175) (lf 8781650099156684619868) (lf 5838675991)) (node (lf 1062952877763625100) (lf 98966650126366) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12175328519692063621130) (lf 9372080992216517935150) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13355992209000642732130) (lf 129752707727386) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 51131384569869) (lf 3490135) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685090997) (lf 131955757547606) (lf 12685090997) (lf 12685090997)) (node (lf 1531287651155091524) (lf 96766150443016) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 62129722499121) (lf 8781496943784004911136) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1597575) (lf 16980599021) (lf 114362363281476) (lf 1597575)) (node (lf 123708011454621) (lf 13087801408) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557187741) (lf 9298023790048298139676) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057693) (lf 130851279847436) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 1206988890263601156) (lf 3547567) (lf 130854501072956) (lf 1206988890263601156)) (node (lf 22542605918217) (lf 1008911876090257472) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953526433) (lf 8855392010868080934952) (lf 12953526433) (lf 12953526433)) (node (lf 7181475939) (lf 8117360104038119899150) (lf 7181475939) (lf 7181475939))) (node (node (lf 31338296188937) (lf 3473719) (lf 31338296188937) (lf 31338296188937)) (node (lf 131403519221903) (lf 138549740404776) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480325) (lf 9372062984415078187066) (lf 15906480325) (lf 15906480325)) (node (lf 13429788193594314408036) (lf 8117450182627737239578) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 121506840682637) (lf 3457381) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564823) (lf 7084324427007554584600) (lf 1564823) (lf 1564823)) (node (lf 1761367) (lf 8781442887394336833544) (lf 1761367) (lf 1761367)) (node (lf 1007699) (lf 8191345248612301635616) (lf 1007699) (lf 1007699)))) (node (node (node (lf 1122437) (lf 9335178535360133824700) (lf 122060555403356) (lf 1122437)) (node (lf 29140078370853) (lf 16912572540) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401697948) (lf 9150593952646429409308) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 69825498701915) (lf 8781532961585907662860) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 95668115988618) (lf 3293455) (lf 8781641078763290329156) (lf 95668115988618)) (node (lf 6789194545579406164104) (lf 1135032463510175844) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172896167502018) (lf 7084333445201925619756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497681093) (lf 8191246159524894654478) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1515673) (lf 3547567) (lf 1515673) (lf 1515673)) (node (lf 35737416605737) (lf 123156980039726) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 5682227753418909384712) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 8781641055673546145818) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 52228882915351) (lf 3285391) (lf 52228882915351) (lf 52228882915351)) (node (lf 12416622745) (lf 8264852999531353325596) (lf 12416622745) (lf 12416622745)) (node (lf 14430150809) (lf 8707854069482969071624) (lf 14430150809) (lf 14430150809)) (node (lf 8389566517) (lf 122056797306916) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 10134560903) (lf 17114833145) (lf 8781532981377116962864) (lf 10134560903)) (node (lf 95119098552453) (lf 109964250284060) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 7084306415907579953182) (lf 12953575599) (lf 12953575599)) (node (lf 1144037465621479582) (lf 84671925010446) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 10537345157) (lf 3490079) (lf 8707863110767084290118) (lf 10537345157)) (node (lf 59927477723149) (lf 95667980976156) (lf 59927477723149) (lf 59927477723149)) (node (lf 1035945575395639430) (lf 8265096202707324796972) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1612349146651181094) (lf 8117288053041151606810) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 120409073901723) (lf 3178833) (lf 120409073901723) (lf 120409073901723)) (node (lf 132503030833321) (lf 116561118134336) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839167571) (lf 84671522357256) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332567638062) (lf 120957017227296) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 122606218076311) (lf 3506553) (lf 122606218076311) (lf 122606218076311)) (node (lf 138001528627387) (lf 9371702679952213475356) (lf 138001528627387) (lf 138001528627387)) (node (lf 1117015867253227672) (lf 6936669403027247153164) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 25233924212) (lf 8117450188125295378468) (lf 25233924212) (lf 25233924212))))) (node (node (node (node (lf 155659) (lf 16846250171) (lf 120958090969136) (lf 155659)) (node (lf 53328528777241) (lf 13087506460) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311925) (lf 9371729701549977747484) (lf 68723839311925) (lf 68723839311925)) (node (lf 14698569883) (lf 7231862344203410636812) (lf 14698569883) (lf 14698569883))) (node (node (lf 900812293645844612) (lf 1144052860462170336) (lf 7305793462074738245692) (lf 900812293645844612)) (node (lf 11342766243) (lf 1080958477897957420) (lf 11342766243) (lf 11342766243)) (node (lf 106115691421857) (lf 8855211866882985787432) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101321377) (lf 90169483231246) (lf 15101321377) (lf 15101321377))) (node (node (lf 10268893331) (lf 3211569) (lf 129757271130206) (lf 10268893331)) (node (lf 34637904994319) (lf 123155906297886) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679499) (lf 8855446060660679245876) (lf 1679499) (lf 1679499)) (node (lf 16040943843) (lf 8117360110635189665818) (lf 16040943843) (lf 16040943843))) (node (node (lf 103914654638235) (lf 3277149) (lf 103914654638235) (lf 103914654638235)) (node (lf 16443154597) (lf 138553498501216) (lf 16443154597) (lf 16443154597)) (node (lf 14832804051) (lf 120955406614536) (lf 14832804051) (lf 14832804051)) (node (lf 132507192107185) (lf 8191237162221244547104) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1335443) (lf 139105067180221) (lf 129755526299716) (lf 1335443)) (node (lf 8265006124671624773784) (lf 14362894422) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 103916399599773) (lf 8265096193911231774748) (lf 103916399599773) (lf 103916399599773)) (node (lf 12839492374438441861148) (lf 8191147079233580695564) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 918820095354028164) (lf 3227913) (lf 8191246189211708604484) (lf 918820095354028164)) (node (lf 31338833158153) (lf 1080980466318344203) (lf 31338833158153) (lf 31338833158153)) (node (lf 565315) (lf 8486466136592473571368) (lf 565315) (lf 565315)) (node (lf 15772475619) (lf 7231970431693979353102) (lf 15772475619) (lf 15772475619))) (node (node (lf 10330428900450345598984) (lf 3391803) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1071961176731410598) (lf 102266124582956) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15906480269) (lf 9150666041026793046100) (lf 15906480269) (lf 15906480269)) (node (lf 13429788193594314358828) (lf 8781532969282489057306) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14832607389) (lf 3424615) (lf 14832607389) (lf 14832607389)) (node (lf 4362543157) (lf 8264925054926368129048) (lf 4362543157) (lf 4362543157)) (node (lf 1540282755446259734) (lf 7305793433487435923464) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 2007267) (lf 122056528871456) (lf 2007267) (lf 2007267)))) (node (node (node (lf 11074117765) (lf 1720444884831944766) (lf 1818718) (lf 11074117765)) (node (lf 88253503491431971867082756) (lf 878297595049787416) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592315) (lf 9150611967044938924060) (lf 4362592315) (lf 4362592315)) (node (lf 52232909938719) (lf 114358605185036) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 5570256915) (lf 3375385) (lf 129755526299716) (lf 5570256915)) (node (lf 828759099802173576) (lf 1144052853146370172) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8412670172895966150788) (lf 9150368781461153497132) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134706081079461) (lf 8707854072781503954958) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 12416393353) (lf 3260741) (lf 12416393353) (lf 12416393353)) (node (lf 11215908654132681343016) (lf 13423247412) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 184725470322766) (lf 7305541231908302716936) (lf 184725470322766) (lf 184725470322766)) (node (lf 1957999) (lf 129752707727386) (lf 1957999) (lf 1957999))) (node (node (lf 86441664234464075638292494) (lf 3482023) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16711688377) (lf 9297870667660967264284) (lf 16711688377) (lf 16711688377)) (node (lf 14430052505) (lf 8781650052977196253192) (lf 14430052505) (lf 14430052505)) (node (lf 16980582645) (lf 6936768495413189017636) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 11208351879) (lf 17114800369) (lf 8707755012281399296048) (lf 11208351879)) (node (lf 125905424130181) (lf 1116978478823964700) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819325087) (lf 9297915704756752678942) (lf 12819325087) (lf 12819325087)) (node (lf 53332690051153) (lf 8117261024846317568014) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 14295670937) (lf 3277089) (lf 8781713137456840015942) (lf 14295670937)) (node (lf 130304007577765) (lf 13423050780) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512009) (lf 9298167914032467279916) (lf 13490512009) (lf 13490512009)) (node (lf 127008828350631) (lf 90170288537626) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 8043618171440365453450) (lf 3293521) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8855301943827497320616) (lf 138551351017536) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430150867) (lf 8191047997842755108872) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485287) (lf 130852622024736) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 122606218043535) (lf 3375485) (lf 122606218043535) (lf 122606218043535)) (node (lf 137451705696443) (lf 7822194192156302082076) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376104027) (lf 84671790792716) (lf 6376104027) (lf 6376104027)) (node (lf 2040053) (lf 8781541981979301953572) (lf 2040053) (lf 2040053))))) (node (node (node (node (lf 1106053) (lf 68727731888189) (lf 130853695766576) (lf 1106053)) (node (lf 10625756950164884652056) (lf 11543863340) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570810925) (lf 7822257242551085383708) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555817045) (lf 96766418878476) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 106507) (lf 1144050660901912768) (lf 108864268189756) (lf 106507)) (node (lf 11745419427) (lf 1144021519279570988) (lf 11745419427) (lf 11745419427)) (node (lf 12953575585) (lf 8855220874082240544808) (lf 12953575585) (lf 12953575585)) (node (lf 15101305041) (lf 107761669537806) (lf 15101305041) (lf 15101305041))) (node (node (lf 10671546515) (lf 3391797) (lf 10671546515) (lf 10671546515)) (node (lf 61027123585039) (lf 139648580960286) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794187) (lf 8855392020763685584954) (lf 1794187) (lf 1794187)) (node (lf 62129722712109) (lf 8781442897289941483546) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 14832345243) (lf 3318163) (lf 14832345243) (lf 14832345243)) (node (lf 466967) (lf 138553766936676) (lf 466967) (lf 466967)) (node (lf 1810645) (lf 130851011411976) (lf 1810645) (lf 1810645)) (node (lf 16175177937) (lf 8191246169420499304480) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1089541) (lf 16980549821) (lf 1622086) (lf 1089541)) (node (lf 11208532131) (lf 15033983072) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138589) (lf 9298113862040845713436) (lf 106115557138589) (lf 106115557138589)) (node (lf 9298167940976811344076) (lf 8117414146134136815628) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 1171471) (lf 3244301) (lf 8117504248913009967172) (lf 1171471)) (node (lf 10920724719606218145800) (lf 1035945575126450262) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1728707) (lf 9150620980841263448104) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 8781496933888400261134) (lf 1876069) (lf 1876069))) (node (node (lf 1253527) (lf 3277117) (lf 1253527) (lf 1253527)) (node (lf 1071961176664227982) (lf 117659287601196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449747535) (lf 9372062998708729348180) (lf 7449747535) (lf 7449747535)) (node (lf 132507057823949) (lf 8117504225823265783834) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 18144022454295) (lf 3441003) (lf 18144022454295) (lf 18144022454295)) (node (lf 4362543145) (lf 8264952076524132401176) (lf 4362543145) (lf 4362543145)) (node (lf 14967038103) (lf 8707745983091911983112) (lf 14967038103) (lf 14967038103)) (node (lf 137455329886418) (lf 130852622024736) (lf 137455329886418) (lf 137455329886418)))) (node (node (node (lf 13221798021) (lf 17114816703) (lf 1949806) (lf 13221798021)) (node (lf 88255274414894044227608580) (lf 1008913529116033048) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228341807) (lf 9298194926834138529820) (lf 4228341807) (lf 4228341807)) (node (lf 105785658228184424664121374) (lf 8707854071681992327180) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1728659) (lf 3522841) (lf 8191291226307494019142) (lf 1728659)) (node (lf 26941055082509) (lf 98966247473176) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736546106338197510) (lf 9297969755648862617644) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099008066820260004) (lf 8781650056275731136526) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 85232590831888008332066826) (lf 3211591) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11216124835161333661736) (lf 138550545711156) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 132506252353741) (lf 8781280757807751200776) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856897071) (lf 6493992592248802672672) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 105014166282395) (lf 3506547) (lf 105014166282395) (lf 105014166282395)) (node (lf 9150449853405299277976) (lf 6862945485923151052828) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711852233) (lf 78074720927756) (lf 16711852233) (lf 16711852233)) (node (lf 16980549861) (lf 8117360116132747804708) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 7305658333200028598407) (lf 17114734785) (lf 8707800048277673082928) (lf 7305658333200028598407)) (node (lf 125906229436549) (lf 963877533244899358) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325151) (lf 9297942726354516951070) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 6051252710184853962766) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 954848893111255172) (lf 3309861) (lf 8781641085360360095824) (lf 954848893111255172)) (node (lf 103915460010125) (lf 125354795368476) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399305) (lf 8855247898978539700270) (lf 14027399305) (lf 14027399305)) (node (lf 127008761233574) (lf 96767358402586) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 33537319477275) (lf 3424597) (lf 33537319477275) (lf 33537319477275)) (node (lf 1080969475564863656) (lf 16107765872) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14698569875) (lf 87970057289736) (lf 14698569875) (lf 14698569875)) (node (lf 1080995317913796782) (lf 8117360113933724549152) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 8191210140627843104918) (lf 3473789) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548349) (lf 8855211860285916020764) (lf 1548349) (lf 1548349)) (node (lf 6376087635) (lf 87970325725196) (lf 6376087635) (lf 6376087635)) (node (lf 8389615723) (lf 8707800041680603316260) (lf 8389615723) (lf 8389615723)))))) (node (node (node (node (node (lf 90117) (lf 8255266875) (lf 8781650068370359042084) (lf 90117)) (node (lf 18144022470681) (lf 3441023) (lf 18144022470681) (lf 18144022470681)) (node (lf 33539064504365) (lf 6862972507520915324956) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967087323) (lf 8117288045344570212364) (lf 14967087323) (lf 14967087323))) (node (node (lf 1188972293469052934) (lf 16980517089) (lf 8781641067768174051376) (lf 1188972293469052934)) (node (lf 8412526040113556504708) (lf 1080956278874701864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35737953509409) (lf 9298194927933650157598) (lf 35737953509409) (lf 35737953509409)) (node (lf 123710025212113) (lf 87970459942926) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1237015) (lf 3506473) (lf 8781713142954398154832) (lf 1237015)) (node (lf 1062952877965025444) (lf 139648446742556) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 647179) (lf 8486529190285791756334) (lf 647179) (lf 647179)) (node (lf 8255283307) (lf 120956614574106) (lf 8255283307) (lf 8255283307))) (node (node (lf 33537319477261) (lf 3408215) (lf 33537319477261) (lf 33537319477261)) (node (lf 1387172460663054372) (lf 131955623329876) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1531274456545771588) (lf 90169080578056) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 62129856946257) (lf 8117414157129253093408) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1138823) (lf 14020088513050675216444) (lf 129754989428796) (lf 1138823)) (node (lf 106113677910169) (lf 12483387450) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714830349899516968988) (lf 9297996768450533867548) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 68725718605853) (lf 122055186694156) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 1269899) (lf 3252619) (lf 8781641074365243818044) (lf 1269899)) (node (lf 8486285992611741450374) (lf 1080971125033140276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559201) (lf 9297996775047603634216) (lf 12953559201) (lf 12953559201)) (node (lf 1843361) (lf 129751902421006) (lf 1843361) (lf 1843361))) (node (node (lf 7895918115861830975622) (lf 3359031) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131403519221927) (lf 123156577386536) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906513101) (lf 9150666026733141884986) (lf 15906513101) (lf 15906513101)) (node (lf 62129722662957) (lf 8781496940485470027802) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 12684894365) (lf 3375461) (lf 12684894365) (lf 12684894365)) (node (lf 1515687) (lf 8855139800492854706200) (lf 1515687) (lf 1515687)) (node (lf 14832804037) (lf 8191147077034557440008) (lf 14832804037) (lf 14832804037)) (node (lf 1007733) (lf 8191291205416773091360) (lf 1007733) (lf 1007733)))) (node (node (node (lf 4630618117) (lf 139104664527037) (lf 1704016) (lf 4630618117)) (node (lf 24741763391523) (lf 16107724912) (lf 24741763391523) (lf 24741763391523)) (node (lf 139100905971869) (lf 9371909845535072895004) (lf 139100905971869) (lf 139100905971869)) (node (lf 9298167940976408625308) (lf 7674728317161321299980) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 96217938911367) (lf 3211535) (lf 8191345268403510935620) (lf 96217938911367)) (node (lf 97318121808009) (lf 1144037463741677664) (lf 97318121808009) (lf 97318121808009)) (node (lf 1459221259480481796) (lf 9372080988917983051816) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 64328208785445) (lf 8707745986390446866446) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1319065) (lf 3440961) (lf 1319065) (lf 1319065)) (node (lf 35737416622121) (lf 138550008840236) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449862223) (lf 9298276037806919712880) (lf 7449862223) (lf 7449862223)) (node (lf 139104127393965) (lf 8191345245313766752282) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 34636831121423) (lf 3309933) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120639513) (lf 7084261378811794538524) (lf 8120639513) (lf 8120639513)) (node (lf 15101255893) (lf 114358336749576) (lf 15101255893) (lf 15101255893)) (node (lf 8121131061) (lf 108862657576996) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1543626759) (lf 140204578824383) (lf 8191237171017337569328) (lf 1543626759)) (node (lf 125905692565667) (lf 878294296783290396) (lf 125905692565667) (lf 125905692565667)) (node (lf 8523341855) (lf 9372062967922403770396) (lf 8523341855) (lf 8523341855)) (node (lf 140202699579551) (lf 130851279847436) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 12147990675) (lf 3375389) (lf 8707854103567829532742) (lf 12147990675)) (node (lf 33538124849165) (lf 86871887822876) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035945575462789314) (lf 9298023798844391161900) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892455) (lf 6936696432321592819738) (lf 1892455) (lf 1892455))) (node (node (lf 120407194837147) (lf 3195211) (lf 120407194837147) (lf 120407194837147)) (node (lf 132503030849705) (lf 136351925076026) (lf 132503030849705) (lf 132503030849705)) (node (lf 131956429430988) (lf 78074452492296) (lf 131956429430988) (lf 131956429430988)) (node (lf 69826438291503) (lf 107762877497376) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 122606352326799) (lf 3424633) (lf 122606352326799) (lf 122606352326799)) (node (lf 11585104751533025091610) (lf 8855193845887406506012) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711950489) (lf 8781289767206029213708) (lf 16711950489) (lf 16711950489)) (node (lf 16443416757) (lf 103365099356196) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 155655) (lf 16980598971) (lf 107763951239216) (lf 155655)) (node (lf 53328528793625) (lf 1597451) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860061) (lf 8855220867485170778140) (lf 68723570860061) (lf 68723570860061)) (node (lf 14967070931) (lf 90169349013516) (lf 14967070931) (lf 14967070931))) (node (node (lf 110512261243017) (lf 16712081601) (lf 129754184122416) (lf 110512261243017)) (node (lf 3154452519) (lf 963877534184423468) (lf 3154452519) (lf 3154452519)) (node (lf 11806208975238511067168) (lf 6420241649148895789096) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15101321377) (lf 7231862345302922264590) (lf 15101321377) (lf 15101321377))) (node (node (lf 2080563219) (lf 3440943) (lf 129757136912476) (lf 2080563219)) (node (lf 8707709976289488437388) (lf 105563719991326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679555) (lf 7084387492795500675124) (lf 1679555) (lf 1679555)) (node (lf 16040960235) (lf 130852219371546) (lf 16040960235) (lf 16040960235))) (node (node (lf 10478164998020239958042) (lf 3539287) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12416622757) (lf 139652339056726) (lf 12416622757) (lf 12416622757)) (node (lf 14832804051) (lf 103363220307976) (lf 14832804051) (lf 14832804051)) (node (lf 1657386792662171696) (lf 7305793446681575456800) (lf 1657386792662171696) (lf 1657386792662171696)))) (node (node (node (lf 1204363) (lf 16980599005) (lf 120959433146436) (lf 1204363)) (node (lf 123708011454617) (lf 1638539) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472891) (lf 1026930676673052700) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718556701) (lf 7231916387398939181068) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 1206988891270258698) (lf 3383707) (lf 8781713131959281877052) (lf 1206988891270258698)) (node (lf 26940786663433) (lf 1026927930309902400) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953460897) (lf 9150539916047970631720) (lf 12953460897) (lf 12953460897)) (node (lf 7181492323) (lf 8191147080333092323342) (lf 7181492323) (lf 7181492323))) (node (node (lf 1261025489527685128) (lf 3506487) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 131403384938639) (lf 139649252048936) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758931085) (lf 8855446067257749012544) (lf 13758931085) (lf 13758931085)) (node (lf 13429734148749317144620) (lf 8191237158922709663770) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 121508719763613) (lf 3539301) (lf 121508719763613) (lf 121508719763613)) (node (lf 1368215) (lf 8264916047727113371672) (lf 1368215) (lf 1368215)) (node (lf 52232641470535) (lf 7231970428395444469768) (lf 52232641470535) (lf 52232641470535)) (node (lf 811091) (lf 120957017227296) (lf 811091) (lf 811091)))) (node (node (node (lf 11074084997) (lf 2089087) (lf 1802332) (lf 11074084997)) (node (lf 55528357437477) (lf 16913031292) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298010295745849426076) (lf 9298167905236374257692) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 69825498701911) (lf 7674737324360576057356) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 783713206178758790) (lf 3326223) (lf 122058944790596) (lf 783713206178758790)) (node (lf 828759099802173604) (lf 1117024657037197323) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7822338331541218279556) (lf 7822203208151649861676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307497681061) (lf 108861181181966) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 101715631349897) (lf 3178821) (lf 101715631349897) (lf 101715631349897)) (node (lf 62125695672361) (lf 131953073193006) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192783) (lf 76974940848136) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368015970476) (lf 122056126218266) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 52228882915343) (lf 3309935) (lf 52228882915343) (lf 52228882915343)) (node (lf 16711622837) (lf 8412426952121298173980) (lf 16711622837) (lf 16711622837)) (node (lf 15101255881) (lf 8781641045777941495816) (lf 15101255881) (lf 15101255881)) (node (lf 7852564565) (lf 1343524) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 11208302727) (lf 17114833137) (lf 7674737344151785357360) (lf 11208302727)) (node (lf 125905692598437) (lf 954848892238331932) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575583) (lf 8412471989217083588638) (lf 12953575583) (lf 12953575583)) (node (lf 1144037465621446814) (lf 6493947546356924235790) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 12147990681) (lf 3522847) (lf 8781650087062056714310) (lf 12147990681)) (node (lf 11068532865974057410596) (lf 98966515908636) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 13490512069) (lf 9298113870836938735660) (lf 13490512069) (lf 13490512069)) (node (lf 1612345298024710182) (lf 87971265249306) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 6862900449933387776138) (lf 3211601) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 132504104607917) (lf 117660629778496) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107603027) (lf 6493947543058389352456) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735783) (lf 122056528871456) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 105014032031887) (lf 3539321) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001394393243) (lf 6420241642551826022428) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117015867253129368) (lf 7674539165976971395084) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 206716307144760) (lf 107763145932836) (lf 206716307144760) (lf 206716307144760))))) (node (node (node (node (lf 286739) (lf 16846119099) (lf 122057602613296) (lf 286739)) (node (lf 53330676293661) (lf 13087522846) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738221912093) (lf 8855247889082935050268) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846119067) (lf 8117306059743079727116) (lf 16846119067) (lf 16846119067))) (node (node (lf 7379454317793297612932) (lf 1144052860462170304) (lf 8117450201319434911804) (lf 7379454317793297612932)) (node (lf 11745435815) (lf 1080971124496269356) (lf 11745435815) (lf 11745435815)) (node (lf 12953575613) (lf 7822203205952626606120) (lf 12953575613) (lf 12953575613)) (node (lf 15101305041) (lf 8707601871202370748430) (lf 15101305041) (lf 15101305041))) (node (node (lf 10671562903) (lf 3309873) (lf 130856782774366) (lf 10671562903)) (node (lf 61027123601455) (lf 125354929586206) (lf 61027123601455) (lf 61027123601455)) (node (lf 1794243) (lf 8265006138411358617658) (lf 1794243) (lf 1794243)) (node (lf 16846282987) (lf 8191147086930162090010) (lf 16846282987) (lf 16846282987))) (node (node (lf 121506840682651) (lf 3342685) (lf 121506840682651) (lf 121506840682651)) (node (lf 1098981675520925860) (lf 139653010145376) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14295916741) (lf 122054918258696) (lf 14295916741) (lf 14295916741)) (node (lf 16175194321) (lf 107762877497376) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 1597587) (lf 139105067049149) (lf 130855037943876) (lf 1597587)) (node (lf 1008911880453079196) (lf 15033171979) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139100906021037) (lf 8412670146501176623132) (lf 139100906021037) (lf 139100906021037)) (node (lf 12839492372788973043740) (lf 96766418878476) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 918828891447050372) (lf 3326217) (lf 108864805060676) (lf 918828891447050372)) (node (lf 31339370061833) (lf 1135023663659057236) (lf 31339370061833) (lf 31339370061833)) (node (lf 581699) (lf 8486511172588747358248) (lf 581699) (lf 581699)) (node (lf 15504007331) (lf 8117414147233648443406) (lf 15504007331) (lf 15504007331))) (node (node (lf 1261038684137005064) (lf 3440955) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1071953480082833550) (lf 105564659515436) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8707854109071898083468) (lf 9298239993616737894484) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091627) (lf 7674737332057157451802) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 121508719730829) (lf 3457383) (lf 121508719730829) (lf 121508719730829)) (node (lf 3825639465) (lf 8855220865286147522584) (lf 3825639465) (lf 3825639465)) (node (lf 14967038163) (lf 7674728314962298044424) (lf 14967038163) (lf 14967038163)) (node (lf 2007251) (lf 8707863089876363362336) (lf 2007251) (lf 2007251)))) (node (node (node (lf 13221601413) (lf 1720444884026638398) (lf 129757271130206) (lf 13221601413)) (node (lf 88255274414894044227608610) (lf 878304192119652376) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592303) (lf 9298185919634883772444) (lf 4362592303) (lf 4362592303)) (node (lf 69825364451359) (lf 8781587004781436207116) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1234031379621265427) (lf 3408153) (lf 130855037943876) (lf 1234031379621265427)) (node (lf 828759099802157192) (lf 1144052856904466556) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1630279) (lf 6862999537914772619308) (lf 1630279) (lf 1630279)) (node (lf 130307497435301) (lf 8781641049076476379150) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1269787) (lf 3293509) (lf 1269787) (lf 1269787)) (node (lf 11216124826914795126824) (lf 123157382692916) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1513271053890756686) (lf 7674476113383164837896) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856929895) (lf 130852219371546) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 86441664369572614550798358) (lf 3359091) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416524441) (lf 9371657643955939688476) (lf 12416524441) (lf 12416524441)) (node (lf 16711868569) (lf 129751499767816) (lf 16711868569) (lf 16711868569)) (node (lf 16712114405) (lf 7231916400593078714404) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 13355835527) (lf 17114800353) (lf 8117504237917893689392) (lf 13355835527)) (node (lf 99517413499013) (lf 1116999920441557020) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325179) (lf 7084333437505344225310) (lf 17114325179) (lf 17114325179)) (node (lf 53332690051105) (lf 8191048001141289992206) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 14295474309) (lf 3326241) (lf 8191345275000580702288) (lf 14295474309)) (node (lf 103915728511117) (lf 116558702215196) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 9150666019036560490540) (lf 14027399365) (lf 14027399365)) (node (lf 131407143297191) (lf 6493992588950267789338) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 8043618172539877081226) (lf 3342673) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1080961229026328744) (lf 139650862661696) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698586323) (lf 84671522357256) (lf 14698586323) (lf 14698586323)) (node (lf 131407411994799) (lf 7231916398394055458848) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 122608365592719) (lf 3391869) (lf 122608365592719) (lf 122608365592719)) (node (lf 1126004373065261210) (lf 8264916049926136627228) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869907) (lf 8707556834106585333772) (lf 6241869907) (lf 6241869907)) (node (lf 2039993) (lf 8117504231320823922724) (lf 2039993) (lf 2039993))))) (node (node (node (node (lf 1138821) (lf 68727329366109) (lf 107764756545596) (lf 1138821)) (node (lf 10625756967207516225564) (lf 13087637548) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570745373) (lf 8264979100320919928860) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057755) (lf 103363488743436) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 122891) (lf 1135043461647171776) (lf 114361826410556) (lf 122891)) (node (lf 15503515811) (lf 963877534318641198) (lf 15503515811) (lf 15503515811)) (node (lf 106115557171377) (lf 9297942731852075089960) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709890896033) (lf 108861181181966) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 14429642899) (lf 3424565) (lf 14429642899) (lf 14429642899)) (node (lf 11142112670088899641358) (lf 94569274638376) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1925259) (lf 9150539925943575281722) (lf 1925259) (lf 1925259)) (node (lf 68726792478821) (lf 7231970438291049119770) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 103914386186381) (lf 3342687) (lf 103914386186381) (lf 103914386186381)) (node (lf 516135) (lf 136354877866086) (lf 516135) (lf 516135)) (node (lf 16443416773) (lf 7231916385199915925512) (lf 16443416773) (lf 16443416773)) (node (lf 16175177905) (lf 108862389141536) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 872488965) (lf 16980484317) (lf 129755660517446) (lf 872488965)) (node (lf 15235063971) (lf 15302418532) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472885) (lf 9371900838335818137628) (lf 139101174472885) (lf 139101174472885)) (node (lf 8265136760400524181660) (lf 103363488743436) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 9961448981879698046982) (lf 3260685) (lf 8191291225207982391364) (lf 9961448981879698046982)) (node (lf 97318121824421) (lf 1144031966183538774) (lf 97318121824421) (lf 97318121824421)) (node (lf 1859779) (lf 9298194933431208296488) (lf 1859779) (lf 1859779)) (node (lf 59930162520133) (lf 7305793436785970806798) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 88520954929289) (lf 3309885) (lf 88520954929289) (lf 88520954929289)) (node (lf 1450033) (lf 123156845821996) (lf 1450033) (lf 1450033)) (node (lf 5436465167) (lf 9372081013107238862932) (lf 5436465167) (lf 5436465167)) (node (lf 139104396091565) (lf 8191291202118238208026) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 18144022454287) (lf 3178861) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362543129) (lf 8855446045267516456984) (lf 4362543129) (lf 4362543129)) (node (lf 14430036119) (lf 7674737322161552801800) (lf 14430036119) (lf 14430036119)) (node (lf 2007157) (lf 8781713116566119088160) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1105927) (lf 17114718431) (lf 7231970450385677025328) (lf 1105927)) (node (lf 95119098552483) (lf 1035935126880305176) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228341791) (lf 9150666010240467468316) (lf 4228341791) (lf 4228341791)) (node (lf 123710025195679) (lf 8781641047976964751372) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 10403111059) (lf 3162395) (lf 114362497499206) (lf 10403111059)) (node (lf 59926672416805) (lf 105563317338136) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027736550504384708614) (lf 7084387488397454164012) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1062975421309026468) (lf 129751902421006) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 85232590957989897477251082) (lf 3227975) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97318524526761) (lf 105565599039546) (lf 97318524526761) (lf 97318524526761)) (node (lf 132506252353737) (lf 6493893499862860808200) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574767) (lf 7231862355198526914592) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 122606352326811) (lf 3539315) (lf 122606352326811) (lf 122606352326811)) (node (lf 34638710399003) (lf 7084306414808068325404) (lf 34638710399003) (lf 34638710399003)) (node (lf 14295834777) (lf 6936615359831718608908) (lf 14295834777) (lf 14295834777)) (node (lf 16980549845) (lf 8191147092427720228900) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1122313) (lf 17114603713) (lf 8781587024572645507120) (lf 1122313)) (node (lf 6641602578041397330052) (lf 1144021518340046878) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9371810785588751483038) (lf 8855301933377975222302) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1585320401457348640) (lf 6936696425724523053070) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 954862087519273106) (lf 3375401) (lf 8707863116264642429008) (lf 954862087519273106)) (node (lf 130304812884133) (lf 126454307012636) (lf 130304812884133) (lf 130304812884133)) (node (lf 936859236700815496) (lf 8486511175887282241582) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857387475110) (lf 103364428267546) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 51129505521691) (lf 3473749) (lf 51129505521691) (lf 51129505521691)) (node (lf 1482805) (lf 16644636792) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 8707583853505326350344) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1144046262788374702) (lf 8191147090228696973344) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 8191210140627843104910) (lf 3539325) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738222026805) (lf 9150359765465805717532) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255168603) (lf 6493974566855176880140) (lf 8255168603) (lf 8255168603)) (node (lf 8389615707) (lf 120957285662756) (lf 8389615707) (lf 8389615707)))))) (node (node (node (node (node (lf 155653) (lf 17114833147) (lf 130852890460196) (lf 155653)) (node (lf 35736342749213) (lf 3473791) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570860085) (lf 7084333436405832597532) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853203) (lf 87970325725196) (lf 14832853203) (lf 14832853203))) (node (node (lf 1188972293469052932) (lf 16980517057) (lf 122057602613296) (lf 1188972293469052932)) (node (lf 8412526040113757855876) (lf 783720902490964012) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11806208975238779568176) (lf 9150666011339979096094) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321437) (lf 8707583856803861233678) (lf 15101321437) (lf 15101321437))) (node (node (lf 1677910035) (lf 3440941) (lf 122060555403356) (lf 1677910035)) (node (lf 1062946280693858444) (lf 92369580261406) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 745539) (lf 9150666020136072118318) (lf 745539) (lf 745539)) (node (lf 7449960547) (lf 122056126218266) (lf 7449960547) (lf 7449960547))) (node (node (lf 51129505521677) (lf 3424599) (lf 51129505521677) (lf 51129505521677)) (node (lf 1387172460931489828) (lf 138552693194836) (lf 1387172460931489828) (lf 1387172460931489828)) (node (lf 1531287651155091538) (lf 8707601867903835865096) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 62129856946225) (lf 103364830920736) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1204359) (lf 14020088513050138345532) (lf 130854501072956) (lf 1204359)) (node (lf 106113677893785) (lf 13087752250) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187765) (lf 9371783744745506291740) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725987057749) (lf 1146892) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 1155085) (lf 3416479) (lf 122058407919676) (lf 1155085)) (node (lf 1384489) (lf 1116999922052169780) (lf 1384489) (lf 1384489)) (node (lf 106115288670369) (lf 8265096200508301541416) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101206689) (lf 130851414065166) (lf 15101206689) (lf 15101206689))) (node (node (lf 1253401) (lf 3408183) (lf 1253401) (lf 1253401)) (node (lf 105015240155279) (lf 125355600674856) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432077) (lf 9298239979323086733370) (lf 14027432077) (lf 14027432077)) (node (lf 68727060930605) (lf 7305793443383040573466) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14832378013) (lf 3391845) (lf 14832378013) (lf 14832378013)) (node (lf 1515671) (lf 6346436649659320827928) (lf 1515671) (lf 1515671)) (node (lf 16443482325) (lf 96766150443016) (lf 16443482325) (lf 16443482325)) (node (lf 958547) (lf 114359947362336) (lf 958547) (lf 958547)))) (node (node (node (lf 4630814725) (lf 139104664395965) (lf 129756331606096) (lf 4630814725)) (node (lf 55528088969251) (lf 16644137080) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100905906333) (lf 8412724189696705167388) (lf 139100905906333) (lf 139100905906333)) (node (lf 1826911) (lf 8117450174931155845132) (lf 1826911) (lf 1826911))) (node (node (lf 86871016292486) (lf 3244303) (lf 120959433146436) (lf 86871016292486)) (node (lf 101716168319113) (lf 1080989267981631588) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953940565910645915652) (lf 6641611587432091074604) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13134604257418382426148) (lf 8781532962685419290638) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 12416393353) (lf 3506497) (lf 12416393353) (lf 12416393353)) (node (lf 62125695688745) (lf 139649520484396) (lf 62125695688745) (lf 62125695688745)) (node (lf 6375989263) (lf 9372063014101892137072) (lf 6375989263) (lf 6375989263)) (node (lf 9298240007368016167116) (lf 120956614574106) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 52229017165839) (lf 3342701) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953526453) (lf 7822131141761518780444) (lf 12953526453) (lf 12953526453)) (node (lf 14430150857) (lf 8707800026287440527368) (lf 14430150857) (lf 14430150857)) (node (lf 8389566565) (lf 114360215797796) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 4764852231) (lf 140203773386943) (lf 107763951239216) (lf 4764852231)) (node (lf 125906229436579) (lf 783712106397941788) (lf 125906229436579) (lf 125906229436579)) (node (lf 96114251527134608856825886) (lf 9372080982320913285148) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144037465621479638) (lf 8781713105571002810380) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 14295474323) (lf 3490077) (lf 8781641079862801956934) (lf 14295474323)) (node (lf 59927477723173) (lf 92369446043676) (lf 59927477723173) (lf 59927477723173)) (node (lf 963880284776317062) (lf 1080973873275338796) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 61029808365639) (lf 7231844337501482516506) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 102814874558611) (lf 3293515) (lf 102814874558611) (lf 102814874558611)) (node (lf 132504104607919) (lf 138550948364346) (lf 132504104607919) (lf 132504104607919)) (node (lf 131956429430984) (lf 8707502788712033533960) (lf 131956429430984) (lf 131956429430984)) (node (lf 110621361578709332567834702) (lf 108862389141536) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 122608365609119) (lf 3449251) (lf 122608365609119) (lf 122608365609119)) (node (lf 1414197357230645274) (lf 9150341751067296202780) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 16711753881) (lf 5903651734897633214476) (lf 16711753881) (lf 16711753881)) (node (lf 9298276040562678857908) (lf 8707709969688055742500) (lf 9298276040562678857908) (lf 9298276040562678857908))))) (node (node (node (node (lf 286727) (lf 17114816731) (lf 108863462883376) (lf 286727)) (node (lf 53330676293663) (lf 13087473688) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977645) (lf 9150368772665060474908) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846151899) (lf 6493992581253686394892) (lf 16846151899) (lf 16846151899))) (node (node (lf 756688309476966532) (lf 16711950529) (lf 130853695766576) (lf 756688309476966532)) (node (lf 6912548903) (lf 1008913530458210348) (lf 6912548903) (lf 6912548903)) (node (lf 11806208974138999439392) (lf 7084324435803647606824) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15101321425) (lf 7305649321597894688782) (lf 15101321425) (lf 15101321425))) (node (node (lf 5838659603) (lf 3506479) (lf 130856648556636) (lf 5838659603)) (node (lf 1433647) (lf 116558836432926) (lf 1433647) (lf 1433647)) (node (lf 1794253) (lf 9297996781644673400884) (lf 1794253) (lf 1794253)) (node (lf 15906726115) (lf 7231916395095520575514) (lf 15906726115) (lf 15906726115))) (node (node (lf 10805813403) (lf 3178845) (lf 10805813403) (lf 10805813403)) (node (lf 12685058213) (lf 131956428636256) (lf 12685058213) (lf 12685058213)) (node (lf 14295916741) (lf 107761266884616) (lf 14295916741) (lf 14295916741)) (node (lf 16175194349) (lf 7674728328156437577760) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 1335435) (lf 16980598973) (lf 122058944790596) (lf 1335435)) (node (lf 864779649745649816) (lf 1638595) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 103916399665325) (lf 1080973872201596956) (lf 103916399665325) (lf 103916399665325)) (node (lf 12839492374438441861204) (lf 7305703363693911605260) (lf 12839492374438441861204) (lf 12839492374438441861204))) (node (node (lf 9887652997285959254020) (lf 3178761) (lf 7674737355146901635140) (lf 9887652997285959254020)) (node (lf 31339370061861) (lf 1116999922857476160) (lf 31339370061861) (lf 31339370061861)) (node (lf 7121298999747529801888) (lf 9298113868637915480104) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504023779) (lf 96766553096206) (lf 15504023779) (lf 15504023779))) (node (node (lf 1261038684137005078) (lf 3522871) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 131404458745999) (lf 95669054717996) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906611405) (lf 1026937276695609428) (lf 15906611405) (lf 15906611405)) (node (lf 13429788193594314407980) (lf 107762474844186) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 12684861581) (lf 3359079) (lf 12684861581) (lf 12684861581)) (node (lf 104465954029718) (lf 8855211858086892765208) (lf 104465954029718) (lf 104465954029718)) (node (lf 52232641372183) (lf 103363220307976) (lf 52232641372183) (lf 52232641372183)) (node (lf 1666398940121808978) (lf 8707854082677108604960) (lf 1666398940121808978) (lf 1666398940121808978)))) (node (node (node (lf 13221568645) (lf 1720444884832075870) (lf 129757136912476) (lf 13221568645)) (node (lf 55528894308389) (lf 17047249022) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808193998979228) (lf 9371954881531346681884) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332690001951) (lf 108861046964236) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1204243) (lf 3358995) (lf 8707863109667572662340) (lf 1204243)) (node (lf 792726454291169416) (lf 1135039060579942512) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8412634141899923931268) (lf 8264925065921484406828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 8191345238716696985614) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10805780617) (lf 3195205) (lf 10805780617) (lf 10805780617)) (node (lf 62126769446957) (lf 102266661453876) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271053890756686) (lf 6493884492663606050824) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9298226494919463764140) (lf 8707863086577828479002) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 52228882882575) (lf 3441009) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953526441) (lf 8855148809891132719132) (lf 12953526441) (lf 12953526441)) (node (lf 15101255833) (lf 122054918258696) (lf 15101255833) (lf 15101255833)) (node (lf 7852564533) (lf 129753378816036) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 13355786375) (lf 17114833121) (lf 8191246178216592326704) (lf 13355786375)) (node (lf 99517145063557) (lf 954870333855924252) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114341567) (lf 8855193846986918133790) (lf 17114341567) (lf 17114341567)) (node (lf 1144036915530088606) (lf 6936669404126758780942) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 14295474329) (lf 3178785) (lf 129755660517446) (lf 14295474329)) (node (lf 103915728511141) (lf 102265050841116) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399367) (lf 9371900847131911159852) (lf 14027399367) (lf 14027399367)) (node (lf 1612349146650951718) (lf 8707583863400931000346) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 8043492070650799079562) (lf 3244369) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 132504104607913) (lf 123158187999296) (lf 132504104607913) (lf 132504104607913)) (node (lf 5704933395) (lf 7231817306008113594376) (lf 5704933395) (lf 5704933395)) (node (lf 132507192058031) (lf 1310752) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 122606218076303) (lf 3187075) (lf 122606218076303) (lf 122606218076303)) (node (lf 138001528610971) (lf 6862963500321660567580) (lf 138001528610971) (lf 138001528610971)) (node (lf 1117015867118911640) (lf 8117261023746805940236) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 206716307144760) (lf 8781532974780047196196) (lf 206716307144760) (lf 206716307144760))))) (node (node (node (node (lf 548883) (lf 9372081034554964132026) (lf 1441840) (lf 548883)) (node (lf 53330676293657) (lf 11275427880) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723839311917) (lf 7084387479601361141788) (lf 68723839311917) (lf 68723839311917)) (node (lf 9224371956933029675162) (lf 90169349013516) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 900812294652502150) (lf 1144052860462039232) (lf 107764756545596) (lf 900812294652502150)) (node (lf 11342766215) (lf 1116999921515298860) (lf 11342766215) (lf 11342766215)) (node (lf 106115691323553) (lf 8264925063722461151272) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843421) (lf 96766553096206) (lf 1843421) (lf 1843421))) (node (node (lf 10268893319) (lf 3326257) (lf 8781713150650979549278) (lf 10268893319)) (node (lf 61026184060943) (lf 131951999451166) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925315) (lf 9298023806540972556346) (lf 1925315) (lf 1925315)) (node (lf 1941613) (lf 96767358402586) (lf 1941613) (lf 1941613))) (node (node (lf 10537361549) (lf 3162463) (lf 10537361549) (lf 10537361549)) (node (lf 516153) (lf 131956697071716) (lf 516153) (lf 516153)) (node (lf 14832804037) (lf 1114120) (lf 14832804037) (lf 14832804037)) (node (lf 16175194289) (lf 8707745996286051516448) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 1597603) (lf 16980549869) (lf 120959567364166) (lf 1597603)) (node (lf 1008911880453079192) (lf 15033524320) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139100906021021) (lf 8855392004271011168284) (lf 139100906021021) (lf 139100906021021)) (node (lf 12839492374438441811996) (lf 8707655913298387664908) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 918828892453707914) (lf 3178765) (lf 8707755023276515573828) (lf 918828892453707914)) (node (lf 10920724719606218145828) (lf 1135023667417153620) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1614019) (lf 8855446054063609479208) (lf 1614019) (lf 1614019)) (node (lf 15772442787) (lf 8191201123528620867598) (lf 15772442787) (lf 15772442787))) (node (node (lf 10805780631) (lf 3522875) (lf 10805780631) (lf 10805780631)) (node (lf 1071961176731410574) (lf 13423181868) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465223) (lf 9372026969911710318676) (lf 5436465223) (lf 5436465223)) (node (lf 139104127639781) (lf 8191246166121964421146) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 8117414157133615939724) (lf 3506535) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 3825639449) (lf 9150368770466037219352) (lf 3825639449) (lf 3825639449)) (node (lf 14430134471) (lf 8117450172732132589576) (lf 14430134471) (lf 14430134471)) (node (lf 2056419) (lf 8781650066171335786528) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1351813) (lf 17114816751) (lf 130856782774366) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 878307490654584856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 9371972895929856196636) (lf 4362592287) (lf 4362592287)) (node (lf 69825364418591) (lf 8191345237617185357836) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1237139) (lf 3424537) (lf 8781713136357328388164) (lf 1237139)) (node (lf 1417261) (lf 85772107743256) (lf 1417261) (lf 1417261)) (node (lf 12027736550504854511682) (lf 7084360466799689891884) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 134705543946405) (lf 122055320911886) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 17044376608787) (lf 3342661) (lf 17044376608787) (lf 17044376608787)) (node (lf 11216124835161333678124) (lf 125356405981236) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 184725470445649) (lf 8117197971152999383048) (lf 184725470445649) (lf 184725470445649)) (node (lf 62129856929839) (lf 8781713113267584204826) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 88521357615255) (lf 3391859) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622825) (lf 6346436651858344083484) (lf 16711622825) (lf 16711622825)) (node (lf 15101239497) (lf 130851011411976) (lf 15101239497) (lf 15101239497)) (node (lf 16712114389) (lf 7305703376888051138596) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 13355901063) (lf 17114800321) (lf 8191291214212866113584) (lf 13355901063)) (node (lf 125906229502117) (lf 1144021518205829148) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 7822203200455068467230) (lf 12819226783) (lf 12819226783)) (node (lf 53332689952801) (lf 84671925010446) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 14295670941) (lf 3195173) (lf 120960238452816) (lf 14295670941)) (node (lf 130304812916909) (lf 117658213859356) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455598217) (lf 9372080991117006307372) (lf 114912455598217) (lf 114912455598217)) (node (lf 130857387704518) (lf 7674584209669826576410) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 1286173) (lf 3375445) (lf 1286173) (lf 1286173)) (node (lf 1080969475564880044) (lf 15034024032) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698602707) (lf 8707556831907562078216) (lf 14698602707) (lf 14698602707)) (node (lf 140203773452463) (lf 7305703374689027883040) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7010483411371519295630) (lf 3416479) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 137451571470490) (lf 8412490002516081475612) (lf 137451571470490) (lf 137451571470490)) (node (lf 8255152219) (lf 8781343810401557757964) (lf 8255152219) (lf 8255152219)) (node (lf 2056315) (lf 8191291207615796346916) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204357) (lf 68726792364093) (lf 108864268189756) (lf 1204357)) (node (lf 10625756967207516209176) (lf 13087653934) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95507501207548606221221916) (lf 8412553052910864777244) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332555816989) (lf 107761535320076) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 221195) (lf 3162371) (lf 8191345264005464424508) (lf 221195)) (node (lf 11745419399) (lf 1008913530592428078) (lf 11745419399) (lf 11745419399)) (node (lf 106115557171361) (lf 7822257249148155150376) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101304993) (lf 120955809267726) (lf 15101304993) (lf 15101304993))) (node (node (lf 10671546503) (lf 3473717) (lf 10671546503) (lf 10671546503)) (node (lf 11142328850567662002214) (lf 95668786282536) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1053962173263921290) (lf 9298113878533520130106) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 59930565189677) (lf 7305757414586021543962) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 121506572230797) (lf 3375457) (lf 121506572230797) (lf 121506572230797)) (node (lf 516119) (lf 138553901154406) (lf 516119) (lf 516119)) (node (lf 1745093) (lf 7305703361494888349704) (lf 1745093) (lf 1745093)) (node (lf 132507057660081) (lf 8707755003485306273824) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 2483101701) (lf 16980484285) (lf 130855172161606) (lf 2483101701)) (node (lf 15235080355) (lf 15436636262) (lf 15235080355) (lf 15235080355)) (node (lf 139101174472861) (lf 8265105201110486532124) (lf 139101174472861) (lf 139101174472861)) (node (lf 9298167940976811344028) (lf 8707709956493916209164) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 9961593097067773902854) (lf 3293453) (lf 114362363281476) (lf 9961593097067773902854)) (node (lf 92919941079177) (lf 1035951072684589152) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 9371981909726180720680) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 8117450176030667472910) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 10268893321) (lf 3211583) (lf 10268893321) (lf 10268893321)) (node (lf 26941189365801) (lf 125355869110316) (lf 26941189365801) (lf 26941189365801)) (node (lf 6375989319) (lf 9150666047623862812768) (lf 6375989319) (lf 6375989319)) (node (lf 139104127590605) (lf 114359544709146) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 34636831121435) (lf 3195245) (lf 34636831121435) (lf 34636831121435)) (node (lf 8120705081) (lf 9150593950447406153752) (lf 8120705081) (lf 8120705081)) (node (lf 122609976631495) (lf 108860778528776) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389599349) (lf 96768029491236) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1006706695) (lf 17114718399) (lf 103365904662576) (lf 1006706695)) (node (lf 99517145063587) (lf 1116999920173121560) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341883) (lf 9298239962830412316700) (lf 8523341883) (lf 8523341883)) (node (lf 123710025162911) (lf 122055186694156) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 14161240211) (lf 3195163) (lf 8707800060372300988486) (lf 14161240211)) (node (lf 33538393350157) (lf 13423018008) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217821735768159698950) (lf 9297996777246626889772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099004218327990436) (lf 130851414065166) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 85232590957988797898440714) (lf 3293511) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106114751783085) (lf 13423296570) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898653896) (lf 6936615357632695353352) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 69826438324327) (lf 90170691190816) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 88521357582479) (lf 3252619) (lf 88521357582479) (lf 88521357582479)) (node (lf 67624059232283) (lf 7822176177757792567324) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711852185) (lf 8190993956846249820172) (lf 16711852185) (lf 16711852185)) (node (lf 16980549813) (lf 8707655926492527198244) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 9740061028098481635332) (lf 16980582641) (lf 8191345257408394657840) (lf 9740061028098481635332)) (node (lf 8412526040113757855906) (lf 774711504212951080) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 8855392005370522796062) (lf 1581121) (lf 1581121)) (node (lf 1585320401457250336) (lf 7231844330904412749838) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 954862087250788484) (lf 3408169) (lf 8781650092559614853200) (lf 954862087250788484)) (node (lf 130303739076749) (lf 131951865233436) (lf 130303739076749) (lf 130303739076749)) (node (lf 647235) (lf 8855446057362144362542) (lf 647235) (lf 647235)) (node (lf 1071983720075411622) (lf 107762474844186) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 33537051025421) (lf 3490133) (lf 33537051025421) (lf 33537051025421)) (node (lf 1387141674337476644) (lf 16913072252) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 1744981) (lf 90169080578056) (lf 1744981) (lf 1744981)) (node (lf 1144046262788341934) (lf 96767761055776) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 8191210140627843072142) (lf 3359103) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738222026797) (lf 9297933718055750565916) (lf 35738222026797) (lf 35738222026797)) (node (lf 6376087579) (lf 6936696424625011425292) (lf 6376087579) (lf 6376087579)) (node (lf 8389615675) (lf 8707854084876131860516) (lf 8389615675) (lf 8389615675)))))) (node (node (node (node (node (lf 286725) (lf 16980599019) (lf 8781713118765142343716) (lf 286725)) (node (lf 53328528793629) (lf 3506559) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064438813) (lf 7822203199355556839452) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846135515) (lf 8707583855704349605900) (lf 16846135515) (lf 16846135515))) (node (node (lf 110511187370119) (lf 16980385985) (lf 8707863098672456384560) (lf 110511187370119)) (node (lf 1368103) (lf 878300894926897196) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568160) (lf 9298239963929923944478) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15101321425) (lf 8781370833098833657870) (lf 15101321425) (lf 15101321425))) (node (node (lf 2080579607) (lf 3359023) (lf 8707863122861712195676) (lf 2080579607)) (node (lf 1062952877965025420) (lf 94568603549726) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 876635) (lf 9298276001523035996206) (lf 876635) (lf 876635)) (node (lf 8255299691) (lf 1261594) (lf 8255299691) (lf 8255299691))) (node (node (lf 51131384602653) (lf 3473751) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916265447589) (lf 123159664394326) (lf 103916265447589) (lf 103916265447589)) (node (lf 1531287650685304900) (lf 8781388844198808289288) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 62129856716849) (lf 8707709967489032486944) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1335431) (lf 14020088509751603462204) (lf 108864805060676) (lf 1335431)) (node (lf 123705863938201) (lf 12886040640) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557187757) (lf 8855301932278463594524) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332555767837) (lf 129751768203276) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 1206980094170578948) (lf 3514795) (lf 129754989428796) (lf 1206980094170578948)) (node (lf 26940786663461) (lf 963877535526600768) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953526449) (lf 8486457129393218813992) (lf 12953526449) (lf 12953526449)) (node (lf 6913040483) (lf 7231916388498450808846) (lf 6913040483) (lf 6913040483))) (node (node (lf 18143619768329) (lf 3424567) (lf 18143619768329) (lf 18143619768329)) (node (lf 131404458762415) (lf 131952670539816) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832738501) (lf 9372026955618059157562) (lf 14832738501) (lf 14832738501)) (node (lf 68726792429613) (lf 7674728324857902694426) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 103914654638221) (lf 3424613) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564839) (lf 6420241640352802766872) (lf 1564839) (lf 1564839)) (node (lf 16443416773) (lf 8707655911099364409352) (lf 16443416773) (lf 16443416773)) (node (lf 1007715) (lf 8781587015776552484896) (lf 1007715) (lf 1007715)))) (node (node (node (lf 9463472261) (lf 139104127525053) (lf 130855843250256) (lf 9463472261)) (node (lf 55528357404707) (lf 16644595832) (lf 55528357404707) (lf 55528357404707)) (node (lf 9298023808194401697964) (lf 8855446047466539712540) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332690034775) (lf 107761535320076) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 95667109314694) (lf 3260687) (lf 8707854102468317904964) (lf 95667109314694)) (node (lf 101716705222793) (lf 1117018065000661092) (lf 101716705222793) (lf 101716705222793)) (node (lf 125908377215173) (lf 6862972516317008347180) (lf 125908377215173) (lf 125908377215173)) (node (lf 13134604253569890156580) (lf 7674737325460087685134) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1253513) (lf 3522881) (lf 1253513) (lf 1253513)) (node (lf 62126769446959) (lf 105564793733166) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731087) (lf 9372081028500401651824) (lf 7449731087) (lf 7449731087)) (node (lf 9298240007368016167084) (lf 8707854079378573721626) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 17044242358287) (lf 3162479) (lf 17044242358287) (lf 17044242358287)) (node (lf 12416622761) (lf 7895918118056491204636) (lf 12416622761) (lf 12416622761)) (node (lf 16711868629) (lf 120955406614536) (lf 16711868629) (lf 16711868629)) (node (lf 8389566549) (lf 120957285662756) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 9597689991) (lf 1148555359906676926) (lf 8707746005082144538672) (lf 9597689991)) (node (lf 99517413531813) (lf 878297595318222876) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575611) (lf 6420223629252828135454) (lf 12953575611) (lf 12953575611)) (node (lf 1008928926708973726) (lf 6051225688587089690638) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 14295670931) (lf 3440927) (lf 122059079008326) (lf 14295670931)) (node (lf 59926403915789) (lf 94568469331996) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035937878814244998) (lf 1135017068803883052) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61029808136231) (lf 7674566195271317061658) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 102815008776339) (lf 3342667) (lf 102815008776339) (lf 102815008776339)) (node (lf 106114751766697) (lf 13423345728) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728595) (lf 8781289765007005958152) (lf 1728595) (lf 1728595)) (node (lf 110620845065368920025317422) (lf 114359947362336) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 87421577519247) (lf 3473785) (lf 87421577519247) (lf 87421577519247)) (node (lf 105016045559963) (lf 9297915703657241051164) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008923978503880856) (lf 84671790792716) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2039929) (lf 7305793448880598712356) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 548871) (lf 17114816699) (lf 114361021104176) (lf 548871)) (node (lf 35736342732825) (lf 10470121500) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221977629) (lf 9297942725255005323292) (lf 35738221977629) (lf 35738221977629)) (node (lf 14967070875) (lf 6936714439023520940044) (lf 14967070875) (lf 14967070875))) (node (node (lf 900803497552822404) (lf 16175079617) (lf 8781713125362212110384) (lf 900803497552822404)) (node (lf 6912598055) (lf 1026927928967725100) (lf 6912598055) (lf 6912598055)) (node (lf 106115691421873) (lf 7822194198753371848744) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025113761) (lf 8191093037137563779086) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 5838725143) (lf 3178801) (lf 8781713149551467921500) (lf 5838725143)) (node (lf 26941189316623) (lf 117658348077086) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925325) (lf 9298023803242437673012) (lf 1925325) (lf 1925325)) (node (lf 16846266603) (lf 7674638252865355120666) (lf 16846266603) (lf 16846266603))) (node (node (lf 88521223397517) (lf 3195229) (lf 88521223397517) (lf 88521223397517)) (node (lf 16443220149) (lf 136354475212896) (lf 16443220149) (lf 16443220149)) (node (lf 1745107) (lf 114358336749576) (lf 1745107) (lf 1745107)) (node (lf 132507192107217) (lf 8117450185926272122912) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1597579) (lf 139105067180253) (lf 1605700) (lf 1597579)) (node (lf 1008894837821505688) (lf 14228676692) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139100906021045) (lf 1135017067730141212) (lf 139100906021045) (lf 139100906021045)) (node (lf 12839366271999406669852) (lf 8117360102938608271372) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 774704907278172292) (lf 3211529) (lf 8117459212916736180292) (lf 774704907278172292)) (node (lf 26940786647049) (lf 131954818023435) (lf 26940786647049) (lf 26940786647049)) (node (lf 1597507) (lf 9371900844932887904296) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 8707655914397899292686) (lf 15772459235) (lf 15772459235))) (node (node (lf 1261038683667218440) (lf 3359035) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 855780697969049742) (lf 98967589650476) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832738445) (lf 1135032463845720164) (lf 14832738445) (lf 14832738445)) (node (lf 13429788191944845590572) (lf 8707745992987516633114) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14832345229) (lf 3408231) (lf 14832345229) (lf 14832345229)) (node (lf 1515577) (lf 6641611576436974796824) (lf 1515577) (lf 1515577)) (node (lf 1540282755446358038) (lf 8781496930589865377800) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 2056437) (lf 8781641058972081029152) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1155205) (lf 1720444884832075838) (lf 130856648556636) (lf 1155205)) (node (lf 55528894341157) (lf 878288798956634136) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 8855464061865049227292) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 8117504218126684389388) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1812127763) (lf 3391763) (lf 8781650085962545086532) (lf 1812127763)) (node (lf 828755251310133384) (lf 1144050657881211000) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8412670170696942895236) (lf 8855220876281263800364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134706081079493) (lf 120955809267726) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 12416458905) (lf 3227973) (lf 12416458905) (lf 12416458905)) (node (lf 62126769446953) (lf 105565196386356) (lf 62126769446953) (lf 62126769446953)) (node (lf 184724396580942) (lf 7231754255613330292744) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298240007367613317292) (lf 8781650062872800903194) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 52231030431759) (lf 3457393) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953526425) (lf 9150296715071022415900) (lf 12953526425) (lf 12953526425)) (node (lf 16711868617) (lf 8707863076682223829000) (lf 16711868617) (lf 16711868617)) (node (lf 7852433461) (lf 130852890460196) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 10134610055) (lf 17114833089) (lf 108863462883376) (lf 10134610055)) (node (lf 125906229469349) (lf 1035935127148740636) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325103) (lf 9150341752166807830558) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 7231817309306648477710) (lf 1843297) (lf 1843297))) (node (node (lf 12147957893) (lf 3211553) (lf 130855172161606) (lf 12147957893)) (node (lf 97318390243469) (lf 105563585773596) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614601) (lf 8855446056262632734764) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143526599) (lf 8781370839695903424538) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 8043618172539944263818) (lf 3260753) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864788446912544936) (lf 131954281152576) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6107619411) (lf 7674539163777948139528) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735727) (lf 129753110380576) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 122608365592731) (lf 3219847) (lf 122608365592731) (lf 122608365592731)) (node (lf 104466222637210) (lf 900814493943431196) (lf 104466222637210) (lf 104466222637210)) (node (lf 1794139) (lf 8191048000041778364428) (lf 1794139) (lf 1794139)) (node (lf 25233924152) (lf 108862657576996) (lf 25233924152) (lf 25233924152))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2072701) (lf 129754184122416) (lf 77978150488493595035746308)) (node (lf 10625612834976808796184) (lf 13087604776) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311901) (lf 900822190524940316) (lf 68723839311901) (lf 68723839311901)) (node (lf 1810525) (lf 8707601870102859120652) (lf 1810525) (lf 1810525))) (node (node (lf 900812294652502148) (lf 1144052859925168320) (lf 8781532987974186729532) (lf 900812294652502148)) (node (lf 15503532199) (lf 1135014320024813612) (lf 15503532199) (lf 15503532199)) (node (lf 12953575601) (lf 8486285992607378423848) (lf 12953575601) (lf 12953575601)) (node (lf 15101304993) (lf 103363622961166) (lf 15101304993) (lf 15101304993))) (node (node (lf 14429659287) (lf 3375413) (lf 130857722298476) (lf 14429659287)) (node (lf 61026049777679) (lf 136350046027806) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925339) (lf 1135017069743407162) (lf 1925339) (lf 1925339)) (node (lf 68727060930667) (lf 8707655920994969059354) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12684861595) (lf 3277151) (lf 12684861595) (lf 12684861595)) (node (lf 466983) (lf 136354743648356) (lf 466983) (lf 466983)) (node (lf 16443482325) (lf 129751499767816) (lf 16443482325) (lf 16443482325)) (node (lf 132507191877809) (lf 8781532972581023940640) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 7158066364012550996100) (lf 16980549853) (lf 122059079008326) (lf 7158066364012550996100)) (node (lf 1008911880453062808) (lf 15033172035) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557138605) (lf 9150539909450900865052) (lf 106115557138605) (lf 106115557138605)) (node (lf 139103053717661) (lf 7231970430594467725324) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 7527046286980775231620) (lf 3195149) (lf 8781541999571487998020) (lf 7527046286980775231620)) (node (lf 10920724715757726105608) (lf 1008923977362178134) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1630403) (lf 9298167911833444024360) (lf 1630403) (lf 1630403)) (node (lf 8634112179769926238370) (lf 103363622961166) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10268893321) (lf 3195197) (lf 10268893321) (lf 10268893321)) (node (lf 8781505959783715618958) (lf 116559775957036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6376005711) (lf 9298276022413756923988) (lf 6376005711) (lf 6376005711)) (node (lf 139104396091621) (lf 108861986488346) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1302559) (lf 3539303) (lf 1302559) (lf 1302559)) (node (lf 8120639541) (lf 9371729699350954491928) (lf 8120639541) (lf 8120639541)) (node (lf 14967038151) (lf 107761266884616) (lf 14967038151) (lf 14967038151)) (node (lf 1859795) (lf 129753110380576) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1613957) (lf 17114816735) (lf 1933420) (lf 1613957)) (node (lf 88255274414894044026257412) (lf 963877532842246168) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 9150620974244193681436) (lf 8523358271) (lf 8523358271)) (node (lf 105784551419033653416149022) (lf 120955675049996) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1269907) (lf 3490073) (lf 8117504250012521594950) (lf 1269907)) (node (lf 33538393350181) (lf 92369177608216) (lf 33538393350181) (lf 33538393350181)) (node (lf 12027664488512300269574) (lf 8855247897879028072492) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1099008066820260036) (lf 8707863079980758712334) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 32437673631771) (lf 3162439) (lf 32437673631771) (lf 32437673631771)) (node (lf 11216124835161333678120) (lf 131953475846196) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 132505178579145) (lf 76974940848136) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574823) (lf 90170691190816) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 88521357615247) (lf 3473779) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622809) (lf 6420223628153316507676) (lf 16711622809) (lf 16711622809)) (node (lf 15101239449) (lf 5903597691702104670220) (lf 15101239449) (lf 15101239449)) (node (lf 16712114357) (lf 7674638258362913259556) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 13356032135) (lf 17114734817) (lf 114361021104176) (lf 13356032135)) (node (lf 125905692565637) (lf 878296495940796446) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325167) (lf 8855220868584682405918) (lf 17114325167) (lf 17114325167)) (node (lf 53332555735073) (lf 8781343811501069385742) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 810733705035399300) (lf 3227941) (lf 8707854109065387671632) (lf 810733705035399300)) (node (lf 130304007577741) (lf 123155772080156) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490495625) (lf 8264952088618760306734) (lf 13490495625) (lf 13490495625)) (node (lf 130857387704486) (lf 8117306067439661121562) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 18143888236557) (lf 3391829) (lf 18143888236557) (lf 18143888236557)) (node (lf 1080969475564880040) (lf 15302459492) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430134419) (lf 8781343808202534502408) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788374758) (lf 7674638256163890004000) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 8191075032088930599054) (lf 3441021) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 137451705688218) (lf 8486276978811053899804) (lf 137451705688218) (lf 137451705688218)) (node (lf 6241869851) (lf 6051252709085342334988) (lf 6241869851) (lf 6241869851)) (node (lf 8523849851) (lf 114360215797796) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1335429) (lf 14020088513050675347548) (lf 120958896275516) (lf 1335429)) (node (lf 106113677910173) (lf 12080734260) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714830349899919622172) (lf 8855274910680699322396) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 68725718605909) (lf 108861046964236) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 1155211) (lf 3195139) (lf 120958896275516) (lf 1155211)) (node (lf 15503581351) (lf 1080959577409585198) (lf 15503581351) (lf 15503581351)) (node (lf 106115557105825) (lf 8855274917277769089064) (lf 106115557105825) (lf 106115557105825)) (node (lf 1843409) (lf 122055320911886) (lf 1843409) (lf 1843409))) (node (node (lf 14429708439) (lf 3506485) (lf 14429708439) (lf 14429708439)) (node (lf 11142328850567594819598) (lf 105564391079976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027432133) (lf 9371900854828492554298) (lf 14027432133) (lf 14027432133)) (node (lf 68726792478765) (lf 8117414153830718210074) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 121508719730843) (lf 3490145) (lf 121508719730843) (lf 121508719730843)) (node (lf 1396149973103722518) (lf 136355548954736) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 2007253) (lf 7674638242969750470664) (lf 2007253) (lf 2007253)) (node (lf 16174948529) (lf 8781541979780278698016) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 4630585349) (lf 16980353213) (lf 120960238452816) (lf 4630585349)) (node (lf 124255955353763) (lf 16107044875) (lf 124255955353763) (lf 124255955353763)) (node (lf 103915996946589) (lf 9150548916650155622428) (lf 103915996946589) (lf 103915996946589)) (node (lf 9298167940976811278492) (lf 8781496932788888633356) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 9961593105863866925062) (lf 3326221) (lf 8707800059272789360708) (lf 9961593105863866925062)) (node (lf 97318121824393) (lf 1080987063388209163) (lf 97318121824393) (lf 97318121824393)) (node (lf 1459221260487139394) (lf 9298275998224501112872) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 64328745918533) (lf 8191237152325639897102) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 10805780617) (lf 3350935) (lf 10805780617) (lf 10805780617)) (node (lf 35737416622125) (lf 131952938975276) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731143) (lf 9298276032309361573990) (lf 7449731143) (lf 7449731143)) (node (lf 139104127590573) (lf 8707800036183045177370) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 52229017165851) (lf 3244397) (lf 52229017165851) (lf 52229017165851)) (node (lf 3825541145) (lf 6346391615862070296604) (lf 3825541145) (lf 3825541145)) (node (lf 122609976533143) (lf 8117504215927661133832) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 103365099356196) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 2617319431) (lf 17114587327) (lf 8707709976285125509168) (lf 2617319431)) (node (lf 125905424130211) (lf 1144021517937393688) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228243487) (lf 9372026939125384740892) (lf 4228243487) (lf 4228243487)) (node (lf 140202833862815) (lf 8781650055176219508748) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 10537345171) (lf 3277083) (lf 8781587036667273412678) (lf 10537345171)) (node (lf 59927477755949) (lf 131951596797976) (lf 59927477755949) (lf 59927477755949)) (node (lf 127008023060679) (lf 900825490133614636) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074083391570215076) (lf 8781713106670514438158) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 87421711769747) (lf 3342663) (lf 87421711769747) (lf 87421711769747)) (node (lf 132503030849709) (lf 123157785346106) (lf 132503030849709) (lf 132503030849709)) (node (lf 123159329734856) (lf 7231763262812585050120) (lf 123159329734856) (lf 123159329734856)) (node (lf 61030076833839) (lf 96767761055776) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 122606352326807) (lf 3375481) (lf 122606352326807) (lf 122606352326807)) (node (lf 1414164371881811994) (lf 8264898035527627112476) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 16711950537) (lf 78074720927756) (lf 16711950537) (lf 16711950537)) (node (lf 16443547861) (lf 8781442902787499622436) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1188963496369373188) (lf 16980582625) (lf 120958090969136) (lf 1188963496369373188)) (node (lf 8412490009117514285188) (lf 878296496611885096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356162593) (lf 9150539910550412492830) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401323032608) (lf 8117288046444081840142) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 954862087519223940) (lf 3424553) (lf 129756331606096) (lf 954862087519223940)) (node (lf 130304812884109) (lf 136349911810076) (lf 130304812884109) (lf 130304812884109)) (node (lf 745551) (lf 9150593962542034059310) (lf 745551) (lf 745551)) (node (lf 1925227) (lf 108861986488346) (lf 1925227) (lf 1925227))) (node (node (lf 51129237069837) (lf 3539285) (lf 51129237069837) (lf 51129237069837)) (node (lf 11363716799950966136868) (lf 123159530176596) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 51132995625029) (lf 6493992579054663139336) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144045712696983726) (lf 8707655924293503942688) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 8191210140077751713934) (lf 3383707) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222026781) (lf 9371720694350722990108) (lf 35738222026781) (lf 35738222026781)) (node (lf 6107586587) (lf 7231844329804901122060) (lf 6107586587) (lf 6107586587)) (node (lf 8523833435) (lf 8781641061171104284708) (lf 8523833435) (lf 8523833435)))))))
set_option maxRecDepth 524288 in
private def p38183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x142c27584e50b7616d427385270a561bbc379850f0a2249ec93f87f30fe249f41d687b91dae3b346ee849919ce1dec44b8327105a3aac18382e119c9339e6ee8ed70a1e14343ca887d1d56205417083e91d6a0c1c40e8ce6a4ff17b40a783ad093222643b68ed524d6032a93dc85510ba1ee41d687f1029e17b27ccc5350a6e152c29c853b0a1649fc33b8f991f6a3a04275807324f6139a93ec50f0a221fcc1d6885d065a032c93e877aa4ff149c882527d8a1e143443e87f30fe20eb43dc8471102949ee8b9876d16f149e629b90caa4eb1fc43dc527391361dbc44a50b78a6e14a486592750a52152c93990b70f1a2de293ac5290a6e49d486552779332244a93ac52d0a5214d429d866f0a1e143493990b70f1a216c334877709be3aec85781e30cee3e2a85bc5350a7216dc85b52738a5a14a429c853b0cde1434333866510b649c68648ec50cee078c7cb526f83c6199a914c043245149b602b85270b46132a935c1dd03c20eb2934c28d1a09499e33b8554a4cb26644e152638a5602da930c42d07260fbc02a826101ae00da92fc04d09ee133a92ec3d505a1496e3fb875b109d49663c98562a4af050c118525580fe230646089ed1159494e0a182369bf737ec0bf8f78a4a3028c050924f874a0e840ff496792ce1422926c94d12d5492e02192498152491e2a79245917e24fc4b9524388e20fba920c0a911720204458c9dd116147c6197829f0eed27f68f889fca47f230c91ec9ef137948ee43885ea82231464088846d0cc948e60c28f10a46f055c1f15235874a0e840fa523393fe27f2918c5fd03960562917d223015148b6461894d93de2532915d135116948a691280a6a44f166431d52258982488e45f893f12a948864ad89dd1189251e4a3894913f5487e00d8023243b051c047491b93ca246a497c9ff125d486e23a832ea43310bc8cc48d793d2229e45388d70259485e14b86f8a42b00ac00d814301f148462349210a42711140da521185260d84197520f829a023a0fdc7c303f5483628884f90abd482e2db8666a41317442af520789f20b42902c58b0f7107ee1db81faa40700ac00d9201828603da8ffc4770ede0a4c19c51fd88ee1de28fdc3a707420b424c0c7c101d21fb63f691f1130144fe15a839f227e23ea8fcc10f01d1248635686f4914b22941c148a9915224828fbc9f512ed47d68f3812ea3e71f043f651f193fe277a15cc3c1057124064e88900a3df37e4710817b1bcd47b64a189e393ca278a8f5c17f1bf147a600d802b01ed479e8db89e8a3cb0edc48cc7c31231473e05191ce85730ae48f1c7ed23c324044e889e6a3bf1cec18349198702229648c88a513c21fb28eec3c10f8609240fdc7ed06fe47044f041f783ee0ea40fd51db843222dc8ecc9ef11dd475e4548946a3ab3d1472b81771f55474e349863aa3a31ab436b51bba37604c246ac9e511a9473e23383eea39b05fc6e351cb81d20a348e3cd05130f261c4d9c9d1136522ae45591c6a39327d446949d39156274c3d651c7930203a28e2c56309f5470e35686f8a38327d448c49239156248c1cf51bf928623fe4f288fe935b27fc4d651bd825a0e7c89f88d0a37723544f28942939f27444e751b9900a1ee2088c51901460284017802d0046006c3338111044607d28dbc8a711ad46d640787b8a367051c04951b19f7a405c1738e18a35f0ba480451ad88b246ae3fe83e0a35326b44ff88d0a34f092c15a51a5935a27fc47d433593fe2602199c333074e0cd28d1c697028646860d28236a33f08e4151519d8c1205b28cdc1d903aa0eb28ccc80b07e9465e3ec88490f6a1b628cac7db10911b8614d86b30ded1b6e36d87b10dc1464e0d291918b4618ea8c7c0d702d946363ef86d6a3170f4c168518980a244c28c3c1a1230b027c02780b0a307217444c5181894e125c1d6517f8b6e13928bec09f05fa14c402880b2937f26fc4a7c9dd129d45ee297804f035e02c2893c053224d45e625b84e6a2ef027c029852b016545d61e683d304691bee17780b285a70a5c37d42cd859a0e8c1694111822604443338519006d45ce05080c6a2e31a3c335516f853e45b635686f6a2d7010416c80a922d30d4c8b3c8b713de24428b2c0a1018a031c048808f023e11d41e9912a8cbb149404f84b700e6139401b855f0162031c062811902be11d432e822103f144c604f9130914702a445c88a3129e130a8b1c8bb22c327244c8515f89621b04261515d89621b0402284c2a2b71c2c8ac8035003e08fc37c86d30eee13443a2880d0fb615cc3dc515985360a643bc51578e1614728aac79d0ac5454e4a988f9933223e28a8c60b0f71453e18a9146a29b183c28e48f7808223dc054c0990151452e0229149855e01840405147813602fa8a2c5af0f5a260c8a1c9f513a9255e4f68956a2831e14395513f93fe248a89ec30d0f020dca89dc065017d44e645a913793da230209dc13b075944d64f688daa267270c4cc88bca263149405948f784aa22e44ee88f6a25f143c2af512d8c4a1f1c411499f9342267a074c5690b5d037e06f80e9006d44ae14b83aca2531f2c391911a84e3097c1388036a24f14ac266512588aa083424551238eea448614f86fca23f0a5c37b511d8b82045c2f6511b8d4e1b1288cc3b107f61212682c6a70dd109a61a6833f1a09096e12d8269006d) (ReplayFast.packedGroup 6 0x14942b1441f842e4c3c81c85411272107c6f08e8505ba4c4424088bd1332244c1aa830d12231a343c992df0a1e158a20fc41f1272085c732930f067627044884e6585ba389a49cd30f042e1a343c989390ac5375e1d284ac9273085c987879310b61a3449c841f1bae120416f833b0a02143c96f8777061a11d414f8e65095a0f4444888172549399644b88990fa221243da86f89baf1a3492c850d216d26f63dc92f70976147249cc2df042e4c3c81c85410676107c4de8939138307b40da92da937b140c2808dd719ce39fa49cc2df12230cec34688db90b61e4c334860f036a4b6220fc217261e0c7e290868324b1085e98790390a7e3ffc98991170a8214fc46d868d1ee206dc10b85252661085e999848105be140439689bd138227bc4e488ef122224e410b933506b2107c094831e91b706dc46d8fbb1dbe39940f6932c91b706dc281850105be4b2446d81ed265e378a46dc48105be140c28084ff036a4a3c40e872d137626f44e089c313da27bc4e4899911b623bc49c8991117a108c319931106f615f46fa8159019a4c7407d528f9cb64a3c7a452c9836e14047438e091f5e07b440e8eef25921cb299cc8f1042d4c4e81c930f1ffe4c4c99bc09f22f54cc62af84f91ba94c4e29f85411dba1a0c30181b70a7e15040f693131f763994996d28f1ea94c4e29082df0a7e140499588170e5a4cb44dd89bd138238246fa89ed13de272424088db122224e499a931306b13ffe98790390a7e15049988fff1dba027c29f80c501920064186911722620b5499985010e5a26f44f789111f724cd62408354a66720748864fffa66240e429f85410a0614047ff8de31dbe4cbe6738ed29fff40e429f9117266240e429f8fff05be4cba7ffc2df252a028429f833b0a06140440e8faf1cb6372c24080ab117a26644e189130e560d541ac86b9061a0a9415780cb25de3ffa998d30f0c061a0c33485210ac6157c97f886b0c714cbe731932d8a021cb44e18999117a4c42995c5990c714ca60a68234a64f0684992c143045d4c8e0a78234936327944d84915927e245298cc0192631489e340922693ab27543d65321809e065498fc0d701fd0c7e22c828b024e0c7a98ec125042d4c6e013827ea633009c13d5317911e2fe2474c9a111d14c560bc8deaa6270a2c29f85410a0613fc20f8423076611640ac80cf063d4a9639689bd13de4a92988c50301554a3e0bc84810a0613fc16e928f117a22d445b899913da27bc48988db11de0d541ac815902b6085c1458459019e0efc18f530fa07214d4821530d90b61e4c286850f25ca4b7c3bb81df053e339297ec69b0a42180c97e8638a61718bc984d2a312d54b064de89ef12d5021644b92c10ef5020e0428001010548960f681b489fb010c28184fd0c7e18e40ba857d244a02b2983c8bb11e20872982c54321cd4c0e3c9885b0aba1714332498593ca2612980c29306614bfe2e28666a5fb180c34181e30cce171497443d787ae0eb297dc81d21c14a7e42d929ea5f3019c023809091e724fc47952f78e261c443dc52f583c64b92979c0a101914bc6240821aa5df0064013830704fd4bb6140838b07594bae8e490df0a8643628e4c5390a6e43aa4bbd1c912ed4ba6290869b0abd4b9e09280f8a5cb1a4485b52e390ca19a2970c7b10f6a212296fc79325bb216c3bd52db8f264b661838bf8a5af1f4442451938a4e464a96ac47125a7202c1f852d18a3a4b3e25d87b8a59b011c058493793de24da965c3cf09594b2628184ff1376270c4f6899911b622f40ac800501594b1e1c580fca58b339411a52c38d4a158a960c30d08fa0d5295fc793257b0c1c59f52bb901e0fc295cc525256f02c405a805106054ad63c985210ac54ace0339172a563031400c80b0a55f20441f852ad939224e245fc93f117d4aae092807ea51f140c94752a98a6e439a953c21b11e3272447852a592220d52951c9ef131d0c7e49389e512160c7a493c927073d4a860a783aca53f1a24334529d8c06216c3428668a523027c948529b830e18c294cc0a3252f035c8ce529581424a42949c03b25094a4603380c4a51f060c055528d81ae183c0b6528b8a5e02840d480b0a51300ec0545287a4ee25c2942c5010a954a0e05388b5116e27b44f788db115e05640058080a50313ac8bf4e9b80760202299c5110189139e2738533250214d429c853b250619dc81e850d0cde216c3348e9b03c63d92941c5270a6a4382940c5330a6a409a46fc9c911bd39262cc81b10c7914ce2998e48a4e31e543bd4e4989ce14e4337850d24e2149c2978e4924ff216c93dc5b70cc949c627385b709ce14e429d866f0a1a142c333866510b649c42958de309d601cc27252718a7214ec93850b790b619a2299c4e7216e14e429d866f0a6649ea93ec04d012520b641688390f7149ee286850b0b6e199442d927b00e645fc27590d2a4f73b142938ed28a67029429c853b0cde1524286850b0c2e19dc29985b709d6199427184e510b6217c150807300ea3a1c1d6814f24f31fcc2f54f99853e0cc22a5c7f10151139e85b85350a6e152c29c853b24f23e6427390e700e63b52766c1431d6b167407c4eab85da0dba273c4e721cd339e40e8ce69bbb050c2ce80d700ae03e2673c2e903121cb489980aa89cf16742734ce5893212a41d647f1a2661cb2273c66f2226)) (q (ReplayFast.packedGroup 6 0x29a055c099015502b604c80ac934f063473249a19dde252629a91c8926b252449a48eb929223aa46cc94911b1249e4f2892692f327944d3493f93ca25e2470c93f11c1232e49f88ca8a1327bc284401793de005a47ac9ef11e926264d0898892fb26844be48e5934223924d2c9d1135126664fa89d4913f27d444f499593ea27ca4b2c9f5134924c64fa893081a727fc069490793fe241a49dc999127522864ee88a092b727744ad492593da249244ec9ed1139258e4f689c692c327b44ca47ad93b61eb249ec9d90f5924ae4eb87ac8e1326e4384450992c61422494c9650a1124964b0850888cb24f4232439f92560e7a467c929073d2336492839e81a72334069489f919e034a00bc89f002d22864508016913b227400b5311831e02c4286816ca277150404d913aa61f0134266525f896a497a906c6a12419498e04f9262a4b7118492d519d814646720b7c0a302dd05ae051816a82e3028c0b84173814605ca274c4b709d1138e25b84e281970284065416d814605b22bdc4b90af502d604f80b4816f027c05b40af813e02ba265c4b50995139625b84e48d6f12ec35b44c9896a1322268c4b509a1133e25a84ce899b12d426640c581420312059c09f016502c604f80b08b4312d42d0526d896a49b2893c4b5224d27262be863a932f27244cb530d8de60a8a981c06d027e012497fc4f1011d4bf61d68141071603da97ac94d115d168602c85270b421b5426852eb8d2e46427ffc6071ffd4b8e25b84eb24d9464629391909ccb028473252db8642467a96cc3210759272e4cc89caa5af149c966c4b50b2a1342964c04d0a4e12d42ca84f709954a9609f92a4a57f129495a52bd80aa09fa05fc065013612cc45788c312b201fc04080bd017e135c084845f051644fa95dc04305ce1b0445152b9813622bc461807f017a04940db822ea56b01a495a52b7892a0c9c1bb528d81324a3295ac06b07594a9695280f8a5631c043b4513f9d3601fc1df913ea54b009404651a5a34a0ad294bc9bf0e554a4e04f852f03524b32947c57d250548960219224a51b00ec91248b3927e22ca912d2250aa14a0e2d481250bcd48964b588b7014d025e1738fbe812b025400c8096a41312d4293859500b2132a8ecc521231f1a642b1517b903a18c28a1c0611d350a161cf87ad2286249213ec285003e09f2063c0a100e20cac06351718fb2212285bc3c701ed42ae0f383ac9fff18143dc4eefa5d614f429f90fc819303248214ee9836a2b9a773cee703064c52773ce0102fa3b9a76fc9df0fd124b61cf89491259032606485350f1240ea72dc89725ae226246ec9ef11b938fe01880fc9bfb280c6f1c9e30fd1263e8ec898e863f0c1c1424217896a147c26540c9842e032481c85411d6d085e06490390a7a429410b817501924c3c81c853f0676396c6f18175138237f418f8de89383028430789c09bfb05d471f8f891dbe05dc29086030d0618ec791855f03da4bfa6f4cee31bfa37a40bd8e389dc73b8c0bb81851e3d3b8e7c1817f1dc53b7e71f90a3030a3e2227ec2e11c35085e0649039042e13f249cc8af116f27bc45b44fd8a7a429210bc0c9261e40e410b8525127213f26f6c26b0599236e25c851c842f03249879039042e37b427e455985c2408a10bc0c91c3603248119039261e032427e893905c24c3c19d82170ab24af210bd30f05c240e4064821709fa0cec96d922511b53b4e343855c938712d402c84cc89fb14fc854421781924c3c81c85210c061a0c49c85210a7e14048558e3f05c24c4445e899913861cb440b853f0c7213f42d19096819340e406482170a7a150476a4e8781464a3273bc525230d26464c889c912a11a3e301863a883f14349044217a072150429f930f042e032476e868f0f2624e42b28521261a107a732c1d7252d396e34781e3045e08cc73285630abe21e472d4e658d1e1434334866710f217442b240c9a072032429e90509cbf2074396450380764a0a064c2170a0602840f180c500de01c4064930f042e1a3c292855f19ca08d495084771cb717448b84503a61e085c2818deda5ea143449c4de1a2ce0d52281d0390a7e445c98782170a06078c94a90390a7e0b7c886881d1cc64a4c6cc450383c61a3c290860325fa158c4358668842f4c3c28190390a7a14fc10b869f0a4a158c3c991128a0740e410b8ded05be40e429e853f042e3784987850306764afa704c0671c0701240464ce790ba0cb43bd45038a061404884911519ce397a6f0d30f0d2637826ebc46b1bae07f26fac47107e537b629e91109bc340e498782170a7a14fc95a9112842f4c3c81c853f0a82085c3438de09bc7149404f92b69bc30cec6f08de31bda3a0c0c38ece9bdb05d40508df5257237966f2818302f2061c6f64df58c1e07b4050816f0cd24b8c95d4de59bea06240c08de49beb380c0be8ee89bc705d46f18df51c123a1c0c38ed29c13027c29281ed256137d66fa8179030e3d226facfaf03023bba6f1cde31f5e06247044de38306061c72d4de182ea1484301863f0c764c0c30181751bc2060c0bc8df51bc639dc04f80d7233a05c40f792d29beb180c050917b014227046fa4de18c063a1c0508de122f638226f0c0a102ea05f477789c183da463a20fc79310b6225c44c87d1109218342e78664842f4c3c10b841f0a4a24e634692589227) (q (ReplayFast.packedGroup 6 0x17d42f9803f09ae01fc084949aa5cf15f4973549b8982130c26b84d90b021a9c8a252278c0606bc913549984ea0e4aa34c59d28d1525e9488475256552560f99290a927195c2d484e4a9230c54060548f82e24b540b649d980da45e44ec84e4a91b01b425b84f122fd453e2a3914ea91714bc0ce80b0a9130edc3f554878d6213a2a42c5b70dee13a2a41c63f0c761f6c40387b88ee3180c2db868109d21dc4332493d933e24f2a40c47102e151fe0f69290a8fb0bdc059547b836e0862a0ec1c50ce65072a3cc6130c2251de36486cf0f7151d69c4941728e7232c4c954718ece272c464546f8a8251b60dd9312a8d71654a34c4eb0995519e14d86b3047d51963609140a8c3019c96c89ef28c1518e3408638a8c3051470451418e024502a28c04d096a14a498784cb0d924e34a28938aa8bf054409e83aca5a320bc9f192d0a8bb1f6436c545b8a86249296cc0c525b245caa2cc32b065a0eb2a2bc06726595156340863aa8a707c40f983aca5b311d496c53898ce64e22a28c6130a39513e0cc944d81ae05c2957c51d255e05c22dec8af116e4c7212bc0d90b7a15ea009c0cd002603fc1bd8256a897099401b544984720eb2a23c1bf288b17f40ac54438d2a18e2963c149258d51062dd83aca87f01bc03883aca80b14a4a02543d80b2143430986110daa1342855c1eb2155502606b9409264550ee4be893ca81305c40f59408a87315a435385850d8a50de4d2897aa86b0a348d29268a86715a42d7858523ee260aa18d2cd0d9a16847ff8527096a166405086810a3a18e440386d501b25042a17c057285b14a42ce84caa85724b44c585af01d217cc31754298bee06ec46f8158a84f009c14054258afa275aa11c14902720eb2a10c0550725507e25b9156a83b505c10c88f1118d46ce02491b2a2cb06648b2541b8096023aa0cc0770759505e2a281c50179505606b9413809216640a380f8a82316cc2bd540f80ca15040dd8177281b02f489c80a6a81714b442085a50c814536051914ca8134b4c32054078c824b540b854058da64e42a01c05d00fd50069f380a6a7ff011c05853fd8a620bf402880b6a7f714c417b80b4a7f30b6405453f7a7ca44ea9fac3cd05954fce07b87e301f137d64058df4a7e3078c94a53ef818e4fb69359294a7d7053499653e981524f9e91184c2a7cb230c45b80a8a7c71c3c9f0c70d0f714f7e07b80f90fc60e4a9eec4d9061a1b8c3bc53db902e18b29ecc4b50a5214729ebd1c30ef14f562da857aa7a70a940404eb580ae3ad24e1c52913854f462da93cf81b215ea9e6c2cd16414f2e018827e93871b4c4e153c985b20abc9dad3b52285040626c9221227503ee080801d01f54f1e16c82af278b4a2449c8e9a91ef003447b414f829e08da9e1c82f0f714f0629486c90d9e131c7ff86410e6a14729dfc6110f714ef6353828d0dd21f2c4d789650d89236e420882f1ffe236c3dc53bb83ae4d3a9dcc46f25a54e4638582f127214ede16c914b276b24e494453b3929a22c49bed37d25113b3602b8ecca5af016436992d6a76318343dc53af87aa0b2a9d6d13922754eae27b808ea75327bc04653a7906a1ee29d2c52d274720ec3a252bb85e24aea9d0c8c3116e02aa9cfc2f722ed4e7602c86d309a14e6e44d8899100a219a239c473101e219a4d9c6c51257269449548cf9366233a9ccd26b018a4bcc037832507594e5e062806f07594e562ce84d0a7271c2c9c8c7910e914d5e2a39356a71f012c03382c3029a02329c6c70f0e1a4e2e2c6859b0f714aee025879105860dcc95b8379064604ec95d53898be218ba09dc14b02754e1e2df8122a70b25549c1c8bf014d4e0645a80a6a6ff16ec091537d8086450c9bdc24b09854de611c8338a6ef01342ce9360a6eb25649b9c8b7014d4dc602882ef015d4dbe42d8664a6db204c6fa536b8232047401b5369a26e02f246fc8df118e02f29b3c025011d4d9640687b8a6c71f7c36c536189ee132a9afc5c909c94d762db84e2a6b74bd426153598a56014c058535780ba453a9aac4ab04594d4e2558234a6a326644d7534f831a4c8a26ec77f0cd61b8c2d484dca69b17c44b3534b80e60c340655349847200da9a3c5f702b54d16255879506ed4d0e49a8a08a683015c268533f8e5a141c318533d831a459236ac6cd0daa1ee2972c60f25c94cee0e6892ca6671f4c35686d8a663216c44b52fd80aa4bf2997d1350bee056400a892492bb1d9c4e5895ca65b012c161808ca647035c0b652bf892a4afa98ec03b014d380e09f8e02a59b149c02b92cca62b0ca48b9531380ba02f295dd2bf01194a861709288a51b04d4950523186524bca914c05d228d251e4a38822a39301cc065516581ae03e289fc6050c0e1b343dc51198cd23bbe407847307e1399618a913a9373072c4dc89ff801602f24fac03101ed27ce38083150ed127be15f82c7075927b603980c493cb129499149dd80ba22d489b914693b700ec89f49d980ce45924ebc0992451228e02188a293ab14d494649d18a6a15424e3c4b1257526e604e92308df7027c37d44c189621302262c4b1098912fe25884be898712c426144dd896613720aec09d02b9056e04e815a89ab12cc26a44db8966136a26cc4b309b1056604e81588183026c06040bb813602ea05ec09b0179135e25984d69353114488c40a78132) (ReplayFast.packedGroup 6 0x589e3c09400ac4b180c332562380ba14ec45a88b9226e22c48a380bd0102577c083845f051658861df91bcac3f05f44dc44d180a61342b0ec05d0a7653fea7f807eac37051c2f656198a7e135ab0bc031003e03f271fc0551c7e0a0ab0ad1e30569584e2b4858492df25bc2a75247a48e029ab08c4b70a39583e02e853b26262304aef560d82ee55b2b05c07309c93b5e2a08ed6ac1325944f0560784960934211560589d61322a13c019284d580e29c96018f0e1542aadc6972ab557fe02a80fd2bfb00c414055fb87fa2d3aafcc5412b01094629d854e801b003412855f783964c4aafac52f035202d2af9c1b101f557c67488ec10d823b6aaf7c52f036602daaf6c6d52bd701642684cd985d23362af4c2f12a89579e02e94fb0101579682b95d585d24082707cde705d23c22671c2dd235e405a66eccdd2baa383a66eccdb235e386266dce3d1c6933566698cd51c4e33661718fcc99ab334c17282e91c15334e6698ce319b20fec66e4cd399a6336c2028cd499a710042088cd2abc7044c0ff55e1807e4d6caefc03f00fd577602180a8abb714ec8a352558a76017492a9146abb306acaebc83f0c7957561708e3c937344d489b85451371500645b896b0aa1417e3c695449aa301740328d509fcb010ca00411b823600da7eec6ef09d13f4617482e71fa138f671e905f05c63f7271ec2dd05b23f92707ce0f1c7a385e16b8e16aba7046401b4e159c2a1b0473055d180ba02eaae7c7f72aa6208c4ca8a00ab9b192c07455cba4662672ae4c53b0aa1571e92685509c1f0b8416d82df1c1d571628b850d0f1a1d12ae1c7c32911570645489faab7f010c91784c09b3b019402e8d9cab7b00f4addc05d010156e60be80aaab6f015407b55b581aa03da451c4b1114556ce89b913a92a701544a980f89daf14f476b44df8b82137c2f655b18f261572ad7c7010a722492ad6c7890aa54da602e9369116949c642d9270ab570b843c2872cab5306dc33355a78346128c11855a593fe0562ad1c17f0bee0562ad0c047011d567e0f680c4a4ff1434344927eab3b17c429b8508ab3752347f755998b8e1392acbc8b9116e253c4b584c10a9e15f4337863cab2b019426c55938e9e2bfa321d579251118f631e850d0c85564614f958f88ea0cc2ac6c5250161562e0bb82e10155562608e8113011d561e0219500ab0b023c048829328bd560e023947c8fe31fc4056558180ca135a4c8c9910c654ea609f8049092a127c25293df256a03549d4557f83ae0312abec531230955ee9228552aaf300ec02e9229017a3a6c03f845f020e0cf414589da828b0514abbc38901ed55d645e88c90152000405e557380c2135aab8d24d098155be0bf956d8086029aab5c019004a18240ce8171233a02dc31f847108664b4aa3ec53128f955a627880932acf174c272474f8f7e1fa23a3c7470a1e1d3aab2c76d053e1bda0b7c60f02dd46fe01b8299075920268df848a900f201c404851ca85b015c275942caac7118442755618032009c141555f865a55760f092f2aab714bc0d4863a8d37148434d856287c720041f143f388ce0fcaaacc7c70c56208aaabc1ff2aab01cc8b955538fee213a8f3c7c1025a479c3f5448788ae121aaa8c455090d553e28f930eaa9b0ef43f591ed090d552e280896d0aa155263c489d0aa8f14ec2a894ed228d5516385874aaa4f148c2ae54bf8136072c2fe94bf0179457e45c88b7129e457ca9384c2aa87180c28e5541808254fe17380a8aa7b0004053553b8f221de2a9cd4db13a154de17780b6a9b30614a6c94e4aa6b11e443354df8d2a537aa99c9571162526a9f1c57b27c554c631d86430bde205ca97c92513761cb237dc0510df554b63c589cd2a5726c44c295298dd21eac2d7552780c222bc4ac807f010213641df9434aa4b22c49735523a6a249a2a4dc0610be2526aa40d4812645548615a88fd0d89547e030803f096222bc4ac896b00fe135c2a781270cea084405389d7117250cc4a787cb098554760f18234aa37180c33355198a2e1d2247ec96511f9545e28b863aaa2b01bc8c055138fd647b424255118d0a4dbaa87c04f035e02daa86c1750c61542e2c5859727c554263079507832a4c8aa82d503248a5392a81c03b2a03061405354ffa9c6153aa7ec60902e153ee9b488aca9f306340ed9322a7c31d3c3a4880727c153de0f180c4a9eb078c11954f3895608daa78c677037653be29d94e90a9d53b64658972a9d724944b454e992d244dc98954e7837602f2a72c6770a9d538e4598972919b005c44f88cca9c3216c33554df907618e2a6ed2d302e5536e4ad896ca7af1c2c3c88329018e4f5c3a454d9a48a029aa6bd3090c69535692280a8a9a717dc28454d183c648c2a67d3f30f71533689b890ea99715140e280c0a99344dca4e54c7804a024aa62c60f03f9530e4a684c0a9831c2c3bd54bf9196259aa5ec03f0a824c4c916d22d098552663f09498a97717848c8495381aa0eb212ac4c312a6255447c88b304aa52e60068080a96f0fc4408851ca96b205c3a654b390160fcaa58c1471c11454e8a98254a95f00dc0718282a95b0a941b954ab91660202a54d2d903e307c406254a7929a130aa52c6ad0f71528e306860b28ed24a69328928a94322cc4b3549f808a1b04262549d80ca150405e52e7807e1304973807ea937)))) (q (q (ReplayFast.packedGroup 6 0x5df62348336aebb211cbae577b8f0a1d9abbcc5f10cad1d863b08658914322844625777836e5dd63509324aee706340ec971908ce08c2bb8d28d01ed5dbe024813f267947f68fe8776ade3012cb78576d809212dc05180d72d3200dabb5c6ad223d5da69469576aecf13c48d9568180aa5a024e4d5a9139255b2bb2c4b113ad553e29586faa4c7014c931529983324a6227ac4f52a9d5d8e03095deaec314d4b24575f8d26157aa32c2db28c9518e3019462aebb18240cf8640aeb706441f381d902d55936290964caeb31a0c2b157578a461e742b0520f8092483abaac553248a5b12ba9c067241d5d4609f8e09058a4fbaba7d3430cb145562919154ae9b44e4afb52b980ba4ae2ba5c07f08be0a2c08389daae93038401b57478a6e19c42a757298a6e5ca2ba2c05d282d5d0e2f88630ae83274c4f88822a59f12e4967465d8a4a02cc27680732aaa19744f6856122f20a6423a835f0eda0cc2a03c52f035e035c30494072a0d5cfe02d92e6ae7b0654b9dc0d725cd52d631886ff29695ce617e874cae6f06544e05655acaa2742b9ac9a50d8d5cce0399280ae6314e43c18550a95b0c34a56572f896617c429e8924a72b015c9ca54f98c1e53e2b96c60903264baa4b7c62f0a6e45844b7572b8a8a524a9cec529273951ae293946aa9d314eca7494e4a6db252c4aa894f226e22cc4b6914701020d142a8416982d24db28a9d15309855ca633a854e933707142a286730be2266ab93c0d702e55c962db85e6ae4714eca7257218a8a02f2b8fc57d2b5152aea558954ae3b1a842b2545b8be2516aac2c06726294a5603392952b0a4aca9dcc43327714d0e22e880107c24d0c427571b8a6202dab8cc0d702d54d2625b807726915c5e3fe8822ae2b028c04f8de99bca37a2b89c64d23f15c4614787591a095c3e20a872710415c363df970b87821faab84c3c323e55c1e1e087eeadc31174b704de39bc627dab82c9e30fd55c0e19a89f0a3e3146c05091f106655c0608f81fea377041c1dd91bb2aa15bfe084812ca35724bc8d55489890a1f0ca4456fd88de0cbab7dc7bd0fd55be63e48380adef0f14b7ac7dd07255bce1738fc4ade30b0c13f56d181465b42b77c7f710a15bb6237877aa91347b4a445369a6d24c72b75d233109d5ba6411969b932a2782b3cc5472d3554fe021953f2446527aaa6c7bd2a9948ae2fb9679245602aab73c83f0c7d5b9640088508b7b00ec02e85bd010157a63c895e8adc71ae47f256e19002193c42848098772202415a56df87961f5c1c953dd8a824f72956d2ad11755b7628d851105e21d2a485c92712160c72b6dc30d06ed5b663cd96d7907a1d2ab6ac8ff05695b4e91988faada311bc1f756cf908e1d2a51aca39146a00da299c1d7031e4c4405880250a655b362768564ab0b11d4ac256cb800a056290ec5990bcd459e024921c86b30d648b380aaad93217c0f286689337266c32b56c787a60eb2b62c18501555b0e0258387058a09eab60c35307720d52b5fc2d726695af60d996aaa7f301049fc56bb908a1ee2b5cc2af05b20d62067c0cf020e0562b5bc5bb0de60eb2b5ac1952309597616b965cad674d5c18a94ccabef1514afb54cda99a0d4ab55c0512d555ac63dc92f70976550a2a9c6770aa55abe02882f901655ab60f580d7255d5aae17c80b6ad230184b4856a98d42157ab48d69113a15a9e4428236ad375a6c8a356258b6e5892b52c5a909d14c269848630ac4348a4145805d017a00ec03f810708be5882b51c515006d5a861949554a9d753ac2a6569f828e0252a7dd4fb00fd5a760db847d04354c7e02a8599071a4c7a98dc01926355a6e46489cb0ed15a6601386e122f1257629f895d2c915a5e277969580da45e24cdc99b119602f2b49c53b00ba1544b48d4e301015a3e4e894e322855a362fb81bb02b55a2e0239130ad13175404a56878a5e06749ff40db81b607540b65685834e02bab41c18725e15a061c6827aacff065c4e0567d8346128c226567b81aa04dc07e567982fe0562b3bd163015559d61618378ace71b4436587b8ace319c4b37c5370aa5139e2a884e70aa9547e29a951eaa331434a8c566d903a1c043f8566b88b624b2b34c28d0dd71a9c375566783864c4ab32c0730dde45e2b31c5390f06154aac0c5412b014a0e45c88b1116a255c030853f00fe4a0c26b53298d424ca2b30c7010e0e26ca9eec065226e255c9ee9146acbf14c417f80b4acbb12041ac565b8d0e157ab2cc5f702f605629b0c0470a564d82b2bc1870ce617c48bd5655a5821caab29c03f0981594695994972b0956a602184c0a6a31a9c38193511a09524e2f88961226e19cca0b81c500b6524aac0c957226e0194ac080bd0b5256a2b27c5210d261572399c52d0a2e1ccc320564d8d26592e276855eac93018426c5647902e1ca2b22c2e1015127260ba89c8ac870b849425641818a08d4037807119c958fe34f8564a70718c49c18992ac7b049411b563b8a461a343cc855cac73078c4f65281896e4a02ac8c9ed22e616dcac884e8ac6f48ac053563580e645fe25b917eac6720f43a354df89360b041bc45898c06160e29694de873316243d28582826718943e38588825704cc1cc812aac6314949ff562f80765872a0cc0752831508607d80d70fae0f2ca1080f8ac5b14ac265562b87560b42b14c9b91169) (q (ReplayFast.packedGroup 6 0x580c82c56bd84761adaa03c77120ae36544b5894d2ca615f44b988f3247a1e24c2b96bd244e501c82a8f0b309e4092c2bc7012a1e06bc16a872d102e1a5431e4771a0ae36543b8878930ae499c82558578ee261563c4896b254648f4c2a9021209619dcc23585585f200fc4b5894d09861ae44b688b12ca615f4be04771ad7a14bc3c480a130aa5ca42a880c900e6414425b8770b0ab5af44b988f3244e4084a039051309e3c1ac29c57d2bfd61462d9936eb09f19d4978435780a20d5ac12c09d3049613603985b709d1612e2b4943b2c256126380872cb08f0b7c40e933f830e4cfac22c86110291dc63b89542b08703fcc20c031050551360ca944caa971e24aa5583f92fa26d2c1ec7cb3077446c68289ad1345040e0819042a0db1c043c2906cb04b17dcad74103b04a38940819056b0671b047ae410382063db2c13d7c71df1525620881faa5531b04c13506d808a1b0416d929696ab14d429b906c8207040c80a435785f260d20d9c7012031046600296588207525408185352551040e3c494b1054a06cca4a87890aa225ac4a6915d12e249dc15280670142525c94892b3061a4cd41a9835709063f2c02382d50166142c0578175036e15444b5894d22ba25cc479807b058a040c08c983304e25eec10c812f11a647041be8b5716a62d54441872716b106ce0d9830d256560e633b9104a92b1e2402392b3061a52c415281b3292a14d406490e124ce25c493b835305aa60d2a4ac7890aa225ac4a6915d292a3f2a0d9c0470a5e4ffc05981b305aa032494358378f0e290a878c5390a6a43c2943c551250e0d4aa4ad49503e20b12c1ac1ad015d60ce12e8267006e142c0595831809204dc06a80f8858b0b1415e83acb05f065c0b8582d8e025f1ac15c11307594cd616f9334afe70464bf952f1837e4bc2c14c1b10c75552e8ae80450d820b6c4a7954b252d609e3809296b04b38942789650b0471e0c84658218f0e445ac0fc46f066160763318894b03700c413d5819871a57ca978c17925e1605e19691c8b02b11dc23488949cbf0b7c72f58118bee6042c09c30d2aa954be38087852a5d004e46e88f50026511aa03c5992d7a501ac08c17b0c5d603e06b819701f160364c69656b01702742fb8553301356bc4b4580785f25a02c02c19d300718243204657837e17f432b580181ae065407c57ff81ae065cadb57fd8d2a5fbabe3c09d2f8d5fee3079726aff31b0416d872aab1f27b4ac79554afef057c01b57f588d612b2bf9c47102ce07e2b28c067008e59424c7c1870ce6595c4c792f0908b5fbc31d88451ffd5fc6bf788371ffd5fbe31f863d0b2e3ffabf6c18304355ab630496aca89f1824a27544b864a4bcc235837484f309e4a2553cb803a4f2a9e9c2c1071609f2771c05b27a64c6a6f2c0a51bca3b8abf5c18303123e82bf4c2e31f895f9eb9381b4afcb010c0bf97e522c602b2bf2c5f702fe18c2bf0c38d03465f82bf1c4b709f628b2bf0c49f08995f7e28685170e954e669cc827d2ac20aec16097d9272d4e661c593992fbb0eac96cc07125b15f6e19292f2a13b01cc4f681dd25b13d2684e817d03123d2284ecf2302fe428a399c52d0e8e1ccc3a64faf82ea060c77189c121393e267c481891f5d488e056922309815f6619281e10195442629c85372211382609f8e08af1f1e44bc757d785ea211c3a357d580865eb6a6a8550aba7197c33185e883e301bc0f849d98a5a211cbd697d28113555419289ed00ce0b1c4ec808922f2139408f912a93b30b1caaa8325064227b425b958500ce2764bce84e90dc2574abe9c2f52d9d5f468bf8dcca71306149c457cf8a5a1d1428b8638af9b14fcab957cbaf025ca2be4c5372f8f17f449257c1871a38fc13e8125054a020a1c3c2c1070d0546a2b81512f815f1629c853521c95f0e0a38e09058e5f0603394a8af7f17f40df815aaf7b18c427f854eaf7719dc33a9048af73046408995b6af6f015413e8283054a00c4adb80ff024a15f404192f52ca54ab606281e725b1107605692ad08395ed6162808caf671a1c33457b181ae065c02a838d01fd4efe30993beaf5f019c90757ad8a2e18fab37c6752cdd4936260924d0aa95eae4b59670ad5b028494c81992d595ea6abd80a6af4f078c97957a580e245ca1c3c38704f95e8e23392d2af431f841c9579f8f5e1ed436e5397a4d64e5abc7c3290e165e3c98a877b06e60dd4979811d08f20f34895579d823e0eb2bcdc89d11595e664b18968aba7019c05089ef0112574abcbc0432f022742bcac4c3249a5d1ababc4f92ead5e4e1c6827ca2a701148a9566d85d259b2a5fc545297d50a60bd9428a65f0274997570f8f8a5c3a8ddc209237548ae0bf922aaad714bcab557918a6a5392ab4c06d2ad1479e1e191e693e71e144f9568d82f65a32b64c6912d9156e617495b899c70fe46714fd185c23f428d7c2e1235d05160248144812f0ba404b578f865254ea9c3c075270d59ee024967aaf1b115cb7755958a825652b72c45d2dc9576634e95d887c711741f154118c165042913c52f244d51a602b9468a5cb076c9725297a52e130abc5c1f308ee032aa87c52f2a1d5af629796bcadef10ecb7b562d80a658b2268c52b09a15e26337863eaf0f5e042a856cf8a5a5b3abc2c49f06f15e0e95f8236af034934261541583325052bbfc11303f9) (ReplayFast.packedGroup 6 0xdc4152969301021c8c9ad522d80ba010c29d954724521c8c91654c38afa530abccd7310a721e0cbcc588f846a0ddcae8c1b7061a5742c46c10708be276e18b89da9293010c4a4588b916e25344e456db80ba22bc4618e9b24520a94b6d40bb836e02ea397c50b0ac5188e0218955117e02b44a5809909621c04c3586230e5d48162cb9204b113010c31c863f0afa05d4911529580924a52bffc38d2ffd50260cc860928114cae29086932655621e0cc9802b0a71ae4c2955c78f0614e4ae358858f0614e4bd6573f804a5cfaba1c6732e85620e0d8863cabaf06c4aeb587f92f604a448082b4b05b1a8c44b58278d2e166431e57c588ce10ae21592d2ad4b050c34b81a50c7a08c4b7b80faad0b050c2cc987eacc316a42f452c780aa4b1ab1bc53d2f8d546e0bb96372a35590e25d823b006d57d63608ff6abbf1a24a7040c98192410aae5c7070bf62492a8dc177288d53564fe884ea86b2144ae5867aa2d345a4b22414b8a72052a9d9c1470ee1472e4e38099096214d4030979713a2472c35f93b30e3a25ac4b4896d2e5e56a42848957116215ac72453ef8a725f529ded4d513a14ece4a5895512ae22ccbb091432ec60efc1259434a1cb25ac4b693b32779032606490149c935a3cbb09763077e0a3415a858512fa240a4a4c53522bd040e2db951a8193040c82b87890086591445b896b0aaa0b84adf85512c86189440b866f0a6e2744b0188bd24ee4fbc0649555061a0d5423e91132aaa27b423a807303e216dc27487a1053e226c3f983ac819303244a48e4921c94fbe3c480432c8a22dc4b5855505c256fc2a896430c4a205c337853713a222f493b93ef00e6555482885b709d21db43ba877301094fbe40b93ef0191563e1e283acaaff0b9c7de53ef8cde14dc87390e11c93180c72453ed85b23f32954c05127d94a2e03991792aaa0a7cac74533aafe14ca8d4c5432f8d040e0819042a1e3143c8c341b38b3e0e4407e414b8e021d9a081c1031c4a06cc0a545ad8f064aa20d9c04f0b5a43c4c13928b0a6e14cc25881b32352608cb4252ab834202ba945c5330b5a43c4c1391a920321e0c29c928b0a9a19bc80981e329ee5e9c038833108d20684119528b896225a4c128f1303c61a2c99345ada1e2552c3c4982709624fbc32285370aa225a42d680512afe60b22d6c03f0f1214dc2a8896b129a130c35d896912c248f4322954b040212c4299928b2bbe19c4c1692ab0b5a1c04c128e5f06ae3bea2d6c5ad2079577e82787012f8e3c0a9f7d0f12a964fbc00c805129ee3f229f7d0f1304e12c4299928b2bbe4fbc889960312d2609478253efa7de43c2aefc7892092078cb1c868b29ee5e9cbe2805b00e21544198896d08d222c411a81252bbd43c68459827304243c4abf9827003253dc88895f52cc155fe00c957eabeb43c4028801929ee444429b855112d62534b29857d2bea576418150f1b04e14cc94590f13042598629b855112d2258482686712cc24aae03992aaacc317c4784903b013a5982955c9ed2aaa563c0db829f2d4a5de2878d827007e414cc1081e32c721a2ca7b97a721e2016c03883310aa211a44b6823511624aaa8e5c03f239546a6945907e8b5b5d1c4b489570a6e55ccba3896d116225a44ab803f2d225d84bb185ad05660aac8d486e8a7df1e240f196390d1653dc02d93ef0aa203240d384a304654fbe01f896d11624fba8e5c9d112d625a44b6894d12ae22c4b2991cb0985620635192c4b04f031caaf928d272e1a8c25481a1046d4fbe03f8125034208ba5aac38b01f5052e0818e25029636240818e250296422c9f793f1008e4a4c299975309e22d525cac6db17292d565aa9823096206cc83f90852d0b59c4c138968a7df4fbc6d253ed85f25a120a5d0571b2a019c0a68047011a4fbc0a542bd85be2074398414b808e14cc94993f100ce1e242589051209659c44b58969129a4574c16814b057a4fb2c39d8251e0d4fbe033814d008e0234ba993ef079a0f1c0d09872af335e64958587f834a03e2c3ec14330f7068c1c680fab0f320740c08630b0ef49a48d4d1a9025961d603091cb807e472c040583f99ca08c2bdad613307e49a28e5d57309b25d8c08491caacc314dc01f84b10aa25a444b58969055e25342848957277a594c26186a92ae61f2c2d596608e0b1c14b30414b8096052cbda5873846e175407d49bfadea03ea081c10320851cbe26189bf0e5d61c6380945ab0df12c44ab949b1249601e0d6838d300e61b601895b6b0d71c0429f8924a9731c0429f8508a2a700fc8ae86c105b60abc4aa9153116652e2c34c98923f145162c0857f2289619e4c485aeb0cb0e340d6805101f603fc092803101060a94c03552f903a54bac31c07f0102618609282a52bfd501e2c794068ee31664c0c410382061dc4712585fab8e4572c2ec96b24cd616e01f896b129a130c4b688b112d2255c03096492ec602048d2d269051a04a48d25855861a1df22d9c6810c064dbc2d9885b30aa5ac641588372d611dc63b89014b0b320441fa5857837e17f432c58558c72171c448584f8de613a29dec0610a6a00fc4b5896912da25344ab88b12ca6130cb2493bd01011dc63b88f6ca80f0364a0847718ee2501c82b582d9f923f3c77885373059501eaa58fca8ee3365482b87890ee2501cc2a960324ce413aa03c771280e))) (q (ReplayFast.packedGroup 6 0x3fa02fd1a123963a8419d805f0ea20e1c14491c920710e1e8e58ea100860e1c7f297cb02ea05dc82889c11e0d0e1e38a95e5071a0b5404c84b10d721c741c396752f6e0aec0ba819728a64c7478390512f9222d28e5c715008614ec02e8ff72a0a1c8c82595e50ee20494af051a181763db20f0c0bb06760c340f08f6d1d420ca402fc05f20b13fde1af95c89fdf255c04c87010a7e5f34c3794329c93255c45a49098bc218f2375d23310a10a264e3853500c2616c4a491cb0a9e4c7439182112bc1017e4e38043096214e43c198a32e6254144b5896912da25344ab88b10986130435f856b1c92010c04c84b10a72628cb98950512d625c44b4896d116e25344e588b1263a130c26081770d7e15ac144805f0dd647dc2c24289810201fc093858512ea47dc06986eb05122272375c7830a721c044d789090dd6052c3b284610635188e8d0915e86bf14ec4b5896912da22dc89b88b1263a4c4c101940283c3010c29d922d13ba02a205dc0bb03c24e3c05d81e100ce5f64ac292b706be3fbc7fb435f8c460d7a7fbd2b701760784ac28ff7208d3fbe05d92b703c256142a48ff720b125760c8822c83c302ec0f0931500b60ca43ca934531860a9402192411b290d7e05d8043316e130c4aa88bf015a05d425586a52db61e7c119823703c617949cd41e1a0b202ec1af951d22e64bcc03881e112ba0b04935495d81764bcc8b9807112ba1e7c1bb41e181760d7ca8e92f322e601c44ae81e12f4e1e7c1bb82cf07aa1a949cd495d894a49aa1afc95d01760c84192951d06be12ac3528fef27361fcc9cb529785da537c9cb435f8176188c02187010f020d7c94b86b92731188e05d870109621e7c34d8fcb314e45744a5904b2bea188c81c55f5ac7227b40eb8f0723524142a8ec95d1b06410a9f7c6150a393fde4518043310a57d27f7c1432a39360e3c193ee92bb416417482d5017625746c1917300e23fbc97981e122e601c4bcc4fef8f3e63126c1c0bb12ba55546c182e92042365481c90431d561e0cc5d4d8381762574aaa82d505ce0ba40218fe31fee360c7f784a30f066304b48495d85d20b9c05d833b061a0c84192895d1f965e6616a9021272e1e7ca6f495d897a62e427d870105d20b9c10090211b2a410c81c84a30f065e64b47895d16ce1b9cc64c457101162e6258963913da075c821905131723c1ac63d8bf20a163161ba8373094a0b3ac61d55f018e0ca416a8375094a4e5ac47c18d311d6306152836e870f0bb41c3561587825852c5fd4f70d165e9c0388325251a4e5c252951cb17b272c4b89730b1770a94b474eab893e3aaac5cc5fd314562de3609004a84350842f658b5804e007c04758b3a6b6410a880c2a5220162c62be817513ad62beba580a6a7d70b0c98d93eab15b1a8492952bfa57e4cb2c55c05d28063a6c09282a5045a57441b754fb80ba53eac54cdad0312371ac53c6c11f9562963cb92c2b1470264c04d8092e6161b61c6986cb13f00c400f80feb13b22bc46195788c5b141c31658938a1a15824dfc143034a16644df9826b11f035c97e586db0da5a028afc04322bd62363019580afcb0694952571d81ae5a12b61c38b2831457e2a0915ea7d34a2449c9402a3435d2c9445101893e624a09dc6b927d102ee09d80bb09f25b6a09dc42102761e543c080bb1d42440416a82e92342426c0a682c309560dbc99680272d861a8c9a984752569468616184ab05aa0dbc1868043013212c429d95c912d625a445b894d226e029c26184c1018205d438e81b70a1208cc310869d20954406021935b0586440438092970d72468484d967585da5e4a8d0c04326b612acb3690f50d3a46829adc53b2f5904ee09d8420a56f0b9c7e54421938e3f2a09dc0bb09560b0cb3a837705aa3a84821830d0586010c054853b116a621489b9059228e4adc191805b02764cb205dd35b1d42108425597e50f3e1a946ca971d05aa0de41ba82a5061a02eabf2c9c71fed10869ad84210f3e410aba5c54700ba22d445c9137116202f48a3988d00fd1086750935b08415ade44d88970fe6217479ed41909ca5adc8bc493da83245fa210c42105aa12ac82186a506f20dd4152830d1b2a02ee02e85bd1d3605d44568233226e02ea210d74b09561084352971d1b29108610080431b864a2402e8055117a22d445c95bf114624ec458857d0b0215fc35c86bb00fe618c092837b071a4cf484d8f3d0312207421097e513720f7449e867cae9712acba586a52e3a47646e3571d80864a2402e971cae9712ac0218dc321ea4a2402e869d2e3b22d445c9137116201fc0408125054a623ab6dc79f2e3957669a483aca6b712ac75095d92db60b9c9ad8d82adb75764750833b2db6010c4e3974aadb71e5402180a9116e14ec25589c72db6360aaeccea104826274c4f82e9008614ec255809909624d6c6ea8dad0e021e0cae4896b116e253428480a7098218842be95d91b8d4d6e29d935b0f025724c50c96912da44dc4589578b13f3a84c4e824100860cecba5c0a9117222c445a91370a7662146ea805d245202f4ba58080b13b12ac3ca989d26b63652c4ec043015222dc3ca853b09565b6c6ca589b8e021e0c39658998e021e0c3955897a77e05cac4ac57d2ae355c42a851a1827e4682c49c2ed06f159b60c4966cb123187c492535b80ba0b54021922d061a) (q (ReplayFast.packedGroup 6 0x3db40d182d5027e127c11682371b0a1e74291837508ea0ce42b0870b2726551427791c310da1dda7aec2d51eda068c09f849f2f0a02542ad82369ddb3bb40ba81a31af23a0c2de8fe5054a1ae412596751eb93bb600b8f6d13b3127cc5640d39f5a05fc7764017802e3a8406990211b0a276482151cb837659624ecc0432cce27640ba81970362029c7a288b5281e26e4870913da91a44124ecc2d513b2599c82549d9808644f435c84c3129e25b412895c90cde1e044ec51a1a5a61d1a217c0d70986130435c857d2a321d1c0b8842f01fd034e750801701a640827d2d2ed130d15b609f8049011a15b4bc140d381a6410a2b6c13f00925a2495240d381a63db20aac38d2d0200c40a380f681a7068c09f849f045a08dc0db866f04a225a489b949d260640e200bc043002e034c84d8dad1d6e14ec0aa8fe5014e16f445b824b3139034e00b8ea120860b540698fa50ad93fde6b9931f1b8d15b629d80431fca029c35c88b5117222dc89b88b112d65c8cae487812fae15b46e34fa582aa3652069c53b027a010c6e980d302aa09049b9989c82ab14ec021835f040e153a069c13d1b2e14ec16a813d00863fdc1af878104a205542618207014e16f445b824b01a5081e103821129f5005e00b902082ab252c4aa9137116615b200bc2d50086005c120838d02aa3a0c7d28d790a76627445b894d014e130c0ba86b92f6d05561c682d5027a068cbf0883d02a925260218949054a56ea0aac24105aa010c6e990ff1db65edc29d86b9294e6272060c53b2af1005e16a80431b0a3a8400b84c31fca252c4aa894f226e22cc4b680c11f4a05546bc515fab921e042b640c192aa22cc4a5913702ea0b54021849f018262ac6e14017802e3db2060c94f12da068c24f82512b9219bc3c089d90181005e8218d850d720b540218017014e22dc4b595c90f0258ca00bc04305aa068c35c8d85227a365429d86b905aa010c7e582470496005cb4995e70f0206dca8c9322a27b211c29697d711c63f8c3c085170afa5e249264d85827a415a471c8470a5a1d322b6d5bb295a48a20aac05d2b7614ecae49147054a44f2060c94f12da2554459894b05aa010c25880990a760944ae480c1061a0dc415295bb1b2205fcba3861d124a1d546b48d9325ca3662060c94f12da0944337853b129644dc06081b724ad034e7fc853b313a361200bd15f008612c404c805d010222bc458894d002e25b4260856d01a605fc31382511e01034e81f853b01a5042e89b922881a7017404088af002e579c0aa810b0316034c4715183915a450a8afd1cd1ad1055602e95e701020554bcd4fe3908e1cca0a8c52109f25d7a09ed15f027a0544144c2c32d3d05468d0828902a2060c7f15001838a52727f1c0432baa02b445c894f1d23629c2614151938e3f8a09ed04322be04f4ac295d5008646844e380a9310a401445b896b2e520544889413da0864684aea915f0086271c05488a32b7e621445a88bb116e44dc4ab916112d65ca474890010306472c09e8ea104a2261c81c413d80960b0c03684f1291a506c8899105027a1e5434a956922f21bcca2f918123055d9e161959b80da5d9a800c28920413a46b948e91200209444c3959aabab0a24aea57f7a3020de2be8c6e330a9261eaca95f9293a44ec1478d05130e5c4abe4c46d0ef55cfe190832528bd0c8e191973e85130a248af84210586228c35c9674af83065c99157bd891e4ad2bccc1b729395d663cf963ead3f13e4b4f52b789f2596a144d15f256e0b0c16a8715097a59d435c8fe502ea0a22b9fc3270759599eb9195f5a48a561a96ac4c309821ae42be92d4aa3b1e7c8ec54df85da0e34bd895611ae6503c4dc8dbd09da5f42976d13b0eb2565296ac05505da0e340d89842a2bf017c6ca4fef80aa009c03792ec9b071a1c2b24623a532513c96a988680bf017c31184210086360c05488b9116256fc2be88a30d72457ca6f8e9b30c63fbc152838b20b21e5c19480c7262a4bcc1bb806f08d60eb2a6fc06120713fbe02180a92b7e228c35f86bb116a22e4458894f22be4684380807f024e3fbc81c515fa342010c05488b9116256fc2be88a30d72078402a80a10176029425b807313da4c54810818309da5934b4c8af12fee06d24edc4ed2c9d188e0218d8301520ceca8e86231d42457c81c4623938e010c05486231172253c45888b5226e228c35d86bf2b7e0ceca6f805d27d2151c09389daa9bf1c044ab804329be3b2a311c0bb0676010c74186231f3554766c1842100be4684276869f00aa010c05488b9129e22c445a91372b7e15f445186b91d420174a0b986320a216dc8bf85e701d65cfaa6fc0611fde5f34084807ea8770424a1949dbacce276c8a34fef92ae0264258853f30d65f347f7986f0ad6584cae5943aa71f1484bac522d89da15726c1c715008612c48d084212bca360c0538fe513ae22e435c857d116207826c1c17502ee0614783931f209525260219675071a5a0435c8031098656dc4aa81251166500a0f0c2ed2f81017e8218d950676010c02f8d83015225240f0938f24594e66aaa9098a71f555481c52db80e60aec37992daa45b017c02191a10e3a3a828e5c677103a5ef28c6c68926dd1c7605488b712d622d489b853b27d20e1e989820b04a1017e21081e100bd0a2602a838d2cea5a04018823b231a) (ReplayFast.packedGroup 6 0x407c77d852d2811525e01f9413292e491c02f951f116e029c0c19022a92f090429f833b1c4e5cc4bdb896b12d225b430b8677254625344ab88b11c36525ca4d929aaf6f00fc3c197312d2225ac4b4896d129a255c458965309865d84bdb97cc9e8f013c7a357d780c2547c4a6838d007e130c260975f0d7215f40ba9863127255b230fc61f31354b46301852d0b32501ca31884125a15f3e01f80a9116e547abe1c2f322ed4286253889a81bb03748504faf9f5e22e2bdbd7630f961b9cc3f9612aa6725ac4b4896d124a2534a99579b8c1e07b433356e38f365b8abc4c79b2a155d5e06e9410aea725b44e84635902e18d2b9fd1cd1cc1542e34a883b0a5a5f3ca858744ae4b491c04c804509660184a8f88b7129a02a49be9653098622b445886c3048e255c4b6889d2f9a5ca4086c10d28655bc635c97ceadc720ec3a3568993c61d3ab3dc3d5059d57d60f697faab8f504c6ca558581ae60baa4bce1b103a3882a30c3c10569515e02684f72ea5509627b9166a8275094959806706420c9402684f728255096044902ea827517c0474feb9c8e0b9c7f552f985d20b9c7f052c1a0360b8c7e0524da58262627a3c2f3306902260448f471f96515c95994972be93d1e7a3958520b13d1e0448f472d164acc1ad84f925f13d1e7a391cd20853d1e7a39056a39b571c8ae45ad808a16b27d7c94f098902260448e249e8f0224ac18e249c1338ec0bc8e04811304f40449056857f06147a34089aeae022470482bf058e49ac6c24de5ae4a3f2a4aec1d712b936160a686a326a527be0d8941281133614b7192b3064a3db4a308049028e12f404494b1058e0d8c16a89ef1bca0d84ac297c32499379616a80a509625a24b9f8faf0d721d1ca8c92d3239a06d46f2942501f5473625880d702e262c407e49ef858e16648e6973f2cf627baa6fc043116e253405384c3098205d4b785461a566537c0f8832528c1473617a91cca9bf3db4044958509e2268482180432f5a492c3c086770cea441402195bf0152492c2be88b90cde253c26186b929bd493641e924d2f3e219c44b85df112547360d891ccae7f5e84b7a8746adc7515cb9f92b2abeb0c84a2f5247abea5e427d7c0431fca5f2c5b3c1851f5d2b762cc858281135ebc95996e301123db41b083250642010c821945f207214d456e8b67041e085492356e3a5660c9419096e2886710cc0b856bbabca2b9a419c8332d754fae81d82e71f8539feabd80a8812f025c9f54e7b9cf639fc0c18eb2af0b164406c80f8aebf0e3402a975ea7973eb49e554c5a98a05c2bc1c43f01f959660d198aca7d7336481149c98a424fac34188b512962722850c58b0af53eb616082bb075927fe0dd89ff2cb13e1e7c3818303123eb27c3cf87030a4282bafc4c309821ae42be9842abaf1664aeb574b8a4218248e9c59923a527660d189d8ae4b0b8c810571d80da13bc27256f18d7215f439956e3a8be0252b44d7e9213559d629a854eac9f46fc14e83acabab1a848aa55799b160b8c6be433987460ce29d4c52d0e8e5f7c217863ea1cb14d42a78535008602644b5896912da22dc4a688b126fa439426184c130de44f63e5857f0e09005e02180171b0a3a849d4813b2eae44f2ab4c4f92c9d529e03684ef241d502e0bf89b8a27b529ca059043008602a445b896b1f4a44f4b9197471f3652347d8513d9f564384b94913ca817502c82195bf0afa14ec925866f29bf20ecbe754a7a606410c7d29038a7533a846c28017294e365402193e9251222d445c95bf226e255c45893a90f3a148ca6f805d207213b42ae86871eda505c82854df8f3a1a84b669038a95b21a433254a79d42005c6ca8eed2085502e021878131654fae341988ca753010cadd83bf00ba1504afc9649293a44ec084828d08be4de41cf941730d10ce61d08338a6f30efc02e9229017a0a2c4a4519ba33605b29b9d1bd046d39ee0c281891cf54c7e0d1849f046d4b9646c812ca57f1a2cb9252a593a214d4bb098750ea661ba92bc1e90759493617a96329db314e476c51bd827e4afc9d44fa5808602a445c894f098622dc4b588b512ae44dcadf935b1f4a0942802d13712ae3e927fbc0492fc93bb694480430e3a588a4ebc68724152526083856d88be46f2060c9770259005e16a801712923bb406082c30ada275c3ce852306f20dcc23496e32de24e4c9bc49d7802e252477680c11d4215b416a80430962275c7f280a70afa1ae445b93eb12d6410c7b695c90a7653943c0904b2a32160a2b6c17503060b0c2b68f6c81833bb44a4801705c6010c19d8ea10182148c7fb8d95315e3f9482c86b927213fde3ce818303123db434d904a81833a8400b82e30182060c7fb40c18086029c45a88b9226e22c46ca80c120853fde776801702fa06247b680551e0e5c748254eed802e0b8c7e54949802e0fe4af24017802e40820f0c54529f5005e6c280172eae0782217c1752dc50786776801705aa010c258833b1b0a1e742918ea1085e275c7f280a70afa1ae445a88b9272622c44a481e129bd25266ca80430b7a092cba59004885f0b5402184bd02ea05dc0c2924d00aa10bc4aa88b312923fda217c4c3085e1ae4beb8f44a49b0b5482591cd908e5f5cbe997df0e1a502c36e468f8d061a3a7a3c1771e8d3bb677690209ebb035c0c680f69ddb005c7768f5d057e))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec99788b52a020004002942888f7219424a847aa04746bc8115913a9f23c6ac88c4ab30594ef602193bcb21f45f4c3449ff92d627fc4b4590d83762f22c85c23b318b1bbcc6257cfb1565f3ac84c8e703a556f615795bcb20f1544a719402b20b06849b8461b92d6186cb315903827a03229ebd31500e64f5a9bdc03f1162253c9bd95ba8e3b00ec38e5515a62a031ca8a585b855e616aa7fc53529fd24a63808929228164068fe832eab571c04ad558f580ae63d2b54c51f2d5152462a39490a6734ce446353ab809a4eaa9b3c01d26cd4fb617093ecb1ff4884afc4fd1ab0222d271ecfd11c793ff616c82e11ff963f6c608330b1f711a423a8234b1f311d419b58f788ea5e72bd7c4f92f5e1a8427c814d012a15941b1829331ee0cba7d7c0431f5e02b29c2c043270a1312c7bc46908ea4ca2a66d4cd228d63d627998f4acbf06b4b2f56a989e65aa2c7ac59d042d63ce35c88e2b1e3127411b58ef8c12066431d58eda7120614a3a899300025d7645f9500aa17184cbae5455a3460694c4396f7304d4f6e26887450afa4f6a2c1c5952a161b3c3648fff0b054d161949344a6c7180c2ca9454a61f1bbc9b146d9809a4c3c26587df0d5e1b62c75c31506a963a6307929e82df5f9c0b758e78c1e028cb0858e58f0e44dc4b4855293ff237489b89fea8a3028ca285829808612c404c85f731c91a0e3419828b1c7230c4ac896b31c5639649288b53165638e97695c8b1c3066c4e058df835a4612c6ec7010f0a397ac6dc78526696366b7298d793fa570ac6ac1ed0cd14cc63489330b1a7050c95f54a58c16183428b885b0f1a417c3a48777106a5292c23c6770f12154c4b592a3247a611ac68c83d20bd633e3c785628e371aa438d87f9136563360bf931cad5700ec056552383365aaa359c29b0d661be2472c1bb2939062e1c0818b11ca247a82dc6a72a453f8682d82dd05b23f8282dd05b05c63f4a804c2e32011632e02a838d0505045608981150189631638686b6ab331764acc58c3896a149caa158c1a2e611d406258bb90020f82c5cc52d1076417ac5bc1a127fd62ce0bf80a6b16305f416e80aca9f701740dd9429000a53ea8afc03b22be0b5438e58af8d0e5b32c55c5352a0954de0289536ae430174b904b1f964e2c7c1a38b1cb14701049ad5539aa725d82c4ec50f0a1a11b42338814b13301cc8bc5887834a050cc43588d8a7648a2c43c59901f502260448016b0ff14c48c35873ac0653b49ab586f8e1614b4aa15869a826032248dc91b1405565e0218fe5015205d4acb5863808e02ca5abcb9f03f62d5ac2dc7892d212d3e5a78b5b080a2dc2c2ac59d2c59610e89c956ca2bf14ec01d835f22be153c103931c8e2f4a8c29d809b0cee05ec2fb85530a121c5c31858358a7606ec989913712d2230c951805d013619dc0bd85f72852154c31880150e2e1422c17d4c911695fa6029946aa2bf00ec29d88b5117222dc89b88b112d6457abf2c8b7129a22cc9be57e18a5a507abebc177263a22dc4b59728aa77013ca3e4c2986521c2ca9d4c159852101460a57b781f20f2407f544782ee511aad7c009001e56bab9fc07305760b04b9f5447a26a46a400a9446aebb035c1f5982eae7f514c0625725a8b622d24e9c9d312ea161ab23c05928d51bde35886f6ab8f1f843dc40dd8b6a0372a5dd181273552b645882eaa92f626c932897113a1490602f8f6c8c8f00ec04c80610a7e12cc92080a92f5a22d445c88b712ae22c44b597612f9a01fc2a7875302120efc492812d0ade191c46883350b5d502601d98849ff760944b4405f80be571a7dfc2d312421b8413f405f9f7e013ca3e805f0a5645dc9ca82d50d72410c82b8fcd8e023f3202fc05f205d3efe8218fbf1c4a3fec29f950520953fee7fd80a12812060c4bc9020a813026429f84b313aa4c7445a89572ec21d4c49285ef15b93fee29f95050076502488597310f0662149e0896d13aa0b541748ffb116205d4175909ea813015c259926d0b464b3429386b9281205d40bb94971ea21824a5d9164a92f1c04b988783314625ac2f7923d2c8e1902a04c03b00c2275498e8783116a22e445b8957116225ac34a97cd00fe5ca42d48125222217a430194ad28c54f061739884a5a30284968528381ae06d27e6c7832ca93efe821805f0a7e134ca098fbf09f6391ca8290c50b3214b47e6818302ee4254bae8f2c9f9b00ec98e869525053efe29f8e472a0a43448628fcd1f7d4be60bb8f289f9b06c401d9731310a25b416a82e711620bac7e04fbf80760184b988783310a25b44ea82e925f222c40bb805500fe3c6c2cc89f5824a45924bcc4b5036249b49e092cc927f1b4c294939485d700ec1c6805500c2450c03f82a5024a27d4b40405f80be013ca3e904305d6415c482d1cd1f950bae030803f208614fc19d805f266e013ca3e82eb29ca25b445880812ec604a44b489572ec21b94373896b129a130cb2987cb096609049b8819530e65482175d4972099017e01f833b1f7e0fe4821805f0e2a389492397252f9e547c175894d120a594c2618979127e1f2c36287ab0b09017ea0494132e7e5c9402f8fccae7f5024b9f8e0aa8130bb471292472fad3efe01f90432812389492397252a3e22dc05381831f7d525e8e697b6a81300fca4b8e25248e547c45b894d014e594c0c181770afa) (ReplayFast.packedGroup 6 0x125c07080eb026630ba65dc18702f23d1265ccf851d6e4294c9a909a985f4dc46f492d916fd305e6178c1708122fba621d263188637a2659c74b2fbe4f8a658c46b1735325e3358bc72149310ea1e817097eb1cdc36b4bd388da563a5e4c469053e563a5cdcb7f03e9123623584952e3237a203cc0e10bc213ec39780790ac509b616180e10576097413684b52bd6133c27580798a2200dc03c944b09192dfea62816a964f314c60e840917e905a614d816882670f24233813332f20e4a375c3c9096e5064ba442a3802e3b020b4c2a12e91059e01d93e88267119c8e780f1079251245e984ad01d62f240b492d31dde0fc43d787b50fea0eb44088fad050e310c0b38029256a01c415097f324e21a2409982a3164e1bac4484b278c7a1e7c9b88b85124343d472b8dc71f56457c76742a381e21a2431e833b048225d459382a3124230dc6318c49181a1d8c312910c85471a2437582a2965718ac3148b7e854718f4448836b26e20a8c7c28e3b030a427a593c921173525d6a3087bd23c1248634486eb8ba61992099c6890c8a03c40998c9717c232ec65e8cb3194e118431387c710a2280450191f713c6584c3f48cb10ba632e2099c0f10d121914120813306e609d45948b25163a2cac59387c50e421d8cc1d413386d61e6c95e86d7097a2ca481086eb17d22f745ef813317ad1bae20d8b1a826704cc23086eb12e90a8e20d8b4082cf310c8e783c908ce0fc41d68bd3095a03ac5e483ef02ce03bc9a48fad10221ed47779449054666041b5879512424af2cc0c77b0de947868f087e8b2ff1a2444859478782654a621c3c908ce0fc41d687af17a612b47d688110f6a4b4ca2491cf06ba0a741b292bd2e9212d42858c3d8e961b5a5e9c223044a2f262338bc926460fba5e4c513328d2f1e5e38bc9187a19546264bc98c9e19346214bc797922f1c3258bd2b2fb01c4062597b80e20c8406543f390160fcacbcc7af07e165de5c28af70c4a2bcacbac81d170b2c045c286271721260608783c1130165ce3ac983ab2e32fcc5fe862517e165be2e891790b815fce2339449044607f4bf9807100aa00dacb6c2792f415d260779748b2b30a54cac5621807e15142de9621014d5636028958cac4322e445888b5226e5882c9fd23b0cc94f7e0bf993ea5ff01b40a692fea16f02549b390b727bd0d7e01d835eaebb61ac4dd476f8ede0cc24c9d75d132549369269730b28f1434ca341e1838a07829f2c04327ca505acb5c799214d65a62a095f9020216a428b936e9393180c4e459678ea65922cb2c0171c754f9e01f93e725114c1ea818185260d1c5e29d81bb285202f400a88c3226e25a438b56c7838a524208ac067018e023c04898c1022a5b1acb1c53b1296253c89b895712da5274afc864d0a9d658689b88b126f23a6acafc625097d657684a813d1c75656e1338a82b2b30a4401b59578fde2bfacaac7bf0fd5654e3ad84610fd627f4429561b8a5a180c41d85890c7e15f40ba9764a45b1e6491655278b3a586a685c6c11a15545e3c79526866f0a4c19b51578142455aa6bc67729ae539212cc85f08ea19a2129c50f2a2d001e12c800704a565467e5907f055e371aca7c69f2c95653627c963eb0671e7c34f89128f6f1edc3da8614a7df60cc7db4c7990f6158a35acc8718f21d6c644423f806a08fc3db87b50d6a4fbac06c09b1eda4144825902120ae4164c069038b29707140dd8f4ab29320044274a05939e2812ca3c3ef07e2035c30992aeb28b0e9c1d082c8b2870c0c89852b78a4a4adaa5bc60f2a0e51340f79523296d27fe29d89ff2e4564fe29a8043013262cc54fd7651fca489445b8a9f327d6506a4e94ed2ce964fe4b59674b27b5fecbe09118a6eb00ec9ba9594b2771c2c9ec59398ef61ddc14f86f8aa4b2534a9254938b5215140c29492b1ef05dc4dc88b52c1960362f8986b3019633e0329934acb71e049ee54ff8a3e13ccb2d51a780c253fa802c523319d342e1738fae953f401445a45978b2e518a196c32d01952a46c59817f2c5109361269494950b0a2c19e91a695070f1cb7a4827852663da412c8250f46209a246c3c707591226246839509112a0620c84091a1529f653e8a8515020d045414a8586960cf454f4a7d952229f41a28a849a1b0ff420a840d1a1964de04b8e1ab26b5ca4a769416b267505ca76966eb26314ac9ff5149807a4522c97c2af1f95408ec539094829f1a8c0a74ce399c6408a804c2d9201158de2599636836701540d9557f85c255fab52c5992d4960863c49820b0471e24c1149f38a8e27cac85c6cb3215520606b9480b1771174c5d40dd8c22037212bc60b04ad609e0d29826adf70f04b7d40bf8a8202fa8adc52922b54d4635f9350a55f028c9574503813a140aa8fd2472a3d52be02a94aea907145ca41592daf5e4aca904c4f324111daeb66876b0cc964ae34f95b0b2531604c1d521d8d264872a9ec18f2b19524ea49899b116a54f2c93c57d31d964962959468b1cb14d4c728e64b247501c36a592180ae050c2ce933c930f44dc4ab8986b23f035c0ca860f036e05b2c8ec4f122cd0406032885b0ef61ddc18686e30201646e2a2809b226e24940079416a7bf02549b393df04ce03dac8cc0c72abe4e5a0a7c4a9029d052e3c1814ab22f1c042a1977ab0d712ccc35591589da58d2997c17f0a8e)) (q (ReplayFast.packedGroup 6 0x1e4168958f01de03ac271846b17a629a44c080eb059e02c24c0c0f101d655f44c08a6d8bca2bc2535cc4b17a2193c632498195e2174464b8bc7220a444440e8c6117a22f9c6208981187129a62f08af0892f306c24b8c4a94cb57947308e3305be38ea531c6730ce23dda530caf715c6193c581492181620c1a484c7e90f6327f4b7247338a621d12271c1752b1e11ac09981432e32138c70445578a22146431d44e3a66e050c099958f08d605d4b8c8cba891b05d45958b84864332943158cb6859f1434334429d96220a7458c864b161d0a76326864f171509b6234958e810f0314197407984da11a4ac7826d00f2021c285851105325d22136c0790a1a138c2e88733026603ac070826d0222199c28585110792021c2f2850f091a46041d3829d07265bdc07797490286051c3d79959059e0dac448915910cd0b3e078863d0a1a199c77383730aae21e43cd8921178e325ccba9110853b460403c80870a16144411c974884db021c8b984690642563a111c22308d607e2043c29509c603ac043824104da1794246833b01e23852043c3c907260a543d796f709c617942e880e10e6601e4287850d01d604cc043836b23020e9c15080710ef20444448866710cd0a56234829d2b1d021e03c80eb1dce1ccc07896f70c7a050c13684e3010e016c2e8850d091a0dcc2ab879b230221e403889210cca32e47128cd932e109b6271808707920a5416780790a1a138c2e8873317a6199407583671dce0db424680f104de563c235944b178e09b43d84111844632c203cc4e30bc204441b283c900f203c4bd0934101c203ac8c2848d09c604cc2e88143028e1e7c43c84fb2aaa32c45e3866b0f6340bc00b8e5c892f10245f94111879201e41c99181092e1ebc07897a126825bdcb6f84e30bc217440a388910222219c3758c7909f51bae03b984e82230f2403c83930f62125c8c096f72dbe138c2f0889110b617440888909028e03c4bd0934114c21bac8e24a61804e158c27484fa92130a6c37586f480f3138c2f08147273201e425b84b509f501e64848143026603840758cb109c617849cc80a100f2051c2e880f1079229a4cb692bc921301e4078833b091a03ac1208a65230a24245318a6101c203bc075848d079211a450791be94c303c419d848d01d6090453284e3230a01e44848a630ba217843f38a612e9208e45e98a67978e29aa484c36104de032c9a093e880f3051c07780eb230a138c078802712120db41b3826f05764d04817807900e64f8a484ca650fce0904075848d067603c453389092635299e1e4949914ce0d9414e97f694cf03c424680eb048229943f3833b1c29298e5318a6d14ce1f045e49615051a29ba533ca6714c6310c5364a6581d6123427185e10ba217945328bd32b1e312461f8c630c9611ac535c66b20a12996246813301d6138c2f28c2114e629c40788c370ba230fc2f08c490286038411c974900e232c45e7810f2e2619344c48a072dca318c4378c610f8e1894a194a6194d629c45308c4314c94fa681793e3802e38929ccc79f0ac529a60398a6909d14b66a098ddf01123b02484c35d1c291236484817502660384a2781710a1a123295ed34109f5242648481751dce050c70451e39be238ec0c08e569dcb060c0be8ee49dcf03bc0574c2f82f639b2484c14302ea04cc484850d185e03840b84c2f997624242978e08921305d47738c2f230a37a4773817509c603c44844c2f82ea03c4c01848d82ea04cc1e480e1230a1234617958e9dcf05d409983c90fba5bd417880e11dce513c0b8861310913b9e0ba83c92dea4dc47044a6982d24602399c5e109c728ac534813309c60dac1b283c90e660e4c075824106da0cec77351e185165852773c0f1111638544428bee9c2b2b945798ae915fe310e145946107821f048f14c1782fa06247a24a69828629a435c83c90e66038409984e306d60d941c980eb0f0203c43cf909b26e238ec60b90952f2e4e64cb24c17a73a49b462196ba94d30f2439984e306d60e4c1b692bd04724602399c4e30fc203bc1b580eb015e03c426787330f366574853473389c61f7439980ef06d603ac05780e102660f2460b848d2b1e29a4617d719170f088c96c8cb094d3138c3ee8733026603ac077836b015e305c0a18de88e671f8407887dd09c60dac09980eb0722513c99b87330c7a08ac7048a6889c704cc0788b870fba03ac271944f266e30bc5784bf197e230642048c38985f18f41158e0897df2fbc5b2840716852fbe20d840b16612e4e773909a8cab19548fc4b7f9c2a391a271c14309c603ac0708b870fae1f743d78133092e22445c98cbb2e322dfcafa95152a692e4e0758af094d3305cc9b8bee89c708ac07580ef026629a48c280af05ee142c286850f06ba51342e684972b1e21ec34481690ef607e427192f3301a3a82534c22b01d603840998b9308d2563c14c8321053a2dfcba48e0914d12e4e115813301c203ac578848d1bd2563cbd28b7e970f050c6174b1197262e1c32a8b10985f03ac61783c902660e4ca27937115e238268f08e091be147868f08f2103063baa8f0c17d02ee3e128e7cf2d212a05f472350f5a39e10246108c0321ea2f628e7cbd517d62fec87ac28b12e932f61749030997732ec7c28f2102f6427a65dccbb1dd606047d54c2f81d62bc41e483932302) (q (ReplayFast.packedGroup 6 0xe3407080ef094210dc1e485e3028e0b2450c8a1b32b1178e03c838d094210dc0a39951163504462f1811094cf38844c0d01105b23f1a088c07901e210e421d848d022122360c2829d82fe3b82088c07901c210e407784250792044414e466794ce391214ec88d00f210ec21b839501e203841c685d3028610e431e80ef0bca1094b8c8af50a1a199c4c0887505392606057898095eb10ec3f0888b086e32cc26586da911b01e407885d3111a2cec21c843b15c62bcc5808af515ee043c32687c728652cee03c843b087203c42464b3988d20a548df4a05896a12ec2858cb30dbd223603c84250872038407783c9022311acac7811100e2174c502822310ea1994289888c96230d2c83f4ae9902a1b521cac0f10729138e02880ae891f05ecc8643959622123c077807901c20e5427184370872109421d83c9015e2ce459d8a0515d22df4578872702f637ca59dc07908722c4421d8af9170218ac5cc4b39967603bc03c8437087202bc588848f099e0e341ca84e308762ce46158d2d0c5634ba59dc07908722c4421d822b09192ce67038dff0d8237da588c48f16222dda502d7192b0a0444855851314092c4624780ef099e01e41c6839514d2138c21b8439015e396472286c11c252c1e8d882db1c152c0e02380ae94fb1fa415fd69b2e2d034e15f80d2872b123c2718079086e10e421d8395045629f457480ef071a133c57881851ede0b841738f59027a3d6a574cb4315ce18ac59b4a7d960e01e421b842508760fe45818a7c872b2c1c03c84370872109421d83f9072a2ba453e439580f210e421d848d160e123c03c8439084a10ec1fc8af116fa2c443938b9717022d843de87fd026627dc4f889e3125e47cc1ca83e0962329a4271904c960f01e421d8439091e178c2468437166a2c0e53484e3209a0b9c588448f8bca123a57fc45d0eae573a247c079087210ec2f0848d15fe03bc2e885e1162201e41e480e1086e10e42478a6909c6109421d83f92b1e02bc5c38b0716063882588c079071a29a47e34aff80f210ec21c85e1091a2c4453484e3086e10941fc80ef015e2ce457f8a7d967a2d0c5a08a7d0f8a378a59cc38d00f12c1e59c8b4316622b9c59b8b3b160e1ff4aac97032e252cae29280b6962317845348079087210ec5884b278a76641a58cc0c920cd2c46246907e96070b9c8264ae9b2e22c0c5748cf0960718ac3148ce886432c0c19086290c4a2f72581ccad196e189c5f34aff9ffa396416d8e1286430c845ef4ae98c4e33aa53ecb4316622d043de971694e740548f88a7c8a3701e41c780e101de10dc212843b1792563c14d8a6f0a362054967816914fa405228dc51b2d4529be28c8513006d29b623491be94d74fb48d84a698d2a01e421c843b01e218f2530d1d514c237c40c28eea94c329848ea4a67a5f23e3a530c17b23d52816038888c891b1234cbb488d874e22324c0cfa91caa05dc7a1488d814246fc8b944e381e201e421b84391fc6412c03c8437087210ec3a3888f32ee01e421d84370e8e223c246445b8a22142ccac444f8fee193c23194348817116c91b42cfae0a27da136c64f08c65bba099c40b2e2d01e61e4807902660e9c0a184ac826709b4440813301d6138c0788af30f822bfa099c26d110e0b3c07584e32b1e11ac5e9813314c2223457642cf89c603ac57f426d81d6138cac7846b17a604cc07883c9059e5264136844f130230745e58c5518663144622864f14e224224c0c0f109c603ac22789810f7e1f2c61b498182662f4cac7846b09c603ac136844f15da298457f888d92122c0a24bc2670595113e07584e314d909b616780eb09c6563c1368bd30266223c4468ae9079203c42279499092e260462a8c33189e314492d8a711bf9260657e83c9089e526424b8b0324b6280c4f19592892f308c6328c0f18a6317463088010eb6299c42742cf859e03ac271958f08d609b45e980790266260435c902114de29a424b888f0e8e28145fe8c5d0e46405a502ca050e4e338c71a4a0597fe2fe43ad925b0e4228143c5449781e22fc43e5863d092e29ac312901094d7308c6328a6b1212318480985d30cd529a6099826d09c60b3c075902114de03c45f88a6905ba0d04539888f0c7a125c7108625160129ce62e8409183d29a627180eb15cd299eb448a0289fb417427e90a69303408407584e302662c9c1e497a104de138c075958f08d62f4c4c0888d0ba6299a4c0c24101e204cc27180eb17e2563c235844f04da2f4c5388a6f14d229cc6308be713022ff2539d0f514e62efc5ff8bd50c9e0d1498b8bf294e7102419e8bd894df300c607840917d529a65348a6f180610246074a718f821f1c6304a6f94d229bc610840918c129be3f4898113be2f645f492332dc929a65fe8bff17f637f4b774981867a4782167d337059d1d3e1e091f2859f138cac7846b089e09b45e9813301e20f2416787dd01d65bd412093fd1092221c44088850fea29a4537874f13022f146038c3b186e30d45ee96e105160f041a296d5140529be6268c09186231246238bdf0f821d6ca6a970a94d30f24b7a805101d6656c0574981859e221444088872b1e138c235826d17a626023a7cbc1184a308432788511406278c3a79707183a09bc5ec498187925bd40758051015e656c57f87c115d22c0c5308afd328e2b92167c1470792) (ReplayFast.packedGroup 6 0x19ccbbc43df89da62621cad28922664502198c3150a8e533218dd86b11690b3e3148822857f069c9ac415796b20fec5b24133807e017429d87230aa2551c593969312d20a2c1df9137150a02f447d811188be041c49140ef80ba578203cc079094201e421b843901de02bc1c680f114d2055c0888425087612345338b3715ce2d0c5988b410f82378c09942a19ef6298c7bc422ba0160b8470e4223896a12ec36e41c9808648bc2624169896a142c3a586de82af01e4249958f087610dc447887b09420afc539815703920a8431582230456175c1ca87e108720f242e680ef01c20e345028b3902d21df41678c8f199633b41a2875b21190b3e3158725059e0d2c1a08c92859f3df484581852e3638ca15fc07909420e54137814705990a8603c84930bae10ec1508ab3156a0afc65680ef01c26564ac742bf80f20fe421d85d703920a842128d1d10f634ec57a89df02225c1c69b42a180f2109421d831b044621ec447807909261284150958f00f210ec5688ad3086e33d41e480ef01c205a4cac8b391a82330c3be8d090eb20d2c80c42a18446072443d888f00f2124c1fc82a113be4d0c088807908761d6c3ab82bf0e9e341c5e48d3e857f01e421d83c9173a2f248958c9a854324bc91986b4844707240ab887b111e175c0888079084a10ec1fc82bf0542277c4979233044618ac6a386b51a49088e69a8d1910020f8cb72840b02a619141118c7c857f350c3158d30854301e42eb843b111e1fa43e087bd1a65072603c83f908721284249888f0876109421b81110bae21ec15082cf18b6317c62e87fd0392277c15f41c988ba24bc91983e107c65b944278c0b02a619143a8822306622f34143829303922f8c1e08922859f01e41fc843b084a10e421b81110bae223c43d82a1059e2fec5fe8bff0f7a1ff422e83df13be48cc427925b0eae2fac5e48bf687bf1fa45fd42cf859e01e41fc843b084a10e421b81110bae223c43d82a107be318461c8c6514e23b7c400845d125e48cc1f0884f181e1d5c5e48c5887bf1ff4392882114e21ef461b42cf80f20fe421d8425087210dc08885d7111e21ec15089f713e227e44f1892f139e0b3c1ef845b0ffa5bec1f08c0d1792116222dc0790bae044421c843b18c21d3c61c445986965bec3928c5718c61d5c3c543df97f65bec5fe42cf93e248cc1e4807907f210ec2128439086e04442eb8493111e21ec15082cf17ce3194895845d1002213c3ab8c58859f27c4497807907f210ec2128439086e04442eb888f10f60a8416789f124660f2403c83f90876109421c84370222175c249888f10f60a8489583df18ae318c22e87572aa50f7e4fb89e3057f1ef43f442a197da307c6118c251832308439287f714e2378c4104157911e044403c8439084a10ec1fc85e308b6055c1508c1f184630845ec872515ee5bea150c15708b6178c43d888f00f212842eb8111087210ec1fc82bf126224d450089fb05422f2434a83df16222fa45f3925b17ad0f7e62d8c3518ba1f04b8b42a1857e24cc4f1815708b6223c2eb811100f210e41508c5b186a1d3c5f142bf82ae116c44785d7022201e421c843b07f20f7c62d8c3518ba0afc5f143df82ae116c2f1887b00f2128421c83f90d2a2c44167d8bb17d10a860ab845b10f6175c0888079087210ec1fc82a117ca2f845ee8be917ce1f0457f42a182ae21ec2eb811100f210e421d83f9054229c461b82cf18710a86150970b13be278491989952e2e3164632875708ba6522150cc5718c22bfc63141578bc601e4250843708720fe453e882502ae1f1c15087fd2e2e27dc4f889e3125e48cc20583df10f6223c088807907f25c2c6428b3b1a890f8622c83e087bf0d2c39280ef071a1a54840971b14cd0a86412815714fa116c2f1887b111e01e424984a1022210941fc83df2b1e0a8428d43df8f8e0f7c6948d272e161c9457b43df8f8e1fdcaac89f713f2278c4e7970b1a42348c3ab834b0e4a1e2a0abc079084a10ec0ab831b8bc2345a0abca7d0bc621ec4478079092608ac21d83f9167a24bc91989070d6a351c1a58b611a120a2c22c831b07be02e40a9815703ea32225b0c079087621ec4478ad3086e124c250845b14e60f2407780e116711ad603c843b07f21174400840b07c65b9442781530c8a088c35a8c8717921d5c6414b3d904a29f42f1888f00f2044421d89df0e9e350c1a5807909421a54808482594fa21ec03c85d70222109421d83f9104a347469d8d3715ea277cb834af5900224bc919840b07c65b9457a8c80904b29f443d85d7022201e421283f9104a346c68f87bd2df61fdcb74482594fa178c43d888f0bae044403c83f90ffa0b3c6988d390e4a20944f8892f2466102c1f196e515ea31fa167c07907f20f043de82cf2e2d29f622d887b111e175c0888079084a10ec1fc8a7d195632bc6548c9d195a11743de95cf0eae1d6c6538bc91925116e2f1807909420e5421b8439079209bc07780e10d2a2cf4164845b016e299a53ec5e300f20444212843b07f229f259ecb0314cd2cee1f196e515eb054c322822294fb21ec447868916762bd40a98157044631bc63887c114f92cee6518ca1193e1c943e387e915ef5a6c4124af595ea330466187c10ffa378caac4af587c62004499893513c627ecaac8cbf0f821fa215fc7c1057e5c2a2f1c69500f2)))) (q (q (ReplayFast.packedGroup 6 0x45a25fec3d317f90e763259233066a5bbc1ce95cc859f1ef43fb82ce988311ac10f84ac987f1fdcaac4c3b869e0ad41cd848a98730f0c48c4c3788fa1e041a78b1e986b202c4244c33878647d48f94c2b8c1e6352336c3cf08d224d41d681170cd925de235846925e5248e0838455124520962b4882512ee161a612c28f32e5308639f91708c6f18dc8ca475b82c211c43ad4c1f8882656a090c4310241306e02490b6983308949654c0f879a0d9c2564437878a10dc2564bc7877a122c8f699549313500405547a587860424b7f88d111b20cd44f585af0f4a1faa2d8d41909d10e7e1cf89890b61032ea1f80ca97570a3c0884b07820e59aa574c0452ae129ae09a8078940f0a7c1d649bda46a5fd23f8c777053e1dea378c5290da61d22359c85b0f2a4dbc2e78898899714a426545a58d661be425d803685370eb47d6919f053609ea2c8c1992e9513f62c885a5137913d629091d286b314acc6f42d3a6ae0c542a39470842f2304add41938902060c1ac4191862a40ca0a6c6a1029a064427c809522ea30645d541918d4213e42b28c09029a0254c9682172e3a179c5e385eb0afa1f5443e888b0f261e64b6d823702ea64fc60d84f514d60b4c16583a700d607fcad0819303221bc43f88e3b1876408c7d742d3842e13e40a680950d422f1c2b285eb2db6306c604971d0f260b4c43e85e70faa48ec89798b5058a303c40a84fd0d6e281a27ec4f90d4205342b28095042e2f1c2f596db18360b1460781d909ea29ac604888b046e05d43cc879310fa179c2be971d325a1ae4137826b2d16111c27e8cd31c763ebc9958c2489fb13f467182df1c3113d627c814d0d4202542b296db0bd621f491d8bc70bce44bc6049367241a12d402684f527561634cac92b50596303c5744a6b89f2053404a86a1042e2f1c2b285eb2db6306cb8e879305a61e64445887d0bce1f5489798b5160e429c53587f10d6e303c36d826b04de334c6718c3498370eac61c9588960f1a8427c8565029a085c60f85ea94d71a8427c8565029a025410b96db0f3217ac445887d0bce1f5491d8bc7225e302485387f1181e2054503c58f0f711fc611b8095058a4ad41c995a10616048466a46f194d62c1a10bc1b70d4213e42b2878118120534c9687930f325b6c50387f30b8e21f4445823702ea306c6108c3318621bc410b8ce3186e30ec0218c3f18561fc497d9098987f010c05688b5226e52747504c3b831a309681384b31dfa40ac612853f0a823b1261bcc3721a1085e02682168de3053427c80952d2e4bfc88f86f11873012c1654c378086053411b81750b52338c05688b522ce255c02d903b1dae135a61ac2d52d16389a619c521288530c673b8e2498571c0481e4c25813a17dc805901b2a5e40ca610c14d0d4213e42b28a07183f222c60ec1a3046d306e35084f9140e1fcc60496c917574ad49074b4594d62c1c7304a0789f25b6c35085650f32047c604814d012a4d9cbd7920d0402152403d85ed0ae24ba42af93030a1614942e0804922ce19140ed96c90cc6656495a82c519ca053c44a81a30eb60c2c8ca87f519ba281c5a288512dca11846634a079406281c46a899f025619f45d54c19874e0ea4c404c0f88ce11c49944c098a1a157a603c0a514c1300eb3980d924012ffe41e838d05f659f25fec29312692fee96691930b4244fa5fbc0432c892fce1c6989f17392fc629d8e7e97db1a74b734be989e21bbcb4a4be7aaf64fe25f2d645248a56b25f0c4a326612f7e89b8701124a003c8a74845a72e4a34c78458bafde21142c5883297bb02ec8534bd9ac8a44e48a74bd192d60b54a6f4bcf8f2255125e5c6ef2d792f261d283a103f92f1e1e983d50bd51cd639a873d0a392f167ff852d2f0a4f0c3204bc1af0603e25dfd4a332752e7617d98ca8e5320a441a92ce8a0f141c3944255807e0952502c2af007a28125ccc5312d692e5e0cd82f324c52e2e29780b68277010c42396cf0e8a0b5409d4b87851e1d8c6824b85822e65ba5c0c46b03f91fe6229954c8f5b1f143fc86a90f592d96c8593d10f712d8629d80bd29da5c8a5acc2f72e352d0e33885f129d52d063439154967b13dc25a86d9229925be33885f112dd2cee17091411376271489b88bf229e0004b224b39916e617259bc2d924952bfe0cc8609253252040fe49fb85b60abc4fd4af780ba14ec01f936c95eb035c0ca804f2a492b4eba3895725492b464a5894f2b0225b43379674956b036402a81b1071a164407f4ab3ab1207f2542c6852c351c6e3e2871a94fb01749bd88c52bb529ce3c991d894e363040fc4a6980ee1bcc8bc454da6161532533d60330765d82531c6b92749281602e95bb1182453a4fdc7852d6527de38587912fa527c617392888d6307e423c877d0ef61ac437c49dd8f1a4b724e7cae515fa0d3c577444f8c4a082c2274205877a0814aa847ed841e553232ac7c10fda19524a3c2130c52251c243493588ea60aa1bfc7c908220dfa499c04d32b249f2483c60d0cc904c6084813082430584921411b8242046a412c109025d1d6e21a94b28e9f2074c4d46b581f203f41c681b48c5712ac99845e38e02151c4b3451ba7ba22d2246c4f91b05052e371814a88bb17c4338938288b744e4b90445990b6396a21cc68924f510960bb81bb15c5102e2ec85d511350f8e4ee928887c3) (q (ReplayFast.packedGroup 6 0x1ebe567864b15811dbe0149173042221e444583cd040204c42a484bb096e485c12583f7948e0fdc52d8a5f109a29621fbc10907ee19f61e187ea87ef277c4f49233066a267c2d7867d0f522af45618ac91539084610081310f26152425d824b097200a411a8211112a11e43b7864529ee215c0ed83370f721eec1fb87f9149e291c3f589e9133e19f451c476f849604c43c982010422225411a890114621e6425d84b508e654d43d786d70ede1fe452788270f7a1f145634a4f87860eec556482784021fe441388d78fd6291a413c1090402235a3fcca5514ba294c52884010ff11dbe149876e88e31f243de8aa4842304c412585150a2612ec25c88710422205493a4211846a08dc238816107aa142c2af851309f2173c16886650756293a098c035004200a40198a97109604c4516821104021a8c44a85d90b9e28d45178a310c96209a527c029075a07fc4f3c29322e5209e312839d133a19ea108ca2d16fe04c454b884b0a26142c01a8021005200cc1088895146a2b142ec85cf0c7228bc51886650c4a192c7d44211945a2dfc50684b5096e13ec03d88890b96291c51887bd18b904c654b87f7097612dc90b8035004200a4019888b111e04c4631808f147a291c51a87bd0fd2277c919826d1592284c5fe8a1c8263223c44583cd152e1fdc25d84b7242e092c25a8035004200a401984fb16fe01ec51e8a47146a28341e187ef13be27a491991b704da2b245098a1d08d6209c518864b02625b941008211144a12b42148a10909b1ef46fe87f704da293c5648a5113ce209c3a88a570c962132564c7632ac52a5e54b8ac9149a21dc5628a2d16ff12d425b8b7e958b00d4010802900662b125bfc08b09f52b265648a4d096a12dc4388b7f09f6022c03d8a47145228341de87ef13d246dc0954b7fa3fe21c4010802918c6023c5238a29143a1fe420b8411142203ac5104ac9849600a48b982930ede2932562ca29146a08545064a9790f22932549ca47144a0ef43f58451080246ac4ef49e7852663e2480c4b9096e047c2e0868930391c9e5258a3d148e28ec5148a1b0f7a0ef439386a70fd6582436247e78a2a142c25d84b519421f4c1358c3c8ac31004a8944a189422a5c6578a9289432b14392872315910da6352872e86b710640fd424b84960ae41ad8363998e318a1add41304960b0c25b84bb242e292c15c8a430a2a142c25a802106c60d6c50d80b30e961c9486880171cc10d8e51e8a430a2a12d40108a1d0ef21d6486980171cc651f436d91170e4228ea15cc50b096a0084014879b0f3e0d8c1b48c6322e6286c05982c3195a1b6c51d801716fd092e1258a470572318c3cf85608573008401484a08497292c1258a1706761f9c3de84a71136224c34f8d2118c601ec15c44a7942e0cec25d84b70f2a1e7c37a8c63147a01ec653424b894e092c52344a7804200a4445856118c6128664f80908497129c2508a1706761ef4b8589df13ce48cc480824b06d60d745218a1d0516496c15c8a4d00f621ec3978c628497285c01a8021096e286c1248fcb28c209fc143828d238628f2124c2410492092c51097a11475348625d84b705160a3450e91231479347e2ed85d1145e28c43129612998f1a7c3974ca1897612d46504b6784022d9a5f6c099198d1dbe23b876e835706ac5f6462b8f2a18aa17ac2f52db1347629897389a3713dca934d198a4648b2661c54919852a0620a8a808d07180c3414d178086130a684c4092359040e34081028d1f14843474d07809e600227fc4ff293502fe01d80be99eb14c49ed4cf1807e588a080c541020133b63c1980a99d71434bf84ce98e024d4266ec50d294933660388fee99ab13dca284ccb8a1e520a663c5352449330e38a99028d0714843414cc180824f0265fc5432b9532f625994b8997312ec25b921692fb072c775491fac2625f448f4bab851e2872491c3bb097612dc4918bab051628f490b8a16921b10c477748e991d22432659c4bb096a32ca65bc7e10dbd32ce3e986d6845708ac8184c7f806a00843ec8c7e996311a4be44caf8e422a3a656cfeb21a11586285872f0bbe1582655ce1d159b32f480d4ac5958a1c9c5664ca9897612dc3b69120994f0a3415c41919d3206448054c498a2a12ec25b8c48994b2014967437f87620dfa651cfe11c6e38ac16b8e1099431f4c36e4c9f8bca023264ec57d1937050c07e4c9782fe3c6a649c1c52819323e3ef8a2e991317dcc354c878f0e5eb2642d13712ae4bb2641c06527c91bf614b86fc990328f43ab8a4c98ff1f741404a8787fa0fec5434c7d85560acc01f8af70982130c032853b0f125524a9c954712d225b49348311226e255c4589875136e4cec9894c79822223ec15a4c718a82010c26095bf2ae2252c1a095b2953f150404c8a9f2ad931be3c086b92f0d319615281250119318e25a97e298c344e4944463385d2207405691630c65317e0248195015d09ce1308273006d317608483c323ea1faa611c8551131305660a83fb0822308a36cc50f0db1316629385952c09315e3c4992f2d21315605186092fc1314e42a88148c7f18e407a863e98a3148c3cc92c2978b050c2cc81a51789313e01f9794989b1fc48e1877698974814a0842a385463ab2596cb3f16360d145964c49874e1be48fe4c43977e14a426643318f0a0b8419883150002) (ReplayFast.packedGroup 6 0x285c5258c630f321e4c37a8a3d051a11242278241145a156c5148975148e21c42f28a4d158a6322227c4b50db628ec84598a720c9112603c8a17147a0a34525835b049612d44458a4712ea422c83282410d821b6c51d43f78c8a192c3fc8a3086d309d41fb43638f8608421adc079004200a41b18223828e02320b4c64f142500be28a8021005e00a401984b70fe216943bb4131942e290c1a78a2880f301e4525835b026205a41ad8a4b00f20da20b4c26b044504c6098835b0e2a292c03c824b02d20c2c1b4416982620d6c38a824b0a16008418180b2826305a4098829304964fd20b4c35b149601e40b487e7044505a622783a508a605a4223813100f2224c23b889b06b61c54149824b00520cbc062865f0891114e03c8a4b06b61c54125847306d30da4521444f82620a4c12582ca86d31c9450d416980f20d6c1b4816887ef12ec25a8cb682d3145425d84a104de1f840b44369878e04c4149824b092d0d6e03c85150a160d6c3a2874b08a60da41e3949886d3142c03c851506b6113c3a287e71126114c777824b149601e428a850b06b61d143f38471089e04c444984770e960a4c014808706d224046f6807b15260fda229c13100f2113c28a850b06b61d143f3889308ee092c1fc930110aa114c1b48a47144230e45064453897612e4ae343f794aa2ab462e8aa686b7113c1ad8131052601e4125850b004200a42298493074a0e841ea83c71126226c043865f089202cc1fb844c8893092c23983050892066c0d381f887ef05d403c8a4b089e124c1ea83c7049628a425a8a4314360fdc510834d049e419c7f28e34892704c4149824b06b60b2a239c50b004210c4058830488a70d6c12583030a16008405983971435113e098829304960d6c9fa4397a14e38f470b8cda86b7292c03c8241072e1f9c135826f148e286c1ad8a2087ef28a4523949514410e5e525844f072e32e412084bb097228345148a3b147a0eec3e2911b135625944d288a913c227e41bf99551442291c3eb82670f72286c3fa970e872f145403c850b0e8a0fdc0988293049612d41cb977d0192419c86a9837217d0e5e1208a4b00f228ec65c87c50ea214543bb8a3d10ea446c523983b12ca0e5c4f087ee86d30a4c0148368889f00a403c813117fa0314149824b065e312419943f780f2331a1b4cbfd010d088e51d8721148506aea6a95c2826301e428a81310ef60a845258a4d143a290c51e925b140626c44f1971114761f9c52395c3144209bc3f08222826301e4098846d10be06ac4398a4b06d228a20d5c131097612e423688590f72217452581ab143904c603c824b149604c443d8875005245cc28984b5006a00840198a1d148628d452387bd07ee0a842278a3d0c8a215c3ac828f0fd2277c4f089e9135a26544cf97110dd21bb451d87a708a63b74869982315a2657c40f4453897612e433c87b90c4a323a1fbc515097612dc1fb444f8f7a12d44338473144a0a8451e87e913be26b449797111476342450d826b2f3d0a8625d84b70df904c652580790496145401a8021005200cc5148a1d14860d1c09882a106d232e44398779147a1cbc51a875920f619d48444369943a290c1a384530a2a12ec25b8a4706d20fde90b877886d30ef43de84730ac22892150c4bb09720a82098ca1d149612ec25c81310543216c42b87b90d1206ae514807914860d1c12585130a1600d401080290066226c51a8cb90faa28f431c8a2f0eb218948414131943a28a403c8a43068e00a48b9824b0a2a144c2858035004200cc09883690d4628d465c8779147a11cc3ac8a2520f64224200867120ba06ac841413180f23a0c663824b1ef601e4289850b006a008401480331eee28b4098889b146a176431c82a0826312dc7ba8a2d0cde21cc2ea85e13282291c5178a0d039a479a03cca4b02621a7c03c41db874a58aa045c493060d01e628581310abe13e4045807902621e6412584bb096e485c51e8a29141a0f34445887905a21dbc5238a4d05260f0c3f587f70cfe2872045c07903b6142c098855f0496144c01a8021005200cc27c91fb0116176443885cf24ba19941d5829322e607f45268a0d146a28bc2278a12811711f409887990ede12ec25b921704960b34120808b144209bc133872681170ec41bf91c113c2235a03cc50b0262157c3cc824b0bca022c3b782cd231609041d580790bb600d40108029006628d451783f7148e0ef48f943f793c247dc68f4079948e08445108079145108461db88a483b7050c12581310a16157c10883cd0a2621e40ed86690f5e1e4c24c8029018a0cdc3cc888b097612dc90b87630ede128c1e682010a9219f41fb47af897212dc3d741db849608441e684a303b621e428a8513102a12ec01084b900663104a6747f9897212dc08f85c08cff27f456441db849604c410883cd094619fc43c850b0abe1e6425b802109721fe4a9e81db0f5e0c1c5328a8a83b7144c0ed86688ff3084424c84a307dd1ebe2e083ab240d1d8e55c8abb156e2a6c53c87630c9e444a33fc1310f320844445876f09321e4c12593010cfd1dbe25d84b50f761ef43e286d7158d19fe098821110f2092c25d84b7242e152410083cd1116128c3b7867d8cfa297c3258a588cfb1ebc33e89df13d248cc4cf867f157a2b0c54e87f7159119fe325864d0cfe29ec3148c4114e9))) (q (ReplayFast.packedGroup 6 0x26a45098a250eb62844109840f091108461fd89a92136429c4a087832dd503c60458a2904921cbc0788079049a1114108905d2136290c111c7890e52429a108c07901e2093412482110402088c394824f00f21114512880b0eb630d46108a130fa228ec22a8bc7148d093e03c8a2514864ee41a38a1c844701e41fd82230e52092403c80f1049a11144248805148601e4078824d088a0c2c12083fb0422080401a8021005200cc51a8a4d02d22884b7280eb183e280c5048a0d142e23fc8eb83bb187509361248079097612e4136882d0e5209343ee8c35049d0936124826d097201e425d882d20ba1ca4108820101e200d40108a87049a1f446598c3505060cdc544424d84da12e40458079097620b482e8a870e5200d40108899194a1f64141824d066e2a3c1678455178d0cde206839715461c8c55042cf95121d6c53b424d954a103454a4249842203c403c84bb096e21f443582050492485c126808b00f2144c25c802905421d6c11a866901da2e145238a4d142628bc19b8a30854300d40108029006628d45238a4d144a05a4c6c8a20849b022c03c844301d62a0c11a826f0eb600d40108029006628d45238a4d144a05a451d87bf12110926126820500f212ec25a8035004209243ee82a117ea09fa150c0790fba21ac43e84bb09720a8439487b9168a1fd454a8a7f15322a34547824b2e1909260788211049a09241674337877a1952167c211004200cc64d424980f221f404580ed03460f6412442a1897612d439b86de8493291c50d8a21142e09241b1424d80f203c422291de8497115c4ef923302d22142108c079097612e4416821100f212ec25c824b10161ee2125c24b00f2093443e8a46849b0934102824f04db286c1a68a42849f417450d83fd1449093603c8729060d092e7b680f101162b1407680eb147228a403c83bd041a28bc51091f314261f044f0875b238228941fd838084230844111c0790fba2882108c0790fa2291c03c883510721f643dd808b2b8608441db89e104824704185838104462a3c2068aaa8447093c50d40f1804200cc07893f3011603c411b8079142212ec25c882d044508160458a2881e303c403c84bb097220b2078c0790a2600cca4781431bd22842045c20500f200d40108029006628bc1258201011603c44378a0d149a22045238887146a05a43d28a310b8a28b2045c08b049600840199200849701e41028a2f0fb6022c508850b004202c4125843b14420fe444091e5148d092e25d84b904471ee42898033101620ac0b88de88117022c03c88871471022e111808b00f2093407a88810496291c5068a21144a286c1e184031231092e03c843d2f45088e102822281170814045822381da28ba045c079110a0a84102888101160d745178a0d148605a45238a1d01ea0f0cca987c31441022e03c843d049609b416782a1097612e404584370e520c2c63f87b91016088a167c43d06ce303c045c72901150a8603c886f149909b603c843d0a165ad412680f510de0fcc5268223944205a451287b1044509361028a2e8497087c1128201040a28bc5068a1301ea041c51083b5025a23644f5822380f2570c4408a46805f12ec25b802f0de908161028079006a00840148033110a21bc44388811486293451a8a4707821f040b49953121228745128469085505a61fb8168840b01e425d84b5006a00840148033142e081443782a10446290c6408887110228d452387c10fd2277c4d69233049628ec3ec87290dad092e1508a3d00f221bc5268029170e341450e839b06c211a419b885307ee0312111c88500f1081603c8885005e21bc03c4121b042608c845407980f200840148223089e11241ad8079049600d401080290066285c5258461143a32a451e8205111221c44458cb3146a29345148a3b06920ee43e28a1b04da280c4d892690ea2093420b840102422842126c26d140226548e087f7128e0934508426d84da11c4bc6424da25a28bc07a96f9144108161ad844900f2285c5258461143a113c01a8021005200cc52383c10f7a1fac4f089e913d626544cf91d7059e28a41268a11082e08145098475078a28d49398895042618a4411867b0fea191443343c5882e1ef43f589e1132a21dc5268457187e1fb451785d71419093603c8a170892113c1ad8a4b08c228741678a290692286c52387bd07821fac4ef9233049600a41e28a3910ee29343fb8457109e1d4412684010243289409080c50665093651c8877149a118450e8ca9147a1ef41e087eb13be48cc3fb8457109e1d74bc68349143627ac8eb89e1132a282c3c084af090e208c410945b137625a48a0966f049a288421f909b0ab628b21e2c079142e11242278a4b059e28a41a48a1b148e1ef41e087eb13c226543378895078a24343378a29148e28943fe8451225a553451780ed15890f161fc84011dde2892167ca4714961ef403c8a1707821fac4ef923306b6092c01a8021005200cc43c888f149a28d41368a1307ee5b94512845314360b3c20d83f90832284462083c514410b3e3fb87bd07821fac4f0899523ba44b41678a21145e03d450844538a1600842294461806a00840148033068628a443c888f1116293451a8a4708c20f043de87eb13be48cc13696ef08e30fdc5094453884e0484490444f86b61e64631444986b601e412584bb096e) (q (ReplayFast.packedGroup 6 0x4d9c13780fc8cb713dc0a393671d6913760db830d09b909ce32d86611131008601082728e6b008439a472f80424daa394c02112651c9e010964e8237008408d4725804229b2391c021296d1c8601099588dfb0084ba446f5804265b2376c02122ad1b7e010986e84f3008413c46d780425ab2342c021100d19fe01095428cfb0084957467b804252ba32fc021229909c601082708a3b008428e40df8042037a12dc02104b500de01080368c371c043c1809900820b9caa0854b116a22dc30d986a8cab13dc4e1464f8f125eb231dc8470c69055602481548c6b14d431a82d5277a56fc92595970f0215f433796f08c6b537c4b589d12cea1e0433793a88c53253468b45dbaa32523a2d2c3010e9115866f48ee8897f264425f450b8f0e142a2adc2ef18bd14567fd9730896b14ec25a4513affa33ac41592050c75142e18a9546898b47e418791c6897746542f6443b85fa1b4c21d44b98e161e3408044b791be4d1a25ace6529da58021fac81307e912be2f886710c61129e40b873289430184301929d0d0a4dbc0db85a9017a4884ab9449785e657ba249c9592fca257a239c09b007a14d4259896b12d244dc4ab8c8522765274bb095732d220c5c3af8319021e0ac4284945b08e5122e04d8535096625ac4b4896d129a44dc4ab88b122765d8427f875f1249121604d803d00c214d4259896b12d225b489b8957116244eca4e97612ae60204147845f021e0ac4493892d11ce26dc37486ab0a1256742fb81d288e7249c2fb990888e3018489b89572bb65f44bb04461aa720a3cb488b27077e31e222bc85b1899115608781d311ce26142d744538a6a5e1cab889d12a725a4435387cb12da0a344589521077e5d8a228c6032a21113e65f984a88935e1cc1e9570888714d425997310e0254ca220d8772f0d10fe1558a66887b0abc590443b89a215f429892630e9a05d431a442b807e14d44e896912f0e55c4a9c896912da1f2c353895711621b14ab99763135604241df92e4883714d44e897872ae254e44b4896d0f961a9c146895711621b14c1d97cd2ec6268c08488aa882f00842949393179e02841948c2922ae2efc40391c328ee0eac1d183a70c220d9a207c18922f50fde083845f12150fce41493a6878b09fc13e823b0fc61ee21e1c18d2e310f0641d852d27520b54c4495970a2e298a1dec1cb0a8a05fca0643b9877231a4639834518f50ee61dc8c67068e31b21dcc343069e31da1dac1af2a1e027c3048396873700fc26243978042035c027944d02da52040fe8bc9022604749f9926101ed0b4e380878505a50e4e22095f2870301942a09429000a503a1bfc3c704de5e821b4c02108ee593a1b3c1f901950d8e0bb8361a74223921aec35d02ee48e21aecdfb1dd5052e0399555061a052c274435bb25e421219bc4ed2c150b3ec97906485735d847249288854303fc2ed80f684db0614649424f8ce26502126c5352cea536c26c424ba1da3edc76d9111319e43fa124c03f164d088e1498778842341fc3c2910c840b41fc8868785221506ae3c290a882d335d46e48d7b13fe3592098d0e30cee3e72078cc7d2d2102363e4837f011757044104079862a00d602193f68067019417093e4805f0ff482e4021804201e425d84b9110621b4102802f0dc602341de80f10fba00d45218a4d1902115c01984850e521ee43fa880b109e289450183fd13c6286ccaa82ce8067250c4f182050066023201ac0f1040a01e40108883011600d2078c02100f221b4526808d005e1b8c102802100f221b4441845701e209b412788011486288464081aa81e302340788a2131ae081422b808d077a00bc371802100f221b44418a431902289442795c329121e9c4ef840d135a286c37493b9175503c61028457011a28841de83fb29110236010807910fe291a01ac131183e09b2019c3bd0fdd00be010807910da220c0178a3c8053103482e402180f200844158837259d008603c80210a1603c405980b1088a022c2898035097200a401984b7145228d40b4808d0e7621f4523886b0422288415095c310161d6c9dc89df0c6e284c3348a1d066a28bcb898923146228342e8911c842303c40b4808d00f2142c01080b1016621ac526808b1452111443e8a470e7600d40198029146a1f7407580f51092283451787f504965c22046c035006600840148a350a1602cc05880790e5e084451080eb183e02346314211811628a452180790042142c05980b1088a088c12487d10421088e03c80210a1602cc0588445049e0fec111909a8423022c5148079097612e482e87b907f6202c5124169811628a403c80210a1603c405980b1088a0cec37d947d049a5b7c43487d110fa28845268c3510921cbc5218457144a1fd410840f1811601e425d84b901e20cec514824d0fa221f4434872f1486293422b87b90e5220b43fa880b144a084451083cb07260ae40b442cf86d228ea15cc2c318c505a625c8079049a1f4425d833b10fa1cbc416872910d229340458a2914861ee43fa8457101628941088a2107960e4c1208035006600840148a3502d2214450491d7140623fc50b83770772449424582b514262b141438934849b00d40198021005228d4045833b00f212ec25a8a47049228843ee8ca511321e6c36b8a3b05721efc2534249811628a452383bd00f2570c4f591d7224a) (ReplayFast.packedGroup 6 0x1c44a2e92cc8b7316e419147bf8676129a3dece472592355a003c0071c490ebe1d78db88f771c2c9d147b181923b6a20dc03f08365a4221ec4b5239a00fc21e47af813a39a23d6c03d30b5011629a8ae913a201144c38968800f4cdc00347a5a4820322022c535008a5e1a3b7c787055e59723b1c52f013e19fa3afc2f72a1d165e81792c91b29044601e80610a6a0934b3a896b12d225b4088894d12ae22c4be596532ae6020436197b485cb21042cb41b980c214d401f9675049a25ac4b4894d12ae594c26184d70f9650e2023c14701ae065c75a4007800e38947b681b92096415c172804705b61d7c2959015172e40840e18b3d20a11d7e03286770a6a63943c4874fab5a64cc4b49137293a06dc82c98e920a10b6e7b689ff1e0d011e17290571eda412c0dc8fcb008e0b6c29a98472042066cc984047808e0b6e75094132029011e16d86770a6a56b44b988f312e249dc3c48ea11e0e05ec02342e5a0ae412c7b68fcb05ca40ba39bc81d0cee154c4b592a3247a4cfa023c04700ce4acc948830d036e0d4c63282188d7b12cc29a86772b5a25ac2f8896912c22374c23817b304a06fcba797be898b27fc5b081b70d790ebe761941320cd070629a985e83733db47e5904b037207046ca41b99f9606e46ca42e5b14e0eba0dccf6d00c25e440dc803d12d625b44b9923d129a22c4479808120ae457481784c505ca1cdc81044c5854a19dc82c90151d421e542624737af864052383c4bd314e1b6c27d8b768407066c9ac41c3a00251ccb2b41c1af2225a489b913b12ae5d8414785352ae625b4458896b254653a40e081c300ca64d433b803d2b76500c158820328551af6797950921990b96172874e8c63207494d4567832a13fe06b94810cf91316194923126b205d4b4e8376894f018401f91a72ec202048d284c288c352f410580ee887b0194b98878312d2551c89b8461293903c601f878901e10f2600e94c6800f001ca9d8e24875f5e44022978086273b04a788b991e590bfe4ff8b991ae50ab6342828a837b14c417b93d6830f0a3ca964111807e14d44b5896912da25344ab88b12ca6130cab997630d8650ea003c111030e3894003853126ee40ba003d65f1eda3f2c003904b037a36947568061326a12e484241bd837a3db2003cf6d1f960ab40298531013e1c2c29a86ed0bde412c33b878d19ce0bfca72896b12d24a8c47a895719ea1ae43648bbf189a131c8ad880d1dde51dc2b386110af232ec01b86310c5e016c0378071102e1f1c26c81f9075a417c1d787f305aa05242c380fd12fe47dc1bd89e1000e1fa41468ae116c62c1c58b42ff8e1658b4893859b0b1a1b249b28c4c855b419486281b91b6d0a9e1a28cc88517454428e4187822214d47b681870516398c7198e571c8e1e1c33b804d09ee154c265896b0afa4a8cc088cd51be10a2e7b6904b202a4164c72902f09ee594475041879f96061c6ab8e330372395a0c3cfcb0a6a12cc82586770516369484690652f2200f44b58969234e4a8c4ab81252ec255cc372859d2cbe408468381871e2a17dc3ae98110c621c1c3e3856913a50a2e7e581bd9b2a06e6bc894e3229104467b68111037238947e580450e1614c43c6904b0cee5e444b589692546253426184c10d7215f43998749102e0bfc14593dd03790a2e29886ed27fe17bca8641bd902e027c14281bd0c6217bc28e41bd830e30ba0dcc111097a15240dc8e331f96355c16684fb087906e60dc965f0ea212f47b685491f9613ec0de907f1b4a417433b979100c2061c4b5896912da0934951894d12ae22c426184c109fe0204361857f0c62206482d41bd9f96597c2988751051619dcbc8896b12da4a8c4a688b1098613048a586b9037a36b46b181870dda17bc31888172b890a2e166995116410a16683932107925bd2088c111037301147e5411182223db47e5904b20b23894bc8896b129a13042bf857d0986051c68390152cbe5e444b988f312e249dc4b589370cee14d425984b50f0e32ec1428eb7037239d2142d65f29624084152965c837b5e444b48957226e0194c9a8b612276565426295f883731204b41965d2d7e1d740de81b9055a0a2cb03892d0f590446088803f008a35f2088c7151eda1cdc33b979112d625a44b6894d12ae22c426184c10d72160408882850ebe36943c0857d2f2225cc479896b254619dc29a84b30f0e3564b2f8daf030e120410e81251a0e35dc2fb875d0c621bfc2534285825e35fc3c38d86825f01848d39761010204a4353828d30761e1ca9041119eda1cdcbc8896b129a13042618fcb0ebe15fc2c08d4b0d7a5e444b988f312e249dc4b589371b4a597c33b81111b16061c240965d2d7e5a0cb03821d055a0a9c189810710320a12088c6771b5e061c240965d2d7e5a0c10e82ad054e044408388d1025d1d7e7b6979112da22c48a590148ebb0274a69473b8e0a142239bc73b0e6d1d366e587871b410436086889c8e7741fc3c3910c8e6f27444b688b10e6e3f1c6c889d112da22c429a95710afa5d8c39d81251a0d1cee29a97870d7a27444b688b112d2255cab887cb0966452cab9976321063c44084809d089e50ca39bce2f1c26452c6aa466189ee013433044558e021e0c032809b0a6a12ccb9885152a8e2d0c4b58969063232f489b89570be6527422a84d68cc316740a3925f012a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d4406b853329f24c4476d9111036e093a125c2010d7a12f42a480c909163b6c6b18ead0f12092c220448b8342080435e8549097a134c27d85350966026c6ca803f0ab61e840908c2d13a25a4ca9c97872ae21884146857f0c4e53ac674848b0c59156e80a8751040211043c087890c5a5d1c2ad91108d7b134c052987f000518b601f896b12d212144a6913712ae10acb2984c3227656542c08c248c031214ba345ff9d5e35948a48e928b37356c0648d9a8b0f036cc4744418a6a15444b489572ae654e44b688b1007e5d8cb488109056611022add0f10201153640e862d1cbd1316306851c88ab080422a443d8cde4ae2125c0a509a6000c0d0804f0a9212cc3c1843d017214cc06480af05aa3f34a4b87c50496145440e8f0d1e361eb49548fc084971e0ca9c86e52e6225ac2a4824b20c202743d68cbd0d8e17fc300892a887b5cc44b688b112d6253403080a509a6000c0d08201009e12cc06085150286115421e8e6b2e763a9a21ec4b30a2a5cc44b688b112d6253491e87010f06018402787ad1cbe10f401f92e72d22035c1528e67300e39b221ece8b1cde5ffc75840c18a6a5cc44b489572ae625b4458896b129a1e0c21e8ea91d7a00fc26084c32ec65a443e5961302120acc060443dae6225a489b9357087a4182230c2fb2f2510ee06b98971dde46d4bd885732f8105a623c94c08007001c00181691c490dbe37f875c82d314d47b68051209619dc21d846105de05a49b881750df6143ca7282c312d225cc89b88f322760c341b7847d043a0494996802700d201ac98d827b23862f4c3bf4169a0963db40b4843b00ca1c5c6ca8f0729d264d40db950920a111868258f6d02d210ec80a80650e2e19dc3a885350f121d3c783443ba0963db421d8461094f504c7504461aa9e0cec33b8751048214d4a72896b12d225b44a6895711623654253902e88773db48258169087614ac29a9015308e5abc810443b82d21c5481785490627032475042ffb2464e52078d02b202203c46c8424b9ce2032479441699eda05a42cd8677017215248be824b328227fc0db95091ea106f6307918c83731834389851c82d33a847b681690cee14d40dc90570a561c2c37682fd27fa4e7437885ef02ea15f43c0854c83733db40b485490372643c3eb41b99eda19dc3a882410a6a53944b5896912da25344ab88b1037206f486887bf1ba506e68be8549019243420b4cecf02d2442c38582fd0f1a1bc20b4d10b0a620bf4c3182410a621bb417e8dc7218a06e433a8cdd220904be06490c68007000c0978e251eda3a8404d8065209619dc38b81692cc625ac4b48cbd226e17bca4e81b72a0e3c1a0b4c67700ca10ec7a99941326a06dc7439112825f001c0018e251eda04bc2cd8169222e3b6cc72954f211505a629a93fd0da64e740ba857d29ae205c9c68d1c825f1524097917d049504be7b6812f06260bfc88b81691db663944ff908b0ab63d4217fcf6d27fa10ec17f958327fa3a84c7289ff032a3c5217fcf6d05fe358a21dcedd13fe06547a941698cee3594ca081b72a1205a2189c12f1d9e442c8868dc72b0612d483f412f8c8a09047b68061087619dc0978313098a3b0a21dc64504823db4767910b218a14c417e812f083611843c086b9280e1d1c41a93e08007001c21d8e250a6a12cc7b6904b0cee1fac35e954f0006161c3c1870119da598c4b587a52b3a1c542a487d48f4b553c2959085308e429417c952330c635c22c3cf6d20961fac35e954f0a5614d484698470fd1000eaa784bd0e2a19dc29a84b30a925e444b489572ae61fb43c187010f4a16ac5a18003234e1e845578abf0bbe17545658ab12e121f044f091f70b0d1fb6bc8896b254614ac29a87a52cae1fa6b5790a88f4b553c2959085308e5abc85246bd8e2a19dc25985490fda1af43c187012482598c3d2896b205a56743eac7a1147d1af62a487ef0fd21c5429a8549019241a43ea86bd05f23cc40cd84e28fdf433cc878dd08fdb1c5433b84b30a925e444b592a30fda1e0c38087a5205a595cace8003234e5a4409282a5300e406a3f6d79112da22c44b4895712d6253438a8677048240cc3dfc5490f7e03223f5d17d20ad1f9e01f97ca8fc700fc29a9691051a11222cdd17d221510ee0038e251eda152421d87150b3614ac3f387eb01921f8a3f5c54924821fa6a098d988fcf166c295843b0e2a09047b685490fce19dcbc8896b12d225b44a6895711621fa406487a50f7d1fa629a84b321a633b4b9b8f2c8fcf44343d290c48b3710ec2cd8f6c8fc714d425990d3218a36dc676947f1e59166e37d982313a225ac951923d0b361f8c33b93950d72141cb5797370fcd141e40e85070c611f9e29a84b3215233b479047e3b046443483f87012d5e4e5484f86b905be59522cdc6fb0a921c542cd90c50a921c542cd853509665abcb9b87d519da3c6cc238f0c8fab41a4c2390968b371bec064443b8faa3db42cd843a8faf45f4868459b8a6214ac868443b814240bc2cd979112d64a8c82b8677273a4e3421d459b80a2442c17e939d0da63efc2c6c58d271a166cb5e93b10a391f567b68549321e191412087d70cee1f523ebc5491b8e443420d92410f0e41fa3eac549321e19141208d95025f59d44b688b112d2255c4b5894d007e06e420d96530986160409747d18142165429394633186) (ReplayFast.packedGroup 6 0x55cc03f8551054a0aa408485890c8e54b22c4c61b0b12165ec5f8ea08b133b549a2911289bb358cc5f8dcc89b306241fc88b712d6000c338967108ba1e0440b84ab0d46226c5b696df08222d4a26ad8bf2e8e432a265c5bd228605fc31688ac890b026429a84b331c622dc053861d0a121d543a9913b24425922239c4730909105e00194551eda105c8af8596882f515400184cb205e134c2a484d505aa0b8c75080a12482105c4bc90a889ab010429a97ad0f02160a265c00328aa40bc7b680410a924b242ca84cb1db6374c920911700ae1f4488886752fae469c4fa8f50899751547b69541116e25ac8178cc12e52416475087d120a10fde03280410a6a02a4bd68167278a22d464282b1055244dc89d83f7293904562598114800740540228e2500063f2a21fd5dd116e25ac45c88b1116a255cadf88a30f9614d4021864f087e450a001c5ff09aa132c29a80030086193c25e854909a64f249fc82d9117222dc92595bf1f4a22c44b5866f0afa13746ea84fb1ac6371cbc897471eda37340a181f10c0217b43f9945889ab000c26585ff1f9614d4021864f27f20b6445a924b2f5a3e9489a89570f02162426a8f6d0cee412a26ad5bf0afa3e9429a924b09b21c2c26a93f1209619c482844d58cde14d476786711daa5dbc42d8e7509aa1dda26ccedd221a4fc4338911289ab1b8c26c84d5001616a4ad181b70cd517fe2ff8fca889314d44e88969226e255c89d9595061e11222ffc5350006010c32782d924965eb47d2866f0f020f042c445a58e1616922c4c5490f6113762a480c90bfd132e29a80030086321c16c8fca89435674bd540038006405208ac92512ae659a001c4711f96000c16c85350082321a001c00320b1013633b81852f51000e817847100063f2c02684dd202901360269014821f078ca70404d9f964fe445d91610942043c02684f70b123db426584f7009a0452265cedb1d9e132c33b81850afa18bcc0885ef1cea028cc9d458989ee515ca178eda89433f2c02085350c9d043e0878fca800f14d401d864e80073f2c00180070942419426ed3c90b2d12860038fcb0006019429a92c909ba3694250993528aa3db2250c4a121091376964810fa7923652003cfcb0006011426980070f7a38cc7239149007a315c2ca972d115a39842c48df1226e57dc72e4003a0964054238800309ba40bc29a8fcb27f222d489b8065228e0c34828810f0c031c2c4ee410f89ee1b64344885b021d137623885350ce23f2c02082d9249111c60228e24821f019489b8957228e1374a4e40039b2a01943a88535000600ec2388175263a16f49ba89d5281a22d445c828d226e255c45891472ae601fc22f8345021e0efc485447180061d44238907f27923f2a25cc345275911c601d80650a6a62ac7b6844108e25d1c2a7866f257222dcc5980a70c5a0624456905d00fe128cb1e4471b15614d44b5896912da121445b91371162190a220d8ab1eda00ec0328535038e110422a854f0cde4ae445b98b3251218b41a5918288ab25ac4b688b711624a241a58e9a88835d1c3388969249244dc1a09146838f00ec29a968f13a25eb44b4833d2b65000e0018751008a134c0038201038e38d47068e2f090a5d1c25c8e30838f000c0228e5709a6001c10087511f96019429a84b32b7a00f41578485115e22b4af39747226e255c31691472c9255cc0e3875d061e1aac22a86e90f52619c4da4003800636540ba80650a6a110401d931d13aa193ca0688b5116e1e044ab847112d657e42a7885b0c9a421221ec43d1ed9000e38a804509a618043788f6d00061bec6d08d7f030a0b9c1828ae68df714d417087892eaa3642378c0451aae369429a8fcb2a82010445a8be5226e19bca4e81b72649180629a84d30c02080400195050e3a00ec32782e71fb1180629a8f6d0c02110401d864f0de23f6477986fb3199110602284411c6518067b6875129f23db429a860100761bc47e54601808a3f2c3d68e2f0c0238c2378c2e70de2550237dc8b7017d193e170864e8de3492445b843c825f04bc76846bd8be219c498496708303230c4ac81808c5b44dc4ab81808bbf3a54064900a8ab72c6475744598372116225ad28d2c81122e33b8f6c88ab44dc4ab913b2b2a0c3c35586e913621c22220c7ad1f950a3e1a295ba849f5d1c0c041c1935a0cd4a944181a93a44ecaca95f908be0a3c08781d32a56239a090d92f1e29011699b804481e35a9492789be808b02942698003008a461c295902e81831c2c3c893dc808b412c0228549018203c4c348ea0808b152406080f130d201ec05284d300060684c5b813f1606143c0228fcb320a4aa460d81810cde4c9c11b81b708d65274462913712b625a4aca89d10dc61e040908779065e48440358e0283031524ca08181036e1e84090932715be17542ef8107170630cc5cf4045b16e143c09f81a1008a07043379372838304fcca081b7237a08b2022c045211611548ae81c1211a596c4a54045896a552c88b8181008a19c43c08101222106060d085350a9e65044b481b727ba4c9c447822c81e3030405284d30a6262dc00140c1814a134c00181810d7a1524269910b0182641438340c183021af48858dc7040212f42a480c9018203c4767424b96aa254a0c0c1a10d7a152425e84d309f6013c12599051e8e1c1c57890a70302)) (q (ReplayFast.packedGroup 6 0x14d406084712ada0224001824109a608ac6e344d38df6090e0448d9484571c243864141811211c4001822b04861364269818502fe3db40a080070b13050c2c444d388e208ac12187150a92134c00385de89b341840038db489a70224238853509b2366a121c22b0e2a022423885350a92010c064864f0b363aa43a686fa8457134c3a7902b011211c400180450a6a06140bf8f6d028200ec3a986c3219a08ac121475397fe000a0a0c0551abe35b405081d701ae5ffcbad813502821c9c065474f89a605d4044847100061524021874d025e0becbaf895511660bac6e3474d88e2010c0ba8089000614d4923817f0cb63db416a975f12aa22cc1758d730e77050cbff444f80c211c435c8d1712aa22fc459928916223a6a20dc06108e2010c04c8003048214d425985512ae25e5ca9c89690f961f8c35389570836113cb0c471d8112364238bd0e508e1196eadf86272495134e32d90c500060224238854909a61c7439d8061263a275445c88b10e2e3a6a39dcbff1b711c762388f6d31561c4a38bc4fb21a2419425182fb06960d3c66f4713811236da32dc08908e2000cbb2956d1fca2fb42be88b70d72196cc3e8f6c8e1b10fc02f470988e255b445c88b117da000c12080611d360d2c02f46fb88e255b445a88b712d622e44a788b11fca5d9404c8ad28cb71524923951f025e091c3a6461b90661ee41d683e9089502260018661011105562d18154811311c4044861b027a40ba2c4c18902fe162230dc61b0cc2000a32ac38d034656da1e4c175028e0f2432a9093282a3c6a32ac14727665ffc33343c989ee167475a870924be09bc1e4464387d2205230dd02f011211c429a80430c9e405226ec535018113663c482e11311030638a85490086032432782a28113415c0018655018202248174449a18a062484a40c18182186c00192d7205d030637d84490182000c238902b030a05fc0c48f6d1dfa190c80d40c1800611c4060907f030a05fc0c4865b1ed90306238804302ea030400185350f0e55c4bcb857d0d722fcc23885350086321c16e9020889303048178471153e2fb4ab68787116e41fc756896b2f225d1c0338f6d29ee42120aac2ed09b90306001866108e21124a0980c1002e4342060c0030caa1c3406090d30113022423840c180060bc416180450e161e4406096cf0e26136470440c1800611c495d815508e20224060415582ea0bc4a0982c302aa39ea389c5991fed1c36238870d153e40ba386c04525b1030600192bb1eda4314b9180c112d11c262ce814701f51c1ea85938b2f61112622490570df7195400146f1830a060c85146d9b1fa45ca361c18502fe3db4a7c8f2e8d5706240bf99132149193616e90248c6b0b7480f4449a05e112482b861b88e217d641d8634889340bc2fa8f6d0c3611c4224864d18e215f488593df2ede3d42326c471153e000c84093df0312193478b444988e22a7c001844920fe4f7c0c4865b9e2a193682e8643827e5ffa224c4711f4a0b5454f804300060904638844905ba1e041a0913b118644dc4a689691a2e59d435c86270e8e20f484f462fb2c6345a30dc5f51eda41647509751000517d68178471248e412a2cbc1752ad9162678697ff20b915be62587b889bb5a040d8838d313d1366385852d0146182428e44cb8e161e343bb424785f6091a262d38b10c2241a253c52d0f1a1eea249c59d30f5122630993ba88e717dcc3c4465803a57f2228c70f0989105e38696bc87ef078caef431da53a11440db85a931fe52720e9c31d11d2074a1f2cdaf28263ae21d7c6a329e5091e3c69632848719c492441d1802e0eba0e0cf0d1b365054830411190ae20a4c88410d8afe1cea082c8ad11623214ba94003800611c202fc535116a22e44ab88b1129e59248a197632b52345c14683bf0d4e1f2ca9040039f96000c08280170086026429a854909660744923805f03820184be784932a3e044426b88b7129a19d4ad48d1726fa1b0c123810d115907467b681c1020a000c00b9455209604f4c5f90510ce243920e0c003020a02246ca4105820a3f2a0c3c03b00c2026429a88b5117222dc4ab88b112d65924ab9807f1d361544b94810902520a3415a952d11f6045419a856f0b5d04b615a81c111f5041629a8041082e40bc08294d9209504167b680410132000c19d85350966412c0e882d505ce0b8c1f2846500ca12240c398b307ee127c6ca84730aa2153c3c084850f16132c31689cd054a0ac412188ad11aa0dc403f830d025a44ec08288a0830f0194001833b0a6a22d445c88b7226e255c458896b227652746ca807f2c9255cc2a898e3020e061a244d04b1b2a11ccba344659eda11942cb905088cb01047b6904b07ca026429a84b30ce217fcc598d9500c2469cba3896912da255c45895731d3604242d582b1048604b444e889f11a50fdec908f2087cb129c23283e5014d07460018f6d067607441fb8d95008202a4232c8b5226e52740db8d8487cb05d432d41d1808202a445b896b117222c445a89570006412c7b6833b013214d425384d90bfe137403093c52c9255cc03f8551054a0ac415481090b1254b408a87590eae17d42fb85f30b5e260c4c5893123ae23ac49683e50912074423245ff916e25acba344d9808202a445b896b117222c445a89571eda000c19d853509b2137403093c52c92) (q (ReplayFast.packedGroup 6 0x4540c482430a6a54147b68045000624fc17641158282090c29a847100c20114001931d13aa045445a84552c06255cba396490dc63b7488b911301421b4c9ce85290b190506121853508e2541404c84b30ea20504003811502fe0cd40879289018215442a797470e3218740c0c50903010cd629a847104860504119c007022a06240bf80452a0a3db400182330006090c23885352a0a3db415a804484673a5c1198efa85d711c4121803b000614d42a897ad12da0b54a564141848614d423895051eda011400182eb021e04bc94480c1031215440a08335280a0bb219ac2b520b90bae121853508e254147b68045000624fc175818905db0ad485342eb8006011449f82ed048614d423895051eda018498e8115116a11544ab97472ae616a417542ed88e2090c01d80030a6a27542a897ad02ea06244b682d5295a429a175d11107ee3b6a15ac1430925093e022893f000509362f0858a8457028c1154233a7761224286943d0ae61b549ca422b81ae0164176838d0e0e590c366956083a31684966913f25d5071e0bf8d72808b0114817414186960d048a188c12275043e23880610006090429a88b5117222dc89b88b112d644ec74d8551068a02fa060c4712512000c120853531410226387920480bf0b7480d404588e2090c0018241008a001c0608471008a04f426e404588e2011405c801708e2011454f8175048600ec29a805f12d6547c21e967480bf090c022805f08e222dc0e895dd19c611c4121894d116e577416a8045153e05d401d975f0005017e238803b000609040e38452808b090c2388003048214d40a0833b008a22bc4ac951f22865d8cab99649077e0a34084822a808b090c0a0833b00be11c401d80030482114c0878089008a22dcaee81d1214e005c0c1817d1eda269c70741d1848611c44a68d170d7256a43e588b72bba0b543c080610112185c04c8003048214d4259852d2a321d24c4586ff0cde1424126856b225250dc2c24141821e090c238854903a222dcaee814108e217d404441d188e2000c1208535115e2564a8f91432ec655ccb248109077e0a340e8822b856a229c48141d18a6a11c44b58551115e450c0018241069610fa0a0d0a705ba156a087c471048600ec0018241021e0cec2298781028225544a688b32a3e450c8808f6c8283090c238803b00064b54044410f88e2022431d824300c2185c00182410a92156c20d843f0696115438491432cea05d441f88af0cde18f44a6971e820b1ae4c6540898112412a060cfa5017e04cc31440898112030423880030a6a5414097817502fe074408782ed05d622b44588105226e255c4b6824e821f0304044812f02ea043c29a84712a0a3db40328003028216220e8c47101820224097810f0a6a54147b680650d5619c4ba3962f12d265844b641418a161102097c471263a275408a84b90b79043e29a84712a0a026454f93df0cb6043c89b913b025e110c099862f0c5904be29a84712a0a000c120871708560d0409740898e3a03040448db708e22a7c0c480890e9a362a087c471129625a4ad486272ce9030608790c508e2050408780c10676000c29a95051eda04540c4817f03a23ac439d8e6e83a311c4060833b028204540ba81d10a6a54147b6803b00c2043c0018045046625b411588b10c8e3a6c03f82d5054a0494c368caa846705fc0ba854f2e8e19bc355849f29ea08cc0eb8f2a845703040a0853508e254147b6833b022a06240e88061021e000c022896b12da22dc45892891d360b54152822b06523aac655411588e200ec03080990006090429a931d13aa22d445c88b712ae22c44b595732c923a6c03f9747051a0efc08482b511f626b419a85af0f5617cc08a86e883a303040e8833b054611c20e8c4710182043c0a085352a0a3db40e88753089108ae0ba8141021e11c400182eb212d074629a84712a0a3db498e88b712d613520a0c713021f043c825405f88e2000c120805f2ad9043e0608471027a0cec0878717025f11c429a86fb00060904923842b0132187431386712b52252c4aa8957022a22ccab9964922865d8c084828d2a59043e23880c1027a043c0c48141025e1d34853414188e20624044874d1ab904be23885350182043c32d82d5011205fc6b981752f1e2704097974708e2026400182410a6a12cc4b58969129a56a468b87cb0c4215fc492870508e206243a683e4825f11c40c4874d2149043e23892471eda04f419d80892ada22dc4b59747021e0744c5f8dce821f11c404c84b30a6a55b445a9765116e25acb3a8619124a1bfc337974717da1e047f286b90afe1f2c9238f6d0112000c1789519025e043c6b38d6127a649c42dc936e821f5e3c087412f80060904382410fb17e3742060c0c108e2050422480c1218a11c40978535263a22dc4b5854f0cde22d44ab95730b52275406080992a0a5d1c7b6810f0a6a255cab985a90f0e045475390630bde49ba087cec12196043c869412f8e2603060a084710a6a010c060812f0c9e330c82e81891d5104be11580c1028211c42a4844f025e0624853444f88e2000c12084d308361e0422784d920ba3aa40c1817d1eda3c449dd951905aa017c94444d988e2000c1208635087d134e2388003048214d492381890cb610ac38b905d0696189c8a192f52b5108ae060814108e20224c5440c188e2) (ReplayFast.packedGroup 6 0xaa638586df0c060a8c154802b2da2363436786c90ade20bcc22413b8222074c29684d90dda181c302813b1b6e51dc253413b82221364b5081d301421b7c6e685371b4a0104296870b05b25eb445187810d7204ec22f41d39c4a11c408884d903a60bd4166843d0562140cbf042b18c0a181c38583f30c0a181c15884a685eb04440e984d9059a0bd41af8503942a0abc80a435f8a5a1c2c28e86df0c0e18141af42f5950a0bd21f9c2d505b240241f9906485631ae4a3b82b1055e419222fc52d0b4910f629b803d0e1610f416a90092d9e31bc471443d8a6e5f5492587810cde0f021f9d47711c50d7e865947718b10bd684282d927ce1ae425341d3ad42074c62a89f71bca4a2445a91371d4257dc78341d3ad42414400b89f703a50ac647b93c485531b7c015870b0a5a53043bc88610dde0b942b742a38dbe00b4015870b0a5a1d14420882f318a15ba0e9cde5251222d489b858d0a76017405e81b7020504467e5904b022213646ca4111822219c429b8e250b1611c426c81d305460b34154942d20ca0abc1af42a98082153c924896d05b24dec75642a3802e50b481741d3822219c429b8e250b1611c40e980412492541416c8f7c83a7010400b81d3285a3e4a0e9c53729b10446712858b08e2136408881d30cee0b3415482a30b1a017417a93c70562419217ad0cb06b613ac59042a3897a0a8c17a8eed087a402217ad08519e24fe2151c2a31daa0abc2db94f92bbe39d40db850285533df474182af05b201749e241d38b1613640888e2508e20bd4166875103a60aa4158835b06bf1a8c59141d3840212f41af853b166e074a1afc2a31daa0abc3458b2285eb162c26c81111c4a11c416682f505520d7c1588fb086bf38942c5811109b20b3417a82a9008254040c288b5226e1364712804108e2163429d805d228e5ea4186878129820ac4166835b210a2c8c43d8b1e8553432c154906485eb0bd47be8e8305b23bb217ac4bd2cce0a8c76a82a9855e1622088c58b1c4a11c4154866f0cee3db400b870b0f2201042c6853b022214a41af830d2452230c45b80a905ea37921afc70b29821de437986ef09d6217442a83f3251a4e2c2f341118f221c2c08890ca855311c42c58e2506be080419d8751002e16340e9c0410a760174b0e825112d625a44b688b7226e22c4c5980bd228e56ec083845f0552074a1afce250b163a847b6835f04a1163676082b11da9162e2388e250b165a8433885370082492416c90148b1713646ca84711c4a5a8482889ed036e01ccacf90151e0e0abc28143f38b6a16ec1f9450382fe17dc28145898d122c8a088c85b0c5616dc0888777106a4dbc37791508b0b377cba28e0485634a0427580190046310a122c05d04d9073e0e5867129dd0736258803d00ba026c338974729de25ac4b681cd039e25344589653098656ec2bf82b1055209144664579901a22422bacb392b0d15ae53880c48ab705ec0dd85450ce64bc429ac8ef11da237489b95a48a1713c427244dd82761e04bd6978705aa63ca26cc47109ab01b4c8e44d3a8ce13a225cc4851ed912de3c6870b2c2208cc3a28829040f081c30a85750dd5077e0ef9386892b3c54842849382fe1226b14956e890b4c0c23843f394d21e343518ce507e65ada238c1092071115633885f1261659c2229c5370a763b22227c055071a068c09a95b488930c9c24a837488870bc4bc744418d221c2c3c692dd10b6132c14f98fb065d10fe3858cdd0a3910f63c6883d17c10b2e39082ca88571d1ca8c94dc8837183ca608eef2e4d09362a0806504990fde0a1833487cb20a442a8890877f07144be42eb85d64d0219ac2fb0caa00c4c6542ed83ae0f0a175c68527150ae62868744851706e4145424fb1665404775424d837612da121c2fb071a38fa11fc2d91f8908cebcf81d0840f185411f8579006d07463db86150f661b720c3c0d901ae18520c0ca1514820d3c51341558146035c01b4141b2021de2097c0a328f21472096c69f24b1045611d805501423364b2182810dfa038c073824a821f015407e9283049504260019042808b01146e140c18a62013c0594045b25e41da003c03f2956130a001c003008a11c41218535000e043c98e803b0182153c1038f6d03020452003c04508e2090c097803b000614d408a81811eda001c0a0940924923b7433a94312225001e001804508e2090c0978007022a06047b6803b00c2090429a875102824a249e282b9249222d445c828d0cea255c458957300fe0efc084812c8283000c0228115259a1b342d0814108e204bc16a82e920420e3455a81b10ee205540a481390576186a0a0c471048604bc0039014822b0454825412f822a000c0228535048611c4097810f263a00ec060854f040e3db40c0893f209904be02284710006093c097852724da168c96686cd03023db40a081750306429c12698188283000c022812f03023db40a0824308e209040c3931c830306940e8412f849e04ba0a0c115049e01140018471048601840a084550a6a153c337910b1db650c45fd91112e523db20a0c24f08e2090c01d853513aa5eb40ba82dd05d6429a097d10b022b11c4121803b008a02640018535096654147b68141022a043c0979289018262cc2a8854f2e8e121430e82330e320602119c93f222a53e47aa41158a6a11c4121823308e2)))) (q (q (ReplayFast.packedGroup 6 0xc9e00f879105e201540c583272982218c601418b80aa106407b82a114d24a320b4c11303161e4400f82f127221d1c288919902d201549e983e508324d241e283ac87cb0c9c0f2847a878b4a340ef41698f22007c178811308920f1400f82f127a601549c885110226062cb50841928324d2433d83ad251a4dfc3c8928d28320bc4110821f2e0205a41bc837509d209743ba96170bb222621e2c3c50f220c9c42e94c0878b007c17882e527a601540c587910e8e4e4428896a1083250641db80372692578c12e824b0b1e20a41e242e580aa610417241138316007cb5082eb07de06d46f4879105e20f9420c841b07f6007c17882eb0832015491a8b9b28320eac2df81132f7205a435a826514de0fca20dc1f707f5106602a8025006203547d6827b07160eb4191930c87f7283c1db827107160de41e795b687cb007c02a96a105d6062c3c882f127224f4ca8c851107ca4d241db83ad03ee05a4bce81130d6a0fce2ea936e87cb03549e543b780aa4d241b842eb803e0bc41754371875a50642dd942302450b9602a95b72ac203fc160c5c9054213920c5c01f0f22028c0c582e501ae01549a482c104e20bc41b843018602334c5408d0f080634521b8c0d706f20dcc307885b230219b40f4938686bf028c06b805526920a14190d42301ed0b0606b82f127a60b02172c791064e07bc20d42c1a4ae10aa0c5c2e5031509c6160941904e10b963c8801f05e2642c06b818d05ca0c8419381d90da210eca6043218bb61d1a119c791064e08ca180c47d1a1a334a0c5c01f0146015406b934903161e44178990b05d60b94180838b01d603d4a0c83ad02aa09e412e874708560de408f8881110e17a2180d4230602007c02a80fd036617542ec858f07ca1ee2180cb3516a210642018b7d25a62d72172c0d700aa0bc414280ff01ee0a842e484e5004e01d47d6827a8317007c0c597671b5908cea60846d06e1062e00f82f12d420baca0290a5059e028c3c8990b01ae062c0ba82e5085608cc17ad6c304f10bae3c88327298211b41ba42338146015406b9349059e14dc21586b90a9e08cc4b58125116e4c7471b80ef1bb50b960ba8537036e153c4b58969116e44dc98e97211bb50b3e33a86711f0505a63c882b1064e05a2158d79d283213920c5c0d700aa42940a9828501fe03dc2eb85dd05422bc45ba8b5116f619d433887c3076e062a142c0d701460e441c593bf2902523ca0c82790e8d0956221801e846714dc2a7924500aa035c07b810f02ea15f44b7931d1c71007e821810920723f2c26c801f1b29081e8bc80238b8a13a200fc023003e5fa4011801f205e62e416a84a70d72081c04f86df30fe0b92103c2f73171074640983f0803f3f2c011965f003d073602e9934803f007c23841419dde5bb41f8412f80e604ba00fc4d9003e3652097d8990b9613a2090c1e510ca19aa00fc1d1025e007c2db86eb0c02486caef401fa85a1e34097801f03a2008c26c804f013e14c4a0f870b059a08cc3998685040e01dc0a084e1164264bcca8812106b6073c756412fa85a1e34011804f003e0734097423db25e40520e6c023013e14c4385885b09961bbc14588350e661f4ccbf412f80e6027c29884b6803f1e3400f4111809e0654b8d401f8046007c180823d0046027c298941f003e1ae40e88111025e05d426c93bf0d5a073439f80b4839b14c404f941f0c1e1c2c16681530e960b540e68141059e1bac53485cb0b8a0c84815423d8046007c180802300e6027c298941f277e59947ee85c50ba2341a00fc111025e1c2c011873302ea027c298801f283d04be3858023013e14c4a0f860f02a607442f784d9047a1d24bef86b90fb2205c9df86ad0ef20c3412a812f0562073453e8eb305ae3aa212ac0732cca3f742e28284847b008c04f8531283e183c0e884d905aa0bac11e86b902a640bc0e6c255325e0734ca8423d85d6008c385809f0a62507c0e88733047a0d7c9df41cd9d5a0734842423d8dde1adc11e814085d7008c04f8531283e1c2c17a82eb0e7e007e00f835f8fb60a1200fd3bf0dde1adc00f80b085d7008c04f8531283e0bd429982d50e16183c0e884d90e661ae46f682e5218a183c29986b905ca0bac9df83018fc21f7c99042f582c627b2175c0732cca3f742e285cb059e0c82172c03d04aa64bc1ad97cb1ef9074601193fb013e1c2c3c8853105ee507cbef86850e9210fc0ca81d1013e14c4a0f879105ee5f7c342843f0c2a15cc275962c825f1c2c09793bf0d5a1de41868ec10a7601748a388c32546432c25790c48563205c25f857d05090aa69df941e85472cbc59883fb1665074e29482eb0e8904ee0d19768822313ac294870b014604bc9ec8745099a132400c87db22f21bbc9df4023a0863f2c26c810903a636f426c81d31aae04440e984d902760aa401182b11b9a1b7c5158db705ea0a8c3c08d6305ca628a151c8470dbe00ac301852d0e160a8cb6784c70d9e1b24320856f0862611217ad00906022862158c0410a6e0ac43c097ad05cb0b646c442b18b0636da011cc550a5a1c2c1588dcd0dbe180c015802305ca1a042db86651fba21842b742b1808214b429b84dd0082402405482f511690aa609d80410222074c26c879113ee005c15495791b9a27dc62a80a9116a50b415842f59ac635ccb0f8dac8563357c6b6961f1b55) (q (ReplayFast.packedGroup 6 0x22a151c0a305510a6e5af8b6d08022e4214ac7f124361dea076c0ed05450a1e53482b082e7225c44d885d07ad05069a481731dde05043bd83ed065d0a161428c2717c60d0c6054285850a0d1c1a28bda850b2f5c1a78c0484fb3bbcb7683ee84cf102420a8d1284cb010c911426180aa00c411c977083a7167c07d41b380aa028c06b9349311d058e0f5832c805f1e3426a802e81db03b420195fa81db2d342068b5a805f00bc385801f3216058c1d483a702da03b41c880e301d605a4c4081b482d305b4c4b83ed028103b608981630e1605b48fd801f005e0154a138281006205a424c8c9b01da0a6c11a4169803e0154089816323f60a040189427005e642c0d980fd02d21794ab341b3836a1c2c0b6885d0ef611bcc4b97e70fb60ae20b4c11302c61c2c0b691fb005e06d400f990b00aa0a04018885d0ef611bcc4b88350fc9058e00f8113005e1c2cc85816302d20e2c07180eb283206cc0da81d30447088c12ec7f1046f021c3bd422390de21b411a41d38e8a1d1c288802083670e440519897004246820b4c01f02261c2c02a8169028609740e9925d036657fa0e9c70b003e044c02a825d005e05a40c681d30286058c11180e513da0cbca60844107de08dc12d92c484bb0e8c11c80e70501096e03a937e846f15f40ba822910da055c116c0f72135008e03980233131088e00f805502d2044c385814302c6642c07e95ff004a036407383a322ea021ca60886d0fca21543dc4163803e044c017870b04460e441c580f501d6058c0da8221045a08dc37585e9065e530442a88692b8a2d9211bd79d2e02198c3f8422d818e4e5a0b1c01f0716506407a80e3072201540518163269200848558747065e2d9440294c0844705a40a18113003e088c11685c70dd606ca116c169022608b40f1844084671fc4197877a845b00bc11180e5003e044c0b4821f04420634385990b045a076c07381ff2aae4944039825b0e8e22643ba82330ae213a2116c01f00aa642c14083d9047249ac197858f298208cc44d4223803e044c0178169031a015438580fd2bfe035406c80e707460f54111832f03fe574ca604223843e0884b1c822309be17a2111c70b003e642c111877682af2d3c0ab840108222d32111c89b10aa4e9a0b4c01f00aa00bc08981b50146035c9a4816913da088ca1180fc844706d406b805501464d24c85832f29823bbc21d97e70fb657120b4c01f005e06d406b805501464d24a11802f036a028c00f811301ae01549a4810f02d206ce92e94272b3105a600f802f036a044c06b805501464d240b4832f2982043c0d981db10b607f20d9c01f036a044c19780a302c6507c13e8743036618046eb41b387b2102c1584169803e00bc0da80d700aa028c9a48163283e0584c858073003e043c0da80d7014606cc2c787b902d2096c414874682d31c2c13e874318a500be26a802e826f478c091cc171e4205fc84f40f781ee5d94865896f218903de72e896f1cad038683f8e3320ca1254756402f805e1c2c0b6801f01ee0e44c8581370246036407087b9045a05a4c4e8744824703dc385802f02da04dc1118123028608b2091c3a9052a048a111c70b003e08dc010851104461d1211bc7470447050c0b4c22f110e08b209bc113005e47ec385816d23fa007c07b8391321604dc06b80d901c237a43dc8ad515c6218c3bd846915de273c1048f7c826f27b40b48de9141e2b9457181370042138457841379bd22bf42b0834b1eda3c540dd8eac805f007c07b870b0226074c017959b0716506402a825d058a099c09b87490a220354397937e83a71c2cc858529273a074c3a28593046647c43bd402f803e03dc1c583910e16642c01780d501b20eb43dc88550fe100be08980f7003e0e2c017870b0286039ca0c805501f215f4111803704ca283a111c01f0716088c0a1823904c20cbc3a394c110da21bc11b426580aa09fc0aa82d5239e56fc8f142238e16007c11180d5075a516437987788447028402a934924d60eda017c70b022603dc00f838b005e039e0ed822305a100be00f80f70716044cc8582410e2a1d4401780d501ae039c1d68de915e60a1c3798af9307a2bea017c38b095a506402a8265005a09841db8747050a15846fa8de915da2bbc4e7802e84cb055401b8de9141d048e23694c081ef048c1d083a7003e044c26a80f6811b2bac5768b0115de30543fe808c82db11e423a877a81ef01541689427050200c4c4f82c101ed048e00f805502460a0c018823902d9048e091801f0e1601540a195b701f6009401880d50502099411b829b8b861754272426589523394111d12b044508ce3ed91b88247007c1198c0f04ca01b416280d50b7604dcbdc812284cb007c02a811304821c541328de92e2a035c07b9349231509965758af915de1f341d88383123a47044d289e122362bec379925d32ad08ce00f8055050200c411c832082db015419041138226410a0b4d3bf02d9044e3c8801f05e205a4368832700aa044c07180f504ca09bc1c5823328321bd453796dd10522d92089c01f02261e441788449003e0c9c02a811305e210641fd84a5043e0894a0c937f06460a6a1fdc01f05e21e4420c805502d2044c1bc82bb04e24a34b6e80fd10520fce2c79672864f044c2558791003e05a4089832705e209bc1bc43e5a88213921e2c6a32d6d) (ReplayFast.packedGroup 6 0x642c38595e9105e236c7ff9673240a00ac9ea4027803e00a40138246810f021c75f8f9103763caa043c3bf1cfa06fc737402f85f61c2cb6b4027803e00a417d98d1003e009c014808700da1cf4286870b09e229a401784e50b6a59cc4318642810f009c00f83a1074614442788086804f007c01482fb31a249fc00f802905f6009cc68402fa8320f92013c78d0052007c28682fb3216009c42188310e7a632c01887b90b6a163c2bd40278e1600a4017801f071a0154286851105f61d1c0708027085232c4046810f2d024d24a11961718a60fca013c029005e068c070801f05f61d1c36881750a221434045838d0e16111c01381db23f6039c0fc83a302920364385838d00aa03f45b28025101e08da013c029003e0e3417d8447005e015401387470da21434288810f2d024d24205838d2c2e2d941f4942281c3007c01482fb0e8e00bc0ba8511071a01541758419269209c4a1196812c2e03662be86b90a5214c471280f71fca42f2013c01f00520bec3a3870b071a29a407680d919620234b40802709ca0384b0b83cf022e0eb2070c01f00520bec38585110a1a022c01781a30e8e03b406c808d2d02009c8bc84e508520e341fc82410b8e0fcc40a85bb0eea15ac0708b2d16ae0d2c1a08b1c81c314c429480e081b300a401781a3003e1444286808b05f61d1c0768a690da20e34c858447022649748c5813501b246d44494135803e1b4402a853132161ad4449858f2369044e014801f071a0bec223802f03461444286808b0e8e29a40879681004e139408985d30b9a226a089c38d00aa14c435a85c707e60f641f4944081db29a400f851105f60bac20c82712d02009c272837909360a1c1d6811726fd00be00f8029071a0bec076844b089a119c01787910e721184c6581db079a5122017c01f00520bec1c680ed08961444286808b00aa642c3858747005e1b443f8934901b246d2076c029003e0e3417d873d05c900be3858029003e0e3417d844d01da023401740ed8052007c17d838d089a112c233818b0832126c12a81f706e1022e1c680552ffe035c0cb97c12f6252049a482a12f72172414392fd2c162f22014c01f22fa00a2043d45f00da012c04984e504be046c162402989aa1e34014402f8116015407f82a12b6e29a48c5827b004e4d7a014c113005203b43858cb1183204dc017801f00aa023404397c5044609ec0168224810f007c01481370e16044c076808d021e32c401795450a220bd400f8029026e1c2c08980ed00aa023408795450a224d24bef8cb1183200bc13d80fd004e0fcc04381b5043e4dfcc404087996221543bd881502c2021a087c0e3011503b609b80290e16007c01786d10226642c02a80ed071603ac071810f026a1cf4151827d0282288c51383fd1431050600f870b0052642c01786d10e7a0a8c0da8279269201d4a0c816d310104d607180eb003e0e2c385802f0da2642caa2851104f250640b68169036a1a8c11a410f803e09bc385905d030209e4a0c91fd09c22cd4590834b16f103b609b801f0e1600bc368990b021e1cf4151827d01da00bc087873d026e044c00f80290da2642c385905d02821cd41568685030e04d20a0ca2714320d345204135803e642c01786d10e161cf415181b500aa05d436982ad193a08b2087c13700521c2c0878301026a063413e4135826e043c18095450a225f7c089801f00aa00a438581350369043e09b95450a225f7c08980290e16043c13e95450a225f7c00f80550e1604d606b816113da0502087c1750e16007c01786d3021e4cc4116857d056201549a480fd044e04d40b9410f803e01540ba870b005e1b4c08997e7036a05b40af9349021e57d490d8600821f08b42be9423021d089600f80550e161b44c85873d0e6a0ab4342818707e603f209bc02902ea1c2c00f802f0da21b4c089990b04c609d413b87410e7e0a8c0da827d026e089410f822919620a54154941f0516097401b934900ea3392154ca23143e10145244295852a1464145822d0afa03f412ec025030e203412e4295ac2200ac07e857d241608b209bc70b003e642c01786d10e820a8c13e873f04ea055c385801f321600bc36886d30e820a8c01481b50e7e09dc13a826b02ea044c82e8181283e0a2c116857d1936061c406982c81170074c0d402981161c2c0178113003e0aa4014813704fa088e1c5870b196212b4535991928320ae4437829504450ae63858cb12a8a5f7c288838b0e16506413c82b181b2314cb394137803e00bc014826f0116044c15482b1243204dc15c82c10826101c5ad42c196620ffc59942b995da2b9c1fe8aee856300bc00f802904de022c08982a90e1609f409b8bef15da2bbc2008b00826f417409b89ce8053022c089801f00aa1c2c014808d04f600c4013989f05424d7cadb408da3f60f340734029803e00bc045811300aa0aa4014808d0e7a0ac4b3992030d090ac606c80ff054215cc5158734811b022c00f802f05521c2c1208715011900a66f4856115fa2bbc575834d00510aa6368990b277e52041af408b8e16007cc85802f0da21d0438a82a304fa1cfc13a826b0482022c15484990952050c07d91e90d46507ca0c83f32b3215e2154c715003e090401782750e7e642c368870b0e820a8c046c27d026e0232045cde915d62c045728aed07661f241c184050ffa))) (q (ReplayFast.packedGroup 6 0x18dc8cb84d0878b4c5403794d12abe5a841e28fad26890f16001854900364fac94488b712d60be6001974721cd09f6817841720b209f42a482b58036415a13ec2b5080e103c14385491f960b9c20a801b0d46414413e82f920410ad6203840f0076152400d8003083243b400185490036106c27591110ce20ad485395e503122fc41e2845c8837105487644198832414433885f104f20ad481044198006105481c4407880e389220bd02f081e101c20b8edc84f30ba413c422b845639d220bc0031bbe3b2c01d84eb082a3b5429b867100ae050c2ce933d1cea05fc22e97a9078b1e0440b84ab078910562758a690d1616dc9ae81210dde4a3426292be88270a94c3644119e6e63a4873440f880e3a847128f6d0a765412206c5b72bbd102e00d8f508813152400d8fb6880f649414344058c1e159a201c0730b7616dc2b543ff8be2646a1fec01b21a109feb5095552e7e6134370916f04fd0fee3c1966c854716dc0de416382c60a8a1f9d465247e5242158c2b12f810fbec5386db16250fb63c298dd062a271448a933482df183c0b743e981ca00da1f2c8cb2f310cbe29b832e87af0b742ac43d1803643ba1e7c2e100c602a21e6d13929210ede44196a687670b746f080aa87630c5481e43a9800643ba1c1d48d20e10dc624e84910759018e45e806311690d7e28b819325ed074e1c781d286bb17dc2f88f34865f14ec76c432d865a424c0be8f28865b062464b43278d460f02190d82f01550c6e036850a8603007480a403d807a579a17cc4eb0346015c0a182b50b3a3b3426785ed004a4ccc8bc42f58286307213ec5f10ce209e200ec27d003a40ba175d74d2541018e93b89cb226e018a164c19f0c120b22172c0ab04ea05dc7728f1a85733aec848825d1e4909d66ff8ee51f0108de2fe81cb046d0976b0f88b52b7106a601f9692803b415c00e83128073552c746401da0a200e4821878905ca0bac00e825d050e06a46ca987320b106a634e81a900a22e2c297851304761c4437786b704ea621a00ec0c9003a0ae2175c2eb20860b9401c905101920bd433a86950f122e3217ad2931d050bae82880390192410c3c482e525265a1c15c42e5a08641441728e24803b032400e42c985624a6200ed48b00a20072158d4812efe5ffa00ec52f2916067400e80b529fa46745e482b107560b2418184272dfa039a158c1fd1702651423a80e6855352045594261a6465204c1881fc807300e482b41a7a76a04ae1a28034807300e413e902e8073412c82190510f1209742588537007204ac51f84a1034e0be41309020834f2cfc0d384e284c31e2416f87371ed9069e0ba871f0d7904ae82182a90072097482887892ce225a44b082b105f2069c1fc85f10ce2014429b8143300e0e348fd826105061ae4627812a85631e24b38896b247a4a8c338902108e6050c3c4854d0afa341c78342a9a086414406482a9050e1e24b38896909e23db4b958ea085531e24175425da08609f412e42a3a8465ffa119c4b104664d5a09fc4b104665b1a01cc27d20a20ac48218039055204fc29b8003215e36c433882a28073410c158827d20a20aa401c813f8006390201cc7890a6e0b8400190af0ce217c4b38975517ce2f9413c896b1eda3f9c01c9091116e04fc1c68f5d015605fc79242a9a086414415882ad0a6e010c00182a917c90ac626a90430f12414415880c905ca3884b388969226e0bac2c28d5685d719c43518b8c85cb1e2429b82e12fa90ac613e8e1d20a2410c13e90c50a6e19c45f2803b1b1904de1588136859f629c59242c58a8a0912160c18d045d04ae10086a3094634ac5dd91bb02560eec32c91b7128a121a122c03b048909f613e905685730efc0fb8b14856327cc3299490855b000c70f42a98ce240d2151c03b17c90a56a4085868517068c766427da08609f4143c003207109f6275878916f109ee1668b1a84f30624b3b840e84ef333c1a18ce0802705e40094271838a263a137c7012e49098e2f8831a803f00c400f425fa5ee2f2a12ec789314e2e5212ad8391f6109360ca80d72a49091e34a95d680c70b843c28701062a151c59d8331229e27cc73294912d821d9c146966900c6118c4674237a92208ce4658112845b151ca364229807e5e1a113c01b1c51089636b8f228447006c82a41ff803641620fdc2dd1bc257720fcc45b2511039e58f81f9186e039a0fccb6f06862d2a0edc1d107de028c28e41938d1261420c5c17b0499061e2fb855a830302941ae41738a72321a0b4c6f11f11007e00e801e82c31a7c68c415f8d96105a0a0c599310504de04d8bde826b015435a411b8d121aca08bc2dd032501ae03587288227026c2f1410f81461c8a07bd3ef1f2503b622990d90a8a3b1a073c345168d038639781fe81174294167909a805f163c9e7402988ca56da013d01d201a0b7470f401f8aee007a00dc01b08e1007e08d85c08037007c013801b0052022c62a852d32160904385878d094e62e441d8cb1005e1b4413a8fff07de12b4bf083d1148a0aa40fd8a1e81170bc4c5c40298052009c62a801f32161c2c3c684a7317220ec36882fb04d609d404540d99dd6072c7b54029804e14b400f80292721023665882328037009c00d8841304d006e00f990b0035022e13e8fff2fc20aa40c0905c80373ffcbf0801b178900a600f86d10a5a) (q (ReplayFast.packedGroup 6 0x4dc4177814b032a000c81e807313da100c2b584e90dc21cba0a5c03f096214e428a87832e6208a44b5896d0d724a8c4588ee3032a03140018eeb0ad619dc08f814b06ba18c478e4133809a03dc00480bd02362414099816300e64ab4039804f032a035cbdb815528ce008a0b1c0031eda43ac7f886c10fcd04ce001809f009e40f403989ed0ad6047c269872e823702f407b8009009a046c7a3973702c601441778133000609fc877416382c63c2c0b18fcb215245744a8916108e619dc7b84163896214548e68ef08237002407b804d02360bbc8278133807e14e43c19731045225b435c88b127a63b8ca54411b920a413a05ec0f7320a013407b8009317e02f401f83a905aa629cbca924d222502f629984b120923d1404e85fd3012413a004cea12096002407b804d017a01742a4801b009e04cc08d81cf13fe5c8cc9a81631e99073e027805d1f66073cba38eeb02c725ac126896c8237152408d840913fe102a099c1a102860eba05ec04d209603dc09980bd05b6065408d95370a1a4c8c0db81db29dd02f67e580bd1ed9046e29d803f2a1206dcb079313024a230ca618d0681df3f2c05ec53b0d824574077894b129e44dc4b683868013412c07b804d017a046c76e832f00120bdc01f987f173209cc3cd816284e75d1ca728e8082c714c4258896b129a130c35c874906de39a2004c32f02c609cc751803f096214543c197312ae225ac4b6857d254622c4c3280091ce63bacb2b8e6c80135cc44b988f312da22c44b5894d0afa25a438084b1032a09f46839537001256bc092850d28b61864310932328f63a02139c27329ca25ac4b4896d129a22c475181ef896214548e687011d1e399ca2d800904f9058ec8289051d45046e76e816305ee14c408d804f17322d640ba8539007e12c4741867729ca25ac4a684c30d7239d40f4d2a30bee52d43ae4163897a058c35c95f105de4f4c76d804f0006027c25885151d9639d4a8480d703d207bcaec41638a7200fc0b1978684e73a148e68e7882c71e0c76d411b896261fc1d4990529f20b5475185ad0a2a399a05ed04b01ee013402e8163017a046c1398fb5039e5d1c17c8eea84e701744ff9723326a0be47a7411b80ba013408d8f6d326a27fc5cc8f048237046c02e827313fe5c8cc9a8f4d05f325ac57a896c84fb013cb9e427382363eccba383e912d107d67dd89ff29d2647c7aa40bd809a03dc825816303ea02f45cc82da817b02f47db9509036e53a20fac11b1f7260d4a74991f1ea5058e099987f20ad04ce09999051f9504ce29d86c122ba03bc4a5894f024a44dc4b693130a9e06dc3379352823714ec04d803f09621e0c099973081ef01342a4827d0036389409e801703ea0f1408d80f72a0617fc88840f78a92006c00b813d04e601cc01f84bd1f665e542ff80f72ada093c96d81631f0d09ce0018f6d21d214dca82411b8a9209f4026801b1c4a000c09e90ed0a92013413e8e2503ea006c00b83c5065204f401f91c9309a06dc0f686f301a6093ca2988bb11e23dbc33b857504361e0423e963504e6046a0fac13d03e909ce3f9827284fb105c207804d1c4a412c82b90590a7254147b68003083262fc17c896b116e55b4c6681891dfe09f480e441980e658e418cd09d2fb20e8c1d286a30fe60c6220bd3e3009904cebc3957112d66024099923d0c3d103e02683fb827a3892081c05502a9037606e810283eb152400d910a81bb067406e852f0b6e1a04c73956b290e332a081c52f013e16dc30181030672147491a84790b6207d41d586f687e314bc8c343a9809e4aaa026c04d205d0ae615c90b0809b01341d443e9a26e3dbcba290528753412c9718286839b377c72e81cd1c090ce63409624829762f40a543198f3652ea18bc3bf2e4102c623780b0857f0634145c1430d4608ba12fd5ed0daa169c12f938a84af13ac945425589d61332110c7a1060101360269014843f05b40704119916e237408c9500809b01346ca405386721c9a026d02f043e0134029828683b719c412a40b187e220440ed40538ea25554275989909d6015c2ce916f099d013602697c3050e013411087830a72014c27591270d723db433b855312d64a8c91e85072041014e3c180530a561d44058817509d60c5cb16857d08aa414205ecfb713fe3d42026c0bd04ae389401d8539057e1e0c1fd804d1ec1095e05e8287057e389412b803b07f63a5a12bc03b07f61e0c29c875100ba0c5c8528671077a5ea40ba8ddd1df508ae2c98256817b02f415f8e250a721e0c01d804d1ed902f615f8e250ea20a1c18b80bd1daa00ec3c185390ce259c4bd4896b02fe22dcaa0822b05150c5e27592810b6e1a2c9ae801900ee45b4266850d2416079449e928d24f102f6828805d007602643c18701093e080429c8671094259c45f897a912d225b41738175226e22c491480bd062e0c640db86a326aa2aa4092880900f90a2e74786712f5205fc1458e66857f0a1ca1690568517035c145427d893e075c4ae997b251a5f64012975a84434e7c82b421fa05e09f411082bf0752087c7dc95032e6617fc88943a989d6398cc4c8073014214ac029954f2c5a02c4a3383e8857f0ea4110c27d2d420a1a10fd059078a087caa78e24843f15241e292310036028430b8e25057e4d64110821f080e031c3ca93452cf6226a203c52b0d0a) (ReplayFast.packedGroup 6 0xcec2a48781003900866ca80230a7200342a4803f0012580c19d878712d60324ab8923d0afa02f408680210a5e00e40ce9805016a205c16a98488073008c2a480090676003405e80c9021a00842978701007e14e43c395710afa580c4b5923d12d261cc258803900a202cc16a872d102e39a48d494631d3d00e6011854900120cec00680bd01920434010954b0e02580c4b4800330e61d4425880391cce03748d48e8e8043552c01f85390f0e55c4b01896d116225ac4a6923d30e6030474e857d31ba027c0278195026609f406b9321015e183c02d8171004210b4744410d8a920cec06498731db503be3d08b88817b00fc29c87872ae215f42a4833b019261cc05e80ef2ab617bc30484b10f5e6022077c0c130e63b3c01f85390f0e55c42be960312da22c44b5894d12d261cc0c7809f009e09f406b94f900b656bc01b97b703de17bc11c919a8183552c01f85390f0e55c42be960312da22c44b5923d30e612c474e851531ba399cc328e6c817b0cec3d840238046352c0ed85390086193c00680231b2d022e24081fa804f58340dd83cc804714e40068549001261ccb01833b0f0e25ac06488b7129a377c2a4833b019200fcbea931d0046193c9fc82d502ea5d7c749402387ae5f52006cd9501de4cdc006800901de008cb2f80270a62000c29c87872c0608a44b586b901164ff417e8175206a02f40888efe817b12c424581e881173db4b01897124ee000c80e876f1f85009e001854907a1008ec3f80ee801b046c006800930e63a82006c009001a03bc01182d52a1d00360458027017a0b5400680c1021902f6006800930e60b540608dd88117022cb2f80ee8117046c09780090f0e14e411486b902964ff4013808b30fe01cc05082d5022219ec11d82390f0e00fc29c95710452580c4b480730a92006ca4280bc82970024013808b203e0b5c7e3412f81160034710408b81de052c9fe817500121e1c29c82290d720144013960330fe14c401f95710afa25ac03980a105aa152400d84b1022219ec11d8239290a04bc0458172825f08ec03982390a92006ca428031258e580c4b988f312d61e1c29c80a105aa0cec25881cf0cee1204b4181e9043a06dc782812523921af412d981f0e4a099c370812e839f12c47758f6b0ce207a20a5c009004e580c077987f0a6214e43c382290d7225ac16a804f02225c6c0ba814b204105ce0f48efa82970b5425882d71eae3bc433b81e8804f046c00498731d42009c08dc54903fd04362a4822681df003471240bd89623da478190492f76046a013c009001a3894011c7870a7245f4aaa992f061a4a1a006c009001a000c2a4801b207a000c19d803f0a721e1cb018173045255c44b582d90d7215f445b931d02ea008c5f98fc280470294013400d8012152400d800d0046043410b803f251222d489b88b9116203bc05e810d807e580cc39817312d60b5416e94df108e3a5a011c00d0a92006c01192d120aa14dc0a58f6d0cea073a011c00d001200fcb01817312d60b5441d94de801b00242a4801b001a008c08682179d4a042e01f853b024657240d48969067a042a091c3410696085c914410da51200fc45a9137117222c405e80efa6b60a3cc4640bd8a92006c76e4023b0e6043474e400d8012152438a812304fe00344f681b700463db405e95030cee15d40c288bb069a4a9a011c03f0a92006c111400d84fe1c542a480bd04fe048c07780090a92003416a82d905b6006c0d18143071a61b41fb80fb2ed6008a16dc54900363f3a006c03f0a92006c9f392892b7e1ae445e88b70afa23e44b597470346050c5f980fb20060dec157800d278d09fe8258009021b580c4b588b7263a1e1c29c8229007e55c40b982d9013214e408641698e0a14243b487670ffe1a9c4d9410d8f9612c4310810c81df002401f8549003603bc4f681b7024609fc0b4931d117622dc478896b05b6022c16e82238446444a16dc54f0a6e442485296831f6909fe01f853902e60b747b69505203d048e2a48009067601cc00d959081df002401f8549003609fc07781230c9a088e29b92490ce24432091c549044503be077960312d622dc091931c84ff01cc004833b0a92006caaa81e30b6e1a2c33584e92f163e62139c85b06710936304819909fd08960c6925283b700246ca4163834a050c1db414b829605d40b1414b807e1a7441d814b0c7a1e04c4a41638296589cab64133809e027c0ca96b5015e14341cb411b8f96258429c809d235232fc35481328013002480a40f7830255b2077c6a302864eec176977303a10026004933701dd02263cd883b2dc61a543a597df0c721abc04440ef81de0024026811b25a2058c07b41cf8a5a152400d924b0a9e0b544b594df116e211cab6960d030608920b1c54900361e6c0a585390a6e444a099d84b0cad03de96880f72f121ae43f38e5c81ef4b442a4801b02663db44d080f71c490556192955c82674b44712854900361e6c099814b0a7214dc7da414b90760f04337854f17a2492a099c07300360c6208dc04d07f6415a077cea1082e00243af805d0236105c004804d026664d4888950f05de03ba099c41700120fc47b6411b8012489c20b40f78f360c9a05ed04d0036413a004c00901ee54ec82b40098006002405e96a1207102f607b8f47009a03dc00480bd0236412c04f813300a2))))) (q (q (q (ReplayFast.packedGroup 6 0x4b7a231c1a32aed04063c9885b0d1a0402230c2fb30d9117e1a18b2288b31e4c346845888bb629c865424d8a42093222dcd9304e2362a212c4251ae5115671182711c35114e7a6838121d10aa60cb804931260aa4be0444d86c608a2225c37d1236214a224cb15160a0d3c58543eb82ee07fa049d2b50596024a1f2d49d03e9066629086090332035ca2794810cfa0fac34c844882030404cb4851712be0f9433444498c12028c27e98ee888f033409a44438076503a220c79310b61a3444b443fa3b602aa21ec4ef00da5db221dc1b7293a4032219d65f080910c64b1800888574cdc097417b82f6061418c420b8376082a214d0c731b6424a213c0a5030a199a20dc1c50641106611498f703990de689c954086e73924a80405386e60de42348052882f184430996732a31105630791192ff5104e3ae88c329cd104618a9012879f0f3c831401d8f0200721dbc3b7065d103e380977a881b04942094407813e101a004c54700110ac60cb82b0872f06541cb401d86760072205c3a32fb9007e015801e8813545c00d43fba00a006a1fbc78f00350e5e0518396852b063414a43f1a35e4a221f4c2e105f10f46286855c879b0ccc5a443cb9f2a0f3c7b943c5836e4a641df43c180064f32143c3bf050d0ede18880bb04f90ec60e780bb05f10ea617480ac84170714105439f890206ec0bc933929210e1e3cc91d8808b07140dd8dee8007000c022423f800608fa1b7c00317250d7600196f28697000cbf543458006440a1a0c00321350cf60018e528673000c7d3432f8006354a193c0031c010c660018dea8627000c33c431180063712182c0031ff10bf600190dc85f3000c82242f7800643ea176c00320f10b6e001907285af000c72742ad800643da147c00321e50a1e0018fa284ff000c6e0427d800636ca13dc003217d099e00190ac84bf000c85c425b800642ea12bc0031f19095600190c084a3000c87e4249800643e211dc00320e908be0018fa08457000c793422980063c02113c0031e7d088e0018f40842f000c77a420b80063cea0ffc0031e7107ee0018d6e83eb000c79941ef80063c3a0f4c0031b1d077e001900e83b7000c81f41cf800640a20e6c003208106a600190428343000c7b3419d8006411a0c9c00321bd063e00190d882e7000c6dd41698006436a0a5c0031c9504de00190d68263000c835412f800636fa08dc0031b3d04460018ff4821b000c7eb410b80063602083c0031f8903be0018ff281c3000c72140d580063942060c7cb02d102262968088817b4444024814731ee3d44a0a819701ae442cc9380f8816b13c40a3941a810b0514165405983be0eb2001c28709aa000a026c4450865008624d97bc801b632cbb59680801344dc09b40039b2a0024001800d2166002402680590042038401d82e1001a1e249ad8ec080b30084004804d01c200ec170800d0f12016486585372f59016602c80210012013407092a1116e25ac45e927700760b843c49555309a1db43b987752f5a1554942866f102e021202cc009001a434c070803b0012013401082e131090036143800d001201340108715017a412c02c80e10042002402692a1116e25ac06087892ce2035202cc5490012013401087150f1202d4004804d00421e2407082e100764a84bd688bd116e1404932896b0e56139c35c80ef00b20952077c021001201343c4992f1f96604c8b540e1801a3892060c0e100b251ac077800d001201340108f6d018225ac45b92a11c4903be7b680ef001a002402680210f12395c170803b2f5a14dcb99910481df0034004804d00421e24933896b116e540c71240b586761e8419980b481c30034004804d00421c5405740dd8c16064a06ac41520a10306004804d00421e242a892670a763b3a006c287324a0032010c287004250b406040218042374a060c0210012363205ed647015d00860109056816b02cc5a540218012013419d80210a92006c199800d09d6270cc9782cd163a02ce750831520b100860109056815f0cec5a28305325e09ea011c22b0a1a183412f40218012013419d800d0a92006c12b400da05e00266ca8021001a002405780bd00464cdc0598549067603240e680b30a7639843c4855112d244dc98981b7253a398a011c009001a02f40578021016a030402e802301aa64cc82840c180ba14ec2a4833b0006191407081a90492154415582b312d244dcaed9313062206dc083839f01ba03bc7b680c129ce1042077c5b7081a03ba06ec53b0aa225a489b9313036e000c06e840d2075038601f853b00061e2406e80e1068a56ecaf388b1036e25b4128840d0261038602e853b24aa451c89b896904a23edc885820b16c103760fa910e816b1524004833b001a02f405780b3019207340108009001a02bc0598e630a7602d43c4855112d244dc98981b7081a0ab205ec009015e003405e802304020356124853b0aa225a489b9313020e0174aed81a905660aac2b640bd84020024057805d0a76003401080bd0f12551c0d482490aa20c3c1598969226e252498940c18f120174aa38003076102f600190ed0d162bdcb29857d0b6e02d488b81210dd64a342f481a1009e03e407d80d507960eb205ace610167042c77640af801a1524004833b062500e634b81a5234616640a1945500aa485407c822f22ca00c423580e08047) (q (ReplayFast.packedGroup 6 0x50540344021802602e400b90b30042023405e86a10ac6143c0a1931f0172004c00b8acd1b6e146c94440bd8762004a046c013004205341d840218026008404680bd01da05b40cc88b5092242ca0ccd02b1ec6540c6c6416d8042023405e80ed2166004c05285990d0632ac0cc8491116a0b92076c01304ae099c13e8689063a00eccb4837304bd02f60468021091a073a046c29d002501a602181a1281e08a2010c0130416008414e801303c23e4c86580650026505c46188b71b1a540c81540218416004c0108069010f13e4bac406986820d2c14e825704f6099c12d82e9083500860a380490416004c05c80ed09f20a24046969f22ce4d9c1638069064600841ba82d5178215f405e816d047a02e40438320817b02947e58a611a1602f423a40ed81da095c133825b04be0e04c76822b0afa603a076c0ed02d2010c03281cd034209b40ed420b802602e4123820b0542005c126808705520ae485a42a9814a527446188b719560b92150c0b901da0d0400b825704b609f40c183c526d1082e0529569282a0d04105836f053a09ec13382e906410a7605c8016847b02943338427053908c617082e71fa9087e0218bf72a823bcc7ec83bd1fb503de021964501ed07f67d98453220d07867c590b1215e0b146d8416d9f1642c4c7690ae82d70f9c0b6816a83a7166430b8055048202e41fc838d059206c40fb820b01fe2c34584801f0f9e2c3c48f8384835b561c82640ed81721504076418f8bd6167c8e8813b127a0f549774187834a1664347417180aa1a840a181a50b320934c13968504a6155c018879308de087c118402982861954012844f071a5ffc0d181d30d420534276917914d247441b880290462493c1684013802630c40d44013802640ba080c52531bd023627c82a8808b035c02a8197071a5ffcbd882b10542175c1e840138026126c0098101008a013c099807b0352023436d82cd031e0784ca1992f013e14940dc8171007e013c0d681872b7622b489b8f511f6e51bc81d41e1b25e0b3a0c7d08b02e23df4c538f15037652f43c998af20dd023604f81a90a4a02e40b892272d5e1e4c42d8459137a4a7c28b808c826704cc0d44187a80e13b42db84e526ba009437787b90b3e0e3c07f41718a4a013ca03819501ae183c32f8405165605c497b842d0b3e4c82099d2b71b29047ec5383ee808b004c06a8045023b1a1c15d40078d720a9400341018202041ec1981a88203004c06a8797315e01160808e4c802703e47b68e25008a0474099905120ae02e40fb8013020e061cba2811f1185061e2cc81af0d26094c31e81c501724084783901502f212045e1879308dd04ce08e80451c4a004c05c83b520a20714ba288c3118e23c408f90a7221619ccb41908a823f0f84825411d9c4a011400981070a4a013c05c81ad2d5e2cac36d811f03ee0474888835b00f60b3422e994b18d504760e297451186237409981872216047406691cb1e11061e01f85990d2605041c9812503c104ce03d82cd314e08f4635411f9c4a013c02281ad01ae414408ec05d2e8a230ca9288c4820f01ec05c8133041607dc0838357039a0d0405c8133266e5d1446192a3023a089c17681870559047608f8340820f0b340018b0480271d44c198107068204740e6983305f25d1446192a33066004c08fd65703b50476c1980b9076a0734ba288c305f20f840ed4107b066013c1fc81ad092e0bcc05b850d020e0734ba288c7132e230c46e854503b608a4339968d2686615a083c1ad009e027c01f80b905625f04a4081b72efe07f4683811f023a1cbc2be946709d213044a591372e8a52740c74013ae8a230cc19804f007e16640d7950f05aa0bbc08386c1002608a21f0d2a32cae4082143c4b1269900be0cb85172f8252040fe977f023e074c01792f6808b011407cc01b0a4604b2022c4a70352011407c8d7901f260cc05c83e103ee0a1c6e48d751b9e369c0c38673214e06b4245428781720f840fb80f908aa0a1c22d8d90850f14940d696af1b220a1c3398d6909171a7c2474455b06636221f0c0b9026503e629284f9325501160d484a70952352c6fc8e5d01f2011427c8e210be219cc2a28de723de26e429a898d04361e4c34f974308fa122c40b80652d6e393207cce271cba03e472b8455038a151482e9657131a44dc4b083e10b520c6ca4e8e2c81f3035c0a380492ffe065ca8593f301f215f42c78e23038a382c3dc949f17d2252ca648e1e895306a46ab879732990b2e1e382ca894f29cc250d33701a9126e24d801a893f1c6cba1449b8d0e0fea248c4910a2e4f7215dc4ed0b6e0aea24cc7970ac912563c986a109da29a49468f3d09521fcc25d96b689231a1cac0448b933650749479474890f46bc9f2447b8f2658fa23ac14d1f6d11ce3f985ec88e306dc94f44179fb663dc77943ef8db6000c1668b24850f35c40dd83ee8417082c14342f1a10a3df4c7b8f1485774d74604876a852b149406dc6a12c95014e06b818d01461e741788055082e0a5406d82bb00a511be437808c87eb61641fa851c86031e04180413b8032009409d941888cf1504259809b124a1bfc9ee440d890a046a13fc48504fd02062068955007e017404085bd115e05d445b84672511103645f85970819119e16a975f07ad103601f88bf11664a24add940305aa10341eb4465aba2) (ReplayFast.packedGroup 6 0x36616281e880af006c0d8834105f2151412e936903f500ce2ce80570172035c01980d902ea0d2c0c280ff068204bc156838d2e8a0de407740d981ae07142a2859d00520b142f88673062209e41a081972f623ad4085812505ce10fa014d369025d008602c80a500264b2407b8029004205ec1f5402980264b2400d8227055a0e0406c82fc8043004c964807b038a12f4010867331da036407c88b511da2634127821904365d0c00083bb103600a207cd13728160f92010c1c503fe17f44dc8021116a04dcac595412b360b6c16180ee81ef004c9bb850d0b3a497c27b814700b2015c00d80b901ae011c13080fd068205d41bf91b300b6505c46188b701560ba417c40ed82ee4da206cc01309ee524c18d40bf80264b240ed4059802612842ce80d50a564d84a3481a100260d640ed81cd0682006c17c9657131a44dcba281c302e500a6412899a8043527446188dd281e05dcb6540138042004c08e8058802700a40768021002602e402c84ed0d42102424c80bf01ee017401d811101b24334863855d0a8a0ef42868f2f269e03e40db90a703124da2088c0292196044400980f70076017405c80ed00b21a8401084ed093202fc014811f077a3cb208fd06105d63ca2088c0f701da0164350802109da12640098029028603e4bb983f1116a44dc8659721036e0f0c0e8934e81ef03b402c8021294e00a46c64059839e00a60108029023a006c17c8013004203b4014801b01ee1a2c2db81210dd65234a7c81430176047c13981db03be2fdc11488b902fe253c68b97650b7a1ae42be82a52bfe092c071838b00b104362db868b0286634c9ae818f22fd03dea4681e88053004c0768021017203dc27686a10812126405f810d022200a4095805d00863d441de9110825702e427686a10812126405f910a80534144009810d0052008407680f7017213b43508499017e044402e8043077a3c1a014c013004203b407b80b909da1a8424c80bf021a04440148bf7116a44dc88295f71e0500a6009802101da03dc05c84ed0d42102424c80bf021a044402e8f1120fa57dc12e88c320ba22dc014821e822313b435084990812529c0a180a5031a5dcc07c8f3d074a06cc1858e3d284215f40e498a72216429c1668fcb211606241578bd4821b02e407680f7004213b43508409093202fca538013021a04446e78dc91aea071c24441118026008407680f70222529c6e64111821a529c27686a1093202e405f812b02222fdc45a940b1ad104aea538d908223368c6b584931b41043605c84ed0d42102424c80bf14d2050cbb98f3d074a03e43c98ce5092a1fcc61140f98d42050cbb984ed031a3cf41d281b3093229a4a53813b093a0e2407d82cd2b320f6207bc013008603b401080b9003603dc02e80f90072043417b82ed055a0ef411382bf036e07640ea81f903660b64182410d839a004c07b80f901da02e400d803900420434088805d00860ef41144111851e0b6c17581fe821b0afc0db81d903aa043494481f9117a22d411d9265226e06cc180931302221404bfc410d85c20b9c8d7873b021903e6009801b076203b207bc01b01da008400980a5017203dc206827f090a0c4401c8bf7025e22d4a0581fb057e07640ea81b3023d03de98183b681db008407b80ed023a073a076c01301ee0084076813901f204aa09cc0f904f904ae05c825704b60ff40e285452e8a4da412288c3030605dc12f88b7068208ac94482c906b90426ba183bb0f8e209207bc0f7004203e6276847a81ef0ad400980ed0172008407c80170842042413980f703b622d40ef913505c207a41148167024a068405281852eca15f422391ca821310640d040f9802603b405c8021002e077c5fb88b5034207a489b974505460732076c4d5004103661fb90d0810b035c05180490109008681c80210f26042205ecf171efe63dc84340698a82010c258809b05c25914adf88a3006a22d43e586bb061e255cafc95950ad2341467489af0a9624943fd89988067459409c8afe804303e4010402fab0e3db2010d02f0042004c017803300d202f482b40bf8d4216640c38521017e63bc12380f0817f050c0c3877102e102f681c80bd17ee22d489b89570922527423395f90ca2414205ec0bd20fe36944e38fcb017e22dcab783f10e763c5205ec6a1034a166412993dd116a577412391ae8067004c03491d9006643b40098043017a124445a894b2ada57740ba8f8705aa3edcbaf9587130102f60328541008602f2019c0331f3636f4837805d25420b8409688b527ca1434287913721ce119494f40338066124445a8bf7202902068428f7d048a3692034c01309f60f045bc816905f207a40ef808105c204aa017c02f008b0534242402f8026008403481a9008a43b4022848d017202340178f9b21ce438484c827120dd02367cd90e731ee3cda022c0430a820194022808d1f0e55b445a8491017b442c888826d1f6d0236022808d092222d4049c1ad1f6d023602280650a82010c05c802f03fa034c1df940c808b01148d780332bba124445a4033808600cc7b680650a8209b48284045828e011424888b501ee2fdcaa097ff1f79011603285410086029405c802f14c25034ca580d8805f13e40a380490146035c0228197005e05140b58092806741fc88280331f5502160cb97ff010901a68ec801302d2))) (q (ReplayFast.packedGroup 6 0x424c02982c51f01022601c81a91b2a001c9ab88c3116e022404980c131ea164494493f920560b147b6814300be035c32a8fc0818363d479640939b2a001c9ab88c3116e017401d8bd9067606a4052928905ba03742c880c1214e2d1439d80928183001c6ca81a9011203749ab88c3116e2314458894d00ba030407693f902c23f0a076c0d72ada05d402a92e681bb00e478340c1a6ae230c45b93f9251212c4462895b1192272c4a6805d00762f6418a8547013657e42d58d172b52048c06040899b2a001c9ab88c3116e00e40d48089214a028c782859127f241247e4873b005d028e0d498f52059022616e96ab2bba0624c7a8f2b0b22430a01ccd950076001c0828089214a00e49ab9139316100e60828089214a05f401c81a91b2a001c2a398f520c655b445a9137082248a2044c0071b2a06a40828039011257dc46188b700762a4407680dd01e2482402f80a281e33654afb88c3116e00ec0d481050072022454880ed02a6029405c98f519465aac078817704e9037682e80dd024263d47e94121a412402a076c03b01da62c480840edb1ea424a044d5f7118622dc1f8894d00ba12c4944956d297e05f437f90a705aa1e642918088807304140d48d9500ba001c09095f70bfa230c46588b7129a00e425892892ada044ca5f82d502fa1bfc85385230f3a02263a486b91a2d00e66ca81212bee230c45b803b1522072c0d498f5020a054c0038547017202240988039026e03b47c04137b1ea09748184131865a424c1d490c681133654090803b152206a4c7a80b9026240acc7a8f932bee230c45b81772d560b540444131b1ea04be01c90c4824306a4c7a829d219504160908d95000e041445a9137045a57dc0d489d91ed504866ca8007020a22d489b95f726ae404a082c247020a365401d98b303520484b0689d91ed104860d498f51b2a00ecc5990c4820b001c6ca803b3166091c09888c3129a04840d4810531ea4312082c1431b2a4a2409782d530fa19542be8031020a0e6a098d3572bee41f2097cd9513024a22090c2471b2a00ecc5981a931ea3db4b06902a82171a4caeb40dd85c605f4b55400780060484003903281b7211c0a040078006001c8868003033a000c88980030b2202e401c8f0b31ee3dc202bc1b7078a0694bba400780060674001812f1e16015c0018121025e0374003810b007604c409b81430d42036cab68189027602ecaa096451fbd04ee80390a727f24c7c8474139831a5dd209bc05d0a8a00ec1368f708263015c0018121025e0374003810b00ba151401d826d1ee21cec06d92892ada0f5c0c48bdd20b9036e0c680da821701742a2803b04da17c408590d51e62050c0988fed00aa1cec99e90970afa06243194131831a27c406dc8b5226e5ddcb904007800e015c06e800300ba151401d826d1f72148c06d4007800643bc02b805d01ba151401d826d025e185c0908003026204dc09c8eeb2c42050c0ba8f49066a001c230413980ba151401d826d1ee2588439d8189204904de05c810b1e62014c39d90690322425c16e83e28263434c7e780b9276e005c846412f80ae000c01d805d077a444a095c03b316622e445888b5226e1504bb1838126f2450a090c00331ea067208fd8f504450476a8080f91169046e49c95008223000c7cf410b80263e5a07cc961226e151c07c40ff807a05a207cc6730be207141ff8761299503de001834526ae0c5418894cb22760bdca4682fc81df000c82c40dd8006444a06cc4b1022502fe05d9116815f000c86940a380ba31848a7409f8172005c80a406b846a05d406e40598006067202bc0031ba900f6c218e64806765ac1a040238f0a0d54bc692b0804305f40ae8159080206dc9a583b280370abc16c96b90eaa0d42001c01300065aa40d4400380260084a7f81a1004200f40198003014a216c035801b002605a40f48439004602ba019c03d00ae00840098033026100f600d82f9007a01ac02b800300b20b84226405983de110c08d403d807a00840de85b702d100f60d0801b05f2000c02c81850042183c04f803c80b3008400981db00b20362035c00300ae006c0108013291a13dc96480a3017e3db409b813105fa07d417081bb0d1248ac06681470cc2487c68d806b275e025205fc1a10146004c96480570006006c01080bf070208a205fc2ad05b607fc07782e106c1028e010948d02d2068400d82f9007a02fc00181850042183c04fc2e108e20c8201ec05703bd000e010801329fe068400d80210026000c01e809f02d213ac9ae962d261e449a01ec0030042004c0a580338b6e51a4286918c8007028c02b80f7003600cc30b80130a8203549ac809f059a000c1ac8341080e2ca440e822706220c140dd803c813f027c01080130a5606e417f40a38146015c00d802100260354295820322ee197c0dc871106064e2cbab95ec81ef004c27b80d530aa004a019c021002653fc01981da81df05d40bb81ff0a4e4d8a06ec1b726d1036600985270b2a188a02cc60f0d02067c8c84057802600840d4851f09e61e5c76940338042004c293859528c6035404f876309a206e438887d901ba1ee2010c01331ea0082014c19b2c6100860d081cd00b2029400d801301720714010803303ee0364014817502ee0dbc212822703fe5d1497188c303a622dcaa082168053151457180570051) (q (ReplayFast.packedGroup 6 0x400380590d0e3464000800700b213b48bf807726ba1a1c2db81430bd645b4c69857d097a029492e8013222e54fc7e540138286634c8bf807500ee0434a1381e501ea60fa004c00921de0004003904f02563c2ca7c8fb8801b01a417081a68013016400080071392061c08840018352021c0068001001213540b484bd0026077c0ce823f00f1002626a8147008a002400084bd00260294b4f802300be0214530956d116a44dc013913b2071009e05c80b32029008e26a802300ca40e2011c4d5001a000425e801301723794aee88b5226e40548a780b3227643ba006c00d00da02d2006c0090046148c27c800d008a0004016802b062a009c16e95dd00f222d47b2913701165b1c3c08ed3206d009e18a8f61203a009c01e80351df60614a0a8634805712f4009864d2bba22d489b84bd002640f47b88c8306c6527482a802b1e1500b6011800d000212f4009802d203100ae0db802a805b417402280010086151c7af900d281e060c0328ef9281a06dc0e2901300571a1c20a4023801a0114000834103be008c0c18f6c804712f400980ff033900360a3804500120004bff838d0ee20034011857d048610bc07d4023aeca22340ed400d801213e4b1d800d09f2002400081470ee25ffc17d8045014a008c2be8135003e1a7c2f34023828e1dc41c697ff0046632c35c8c072709008e0a380312b6e05d404684bd002600f482c400d8012012c17d8001097a004c7df815f028e5ffc022800d173a090c016858f0b3e0bc429184510f7100360a397ff008a1dc40c080090a46000405286b905e2501cb39938508a215f401581348013000425e8013028e011402084f900a60b5402b8009235e008c0238771001a3d7c8088ef907024032006d6972d320032023c0530012008c1738057008a00040218ef31eb2503c20b948d0461008e8d781472ffe55fa004c05700a6010402280090002010c7bf8063282a420408e9587210e22d4a46860f226e41c4a4e8047036e008c71e4063808a015c7bf800100863c5c05e940f0705015e02980450012051c00080a505c20f5c7b680271e125ffc5a24053808213e40228009028e000425e80130172405418a80792bba22f445a9277226e453ca48805b23660a94198835100a63e74104820d0d3e0ccc5d8405389f246cc1528331097a004ca46843d077e3d340138fb2808f10ecbe04041808a00240008f6d0082077caee88b5226e018c07b404187d2077a011c1470d0e5ffc20a4009800212f4009905880030024c7a9065001213e402391b300b60104000807b229e230c46488b7247a49dc4e58053004658ec8184023862a151c19882e10f0a5504ad5840f051a5b0415b96d30045014e000902c808f00240239031070e011c81880570f024194152814700120004816948d2056014c08b902720360e040428efc80af002429184f900023b4c8164047854a0104198900a8083000c000805704a2121412a948d06725094024814709ee4b242ce8193004a0254124925f01fa0e041bf8047023d00e6c7a903280030004004c1cf028e01243309377284a13dc2ce8511004a025416580fc8003000c03d814d007201040e298f520d200240c298ed0ce6047407c800111da26344cd941d0212086a004c645001263d4833838720c100e601c8053829a014a01cc14d00ae5b1c01c88c280bf1a4c06d4039916e63d49fc8039116e4fe4c7a805f31ea051c0e28fc127665ffc81581191df900e605280ab2d8a05dc0c183c91f8100262a2800700f600e41708053038a55d493292771396015c18a878506622cecad58009081e5b043e288b5051a1a9caa082b711fa1b1a02bd8f5015d014ec7a8f62807300e4020d8f51ee500e6001807b31ea00e483485fd04ba1c04c8d905d265e22d4830954127663f4a01cc00331ea070478690690be20474c768673008215f413c8fd32f624172003c0071b2a00ec0d480390112014cc7a80ed00d6015c04083cf07960b1406b408180ae01ac0768089007206a46ca805d010202a47758093090d02a602b806b015102060358057000e022401c81a90a8e3c4c2c8808120f9015e035800701da1c0401c81a91b2a151c06e8591018212c47a585910136015c18b9369118605d428485ef09e9030601c81a901ba164406040dd81ba01ac6ca904b058a3db206ec1a901da63d409e902c80d703b40d498f5017201ac06e80bb025d037604480391df206a404480dd00d703c40449013028606a43508d95000e151c03540f1828606a435080ed01123654003854701e201ae255806b075d03c638098f50a8e026c07883f1117e0a1c83240f182861a84c7a900b0e02151c04d828711964c4c0db95a681db014c04490170172005c0d498f521a2014e0d498f500a5035e786859120c1014e02980d681bb164480840d781124052054c1a90b2202246ca90851ebe0b1483f4053853a014a049ceeb058a042c788405380723bf46ca803b000e151c02980a9116a44dc98981b7035216446ca813901ad014e04481a91b2a00ec00385470ea202e404980a726d222d489b922901ba06440d485911b2a001c3a880b92582014c06b40dda05a402c0e289d91ec5024e04980890352164406e89d9201503766ca80d7a05a40ac1628f6281274b040d48591012606248154093835216440448d95000e1d4405c90a520ba) (ReplayFast.packedGroup 6 0x12d202bc03f2f9a136c8a184c109860a34c9440478c4a192c1ce899d0625010637c877c807b1274b2c403985c2026433996c5146e09ba018c3ab00de1b62016c1f32fb500ae29281ed2bea638405892f28053013cc199942804f24e401740238f2e0dda00ad53510ce11dc9794011802a0044c38401f8fe6428200ec9932711005e050867e801f00542828158800300047504009824a585a002c025258d000e1708008800300e4023801d067600040078003000a0844013801f00ba44348a791050e020b4c0118233118a1a1c371884b0bde256c00b8665005a438200fc005008e007c6e34027800a011c01c8001220a53fc862401f808e00140ed802b008e000400292b72209007600e800120a100760189227005500060018005007a413c01e8001004e39dc292801d003e0174322800f000a02e43808041096208cca5f85ef00523d12020c01f003a4d5c4649277001e27ec18a803d004e63d40008e770a4a1c540028f8f1fd25abc214403d8002009c73b801d003e0cec322800f0006001405c81af2a1e16642c8869300820f1416a831703ee18f42f788c3102e48f40778785062a27ec16982330e621a9c1998c7507321f2cb9a897a8003007c032801d003e003c02b8003000200f42c88e6300be37c202bc057004f019400fc001003e035400f802700af000401ad8f51c39009e00f80030002398c00784b1003a017438094bf003e00140008e57004e007c00085911be1009e013801f835263d4c19900b035239dc00f83c5003a5c8446580410bde60cc00180692119007e0d4983331ea39dc292801d00ba1514322800f0006001404d80b9210641847bc870109625d1446194bf0a123c442f78028803b007400281db266e007a00ec01f003a1514007800301361494c7a9833006a06bc2c8950f0d261664b1882d51b5235ac6cd8701096252fca988d9d0f02276a01ac01f30660074002907e803f00140008e57004e63d400e800f000600042c881511a9e35646a68d4909621c043cf89db1aa252fa00ec00500020074c7a801f05ae4b24197401f8b3a63d400293610855007600780030002007401a803d0b22007c6a78d591a9212c411b401f80060004714803d028e13e490e814d078a19140078315292223244e599170dc65a5c00f89ef00c500d600e800f00060014000833d05ae0cbc0709415008a0c6402c8326803b0014035842b000a01140e7801d038a0f14117401d803a505401a401d8972015c0d782470039015e0078003000a092402c81fe803b02e4322833b008a07dc0078715000600741a08057044605e43d08bcc80d7001403590c5035e58c46db406b80d6000c002806d221a01ac0368003035e58c46cc406d801e12c4292854501361c043c2806d035e543c349859905aa54c2036ce77000a3eac0078e77077e1494002813f00ae0fcc2fe8ef72d5e3c7a035c5252d6901a606c800e80af003c240805680cb003c00186450e2a0cec1104063800238140078785062a0004b6388c924ee4cd471d405f8bfa08ca02cc5fd027d015e16f800f0f0a63ac218890e80a71e642b1400f801e011e99b802a801f415c01c8799001e00146e3994d0071003e001800f006300ac01c800530664042007c00f140a00c2020c1af09e900f600280011c4100e60138005266e076a01ac00503b500c67e587eb0055003e8868005835200acc198039005606a495b901501de00c401e8e65118a256c461894d11ba019400780350a8e080429286172c7613ccb0c95950dca01046db84332cbe35cc6d68cbb0bee50a40c5839f07ba033c00291450981010600781a9005614942198f07001e00ac01e8031202a03bc5028fcb27fa05d473288c500ca256caca86e72c32151c46188dd006a17dca14818b29f6033c06881290b5e262c49683db2cbe408201ec00f0352058481c4039806a4142007c00f20ad00a60278195072e02da007c031202a00d4077800f005200e47a580ef202a00c41f68035005200e485289fb035200ac29295231f9500e607789fb007206a40158525021e3f2a01cc03101de003c7834029805204cc0154029806203bc80a800f07da00d40d4802b214a3c140148d92806b00c433980ef000606a405c9015062a1a7c1e64031805606a473b8f6c805b16a4afc400f8062003c2a3802d006317dc38085470826044c00588e1239500b600a942880570004712402780020352011c05d062a59e200bc4ed26b900060008007835263d48174001813e00040039357118622dcab68175002e151c18a83e305aa253416e803b2ebe408200bc001000e28147e5400180023652009c2e109ea4cac0ba8817001302ac89995aa800f000c00490ef00020164003800d8d0e13b42db8c0913ae199423c893d0fe605242f5400980b263d402c8001000e1a1c00480130076503c2a0805d0172003400b8f310b22183c8648185281a06dcc9e400d8026009c011800d21a5008e02c8001000e1a1c00480130076503c78c90690b22183c0119082804f0164c7a8009002600040038059004e00aca8188b507021a1c798860f2b0100aec7a90d52192180c56e402780b2000400389c90d0e443400480130076503c00080072b0e22d4ac0860f1ea5008e7e8958680130024009c0011ba90026004803900b10026000800700b21a1c7dc800922aa02fa004c0091f72)))) (q (q (ReplayFast.packedGroup 6 0x25c067838b1c7d010e022808b254222d435080430132016425887852cda61c485284a305e9037e38a80291c4a022c17088a281b3036438a80d681b3022c1708045314e4f9a06bc0291c4903561a98e9b061a016c0344085854a0494c29401f803e01ea039ce2500cf00a40d44019803211ac07040299cee14940448029000a012a027c1a900ce0b54027913080cf389482b82e10115012e0338091016a012c042807281a70a5c1ea807a81a302cc3b680f0817f2eb45d4834f174902460338068810b02445fe808e80f701ec042407980f601e2047c08f1b2902460488d94816b13e46ca40b1828e3652022c0451b2901260248d948097012c6ca406780ce365202bd3b700ad00ce0c280328047008c0d44013802606a2054c189076500661d38018813f06ac068409db15a06a2047c067011d02460338090811304040d4406d8b2206a2023c0470351017ebe6906d12b23f2c45b8bf71cae1494002405180be0b02023c69b02c6609a019d5031176458445a8099093e5cba016d1350f9614f4b1b97bf09ae1aa4401984a80571f2c030853d2c92135c49286a70bf6612a012c09f31ea0222011c0af25be115c42d80a901be64e200acd95035213e405f400f8082003c3708036801f01041034005825a46248be80512d5e4cdcb5a80b50d3e001435c808b12260b54783904b20ae02743c085f7002a426400790a8802b17dc04e82bd20725d7482c400f8a7e12cc4948032800b1a7c2af805100f646248be96af266e0014b5a806d2b1a003c00a80f50bb200ac0168c0f02ae4082007c02300d2003c06380d9074600ac07180d2802b1a7c2af8913004601ec8c4917d00a25abc99b80052d6a01b40128071258e021400a83ad005a21c42e7808b1eda4084240829b16e22dcc5b4804716d5001605891951842212409687dd0056007c0428005001d0056028918901aa035c096802a80030054000400f801e1b6400040f187be0002077c00f063d0196032800080c7018c0004017802e0002010c021000101b603683f481db01b422c40e1b02e000206fc1150001037619b800081b7003c10240d9801e4c0206bc00f086d032e065800081ab25dc00040d380da1c9a068c00f20b9033ec8c800081935e6c00040c7b1820002062d5f50001030e03685b2818359fc00040bfa52a000205ec001001e032205dc06d2d6102e65b38000816f472400040b58cba0002059d555000102c60368684815f339c000407180e20002056c00f202d02ae03680de81530cac00040a781860002050c00f0959027e00790648137003c83f4097801e0c1a049c00f0615022e00790148113003c0ef4085801e0b42033c067000101e600782cc806f01b401b4073818a0002034d1730001017e0eb8000809b0774000404180e60002018cfb90f0a3eda016c00112ee605444a847925e500ae000800f0502509c11c86d8804700040078030803f000403889e6803311a423680411961003e04f802b03525754007801913b2025a00cc02b0352575404f80192bca003a00cc0010056102c0118093252d003e00081a900565aa4011809f003e017c05d800f00320774016832d0d36468ca2a836d009900b60008069001d00660078175051600aa007c00100f200ac04f805f017606a4aea801908165aa435080232826365401d801f015a22d48698f2d0a861c049cb802d226a003cbe340798002631c015406982ea00ac0d4840b0d42008c422405f805606a4aea9056805b06dc4f2402b835263d404f808b010a022c82b80012826365404f802b0d26148403c802d0076007c09e90d300be432c796817700d100ae045802d003e02843cf809b20ae027c052802b011101be8888673221500b6a7f81a90002024c04f8b41322a07c4016840b075a01bc859813d21d901be000868700de4e3c5a094131b2a027c01d801f015208f405388b521a6027c0528099003e43447968c89011102a6000809f003e04f4069806f2826365401d80a72eca22d445c857d12ae22c4bb18125222e5f343f9966081271e7c0d4406f83520004194891080470554000401980021e5c19493152abe6464012801900de129401183d3314a14942318092814300042018336813f041c712409b8002102c00f8329262a4bcc03786b080831c44020409586ce0002046c9ed0001007601d801c803f06a4a8e879f0d3e244c00f40899cae04f4862404d86d6013202fc70120b10136000840b06ca563c98c91728057000430b9413013204f40cc90cb2166098c869401f800200ac046808908161e7c34f801f012900ae015805e803f000434f879f0ac61434046808b0112102c98a8329004a0eb48c0801f06ea0134049405f800201b434f879f011a01640f695f52b3e2704615805f25e6059421a8019003e0da204ac3ad23021fcc9cd409386ee0dd47d68308811b000403781e70189022e34f91548113000419281eb25e5008e0008329004502160428f92810f2b7c56d834f15ad00ae0158000810b04f47db408182a2365203cc7970ac501de02c8f6c80eb4ed4c30976280db0284000406b85c20e52034d44727010196063955f272e09940ba814e80c707cc42f97b280bf07b46158eef02dd016602c800080bb12c445c894f116a00ec04c853f3122130202cc1a903c61a44bd3964100b2096423b841f0cd5016634881e332fa) (q (ReplayFast.packedGroup 6 0x1fcc44d814900161204489805900ca084c570806d1742025c05f406d878e479456c406580b205240058481011a2ef41e391e5177101660058481042a02341e38053971e47945a9404d807a0524005869f15be08545c6403d802600dc045847d0d3e244c0058201009a020401e80591132034c032807b00f201c41d5829102060254322806d00a60cfc0488087042a083c6779213188d021e0058201010e2eec1098ba28123174c2f283d10cc9021e00980ab036a11145d64053801633f4109821500a501b6120800b08fe1204241834d068e01b410982150122021c04e80ab174d021e1a38241001611fc2408483183e09ac052837d010e02ac5d740a5922e247491989a510a621443c287570f4e1e8c3628d02812330440558bb680db34046668cfb183e1d5c2258cf680b3020401e804d0016022c240869f122621a40368091014a0d341a3805919fe33348f28c1f19ed0166005821500b233445d391e501d63312052c0910016120448980a5042a0164053833f04d22ecc8f280eb19f1029e6798bad23ca03ac66b40598eb60162052c00b090234f467e91e5067e344460f8cee8123002c0488c1f013a02941098cfd067e33ba052cc0b067e2fe204ec00b069a0d1c5f5821319990246005848101220d1c04391e519fe084c6064087810e002a048c00b01224794688821318250246048800a80db020401e806d006d024662d82131a79021e67b8213180100f601e803681030134045847d0d3e002c0488899008a11dc0468213042a020405280a7013a021a052c00b041a11f4224409d81560a64a114097a7720162040c47d139d0116005808b09021a7c489847d008901662228096808b0164109820d050a0ee43ad8097088a02041a48044812f004c10081b5018a4294339909e8123022c005869f08fa0242026c0370116013401e847d0d3e226c0058091811a0854b1f85e5010d0236591834f1719016602c834f068e325202cccfd068632d2029cc0b01562eca026c091003e11f4073808a808b0cfc1a68c98808302bc79e40358a46014a012d0a7011601e436d992f20462c92008c4ed2d31002e7b680451eda11f404e80131eda06a4c7a800118a243440098f6d00b206a4c7a800108fa1a941128035008206dc0ba81a3004a4c7445e9265116a44d481680111e52424c2fe944502b6100400595ab009a4322008c0131eda06a4c7a800108fa1a94112803502ea068c012931d117a49940088f1b31ba3cc4026800f00c2409a008c0131eda01640d498f50002314423e86a5006a01040db8175034600941eb931d116a40b4915800b0022434c026c01303523db4000803518a205d498e88b9116200940d183d7014a1e4c04b8b3f069e3a6a020c143046900d67b681a91cee00d2007c08d009a010406380b30d4a016427680f101ba11ec14f8a070b6a4a343f9814f09be03cc072800e806b06a47b68013000200d2049c03f1f7259b406b408f80264432040c08104ee0d3c15340819922322c1a38c8c804f009c8a1406d80f60e9c0654065874e0e8403d402b8962255c01d809900561302028c0131f5500cea8188b9129e007401d857f276e00cc26140498026412a023c013205500de05a80368087019c04b403781620124047402da14a003484c40138026005ec7a81a88027005c009804300ca3db200bc047002706a4009933731ea391c036802d31ea010c02880130d2614842b190d10f02009495082e1117a22d445c9277116203541528f2d048e29cc00b90d321961c04a23402db1ea010c028801321a24cdc0128feb325e01e458d82470125004e009806d266e08041238e088027010c05e964d002500860338e608027004c02193371cc2014402180bd0c2e55b4bb28fe5116a22e43e58957116200b401b80612ec6008488b81270c8a50ccb0c4037808643b2016c0430a421e4c061903b0043255c03680510086185c0308f51005a4442009c021011612c401b80992ada22d40408701002617bc301986b260a2492040c599008602f4290808128c6501c05d905881030144036808b004200dcab688b9129e22d404c803f0962033479b8f4b09823f9435d8080819b55b445a82e12b7e3f943e586bb2072033c8284037a66e3892010d3371c4a014402180bd01e2276c3c085210d2613b4ad886e1001a0104123806d011600fc01090a91ea6444c08b951b325e033402a8036804355b445a91350132014402180bd01e2276c3c085210d2613b4ad886e1001a0104123806d09621c0403580030026629c2f78055124a00dc2a180cd1e96008485240818f96255c02886170a7a00ac0409572802f014401d80a5002e180c37f805500a24a2445e926500861cac2a586b9102e18fc07740cf92ae014430b80610a7a58dc054c4d701031c0cc254065805202f2028c0810351011e0238f928087010c3cc81a8808706a4296918e807b0a4c03d4029808e0006825808b0d42010c02c802900820a5405980f101ba5b342dd80c71c4a31441868a070f02034402895650f6a1fcc01e800125c22252028c47d093a02a4853402980521a841fd804320ad00a6350802902860142014c0430052314488b4029808a022c021805918a23d4488890ed0a8600a4712817f276e60a47f2913d2ec9010e38a80d900523894825808b05c2037c35c804320b2050c032857d30fa) (ReplayFast.packedGroup 5 0x4600981a90006008400d808b002201849e3802900763edc7e5910b030a1a7c013802f00665d9415582b3116a22e488889571162253c027976300ae001409385a901d20dec1c680c91316429c7a8892d07b6107200dd0ed0352004c00180110052008400d910b1f6e1e4c276800d0d3e64ac888806f0a1e007498380410afa0494239401b8352004c0018021002200a42588099003e445c2a180ad22163edc01785f1030a007445e88b5124a3f942c0857f24ee006c382401f835200348884011802e4342004c08b1eda005c00981a9009600447128009212a427cc95879309da4264013803300160a94852801987220d7c0114009835264ac0d480172d5622ec8b088b9129e22d4276801f205e000cb5588b9129e22c445e893b2b52345c2be86b900322074211837b01de010c15282830012020a00cc01303524384882879300ea03b41c580190141007e00b801312ae595c86290e12b52345c030802b0a7a1f2c35d80a8802306a402580111c4a004c0d4804b01165aac45e9265003e027c84f90a90d3e612438080390059007e0d4801300965aac45e92650116412cc6e90588023004c00b81a9011600c47d58f9301263e12001c0030351002eaee88b9129e22c401d9763276a130404293e6800b00ec01384c32ec602142604003807a1e6482b8003061a002c01b803d0f26022c24087810d3e001495088bd24ca012400890a900721c0401695aa802300dc17092a1117a49dc1a9992f00aa0a941c69059254222f493298f50e0201acad586b900a600441404005801600f43cc808b090208040028e248007004c0058037007a1e4c3cc808b09021a7cc7a8201003e01a4059805b000a000c02280251c8e395c73184b1007e19cc2f887010a8601fc51994a0804b004c059800b00764a8445c88b100fa0d0c5a48673008e5d8c8704005806e63d42928089000a0092001c01331ea00dc0459051001a000c72b90c5009a442a001d8f5006e022c828800d000643448768e61007e046cbb14003801a00dcc7a80031c8e398c71d8e4d09621c0406097630a7e37c43ae88ae800700dcc7a803b2a02061445c88b10006434cbb190ee800700dcc7a870100a6000a016d8f5005a017484a4053a0720174817404da1c22fdc49c9762808b004c868910b21da00cc730401f808a002c10a80370d3e2d2400f845e808b002c092803d0f3200dcc7a847d0fe601141ec83890716022c2408024808b1fcc1e3808b0016085434f848100a500f634f800b08fa022c240803d02921fcc44d804d068e016402283c700ca085467f91e519ed01965da91e5175d0166045804d069e0d3434f847d007a))) (q (ReplayFast.packedGroup 4 0x389401980408013007c004800300224a840c288bd001a499493b8023061a02dc0db80390ce6028c88995bf0c4a56aa005c0110e2a01ca004c781003a010a001c011001200bc012800b25420b8401088bd116a22ec45f801d0096003493289cb11e21b8c01880130d7e1aec023800100a202642588715008a023cc2487010a8632fc4b387650bf2194c32480032e81007e00e804680270094008800b0012008400e806b008e023a005c013003d0026017802b0116004438a800100a6454c033801f1f9600c495082e12b7e22f445c88a30f9624ec458805500165d8c1bd838d0716049c01e8029001250cc01b850d009a205c024808f014200d2029c00100a100ae008871500ce00bc008853d0116018400f92a105c256fc45a88b911461f2c4ab894f0d7602a4015401380221c5403340118022006c0094035888206a2009c0350351003e00781a88003004c00081a8809b06a4009805e809703c40d4404980c606a2023c47b0351011600980da808758fc0d44041b29e06a2006c00d035100f600980b88007000cbf6403b8f2606a201cc003043500de0018422806714940d44017802e1b6a018c013220900be0098017218900b6001821c8053004c84f40258026026a011c00306a9008600990e0803f004c72b401d89da06a200dc69f0351) (q (ReplayFast.packedGroup 3 0x140c2837b071a004c852400d92ae0044001853d2e5e33a4b2440098012022c00892a111764584478800100061c547cd90e7030a19ccb2b802d0072426409281bf1e6e5ffc0cb8017314e3112005c08b0022002c95088b9129e003401f8e9100210036001800b0012022c000800d00224a8445c894f001e009c152803b11620064002400d8016000c03b81850116004495088b9129e22c445e893b05c20004001800f001a00141bd838d2152004e40e8036801f002481c400d8116004495088bd24ca000c380805d2b5500260458009001e3db2004c011001223bc45b92a10019002600480110e2a013a004c009001b) (ReplayFast.packedGroup 1 0x54003801b0016004438a80671c4a00fc000808b0022000c04c92a105c222f445a88b9127622c44a78009276e009c26184c11f960aac2bf800d1f62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38183 : (runProg 6 (evenMask 217) (s38183,get4 s38183 0) p38183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h52 h72 h74 h85 h103 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6433 u21 21) u52 52) u85 85) u116 116)
  have u89 := (R (R (R (R Z6434 u21 21) u52 52) u85 85) u116 116)
  have u59 := (R (R (R (R Z6435 u21 21) u52 52) u85 85) u116 116)
  have u123 := (R (R (R (R Z6436 u21 21) u52 52) u85 85) u116 116)
  have good : Claims4 f s38183 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z3118 57),(R (R Z7557 u52 52) u116 116),(R u1 Z3 1)⟩,⟨Z777,Z3882,Z777,Z777⟩,⟨Z1504,Z5102,Z1504,Z1504⟩,⟨(R u37 Z2296 37),Z6938,(R u37 Z2296 37),(R u37 Z2296 37)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R u128 Z3303 128),Z7675,(R (R Z164 u8 8) u36 36)⟩,⟨Z933,Z4258,Z933,Z933⟩,⟨Z1620,Z5283,Z1620,Z1620⟩,⟨(R u108 Z2462 108),Z7077,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u74 Z511 74),Z3512,(R (R Z7813 u52 52) u116 116),(R u74 Z511 74)⟩,⟨(R Z1142 u85 85),(R (R Z4766 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1880 37),Z5571,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2703 37),(R (R Z7324 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z681,Z3716,Z681,Z681⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z4870 u8 8) u72 72),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2134,Z6798,Z2134,Z2134⟩,⟨Z2859,Z7434,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3180 u64 64),(R (R (R (R Z7584 u21 21) u52 52) u85 85) u116 116),(R u65 Z23 65)⟩,⟨Z807,(R (R Z4000 u8 8) u72 72),Z807,Z807⟩,⟨Z1525,Z5135,Z1525,Z1525⟩,⟨Z2336,(R (R Z6965 u21 21) u85 85),Z2336,Z2336⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3321,Z7720,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z982 91),Z4448,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u128 Z1647 128),Z5360,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u108 Z2479 108),(R (R (R (R Z7103 u21 21) u52 52) u85 85) u116 116),(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R u91 Z558 91),Z3570,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1180,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1933 101),Z5699,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2764,(R (R Z7349 u52 52) u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u74 Z708 74),Z3763,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1379 91),Z4905,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2160,Z6823,Z2160,Z2160⟩,⟨(R Z2908 u116 116),Z7462,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3201,(R (R Z7607 u21 21) u85 85),(R u1 Z41 1)⟩,⟨Z883,(R (R Z4034 u8 8) u72 72),Z883,Z883⟩,⟨Z1544,Z5170,Z1544,Z1544⟩,⟨Z2380,Z6992,Z2380,Z2380⟩⟩,⟨⟨(R Z324 u8 8),Z3382,Z7746,(R Z324 u8 8)⟩,⟨Z1026,Z4664,Z1026,Z1026⟩,⟨(R (R Z1734 u36 36) u38 38),Z5416,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2560,(R (R Z7133 u52 52) u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u74 Z603 74),Z3614,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1205,(R (R Z4810 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u37 Z1971 37),Z5868,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2798,Z7375,Z2798,Z2798⟩⟩,⟨⟨Z729,Z3814,Z729,Z729⟩,⟨(R u27 Z1403 27),Z5061,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2222 u123 123),Z6858,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u57 Z2949 57),(R (R Z7491 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3251,Z7646,(R u1 Z92 1)⟩,⟨Z914,Z4126,Z914,Z914⟩,⟨(R u27 Z1571 27),Z5190,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2424,(R (R Z7031 u52 52) u116 116),Z2424,Z2424⟩⟩,⟨⟨(R u74 Z488 74),Z3449,(R (R Z7783 u52 52) u116 116),(R u74 Z488 74)⟩,⟨Z1111,(R (R Z4748 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1801,Z5460,Z1801,Z1801⟩,⟨(R Z2593 u116 116),(R (R Z7294 u21 21) u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z647,Z3661,Z647,Z647⟩,⟨Z1232,(R (R Z4843 u8 8) u72 72),Z1232,Z1232⟩,⟨(R (R Z2060 u72 72) u103 103),Z6743,(R (R Z2060 u72 72) u103 103),(R (R Z2060 u72 72) u103 103)⟩,⟨Z2821,(R (R Z7412 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨Z758,Z3859,Z758,Z758⟩,⟨(R (R Z1469 u21 21) u25 25),Z5083,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u108 Z2267 108),Z6898,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2981 121),Z7512,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z3137 121),(R (R Z7567 u21 21) u85 85),(R u1 Z8 1)⟩,⟨Z783,Z3886,Z783,Z783⟩,⟨Z1509,Z5108,Z1509,Z1509⟩,⟨(R u101 Z2311 101),Z6944,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨Z183,(R u128 Z3307 128),Z7680,Z183⟩,⟨(R u27 Z938 27),Z4324,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1630 u64 64),Z5312,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u128 (R u108 Z2467 108) 128),Z7084,(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩⟩,⟨⟨(R u27 Z522 27),Z3538,Z7835,(R u27 Z522 27)⟩,⟨(R Z1146 u85 85),(R (R Z4771 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5586,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2722 u21 21),(R (R Z7329 u21 21) u85 85),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z691,Z3722,Z691,Z691⟩,⟨(R u74 Z1345 74),(R (R Z4879 u8 8) u72 72),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R (R Z2143 u10 10) u44 44),(R (R Z6806 u21 21) u85 85),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨Z2875,Z7442,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u128 Z3186 128),(R (R Z7589 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z819,(R (R Z4008 u8 8) u72 72),Z819,Z819⟩,⟨Z1529,Z5146,Z1529,Z1529⟩,⟨Z2345,(R (R Z6969 u21 21) u85 85),Z2345,Z2345⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3339,(R (R Z7728 u52 52) u116 116),(R (R Z270 u8 8) u38 38)⟩,⟨Z992,Z4527,Z992,Z992⟩,⟨(R u128 Z1651 128),Z5386,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u57 Z2493 57),Z7112,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z582,Z3577,Z582,Z582⟩,⟨Z1184,(R (R Z4797 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u101 Z1937 101),Z5706,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2774 u38 38),Z7356,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z712,Z3780,Z712,Z712⟩,⟨(R u91 Z1388 91),Z4955,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2170,Z6827,Z2170,Z2170⟩,⟨(R u57 Z2924 57),Z7474,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3209,(R (R Z7618 u21 21) u85 85),(R u74 (R u65 Z63 65) 74)⟩,⟨Z894,(R (R Z4042 u8 8) u72 72),Z894,Z894⟩,⟨Z1549,Z5175,Z1549,Z1549⟩,⟨Z2385,Z6999,Z2385,Z2385⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3388,Z7757,(R (R Z350 u72 72) u103 103)⟩,⟨Z1036,Z4688,Z1036,Z1036⟩,⟨Z1759,Z5420,Z1759,Z1759⟩,⟨Z2573,Z7140,Z2573,Z2573⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3620,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1212,(R (R Z4819 u8 8) u72 72),Z1212,Z1212⟩,⟨Z2011,Z6715,Z2011,Z2011⟩,⟨Z2802,Z7386,Z2802,Z2802⟩⟩,⟨⟨Z737,Z3823,Z737,Z737⟩,⟨(R u91 Z1423 91),Z5066,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2253 108),Z6871,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2953 57),(R (R Z7496 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 Z3291 128),Z7650,(R u65 Z116 65)⟩,⟨Z921,(R Z4152 u36 36),Z921,Z921⟩,⟨(R u91 Z1584 91),Z5197,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2432 u103 103),(R (R Z7055 u21 21) u85 85),(R Z2432 u103 103),(R Z2432 u103 103)⟩⟩,⟨⟨(R u74 Z496 74),Z3465,Z7788,(R u74 Z496 74)⟩,⟨Z1115,(R (R Z4754 u8 8) u72 72),Z1115,Z1115⟩,⟨(R Z1817 u103 103),Z5474,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2616 u52 52) u59 59),Z7301,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨Z660,Z3689,Z660,Z660⟩,⟨Z1240,(R (R Z4850 u8 8) u72 72),Z1240,Z1240⟩,⟨(R u57 Z2067 57),(R (R Z6766 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2830,(R (R Z7417 u21 21) u85 85),Z2830,Z2830⟩⟩,⟨⟨Z763,Z3863,Z763,Z763⟩,⟨Z1477,Z5087,Z1477,Z1477⟩,⟨(R u108 Z2272 108),Z6921,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),Z7525,(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z3149 121),(R (R Z7572 u21 21) u85 85),(R u1 Z12 1)⟩,⟨Z790,(R (R Z3980 u8 8) u72 72),Z790,Z790⟩,⟨Z1513,Z5114,Z1513,Z1513⟩,⟨(R u101 Z2320 101),Z6949,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R Z190 u72 72),(R u128 Z3311 128),Z7688,(R Z190 u72 72)⟩,⟨(R u91 Z964 91),Z4354,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1635,Z5323,Z1635,Z1635⟩,⟨(R u128 Z2471 128),(R (R Z7091 u52 52) u116 116),(R u128 Z2471 128),(R u128 Z2471 128)⟩⟩,⟨⟨(R u91 Z541 91),Z3546,(R (R Z7843 u52 52) u116 116),(R u91 Z541 91)⟩,⟨Z1156,(R (R Z4777 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u101 Z1893 101),Z5634,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2738 101),Z7337,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z700,Z3746,Z700,Z700⟩,⟨(R u74 Z1353 74),(R (R Z4887 u8 8) u72 72),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2150 74),(R (R Z6812 u21 21) u85 85),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2889,Z7448,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3193,(R (R Z7594 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z826,(R (R Z4020 u8 8) u72 72),Z826,Z826⟩,⟨Z1534,Z5158,Z1534,Z1534⟩,⟨(R Z2353 u38 38),Z6977,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R Z295 u72 72),Z3353,Z7736,(R Z295 u72 72)⟩,⟨Z1003,Z4605,Z1003,Z1003⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5392,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2525 121),Z7118,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z590 u44 44),Z3591,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1196 u85 85),(R (R Z4801 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1941 101),Z5811,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2779 u38 38),Z7360,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u74 Z716 74),Z3787,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1395 27),Z4972,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2195 u44 44) u59 59),Z6839,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u121 Z2932 121),(R (R Z7479 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3234 u59 59) u64 64),(R (R (R (R Z7623 u21 21) u52 52) u85 85) u116 116),(R u65 Z67 65)⟩,⟨Z904,Z4068,Z904,Z904⟩,⟨(R u27 Z1554 27),Z5180,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2395,(R (R Z7012 u52 52) u116 116),Z2395,Z2395⟩⟩,⟨⟨(R u1 Z424 1),Z3432,(R (R Z7763 u52 52) u116 116),(R u1 Z424 1)⟩,⟨(R Z1040 u116 116),Z4730,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1763,Z5428,Z1763,Z1763⟩,⟨Z2585,Z7160,Z2585,Z2585⟩⟩,⟨⟨(R u108 Z611 108),Z3637,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1222 u8 8),(R (R (R Z4828 u8 8) u36 36) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6722,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2806,(R (R Z7392 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨Z746,Z3830,Z746,Z746⟩,⟨(R u91 Z1427 91),Z5071,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2258 108),Z6876,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2973 121),Z7501,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 Z3295 128),Z7657,(R u65 Z126 65)⟩,⟨Z925,Z4178,Z925,Z925⟩,⟨(R u91 Z1591 91),Z5206,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2437,Z7062,Z2437,Z2437⟩⟩,⟨⟨(R u74 Z501 74),Z3472,Z7794,(R u74 Z501 74)⟩,⟨Z1134,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1134,Z1134⟩,⟨(R u108 Z1853 108),Z5492,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2636,(R (R Z7307 u21 21) u85 85),Z2636,Z2636⟩⟩,⟨⟨Z669,Z3694,Z669,Z669⟩,⟨Z1249,(R (R Z4857 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u121 Z2093 121),Z6774,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2843,(R (R Z7421 u21 21) u85 85),Z2843,Z2843⟩⟩,⟨⟨Z768,Z3873,Z768,Z768⟩,⟨(R (R Z1495 u85 85) u89 89),Z5093,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u37 Z2278 37),(R (R Z6928 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u128 (R u108 Z3090 108) 128),Z7537,(R u128 (R u108 Z3090 108) 128),(R u128 (R u108 Z3090 108) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3168,(R (R Z7576 u21 21) u85 85),(R u65 Z19 65)⟩,⟨(R Z799 u8 8),(R (R Z3990 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1518,Z5129,Z1518,Z1518⟩,⟨Z2330,(R (R Z6959 u21 21) u85 85),Z2330,Z2330⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u128 Z3315 128),(R (R Z7701 u52 52) u116 116),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z973 91),Z4368,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u128 Z1642 128),Z5336,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u128 Z2475 128),(R (R Z7097 u21 21) u85 85),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u91 Z550 91),Z3564,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1168,(R (R Z4783 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u101 Z1902 101),Z5676,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2757,Z7341,Z2757,Z2757⟩⟩,⟨⟨(R u74 Z704 74),Z3756,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1365 27),(R (R Z4892 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R (R Z6816 u21 21) u85 85),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u128 Z2899 128),Z7456,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3197 128),(R (R (R (R Z7601 u21 21) u52 52) u85 85) u116 116),Z35⟩,⟨(R u65 Z859 65),(R (R Z4024 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1538,Z5163,Z1538,Z1538⟩,⟨Z2376,Z6986,Z2376,Z2376⟩⟩,⟨⟨Z300,Z3375,Z7742,Z300⟩,⟨(R Z1014 u52 52),Z4632,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5409,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2541,Z7126,Z2541,Z2541⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3602,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R Z1200 u85 85),(R (R Z4805 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1961 37),Z5815,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2791,Z7371,Z2791,Z2791⟩⟩,⟨⟨Z725,Z3805,Z725,Z725⟩,⟨(R u27 Z1399 27),Z4984,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2203 108),Z6845,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7484 u52 52) u116 116),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 Z3241 128),(R (R (R (R Z7628 u21 21) u52 52) u85 85) u116 116),(R u65 Z71 65)⟩,⟨Z909,Z4096,Z909,Z909⟩,⟨(R u27 Z1564 27),Z5185,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2406,Z7024,Z2406,Z2406⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3439,Z7771,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1107,(R (R Z4738 u8 8) u72 72),Z1107,Z1107⟩,⟨(R Z1788 u36 36),Z5441,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2589 u116 116),Z7165,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z640,Z3644,Z640,Z640⟩,⟨(R Z1227 u8 8),(R (R Z4836 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2051,Z6729,Z2051,Z2051⟩,⟨Z2813,Z7399,Z2813,Z2813⟩⟩,⟨⟨Z753,Z3840,Z753,Z753⟩,⟨Z1446,Z5076,Z1446,Z1446⟩,⟨(R u108 Z2263 108),(R (R Z6888 u21 21) u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2977 121),Z7506,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨Z139,(R u128 Z3299 128),Z7664,Z139⟩,⟨Z929,Z4224,Z929,Z929⟩,⟨(R u91 Z1598 91),Z5233,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7068,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u74 Z507 74),Z3495,Z7806,(R u74 Z507 74)⟩,⟨Z1138,(R (R Z4762 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u108 Z1862 108),Z5517,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7320 u21 21) u85 85),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨Z674,Z3710,Z674,Z674⟩,⟨(R Z1253 u72 72),(R (R (R Z4864 u8 8) u36 36) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2109 121),(R (R Z6789 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2855 u103 103),Z7428,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z773,Z3877,Z773,Z773⟩,⟨Z1500,Z5098,Z1500,Z1500⟩,⟨(R u37 Z2287 37),(R (R Z6933 u21 21) u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3110 57),Z7543,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z3123 57),Z7559,(R u1 Z4 1)⟩,⟨Z778,Z3883,Z778,Z778⟩,⟨Z1505,Z5103,Z1505,Z1505⟩,⟨(R u101 Z2304 101),Z6940,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R u128 Z3304 128),Z7676,(R (R Z166 u8 8) u36 36)⟩,⟨Z934,Z4298,Z934,Z934⟩,⟨Z1623,Z5305,Z1623,Z1623⟩,⟨Z2463,(R (R Z7078 u52 52) u116 116),Z2463,Z2463⟩⟩,⟨⟨Z512,Z3514,Z7815,Z512⟩,⟨(R Z1143 u85 85),(R (R Z4767 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1881 37),Z5572,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2708 37),(R (R Z7326 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z685,Z3718,Z685,Z685⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z4872 u8 8) u72 72),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R (R Z2139 u10 10) u44 44),(R (R Z6802 u52 52) u116 116),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨Z2862,Z7438,Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3181 u64 64),(R (R Z7585 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z809,(R (R Z4002 u8 8) u72 72),Z809,Z809⟩,⟨Z1526,Z5136,Z1526,Z1526⟩,⟨Z2339,(R (R Z6966 u21 21) u85 85),Z2339,Z2339⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3322,Z7721,(R u101 (R u65 Z238 65) 101)⟩,⟨Z985,Z4456,Z985,Z985⟩,⟨(R u128 Z1648 128),Z5361,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u128 (R u108 Z2480 108) 128),(R (R Z7104 u21 21) u85 85),(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨Z560,Z3572,Z560,Z560⟩,⟨Z1181,(R (R Z4792 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u101 Z1934 101),Z5702,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2766,Z7351,Z2766,Z2766⟩⟩,⟨⟨(R u74 Z709 74),Z3775,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1380 91),Z4917,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u74 Z2161 74),Z6824,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2915 57),Z7463,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3202,(R (R (R (R Z7608 u21 21) u52 52) u85 85) u116 116),(R u1 Z42 1)⟩,⟨Z884,(R (R Z4036 u8 8) u72 72),Z884,Z884⟩,⟨Z1545,Z5171,Z1545,Z1545⟩,⟨Z2381,Z6993,Z2381,Z2381⟩⟩,⟨⟨Z343,Z3384,Z7754,Z343⟩,⟨Z1027,Z4672,Z1027,Z1027⟩,⟨(R (R Z1735 u36 36) u38 38),Z5417,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2561,Z7134,Z2561,Z2561⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3616,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1206,(R (R Z4811 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u37 Z1972 37),Z5869,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2799,Z7383,Z2799,Z2799⟩⟩,⟨⟨Z732,Z3816,Z732,Z732⟩,⟨(R u27 Z1404 27),Z5062,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2250 108),(R (R Z6859 u52 52) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2950 57),(R (R Z7492 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3252,Z7647,(R u1 Z99 1)⟩,⟨Z916,Z4128,Z916,Z916⟩,⟨(R u27 Z1572 27),Z5191,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2427,(R (R Z7032 u52 52) u116 116),Z2427,Z2427⟩⟩,⟨⟨(R u74 Z491 74),Z3451,Z7784,(R u74 Z491 74)⟩,⟨Z1112,(R (R Z4751 u8 8) u72 72),Z1112,Z1112⟩,⟨(R Z1812 u103 103),Z5462,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2594,Z7296,Z2594,Z2594⟩⟩,⟨⟨Z648,Z3663,Z648,Z648⟩,⟨Z1234,(R (R Z4846 u8 8) u72 72),Z1234,Z1234⟩,⟨(R (R Z2061 u72 72) u103 103),(R (R Z6744 u52 52) u116 116),(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,⟨Z2824,(R (R Z7413 u21 21) u85 85),Z2824,Z2824⟩⟩,⟨⟨Z759,Z3860,Z759,Z759⟩,⟨(R Z1470 u25 25),Z5084,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u108 Z2268 108),Z6899,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2982 121),(R (R Z7518 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z3138 121),(R (R Z7568 u21 21) u85 85),(R u1 Z9 1)⟩,⟨Z784,(R (R Z3894 u8 8) u72 72),Z784,Z784⟩,⟨Z1510,Z5111,Z1510,Z1510⟩,⟨(R u101 Z2313 101),(R (R Z6946 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨Z187,(R u128 Z3308 128),(R (R Z7682 u52 52) u116 116),Z187⟩,⟨(R u27 Z941 27),Z4340,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1631 u64 64),Z5313,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u108 Z2468 108),Z7085,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u27 Z524 27),Z3539,(R (R Z7837 u52 52) u116 116),(R u27 Z524 27)⟩,⟨Z1147,(R (R Z4773 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u101 Z1890 101),Z5587,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2729 101),(R (R Z7330 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z694 u10 10),Z3724,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u74 Z1347 74),(R (R Z4882 u8 8) u72 72),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2144 108),(R (R Z6807 u21 21) u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R (R Z2881 u52 52) u64 64),Z7444,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 Z3187 128),(R (R Z7591 u21 21) u85 85),(R u65 Z28 65)⟩,⟨Z822,(R (R (R Z4010 u8 8) u36 36) u72 72),Z822,Z822⟩,⟨Z1530,(R Z5151 u36 36),Z1530,Z1530⟩,⟨Z2348,Z6972,Z2348,Z2348⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3341,Z7730,(R (R Z271 u8 8) u38 38)⟩,⟨Z995,Z4532,Z995,Z995⟩,⟨(R u128 Z1652 128),Z5387,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u57 Z2499 57),Z7113,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3578,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1193,(R (R Z4798 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u101 Z1938 101),Z5734,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2776 u38 38),Z7357,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z713,Z3783,Z713,Z713⟩,⟨(R u91 Z1390 91),Z4959,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2181,Z6829,Z2181,Z2181⟩,⟨(R u57 Z2926 57),(R (R Z7475 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3211,(R (R (R (R Z7619 u21 21) u52 52) u85 85) u116 116),(R u65 Z64 65)⟩,⟨Z896,(R (R Z4044 u8 8) u72 72),Z896,Z896⟩,⟨Z1551,Z5176,Z1551,Z1551⟩,⟨Z2388,Z7001,Z2388,Z2388⟩⟩,⟨⟨(R Z352 u103 103),Z3390,(R (R Z7759 u52 52) u116 116),(R Z352 u103 103)⟩,⟨(R Z1037 u116 116),Z4709,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1760,Z5422,Z1760,Z1760⟩,⟨Z2574,(R (R Z7141 u52 52) u116 116),Z2574,Z2574⟩⟩,⟨⟨Z608,Z3632,Z608,Z608⟩,⟨Z1214,(R (R Z4822 u8 8) u72 72),Z1214,Z1214⟩,⟨Z2019,(R (R Z6718 u21 21) u85 85),Z2019,Z2019⟩,⟨Z2803,(R (R Z7388 u52 52) u116 116),Z2803,Z2803⟩⟩,⟨⟨Z739,Z3824,Z739,Z739⟩,⟨(R u91 Z1424 91),Z5067,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2254 108),Z6872,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2954 57),(R (R (R (R Z7497 u21 21) u52 52) u85 85) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 Z3292 128),Z7652,(R u65 Z117 65)⟩,⟨Z922,Z4154,Z922,Z922⟩,⟨(R u91 Z1585 91),Z5202,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2433 u103 103),Z7056,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u74 Z497 74),Z3467,Z7789,(R u74 Z497 74)⟩,⟨(R Z1117 u21 21),(R (R Z4755 u8 8) u72 72),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u108 Z1846 108),Z5479,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z7303 u52 52) u116 116),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨Z665,Z3690,Z665,Z665⟩,⟨Z1242,(R (R Z4851 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u57 Z2070 57),Z6767,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2837,(R (R Z7418 u21 21) u85 85),Z2837,Z2837⟩⟩,⟨⟨Z764,Z3864,Z764,Z764⟩,⟨Z1483,Z5088,Z1483,Z1483⟩,⟨(R u108 Z2274 108),Z6924,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R (R Z3074 u52 52) u59 59) u64 64),(R (R Z7527 u52 52) u116 116),(R (R (R Z3074 u52 52) u59 59) u64 64),(R (R (R Z3074 u52 52) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3150 121),(R (R Z7573 u21 21) u85 85),(R u1 Z15 1)⟩,⟨Z793,(R (R Z3984 u8 8) u72 72),Z793,Z793⟩,⟨Z1514,Z5123,Z1514,Z1514⟩,⟨(R u101 Z2322 101),Z6953,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨Z191,(R u128 Z3312 128),Z7691,Z191⟩,⟨(R u91 Z967 91),Z4356,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1636 128),Z5331,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u108 Z2472 108),Z7092,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u91 Z544 91),Z3550,(R (R Z7844 u52 52) u116 116),(R u91 Z544 91)⟩,⟨Z1157,(R (R Z4778 u8 8) u72 72),Z1157,Z1157⟩,⟨(R u101 Z1898 101),Z5656,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2740 101),Z7338,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z701,Z3749,Z701,Z701⟩,⟨(R Z1355 u89 89),(R (R Z4888 u8 8) u72 72),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u74 Z2152 74),(R (R Z6813 u21 21) u85 85),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u128 Z2893 128),(R (R Z7449 u52 52) u116 116),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3194,(R (R Z7595 u21 21) u85 85),(R u65 Z32 65)⟩,⟨(R Z827 u72 72),(R (R Z4021 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1535,Z5159,Z1535,Z1535⟩,⟨(R Z2354 u38 38),(R (R Z6978 u52 52) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨(R Z296 u72 72),Z3359,(R (R Z7737 u52 52) u116 116),(R Z296 u72 72)⟩,⟨Z1006,Z4614,Z1006,Z1006⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5398,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2529 121),Z7122,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3593,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R Z1197 u85 85),(R (R Z4802 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1957,Z5812,Z1957,Z1957⟩,⟨Z2781,Z7362,Z2781,Z2781⟩⟩,⟨⟨Z717,Z3789,Z717,Z717⟩,⟨(R u27 Z1396 27),Z4975,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2197 108),Z6840,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2933 121),Z7480,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3236 u59 59) u64 64),(R (R Z7624 u21 21) u85 85),(R u65 Z68 65)⟩,⟨Z905,Z4076,Z905,Z905⟩,⟨(R u27 Z1558 27),Z5181,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2398,Z7014,Z2398,Z2398⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z3433,(R (R Z7764 u52 52) u116 116),(R (R Z429 u10 10) u25 25)⟩,⟨(R Z1041 u116 116),Z4732,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1765,Z5431,Z1765,Z1765⟩,⟨Z2586,Z7161,Z2586,Z2586⟩⟩,⟨⟨Z618,Z3639,Z618,Z618⟩,⟨(R Z1224 u8 8),(R (R Z4831 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6723,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2807,(R (R Z7393 u52 52) u116 116),Z2807,Z2807⟩⟩,⟨⟨Z747,Z3833,Z747,Z747⟩,⟨(R u91 Z1428 91),Z5072,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2259 108),(R (R Z6878 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2974 121),Z7502,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u128 Z3296 128),Z7661,(R u65 Z127 65)⟩,⟨Z926,Z4180,Z926,Z926⟩,⟨(R u91 Z1592 91),Z5224,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2439,Z7063,Z2439,Z2439⟩⟩,⟨⟨(R u74 Z503 74),Z3475,Z7803,(R u74 Z503 74)⟩,⟨Z1135,(R (R Z4759 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u108 Z1855 108),Z5503,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2639,Z7308,Z2639,Z2639⟩⟩,⟨⟨Z670,Z3696,Z670,Z670⟩,⟨(R Z1250 u72 72),(R (R Z4858 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u121 Z2096 121),(R (R Z6775 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2845,Z7424,Z2845,Z2845⟩⟩,⟨⟨Z770,Z3874,Z770,Z770⟩,⟨(R Z1496 u89 89),Z5095,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u37 Z2281 37),Z6929,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u128 (R u108 Z3097 108) 128),Z7540,(R u128 (R u108 Z3097 108) 128),(R u128 (R u108 Z3097 108) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3175,(R (R Z7578 u21 21) u85 85),(R u65 Z20 65)⟩,⟨(R Z801 u8 8),(R (R Z3992 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1520,Z5131,Z1520,Z1520⟩,⟨Z2332,(R (R Z6960 u21 21) u85 85),Z2332,Z2332⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u128 Z3316 128),(R (R Z7708 u52 52) u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z977 91),Z4392,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1643,Z5338,Z1643,Z1643⟩,⟨Z2476,(R (R Z7098 u21 21) u85 85),Z2476,Z2476⟩⟩,⟨⟨(R u91 Z554 91),Z3566,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1169 u21 21),(R (R Z4784 u8 8) u72 72),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1903 101),Z5677,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2758,Z7343,Z2758,Z2758⟩⟩,⟨⟨Z705,Z3757,Z705,Z705⟩,⟨(R u27 Z1371 27),(R (R Z4895 u8 8) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2157 108),Z6819,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u128 Z2900 128),(R (R Z7457 u52 52) u116 116),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3198 128),(R (R Z7602 u21 21) u85 85),(R u1 Z36 1)⟩,⟨(R u65 Z866 65),(R (R Z4028 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1539,Z5164,Z1539,Z1539⟩,⟨Z2377,(R (R Z6988 u52 52) u116 116),Z2377,Z2377⟩⟩,⟨⟨(R Z321 u8 8),Z3376,Z7743,(R Z321 u8 8)⟩,⟨Z1016,Z4648,Z1016,Z1016⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5410,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2547,Z7128,Z2547,Z2547⟩⟩,⟨⟨Z596,Z3603,Z596,Z596⟩,⟨Z1201,(R (R Z4806 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u37 Z1962 37),Z5816,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2794,Z7372,Z2794,Z2794⟩⟩,⟨⟨Z726,Z3810,Z726,Z726⟩,⟨(R u27 Z1400 27),Z5038,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2205 108),Z6848,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2946,Z7486,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3245 128),Z7633,Z88⟩,⟨Z910,Z4104,Z910,Z910⟩,⟨(R u27 Z1565 27),Z5187,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2412,Z7025,Z2412,Z2412⟩⟩,⟨⟨(R u65 Z443 65),Z3441,(R (R Z7772 u52 52) u116 116),(R u65 Z443 65)⟩,⟨Z1108,(R (R Z4740 u8 8) u72 72),Z1108,Z1108⟩,⟨(R Z1789 u36 36),Z5443,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2590 u116 116),(R (R Z7167 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z642,Z3645,Z642,Z642⟩,⟨Z1228,(R (R Z4838 u8 8) u72 72),Z1228,Z1228⟩,⟨Z2054,Z6736,Z2054,Z2054⟩,⟨Z2815,Z7401,Z2815,Z2815⟩⟩,⟨⟨Z754,Z3841,Z754,Z754⟩,⟨Z1450,Z5077,Z1450,Z1450⟩,⟨(R u108 Z2264 108),Z6890,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2978 121),Z7507,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨Z141,(R u128 Z3300 128),Z7665,Z141⟩,⟨Z930,Z4252,Z930,Z930⟩,⟨Z1603,Z5264,Z1603,Z1603⟩,⟨(R (R Z2458 u44 44) u64 64),Z7071,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨(R u74 Z508 74),Z3508,Z7809,(R u74 Z508 74)⟩,⟨Z1139,(R (R Z4763 u8 8) u72 72),Z1139,Z1139⟩,⟨(R Z1867 u116 116),Z5567,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7321 u21 21) u85 85),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨Z675,Z3712,Z675,Z675⟩,⟨Z1307,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1307,Z1307⟩,⟨Z2112,Z6790,Z2112,Z2112⟩,⟨(R Z2856 u103 103),Z7429,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z774,Z3879,Z774,Z774⟩,⟨Z1501,Z5099,Z1501,Z1501⟩,⟨(R u37 Z2290 37),Z6934,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3111 57),(R (R Z7553 u52 52) u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3132 121),(R (R Z7562 u52 52) u116 116),(R u1 Z5 1)⟩,⟨Z780,Z3884,Z780,Z780⟩,⟨Z1507,Z5104,Z1507,Z1507⟩,⟨(R u101 Z2307 101),(R (R Z6942 u52 52) u116 116),(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R u128 Z3305 128),(R (R Z7678 u52 52) u116 116),(R (R Z167 u8 8) u36 36)⟩,⟨Z935,Z4314,Z935,Z935⟩,⟨(R Z1628 u64 64),Z5307,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u128 Z2464 128),Z7079,(R u128 Z2464 128),(R u128 Z2464 128)⟩⟩,⟨⟨(R u27 Z515 27),Z3530,(R (R Z7833 u52 52) u116 116),(R u27 Z515 27)⟩,⟨(R Z1144 u85 85),(R (R Z4768 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1882 37),Z5581,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 Z2712 37),(R (R Z7327 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z686,Z3719,Z686,Z686⟩,⟨(R (R Z1332 u10 10) u25 25),(R (R Z4874 u8 8) u72 72),(R (R Z1332 u10 10) u25 25),(R (R Z1332 u10 10) u25 25)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6803,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨Z2863,(R (R Z7440 u52 52) u116 116),Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3182 u64 64),(R (R Z7586 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z815,(R (R Z4004 u8 8) u72 72),Z815,Z815⟩,⟨Z1527,Z5137,Z1527,Z1527⟩,⟨Z2341,(R (R (R (R Z6967 u21 21) u52 52) u85 85) u116 116),Z2341,Z2341⟩⟩,⟨⟨Z247,Z3331,(R (R Z7723 u52 52) u116 116),Z247⟩,⟨Z989,Z4460,Z989,Z989⟩,⟨Z1649,Z5383,Z1649,Z1649⟩,⟨(R u128 Z2481 128),(R (R Z7105 u21 21) u85 85),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z565,Z3574,Z565,Z565⟩,⟨Z1182,(R (R Z4793 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u101 Z1935 101),Z5703,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2768,Z7353,Z2768,Z2768⟩⟩,⟨⟨(R u74 Z710 74),Z3776,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1381 91),Z4937,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u74 Z2162 74),(R (R Z6825 u52 52) u116 116),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2917 57),(R (R Z7464 u52 52) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3203,(R (R Z7609 u21 21) u85 85),(R u1 Z45 1)⟩,⟨Z887,(R (R Z4038 u8 8) u72 72),Z887,Z887⟩,⟨Z1546,Z5172,Z1546,Z1546⟩,⟨Z2382,Z6995,Z2382,Z2382⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3385,(R (R Z7755 u52 52) u116 116),(R (R Z348 u72 72) u103 103)⟩,⟨Z1029,Z4680,Z1029,Z1029⟩,⟨(R Z1737 u38 38),Z5418,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2563 u52 52),Z7135,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u74 Z605 74),Z3618,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1208,(R (R Z4812 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u37 Z1973 37),Z5870,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2800,(R (R Z7384 u52 52) u116 116),Z2800,Z2800⟩⟩,⟨⟨Z733,Z3817,Z733,Z733⟩,⟨(R u91 Z1421 91),Z5064,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2251 108),Z6860,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2951 57),(R (R Z7493 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3257,(R (R Z7648 u52 52) u116 116),(R u1 Z101 1)⟩,⟨Z918,Z4134,Z918,Z918⟩,⟨Z1577,Z5192,Z1577,Z1577⟩,⟨(R Z2429 u103 103),Z7034,(R Z2429 u103 103),(R Z2429 u103 103)⟩⟩,⟨⟨(R u74 Z492 74),Z3456,Z7785,(R u74 Z492 74)⟩,⟨Z1113,(R (R Z4752 u8 8) u72 72),Z1113,Z1113⟩,⟨(R Z1813 u103 103),(R Z5469 u36 36),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2606,Z7297,Z2606,Z2606⟩⟩,⟨⟨Z650,Z3668,Z650,Z650⟩,⟨Z1236,(R (R Z4847 u8 8) u72 72),Z1236,Z1236⟩,⟨(R (R Z2062 u72 72) u103 103),Z6745,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨Z2827,(R (R Z7414 u21 21) u85 85),Z2827,Z2827⟩⟩,⟨⟨Z760,Z3861,Z760,Z760⟩,⟨(R (R Z1472 u21 21) u25 25),Z5085,(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨(R u108 Z2269 108),Z6917,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2998,Z7519,Z2998,Z2998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z3143 121),(R (R Z7569 u21 21) u85 85),(R u1 Z10 1)⟩,⟨Z787,(R (R Z3976 u8 8) u72 72),Z787,Z787⟩,⟨Z1511,Z5112,Z1511,Z1511⟩,⟨(R u101 Z2316 101),Z6947,(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨(R Z188 u72 72),(R u128 Z3309 128),(R (R Z7683 u52 52) u116 116),(R Z188 u72 72)⟩,⟨(R u27 Z945 27),Z4344,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1632 u64 64),Z5316,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u128 Z2469 128),Z7086,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R u27 Z528 27),Z3542,(R (R Z7838 u52 52) u116 116),(R u27 Z528 27)⟩,⟨Z1148,(R (R Z4775 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z1891 101),Z5596,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2732 101),Z7333,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u74 Z698 74),Z3742,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u74 Z1350 74),(R (R Z4885 u8 8) u72 72),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2145 108),(R (R Z6808 u21 21) u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u128 Z2887 128),Z7445,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 Z3188 128),(R (R Z7592 u21 21) u85 85),(R u65 Z29 65)⟩,⟨(R Z824 u72 72),(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1531,(R Z5153 u36 36),Z1531,Z1531⟩,⟨(R Z2350 u38 38),Z6973,(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3351,Z7733,(R Z272 u38 38)⟩,⟨Z1000,Z4544,Z1000,Z1000⟩,⟨Z1653,Z5388,Z1653,Z1653⟩,⟨(R u121 Z2516 121),(R (R Z7114 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3579,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1194,(R (R Z4799 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u101 Z1939 101),(R Z5755 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2777 u38 38),(R (R Z7358 u52 52) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u74 Z714 74),Z3784,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4962,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2188,(R (R Z6835 u52 52) u116 116),Z2188,Z2188⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7476,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3232 u59 59) u64 64),(R (R Z7620 u21 21) u85 85),(R u65 Z65 65)⟩,⟨Z898,(R (R Z4048 u8 8) u72 72),Z898,Z898⟩,⟨Z1552,Z5177,Z1552,Z1552⟩,⟨Z2389,(R (R Z7005 u52 52) u116 116),Z2389,Z2389⟩⟩,⟨⟨Z406,Z3401,Z7760,Z406⟩,⟨(R Z1038 u116 116),Z4716,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1761,Z5424,Z1761,Z1761⟩,⟨Z2577,Z7158,Z2577,Z2577⟩⟩,⟨⟨(R u108 Z609 108),Z3633,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1216,(R (R Z4826 u8 8) u72 72),Z1216,Z1216⟩,⟨(R (R Z2032 u36 36) u38 38),Z6719,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2804,Z7389,Z2804,Z2804⟩⟩,⟨⟨Z742,Z3828,Z742,Z742⟩,⟨(R u91 Z1425 91),Z5069,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2256 108),(R (R Z6874 u52 52) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2955 57),(R (R Z7498 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 Z3293 128),Z7655,(R u65 Z118 65)⟩,⟨Z923,Z4156,Z923,Z923⟩,⟨(R u91 Z1586 91),Z5204,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2434 u103 103),Z7057,(R Z2434 u103 103),(R Z2434 u103 103)⟩⟩,⟨⟨(R u74 Z498 74),Z3469,(R (R Z7791 u52 52) u116 116),(R u74 Z498 74)⟩,⟨Z1132,(R (R Z4756 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u108 Z1849 108),Z5480,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2619 u52 52) u59 59),Z7304,(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨Z666,Z3691,Z666,Z666⟩,⟨Z1245,(R (R Z4852 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u57 Z2074 57),Z6769,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2839,(R (R (R (R Z7419 u21 21) u52 52) u85 85) u116 116),Z2839,Z2839⟩⟩,⟨⟨Z765,Z3866,Z765,Z765⟩,⟨Z1489,Z5090,Z1489,Z1489⟩,⟨(R u108 Z2275 108),Z6926,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),Z7529,(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3155,(R (R (R (R Z7574 u21 21) u52 52) u85 85) u116 116),(R u1 Z16 1)⟩,⟨Z796,(R (R Z3986 u8 8) u72 72),Z796,Z796⟩,⟨Z1515,Z5127,Z1515,Z1515⟩,⟨Z2325,(R (R Z6955 u52 52) u116 116),Z2325,Z2325⟩⟩,⟨⟨(R Z192 u72 72),(R u128 Z3313 128),(R (R Z7693 u52 52) u116 116),(R Z192 u72 72)⟩,⟨(R u91 Z970 91),Z4360,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1640,Z5333,Z1640,Z1640⟩,⟨(R u128 (R u108 Z2473 108) 128),(R (R Z7095 u21 21) u85 85),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩,⟨⟨(R u91 Z546 91),Z3551,Z7846,(R u91 Z546 91)⟩,⟨Z1158,(R (R Z4780 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u101 Z1899 101),Z5661,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2753,(R (R Z7339 u52 52) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u74 Z702 74),Z3750,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1363 27),(R (R Z4890 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2154 108),(R (R (R (R Z6814 u21 21) u52 52) u85 85) u116 116),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u128 Z2894 128),Z7450,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 Z3195 128),(R (R Z7599 u21 21) u85 85),(R u65 Z33 65)⟩,⟨(R Z828 u72 72),(R (R Z4022 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1536,Z5161,Z1536,Z1536⟩,⟨(R Z2355 u38 38),Z6979,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨(R Z297 u72 72),Z3372,Z7738,(R Z297 u72 72)⟩,⟨(R Z1011 u52 52),Z4616,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5399,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2532 121),Z7123,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u74 Z592 74),Z3596,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1198 u85 85),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1959 37),Z5813,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2784,Z7365,Z2784,Z2784⟩⟩,⟨⟨Z721,Z3791,Z721,Z721⟩,⟨(R u27 Z1397 27),Z4976,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2198 108),Z6842,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2939 121),Z7481,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u128 Z3239 128),(R (R Z7625 u21 21) u85 85),(R u74 (R u65 Z69 65) 74)⟩,⟨Z906,Z4080,Z906,Z906⟩,⟨(R u27 Z1559 27),Z5182,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2401,Z7022,Z2401,Z2401⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3434,Z7766,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1095,(R (R Z4733 u8 8) u72 72),Z1095,Z1095⟩,⟨(R Z1786 u36 36),Z5432,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2587,(R (R Z7163 u52 52) u116 116),Z2587,Z2587⟩⟩,⟨⟨Z619,Z3641,Z619,Z619⟩,⟨(R Z1225 u8 8),(R (R Z4832 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6725,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2810,Z7395,Z2810,Z2810⟩⟩,⟨⟨Z751,Z3835,Z751,Z751⟩,⟨(R u91 Z1429 91),Z5073,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2260 108),(R (R Z6879 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2975 121),Z7503,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u128 Z3297 128),Z7662,(R u65 Z129 65)⟩,⟨Z927,Z4188,Z927,Z927⟩,⟨(R u91 Z1596 91),Z5226,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2444,(R (R Z7064 u52 52) u116 116),Z2444,Z2444⟩⟩,⟨⟨(R u74 Z504 74),Z3489,(R (R Z7804 u52 52) u116 116),(R u74 Z504 74)⟩,⟨Z1136,(R (R Z4760 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1857,Z5508,Z1857,Z1857⟩,⟨(R (R Z2641 u116 116) u123 123),Z7312,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨Z671,Z3707,Z671,Z671⟩,⟨(R Z1251 u72 72),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2102 121),Z6776,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2850,Z7425,Z2850,Z2850⟩⟩,⟨⟨Z771,Z3875,Z771,Z771⟩,⟨(R (R Z1498 u85 85) u89 89),Z5096,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u37 Z2284 37),Z6930,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3105,Z7541,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3178,(R (R Z7579 u21 21) u85 85),(R u65 Z21 65)⟩,⟨(R Z803 u8 8),(R (R Z3996 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1521,Z5132,Z1521,Z1521⟩,⟨Z2333,(R (R Z6961 u21 21) u85 85),Z2333,Z2333⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3317,Z7718,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z979 91),Z4396,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1644,Z5354,Z1644,Z1644⟩,⟨(R u128 Z2477 128),(R (R Z7101 u21 21) u85 85),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u91 Z555 91),Z3568,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1170 u21 21),(R (R Z4785 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R u101 Z1904 101) u103 103),Z5678,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2760,Z7344,Z2760,Z2760⟩⟩,⟨⟨Z706,Z3758,Z706,Z706⟩,⟨(R u27 Z1372 27),(R (R Z4896 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6820,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨Z2901,Z7458,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z3199 128),(R (R Z7603 u21 21) u85 85),(R u1 Z38 1)⟩,⟨(R u65 Z872 65),(R (R Z4032 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1542,Z5165,Z1542,Z1542⟩,⟨Z2378,Z6989,Z2378,Z2378⟩⟩,⟨⟨(R Z322 u8 8),Z3378,(R (R Z7744 u52 52) u116 116),(R Z322 u8 8)⟩,⟨Z1018,Z4656,Z1018,Z1018⟩,⟨Z1712,Z5411,Z1712,Z1712⟩,⟨Z2551,Z7131,Z2551,Z2551⟩⟩,⟨⟨(R u108 Z600 108),Z3608,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1202,(R (R Z4807 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u37 Z1969 37),Z5847,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2796,(R (R Z7373 u52 52) u116 116),Z2796,Z2796⟩⟩,⟨⟨Z727,Z3811,Z727,Z727⟩,⟨(R u27 Z1401 27),Z5039,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2207,(R (R Z6852 u52 52) u116 116),Z2207,Z2207⟩,⟨(R u57 Z2947 57),(R (R Z7489 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 Z3246 128),(R (R Z7639 u52 52) u116 116),(R u1 Z89 1)⟩,⟨Z911,Z4112,Z911,Z911⟩,⟨(R u27 Z1566 27),Z5188,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2415,(R (R Z7027 u52 52) u116 116),Z2415,Z2415⟩⟩,⟨⟨(R u65 Z450 65),Z3443,Z7773,(R u65 Z450 65)⟩,⟨Z1109,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1109,Z1109⟩,⟨Z1791,Z5452,Z1791,Z1791⟩,⟨(R Z2591 u116 116),(R (R Z7168 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z643,Z3649,Z643,Z643⟩,⟨Z1229,(R (R (R Z4839 u8 8) u36 36) u72 72),Z1229,Z1229⟩,⟨(R Z2058 u103 103),Z6737,(R Z2058 u103 103),(R Z2058 u103 103)⟩,⟨Z2817,(R (R Z7407 u52 52) u116 116),Z2817,Z2817⟩⟩,⟨⟨Z755,Z3854,Z755,Z755⟩,⟨Z1457,Z5079,Z1457,Z1457⟩,⟨(R u108 Z2265 108),Z6896,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2979 121),Z7509,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R u128 Z3301 128),Z7673,(R Z162 u8 8)⟩,⟨Z931,Z4254,Z931,Z931⟩,⟨Z1606,Z5281,Z1606,Z1606⟩,⟨(R (R Z2460 u44 44) u64 64),Z7072,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨(R u74 Z509 74),Z3509,Z7810,(R u74 Z509 74)⟩,⟨Z1140,(R (R Z4764 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u37 Z1878 37),Z5568,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2646 u123 123),(R (R Z7322 u21 21) u85 85),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z679,Z3713,Z679,Z679⟩,⟨(R (R Z1328 u10 10) u25 25),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨Z2117,(R (R Z6793 u21 21) u85 85),Z2117,Z2117⟩,⟨(R Z2857 u103 103),(R (R Z7430 u52 52) u116 116),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z775,Z3880,Z775,Z775⟩,⟨Z1502,Z5100,Z1502,Z1502⟩,⟨(R u37 Z2291 37),Z6935,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3112 57),Z7554,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z3136 121),Z7564,(R u1 Z6 1)⟩,⟨Z781,Z3885,Z781,Z781⟩,⟨Z1508,Z5106,Z1508,Z1508⟩,⟨(R u101 Z2310 101),Z6943,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨Z176,(R u128 Z3306 128),Z7679,Z176⟩,⟨Z936,Z4320,Z936,Z936⟩,⟨(R Z1629 u64 64),Z5308,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u108 Z2466 108),Z7080,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u27 Z518 27),Z3536,Z7834,(R u27 Z518 27)⟩,⟨(R Z1145 u85 85),(R (R Z4769 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1885 37),Z5584,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2714 37),(R (R (R (R Z7328 u21 21) u52 52) u85 85) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z687,Z3721,Z687,Z687⟩,⟨Z1344,(R (R Z4876 u8 8) u72 72),Z1344,Z1344⟩,⟨(R (R Z2141 u10 10) u44 44),Z6804,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨Z2869,Z7441,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3184 u64 64),(R (R Z7588 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z816,(R (R Z4006 u8 8) u72 72),Z816,Z816⟩,⟨Z1528,Z5144,Z1528,Z1528⟩,⟨Z2342,(R (R Z6968 u21 21) u85 85),Z2342,Z2342⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3337,(R (R Z7727 u52 52) u116 116),(R (R Z269 u8 8) u38 38)⟩,⟨Z990,Z4524,Z990,Z990⟩,⟨(R u128 Z1650 128),Z5385,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u57 Z2490 57),Z7108,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z570,Z3575,Z570,Z570⟩,⟨Z1183,(R (R Z4795 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u101 Z1936 101),Z5704,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2771,Z7354,Z2771,Z2771⟩⟩,⟨⟨Z711,Z3778,Z711,Z711⟩,⟨(R u91 Z1387 91),Z4952,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u74 Z2163 74),Z6826,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2923 57),Z7466,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3204,(R (R Z7610 u21 21) u85 85),(R u65 Z62 65)⟩,⟨Z890,(R (R Z4040 u8 8) u72 72),Z890,Z890⟩,⟨Z1548,Z5174,Z1548,Z1548⟩,⟨Z2383,(R (R Z6997 u52 52) u116 116),Z2383,Z2383⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3386,Z7756,(R (R Z349 u72 72) u103 103)⟩,⟨Z1032,Z4684,Z1032,Z1032⟩,⟨Z1752,Z5419,Z1752,Z1752⟩,⟨(R Z2565 u52 52),Z7137,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z3619,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1210,(R (R Z4815 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u37 Z1974 37),Z5871,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2801,Z7385,Z2801,Z2801⟩⟩,⟨⟨Z735,Z3818,Z735,Z735⟩,⟨(R u91 Z1422 91),Z5065,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2252 108),(R (R Z6870 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2952 57),(R (R Z7495 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3263 u123 123),Z7649,(R u65 Z115 65)⟩,⟨Z920,Z4136,Z920,Z920⟩,⟨(R u91 Z1580 91),Z5194,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2430 u103 103),Z7054,(R Z2430 u103 103),(R Z2430 u103 103)⟩⟩,⟨⟨(R u74 Z495 74),Z3463,(R (R Z7787 u52 52) u116 116),(R u74 Z495 74)⟩,⟨Z1114,(R (R Z4753 u8 8) u72 72),Z1114,Z1114⟩,⟨(R Z1814 u103 103),(R Z5471 u36 36),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2613,Z7299,Z2613,Z2613⟩⟩,⟨⟨Z656,Z3670,Z656,Z656⟩,⟨Z1238,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1238,Z1238⟩,⟨Z2064,Z6746,Z2064,Z2064⟩,⟨Z2829,(R (R Z7415 u21 21) u85 85),Z2829,Z2829⟩⟩,⟨⟨Z761,Z3862,Z761,Z761⟩,⟨Z1476,Z5086,Z1476,Z1476⟩,⟨(R u108 Z2271 108),(R (R Z6919 u21 21) u85 85),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3052,Z7522,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3144 121),(R (R Z7570 u21 21) u85 85),(R u1 Z11 1)⟩,⟨Z789,(R (R Z3978 u8 8) u72 72),Z789,Z789⟩,⟨Z1512,Z5113,Z1512,Z1512⟩,⟨(R u101 Z2317 101),Z6948,(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨(R Z189 u72 72),(R u128 Z3310 128),Z7685,(R Z189 u72 72)⟩,⟨(R u27 Z954 27),Z4348,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1634,Z5318,Z1634,Z1634⟩,⟨Z2470,Z7090,Z2470,Z2470⟩⟩,⟨⟨(R u27 Z531 27),Z3545,Z7840,(R u27 Z531 27)⟩,⟨Z1154,(R (R Z4776 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u101 Z1892 101),Z5606,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2734 101),Z7335,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z699,Z3743,Z699,Z699⟩,⟨(R u74 Z1352 74),(R (R Z4886 u8 8) u72 72),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R Z6810 u21 21) u85 85),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨Z2888,Z7447,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3192,(R (R (R (R Z7593 u21 21) u52 52) u85 85) u116 116),(R u65 Z30 65)⟩,⟨(R Z825 u72 72),(R (R Z4016 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1533,(R Z5155 u36 36),Z1533,Z1533⟩,⟨(R Z2351 u38 38),Z6976,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R Z294 u72 72),Z3352,Z7735,(R Z294 u72 72)⟩,⟨Z1001,(R Z4573 u36 36),Z1001,Z1001⟩,⟨Z1659,Z5389,Z1659,Z1659⟩,⟨(R u121 Z2519 121),Z7115,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3589,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1195 u85 85),(R (R Z4800 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1940 101),(R Z5777 u36 36),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2778 u38 38),Z7359,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z715 74),Z3786,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1394,Z4966,Z1394,Z1394⟩,⟨(R (R Z2193 u44 44) u59 59),Z6837,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z2931 121),Z7477,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z3233 u59 59) u64 64),(R (R Z7621 u21 21) u85 85),(R u74 (R u65 Z66 65) 74)⟩,⟨Z901,Z4056,Z901,Z901⟩,⟨Z1553,Z5179,Z1553,Z1553⟩,⟨Z2392,Z7010,Z2392,Z2392⟩⟩,⟨⟨(R u1 Z417 1),Z3403,Z7761,(R u1 Z417 1)⟩,⟨(R Z1039 u116 116),Z4728,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1762,Z5427,Z1762,Z1762⟩,⟨Z2584,(R (R Z7159 u52 52) u116 116),Z2584,Z2584⟩⟩,⟨⟨(R u108 Z610 108),Z3635,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1219,(R (R Z4827 u8 8) u72 72),Z1219,Z1219⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6721,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2805,Z7390,Z2805,Z2805⟩⟩,⟨⟨Z744,Z3829,Z744,Z744⟩,⟨(R u91 Z1426 91),Z5070,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2257 108),Z6875,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2956 57),(R (R Z7499 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 Z3294 128),(R (R Z7656 u52 52) u116 116),(R u65 Z125 65)⟩,⟨Z924,Z4172,Z924,Z924⟩,⟨(R u91 Z1590 91),Z5205,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2435,Z7058,Z2435,Z2435⟩⟩,⟨⟨(R u74 Z499 74),Z3470,(R (R Z7792 u52 52) u116 116),(R u74 Z499 74)⟩,⟨Z1133,(R (R Z4757 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1851,Z5490,Z1851,Z1851⟩,⟨Z2632,Z7305,Z2632,Z2632⟩⟩,⟨⟨Z668,Z3692,Z668,Z668⟩,⟨(R Z1248 u72 72),(R (R Z4855 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2076 57),Z6771,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2841,(R (R Z7420 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨Z766,Z3868,Z766,Z766⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5092 u36 36),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2276,Z6927,Z2276,Z2276⟩,⟨(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R (R Z7535 u52 52) u116 116),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3158,(R (R Z7575 u21 21) u85 85),(R u1 Z18 1)⟩,⟨(R Z798 u8 8),(R (R Z3988 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1516,(R Z5128 u36 36),Z1516,Z1516⟩,⟨Z2329,Z6956,Z2329,Z2329⟩⟩,⟨⟨(R Z193 u72 72),(R u128 Z3314 128),Z7695,(R Z193 u72 72)⟩,⟨(R u91 Z971 91),Z4364,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1641 128),Z5335,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u108 Z2474 108),(R (R Z7096 u21 21) u85 85),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u91 Z548 91),Z3563,(R (R Z7849 u52 52) u116 116),(R u91 Z548 91)⟩,⟨Z1167,(R (R Z4781 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u101 Z1901 101),(R Z5670 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2755,Z7340,Z2755,Z2755⟩⟩,⟨⟨(R u74 Z703 74),Z3754,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1364 27),(R (R Z4891 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2155 108),(R (R Z6815 u21 21) u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2895,Z7451,Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3196 128),(R (R Z7600 u21 21) u85 85),(R u65 Z34 65)⟩,⟨(R Z829 u72 72),(R (R Z4023 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1537,Z5162,Z1537,Z1537⟩,⟨Z2374,Z6982,Z2374,Z2374⟩⟩,⟨⟨Z298,Z3373,Z7739,Z298⟩,⟨(R Z1013 u52 52),Z4624,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5401,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2537,(R (R Z7124 u52 52) u116 116),Z2537,Z2537⟩⟩,⟨⟨(R u74 Z593 74),Z3599,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1199,(R (R Z4804 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u37 Z1960 37),Z5814,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2790,(R (R Z7366 u52 52) u116 116),Z2790,Z2790⟩⟩,⟨⟨Z724,Z3792,Z724,Z724⟩,⟨(R u27 Z1398 27),Z4978,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2201 108),(R (R Z6844 u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2942 121),(R (R Z7483 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R u128 Z3240 128),(R (R (R (R Z7627 u21 21) u52 52) u85 85) u116 116),(R u74 (R u65 Z70 65) 74)⟩,⟨Z908,Z4092,Z908,Z908⟩,⟨(R u27 Z1560 27),Z5184,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2404,(R (R Z7023 u52 52) u116 116),Z2404,Z2404⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3437,Z7770,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1106,(R (R Z4735 u8 8) u72 72),Z1106,Z1106⟩,⟨(R Z1787 u36 36),Z5439,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2588 u116 116),Z7164,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z621,Z3642,Z621,Z621⟩,⟨(R Z1226 u8 8),(R (R Z4834 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2049,(R (R Z6727 u52 52) u116 116),Z2049,Z2049⟩,⟨Z2811,(R (R Z7398 u21 21) u85 85),Z2811,Z2811⟩⟩,⟨⟨Z752,Z3839,Z752,Z752⟩,⟨(R u91 Z1430 91),Z5074,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2262 108),Z6886,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2976 121),Z7504,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u128 Z3298 128),(R (R Z7663 u52 52) u116 116),(R u65 Z130 65)⟩,⟨Z928,Z4196,Z928,Z928⟩,⟨(R u91 Z1597 91),Z5231,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2450,Z7066,Z2450,Z2450⟩⟩,⟨⟨(R u74 Z506 74),Z3491,Z7805,(R u74 Z506 74)⟩,⟨Z1137,(R (R Z4761 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u108 Z1859 108),Z5514,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2642 u116 116) u123 123),Z7314,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨Z673,Z3708,Z673,Z673⟩,⟨(R Z1252 u72 72),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2106 121),Z6777,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2853 u103 103),Z7426,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z772,Z3876,Z772,Z772⟩,⟨(R (R Z1499 u85 85) u89 89),Z5097,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u37 Z2285 37),Z6932,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3106 57),(R (R Z7542 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3179 u64 64),(R (R Z7582 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z806,(R (R Z3998 u8 8) u72 72),Z806,Z806⟩,⟨Z1524,Z5134,Z1524,Z1524⟩,⟨Z2335,(R (R Z6962 u21 21) u85 85),Z2335,Z2335⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3319,(R (R Z7719 u52 52) u116 116),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z980 91),Z4406,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1646,Z5359,Z1646,Z1646⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z7102 u21 21) u85 85),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨(R u91 Z557 91),Z3569,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1174 u21 21),(R (R Z4788 u8 8) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1932 101),Z5679,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2762,Z7347,Z2762,Z2762⟩⟩,⟨⟨Z707,Z3762,Z707,Z707⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4898 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6821,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u128 Z2905 128),Z7459,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z3200 128),(R (R Z7606 u21 21) u85 85),(R u1 Z39 1)⟩,⟨(R (R Z878 u85 85) u89 89),(R (R Z4033 u8 8) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1543,Z5169,Z1543,Z1543⟩,⟨Z2379,Z6990,Z2379,Z2379⟩⟩,⟨⟨(R Z323 u8 8),Z3380,Z7745,(R Z323 u8 8)⟩,⟨Z1021,Z4657,Z1021,Z1021⟩,⟨(R (R Z1733 u36 36) u38 38),Z5415,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2558,Z7132,Z2558,Z2558⟩⟩,⟨⟨(R u74 Z602 74),Z3613,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1203,(R (R Z4809 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u37 Z1970 37),Z5866,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2797,Z7374,Z2797,Z2797⟩⟩,⟨⟨Z728,Z3813,Z728,Z728⟩,⟨(R u27 Z1402 27),Z5058,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2214,Z6857,Z2214,Z2214⟩,⟨(R u57 Z2948 57),(R (R Z7490 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 Z3247 128),Z7640,(R u1 Z91 1)⟩,⟨Z913,Z4120,Z913,Z913⟩,⟨(R u27 Z1570 27),Z5189,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2418,Z7029,Z2418,Z2418⟩⟩,⟨⟨(R u74 Z486 74),Z3446,Z7774,(R u74 Z486 74)⟩,⟨Z1110,(R (R Z4747 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1799,(R Z5454 u36 36),Z1799,Z1799⟩,⟨Z2592,Z7170,Z2592,Z2592⟩⟩,⟨⟨Z645,Z3651,Z645,Z645⟩,⟨Z1231,(R (R Z4842 u8 8) u72 72),Z1231,Z1231⟩,⟨(R (R Z2059 u72 72) u103 103),Z6738,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨Z2819,(R (R Z7411 u21 21) u85 85),Z2819,Z2819⟩⟩,⟨⟨Z757,Z3858,Z757,Z757⟩,⟨(R (R Z1468 u21 21) u25 25),Z5081,(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,⟨(R u108 Z2266 108),(R (R Z6897 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2980 121),Z7510,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R u128 Z3302 128),(R (R Z7674 u52 52) u116 116),(R (R Z163 u8 8) u36 36)⟩,⟨Z932,Z4256,Z932,Z932⟩,⟨Z1614,Z5282,Z1614,Z1614⟩,⟨(R (R Z2461 u44 44) u64 64),Z7076,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨(R u74 Z510 74),Z3510,(R (R Z7812 u52 52) u116 116),(R u74 Z510 74)⟩,⟨Z1141,(R (R Z4765 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u37 Z1879 37),Z5569,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2700,(R (R Z7323 u21 21) u85 85),Z2700,Z2700⟩⟩,⟨⟨Z680,Z3715,Z680,Z680⟩,⟨(R Z1329 u25 25),(R (R Z4869 u8 8) u72 72),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2122,Z6794,Z2122,Z2122⟩,⟨(R Z2858 u103 103),Z7431,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z776,Z3881,Z776,Z776⟩,⟨Z1503,Z5101,Z1503,Z1503⟩,⟨(R u37 Z2294 37),Z6936,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3117 57),Z7555,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38183 ok38183)
