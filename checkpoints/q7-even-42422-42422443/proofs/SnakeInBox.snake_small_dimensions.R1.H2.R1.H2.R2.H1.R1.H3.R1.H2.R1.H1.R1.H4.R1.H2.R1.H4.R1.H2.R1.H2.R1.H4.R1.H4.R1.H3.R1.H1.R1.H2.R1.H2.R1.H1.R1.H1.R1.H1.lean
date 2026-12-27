import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s14470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 127557845188696) (lf 57349) (lf 57349)) (lf 12416622745) (lf 16040943787) (lf 878287699444989976)) (node (lf 117110136316053) (lf 48933166964745) (lf 16980549845) (lf 1035935129162006586)) (node (lf 10625756967207516225564) (lf 66526963769429) (lf 70927023743073) (lf 8855337967672552390696)) (node (lf 128655344124075) (lf 17248821409) (lf 3162411) (lf 108861583835156))) (node (node (lf 2483200005) (lf 4362592303) (lf 1648386740367253550) (lf 878294296917508126)) (node (lf 84628054252196339615170568) (lf 1794243) (lf 1153058410180968664) (lf 1026930679290298440)) (node (lf 15235113123) (lf 136904298930389) (lf 141304358969585) (lf 9372026958916594040896)) (node (lf 8781505959783715618958) (lf 16443547813) (lf 3408193) (lf 9445732849527552720922))) (node (node (lf 9740205152082650513412) (lf 17114325167) (lf 7584211049) (lf 1026927928699289640)) (node (lf 981886983818403986) (lf 12544308436063486623764) (lf 16846119099) (lf 1144031966183538774)) (node (lf 1368103) (lf 138553499271380) (lf 3162371) (lf 118756383326216)) (node (lf 132503030849705) (lf 66528037642343) (lf 3211615) (lf 108862657576996))) (node (node (lf 13892968591) (lf 1728707) (lf 2056437) (lf 139651063988268)) (node (lf 122606352326811) (lf 999917878962176198) (lf 141304358985951) (lf 1144046259834699888)) (node (lf 89464347826477860678582280) (lf 9371954918371161129118) (lf 3293455) (lf 122055320911886)) (node (lf 1515671) (lf 128108608430249) (lf 3408249) (lf 108863462883376)))) (node (node (node (node (lf 1204357) (lf 130856782774366) (lf 1204357) (lf 1204357)) (lf 16711688377) (lf 16980517093) (lf 900827138058944536)) (node (lf 5838725143) (lf 7047028745) (lf 16443416757) (lf 900827140743299136)) (node (lf 15100813471) (lf 66526426865689) (lf 70926889590881) (lf 1144019866924613676)) (node (lf 1433647) (lf 6913024035) (lf 3178801) (lf 130851816718356))) (node (node (lf 1220741) (lf 8523341883) (lf 140203907735727) (lf 1116999920575774750)) (node (lf 119309428007049) (lf 14966972615) (lf 1153058409375531192) (lf 1135017070347386952)) (node (lf 29140078370853) (lf 123709622395033) (lf 141304358904001) (lf 81372987424776)) (node (lf 35737416622121) (lf 131407277777123) (lf 3227975) (lf 96767761055776))) (node (node (lf 13490135177) (lf 35738356162593) (lf 8657969257) (lf 1135014319756378152)) (node (lf 10537361557) (lf 1098997070630109332) (lf 17249050875) (lf 1135030264486920288)) (node (lf 6912598055) (lf 69825498701911) (lf 3514795) (lf 140746616209416)) (node (lf 16174817457) (lf 57731273269289) (lf 3514795) (lf 130852890460196))) (node (node (lf 1450127) (lf 1468220762355195910) (lf 2007157) (lf 954870335063883822)) (node (lf 7010483411371519295630) (lf 999917328870719638) (lf 1153061709118554302) (lf 1080947480969183256)) (node (lf 128105521160357) (lf 53332690018337) (lf 3162395) (lf 8560262105793049591822)) (node (lf 104465954029718) (lf 136904835899593) (lf 3506553) (lf 130853695766576)))) (node (node (node (node (lf 1597575) (lf 8560289168072744091736) (lf 1597575) (lf 1597575)) (lf 9150449853405299277976) (lf 16913350884) (lf 1080971123154092056)) (node (lf 14429708439) (lf 128107668906121) (lf 70926621024313) (lf 1035935129564659776)) (node (lf 15101075617) (lf 119311441764553) (lf 70926889394241) (lf 7379562416274619760686)) (node (lf 61026049810447) (lf 8634112179769926238370) (lf 3359031) (lf 93468823470106))) (node (node (lf 4764852231) (lf 12953575611) (lf 140203773255855) (lf 878297596123529256)) (node (lf 7969822190145161560200) (lf 14966972559) (lf 8523833403) (lf 1035944475614822484)) (node (lf 55528894341157) (lf 1827035) (lf 141303956250849) (lf 8559982879317617229832)) (node (lf 62125695672361) (lf 1071984270166999238) (lf 3211601) (lf 118757993938976))) (node (node (lf 1278084) (lf 11806492703664705568800) (lf 16175194345) (lf 107215269134380)) (node (lf 1286293) (lf 12617996333166656897046) (lf 2105597) (lf 1117018065000661092)) (node (lf 15503581351) (lf 1576312652513853470) (lf 3211529) (lf 84671925010446)) (node (lf 134702591025317) (lf 66527500738601) (lf 3260783) (lf 108863060230186))) (node (node (lf 96767761825928) (lf 7896134315035445444742) (lf 8389566565) (lf 878307492533633076)) (node (lf 1318945) (lf 66526426882133) (lf 2105473) (lf 8855337958876459368472)) (node (lf 8560081976655523119240) (lf 6510288929) (lf 3490079) (lf 8781343814799604269076)) (node (lf 8120639541) (lf 132506789159081) (lf 3391869) (lf 1818718)))) (node (node (node (lf 873787397950718084) (lf 137451705688234) (lf 62129856897071) (lf 900827138327379996)) (node (lf 31337759285257) (lf 127557845983368) (lf 13872496542763149099064) (lf 1144021520621748288)) (node (lf 11208532131) (lf 123709622509721) (lf 141304359002361) (lf 9150449847353957941294)) (node (lf 131403384971407) (lf 15369789605) (lf 3506487) (lf 122056126218266))) (node (node (lf 13356032135) (lf 12819325103) (lf 9372026984762365821102) (lf 900827139132686376)) (node (lf 1270046982769172498) (lf 5839167571) (lf 17114816747) (lf 1008923977362178134)) (node (lf 1026919682362613922) (lf 16846151899) (lf 9482770506747171700960) (lf 96766150443016)) (node (lf 11216124835161333678120) (lf 1908841) (lf 3391829) (lf 140748226822176))) (node (node (lf 148437157003279) (lf 1153027620231053472) (lf 17248952553) (lf 126456924258348)) (node (lf 52229017165839) (lf 122610110881991) (lf 14093889002893577404510) (lf 1135033563021803622)) (node (lf 57727112224777) (lf 140202699579551) (lf 3162383) (lf 93468018163726)) (node (lf 466967) (lf 136904835916005) (lf 3457393) (lf 130853293113386))) (node (node (lf 945840594210685075) (lf 1646665) (lf 16712114405) (lf 1080971125033140276)) (node (lf 53330676293663) (lf 66526426882121) (lf 70927023841345) (lf 8855337962174994251806)) (node (lf 32438747504683) (lf 15101321377) (lf 3326241) (lf 96766955749396)) (node (lf 8120639529) (lf 1958123) (lf 3408255) (lf 118760544075846))))) (node (node (node (node (node (lf 155655) (lf 130856380121176) (lf 155655) (lf 155655)) (lf 16711622837) (lf 15772442795) (lf 878294296514854936)) (node (lf 7822230218758660702340) (lf 57729259986953) (lf 16980549813) (lf 1080971125435793466)) (node (lf 10625756967207516225560) (lf 53332287332377) (lf 70927023743041) (lf 1008901980485435436)) (node (lf 128655344099490) (lf 141302345441441) (lf 3195179) (lf 118757188632596))) (node (node (lf 1122437) (lf 4362592287) (lf 13503584177088541540398) (lf 900827138461597726)) (node (lf 84628054252200188107210760) (lf 1925315) (lf 1153058410180968632) (lf 1035937878545055816)) (node (lf 1017906985415508131) (lf 136903762026697) (lf 141304358969569) (lf 9372026976508780085344)) (node (lf 1450033) (lf 1099005867797004452) (lf 3440961) (lf 8781695098869074690074))) (node (node (lf 9740205152083657170950) (lf 17114325151) (lf 62129856913457) (lf 1035935127954047016)) (node (lf 1286173) (lf 14564368595) (lf 1711438235534573684) (lf 1035951072684589152)) (node (lf 3154452519) (lf 123159933780124) (lf 3195139) (lf 122054918258696)) (node (lf 12953460911) (lf 62129454243881) (lf 3277151) (lf 118758262374436))) (node (node (lf 927837191354310790) (lf 1859779) (lf 2056419) (lf 878300895061114926)) (node (lf 105014032031887) (lf 999917878962176150) (lf 141304358887647) (lf 1135043458626453624)) (node (lf 92919941079177) (lf 9371954918370892693662) (lf 3326223) (lf 127552879132686)) (node (lf 1564839) (lf 136905372803301) (lf 3424633) (lf 118759067680816)))) (node (node (node (node (lf 1335429) (lf 140752387571806) (lf 1335429) (lf 1335429)) (lf 12416524441) (lf 138554573144292) (lf 954870333587488792)) (node (lf 10671562903) (lf 128107668906183) (lf 2039929) (lf 954870336271843392)) (node (lf 12953329821) (lf 66526963769417) (lf 70926889590849) (lf 1135043453861691436)) (node (lf 26941189349391) (lf 15504023779) (lf 3309873) (lf 140747421515796))) (node (node (lf 1351813) (lf 4228243487) (lf 132507191861423) (lf 1135014319085289502)) (node (lf 6789122479188201341064) (lf 16040714439) (lf 2056315) (lf 1144024269602144328)) (node (lf 24741763391493) (lf 136904298930329) (lf 141304224751857) (lf 81372987424776)) (node (lf 62125695688745) (lf 128108608643271) (lf 3293511) (lf 1310752))) (node (node (lf 13490266249) (lf 70922862583857) (lf 7584161841) (lf 1144021519011135528)) (node (lf 1286299) (lf 1761367) (lf 2072827) (lf 1144037463741677664)) (node (lf 11745435815) (lf 69825498701855) (lf 3547567) (lf 9445732839631948070920)) (node (lf 1080969475564880040) (lf 66528037642341) (lf 3375461) (lf 140748495257636))) (node (node (lf 1319049) (lf 1468229558448218118) (lf 8389599349) (lf 1008913530592428078)) (node (lf 8191075032088930599054) (lf 1777753) (lf 1153061709118423230) (lf 9150395792063801491480)) (node (lf 128104447385737) (lf 8657838175) (lf 3195163) (lf 6051225691885624573972)) (node (lf 1515577) (lf 136904835899561) (lf 3539321) (lf 140749300564016)))) (node (node (node (node (lf 1335443) (lf 9445804944504986124382) (lf 1335443) (lf 1335443)) (lf 1531963) (lf 16913400036) (lf 1116999920173121560)) (node (lf 14429642887) (lf 127557845983430) (lf 13872528070710125199448) (lf 1080971125838446656)) (node (lf 8265006124671624773784) (lf 119311441764505) (lf 70926621089889) (lf 7822284274044454305838)) (node (lf 131403519221931) (lf 1876069) (lf 3408183) (lf 96767358402586))) (node (node (lf 13355786375) (lf 12953575599) (lf 9372026984762366017742) (lf 878300894658461736)) (node (lf 32437673631771) (lf 16040714383) (lf 17114833147) (lf 1080980471888609364)) (node (lf 88255274378863047984037892) (lf 1794259) (lf 141303956250817) (lf 90169080578056)) (node (lf 62126769446953) (lf 1071984270166999206) (lf 3244369) (lf 122056528871456))) (node (node (lf 1171471) (lf 869299194036617376) (lf 17248952559) (lf 109964249595948)) (node (lf 1302559) (lf 12617996333166656798742) (lf 2072821) (lf 1144039662764933220)) (node (lf 1384489) (lf 1576329145255452702) (lf 3227913) (lf 84671925010446)) (node (lf 134152768102564) (lf 57731139051561) (lf 3285391) (lf 118758665027626))) (node (node (lf 1204243) (lf 8486430125394151096454) (lf 8389566549) (lf 900827139937992756)) (node (lf 18144022470681) (lf 48934106603545) (lf 70927023841401) (lf 9372026936926361485336)) (node (lf 8560118009301034123400) (lf 8657838113) (lf 3178785) (lf 87970862596116)) (node (lf 4362543145) (lf 9150666052579048063144) (lf 3416479) (lf 1900648)))) (node (node (node (lf 1089541) (lf 137451705688218) (lf 69826572574767) (lf 1080971123422527516)) (node (lf 48929945329673) (lf 1695939) (lf 13872528070709319761976) (lf 954873085252239432)) (node (lf 11476967587) (lf 136903762043081) (lf 141304359002353) (lf 8412724199592309817390)) (node (lf 8781505959783715651750) (lf 16443580645) (lf 3359035) (lf 127553684439066))) (node (node (lf 1122313) (lf 12819325087) (lf 9372026984762097385646) (lf 954870334661230632)) (node (lf 120409073901723) (lf 14430134419) (lf 17114816731) (lf 1035945575126450262)) (node (lf 1026913085091496068) (lf 14967070875) (lf 9482770506747171700928) (lf 1114120)) (node (lf 11216124835161333661736) (lf 66527500755045) (lf 3359063) (lf 93469494558756))) (node (node (lf 11745222791) (lf 9445602264933327044768) (lf 16175145137) (lf 131954482479148)) (node (lf 34636696870927) (lf 119311441649815) (lf 14093889002893577404478) (lf 1144040762276560998)) (node (lf 57727649128457) (lf 9371954918371161194702) (lf 3211535) (lf 96766553096206)) (node (lf 1396149973103722518) (lf 128108608659657) (lf 3482023) (lf 140748897910826))) (node (node (lf 46732801155093) (lf 5973286983) (lf 16712114389) (lf 1116999922052169780)) (node (lf 53330676293661) (lf 48934106505241) (lf 70927023808625) (lf 9372026940224896368670)) (node (lf 1342097980676988962) (lf 141302345490649) (lf 3457315) (lf 7969786154746709934100)) (node (lf 8120639513) (lf 1925347) (lf 3441023) (lf 127556637229126))))) (node (node (node (node (node (lf 1161947396767268868) (lf 140751984918616) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 12953526441) (lf 16846250155) (lf 107212584615960)) (node (lf 2080579607) (lf 7047159881) (lf 16443547861) (lf 1116999922454822970)) (node (lf 10625756967207516209176) (lf 66526426865737) (lf 70927023611969) (lf 1116998268757737516)) (node (lf 1053944579064422562) (lf 1153045214564909216) (lf 3309867) (lf 122055723565076))) (node (node (lf 10000343173) (lf 8523358271) (lf 140203907735783) (lf 1035935127282958366)) (node (lf 119307280507017) (lf 1925339) (lf 1153058410180837560) (lf 1080973874818842696)) (node (lf 1351717) (lf 136903762026649) (lf 141304358969537) (lf 78074452492296)) (node (lf 26941189365801) (lf 1892455) (lf 3522881) (lf 90170691190816))) (node (node (lf 9740205152083657170948) (lf 9371810785588751483038) (lf 8657969263) (lf 1080971124227833896)) (node (lf 18143888236565) (lf 16443449557) (lf 1711438235534573684) (lf 1080987068958376032)) (node (lf 6912548903) (lf 138553499271324) (lf 3227907) (lf 127552476479496)) (node (lf 132504104607913) (lf 66527500755017) (lf 3318163) (lf 122056797306916))) (node (node (lf 1171593) (lf 1630279) (lf 2056403) (lf 878307492130979886)) (node (lf 122606218043535) (lf 972895731106496662) (lf 140204578824383) (lf 1144050657881211000)) (node (lf 128104984289445) (lf 1843297) (lf 3408153) (lf 130851414065166)) (node (lf 1564823) (lf 132506789388489) (lf 3449251) (lf 122057602613296)))) (node (node (node (node (lf 1597573) (lf 130857453863016) (lf 1597573) (lf 1597573)) (lf 16711622825) (lf 16108044516) (lf 1008913529116033048)) (node (lf 14429659287) (lf 119310502125705) (lf 70926621122665) (lf 963877535526600768)) (node (lf 15100813469) (lf 66526963769369) (lf 70926889525345) (lf 1144050653250650156)) (node (lf 61026184060971) (lf 15772475619) (lf 3391797) (lf 87971265249306))) (node (node (lf 1006706695) (lf 8523341871) (lf 140203773485231) (lf 1144021518340046878)) (node (lf 7969714099905612644488) (lf 13893165199) (lf 8523849851) (lf 963886881576763476)) (node (lf 55528357437477) (lf 9150593986187843240136) (lf 141304224751841) (lf 8559955857719852957704)) (node (lf 62126769446959) (lf 131407277777095) (lf 3342663) (lf 122056528871456))) (node (node (lf 7379454317793297612932) (lf 70922862469153) (lf 8657969201) (lf 107214061027372)) (node (lf 10805813397) (lf 52232775721031) (lf 17249050869) (lf 1035953271707844708)) (node (lf 15503532199) (lf 69825364418591) (lf 3383707) (lf 8781695088973470040072)) (node (lf 1387172460663054372) (lf 62129454227497) (lf 3391845) (lf 96768432144426))) (node (node (lf 1450121) (lf 127008023044231) (lf 8121131093) (lf 1116999921649516590)) (node (lf 8191210140627843104910) (lf 53332287348821) (lf 1153061708313116862) (lf 7379562404179991855128)) (node (lf 6789194545579406164104) (lf 6510338081) (lf 3326235) (lf 84672327663636)) (node (lf 4362543157) (lf 136905372803273) (lf 3187075) (lf 1622086)))) (node (node (node (lf 1597587) (lf 1414197357364863018) (lf 1957999) (lf 1135014318682636312)) (node (lf 18143619751945) (lf 118760746303624) (lf 13872528070710125199416) (lf 1116999922857476160)) (node (lf 2885984291) (lf 123709622509769) (lf 70926621089857) (lf 8265006131814288850990)) (node (lf 96218744414351) (lf 1603345245998456930) (lf 3424567) (lf 1261594))) (node (node (lf 13355835527) (lf 12953575583) (lf 9372026984762366017710) (lf 878304193193394216)) (node (lf 10404224882845128286226) (lf 1071978770998018190) (lf 16980599019) (lf 1117009268907638868)) (node (lf 125906229469349) (lf 2056411) (lf 141303956119745) (lf 8781388844198808289288)) (node (lf 11216124826914795126824) (lf 1044962122311188646) (lf 3293521) (lf 127554087092256))) (node (node (lf 148436083138566) (lf 1153027620231119024) (lf 16175194289) (lf 116561319460908)) (node (lf 18144022454287) (lf 122610110882003) (lf 2089087) (lf 1080990367493259366)) (node (lf 26940786647049) (lf 140202833862871) (lf 3293449) (lf 87970459942926)) (node (lf 134152768102548) (lf 66528037642281) (lf 3309935) (lf 122057199960106))) (node (node (lf 1812111379) (lf 8486466154191170060422) (lf 8389566517) (lf 1026927929504596020)) (node (lf 35736342749209) (lf 53332287348809) (lf 70927023841393) (lf 8265006123018195828766)) (node (lf 8560118009301034107016) (lf 15101321433) (lf 3211553) (lf 90169885884436)) (node (lf 4362543129) (lf 9150634525732254580904) (lf 3359103) (lf 1949806)))) (node (node (node (lf 1409359877) (lf 137451504222362) (lf 69826438291503) (lf 1116999920441557020)) (node (lf 48930482233353) (lf 1794255) (lf 136905641238745) (lf 963880284506996808)) (node (lf 15235063971) (lf 119311441666201) (lf 141304359002337) (lf 8855446057362144362542)) (node (lf 8781442908838841073806) (lf 15638241445) (lf 3506491) (lf 130852219371546))) (node (node (lf 40134926082057) (lf 17114325179) (lf 9372022478413690945710) (lf 963877533915988008)) (node (lf 981871590655615122) (lf 14698569875) (lf 17114816699) (lf 1080981571400237142)) (node (lf 1026919682161262724) (lf 14698569883) (lf 9482770506747171569856) (lf 127552476479496)) (node (lf 106114751783081) (lf 57731273498697) (lf 3424599) (lf 96768029491236))) (node (node (lf 11745353871) (lf 1153027619828400288) (lf 17248952497) (lf 136352529055788)) (node (lf 52228882915343) (lf 122609976631495) (lf 14093889002893577273406) (lf 1117024662070427760)) (node (lf 89464347826477860678582308) (lf 8265145767599913156766) (lf 3244303) (lf 1163278)) (node (lf 1564857) (lf 136905372803303) (lf 3252619) (lf 9445732858323645743146))) (node (node (lf 46732801187861) (lf 7047028807) (lf 16712114357) (lf 1144021519816441908)) (node (lf 53330676293657) (lf 66526426882073) (lf 70927023808609) (lf 8264925063722461151272)) (node (lf 102266259726498) (lf 17248821465) (lf 3309861) (lf 8560081965106489327636)) (node (lf 12953526453) (lf 2056427) (lf 3473791) (lf 130855172161606))))) (node (node (node (node (node (lf 1106053) (lf 127558247841886) (lf 1106053) (lf 1106053)) (lf 12953526425) (lf 16175161573) (lf 878307490654584856)) (node (lf 5838675991) (lf 5973286921) (lf 16443547829) (lf 1135014320964337722)) (node (lf 10805829789) (lf 48933972287513) (lf 70926889590897) (lf 1135012667535654956)) (node (lf 26941055131685) (lf 6913040483) (lf 3326251) (lf 127553281785876))) (node (node (lf 11074084997) (lf 4228341791) (lf 132507192058031) (lf 1080971123556745246)) (node (lf 119307280490633) (lf 128657491869890) (lf 1121530463204868280) (lf 1117002671837872200)) (node (lf 24741763391523) (lf 136904298930377) (lf 141304358904033) (lf 78074452492296)) (node (lf 35737416622125) (lf 61029942616135) (lf 3162439) (lf 93469226123296))) (node (node (lf 11342651529) (lf 1581121) (lf 7584210993) (lf 1116999921246863400)) (node (lf 10805813403) (lf 14564368533) (lf 17249050875) (lf 1117015865977405536)) (node (lf 6912532515) (lf 1826911) (lf 3318163) (lf 130851011411976)) (node (lf 16174686377) (lf 66527500754985) (lf 3342687) (lf 127554355527716))) (node (node (lf 1319055) (lf 56630687899719) (lf 137455329886418) (lf 900827139535339566)) (node (lf 122608365592719) (lf 999917878962077846) (lf 1153061709118554334) (lf 1144052856904466556)) (node (lf 101716168319113) (lf 6510338137) (lf 3490073) (lf 140747018862606)) (node (lf 1368215) (lf 132506789388457) (lf 3473785) (lf 127555160834096)))) (node (node (node (node (lf 1335431) (lf 140753461313646) (lf 1335431) (lf 1335431)) (lf 16711622809) (lf 16913400042) (lf 1035935126880305176)) (node (lf 14429642899) (lf 128106595147913) (lf 70926621024345) (lf 1026927930309902400)) (node (lf 15100813465) (lf 66526426767385) (lf 70926889525313) (lf 1144052852273938476)) (node (lf 61026184060943) (lf 15504007331) (lf 3506485) (lf 90170288537626))) (node (node (lf 4764803079) (lf 8523341855) (lf 140203773452463) (lf 107213658357800)) (node (lf 7969822190145161576596) (lf 16040845519) (lf 8389615675) (lf 1008922877850550356)) (node (lf 55528894308389) (lf 9150593986187708924056) (lf 141304224686305) (lf 84671522357256)) (node (lf 35737416605737) (lf 131407143526599) (lf 3178833) (lf 108862389141536))) (node (node (lf 1286277) (lf 11806492703664705568816) (lf 13577380161132323209264) (lf 107214463729708)) (node (lf 1319069) (lf 52232641372183) (lf 17249050869) (lf 1080989267981631588)) (node (lf 15503515811) (lf 1576329145255452758) (lf 3178761) (lf 81373390077966)) (node (lf 1387172460663054356) (lf 66527500738633) (lf 3211631) (lf 1392682))) (node (node (lf 1450145) (lf 8486466157489772093634) (lf 8121131061) (lf 1135014320159031342)) (node (lf 8191210140627843072142) (lf 48934106603593) (lf 1148555359906676926) (lf 8265042148516679974936)) (node (lf 8560118009301034123428) (lf 70925010329633) (lf 3440927) (lf 84672327663636)) (node (lf 3825639449) (lf 136905372803241) (lf 3219847) (lf 1769560)))) (node (node (node (lf 1597603) (lf 1414197357364863002) (lf 69826572574823) (lf 1144021517937393688)) (node (lf 48930482233365) (lf 127556839325832) (lf 13872528070710125068344) (lf 1135014321366990912)) (node (lf 10699552938607316860963) (lf 136904298930391) (lf 70926620958785) (lf 8855301942174068244526)) (node (lf 105015105904783) (lf 15638241507) (lf 3473719) (lf 130852219371546))) (node (node (lf 13355901063) (lf 17114341567) (lf 8855513644349823500462) (lf 878307491728326696)) (node (lf 1270031589472165906) (lf 184725470445640) (lf 16980598971) (lf 1144030866671910996)) (node (lf 810740302977712260) (lf 1794203) (lf 141303419248833) (lf 93467615510536)) (node (lf 11216124835161333678124) (lf 1071983720075411622) (lf 3342673) (lf 130852622024736))) (node (node (lf 148437156880390) (lf 1153027620231119008) (lf 141303419363561) (lf 125357412614188)) (node (lf 52229017165851) (lf 119311441748167) (lf 70927023726687) (lf 1117019164512288870)) (node (lf 57727649128485) (lf 140202833862815) (lf 3326217) (lf 90169483231246)) (node (lf 1098979476296204436) (lf 66527500509225) (lf 3342703) (lf 127554758180906))) (node (node (lf 14161240211) (lf 8486466157489704943750) (lf 16980582645) (lf 1035935128759353396)) (node (lf 53328528793625) (lf 66526963769431) (lf 70927023841377) (lf 8855301933377975222302)) (node (lf 1400875) (lf 17248821471) (lf 3277089) (lf 93468420816916)) (node (lf 8120705081) (lf 9150666052578913616040) (lf 3383707) (lf 2097280)))) (node (node (node (lf 2483101701) (lf 4362592315) (lf 1648379043718676526) (lf 1135014318951071772)) (node (lf 84628054252200188107210772) (lf 1925327) (lf 141303956185305) (lf 1008916280780783688)) (node (lf 11476983971) (lf 123709622493385) (lf 141304359002305) (lf 8855446067257749012544)) (node (lf 8781505959783715651726) (lf 134705812644005) (lf 3350935) (lf 140747824168986))) (node (node (lf 9740205143286557491204) (lf 12819226783) (lf 1974385) (lf 1008913530189774888)) (node (lf 981886983952629915) (lf 8043744303020015894674) (lf 16846250171) (lf 1117010368419266646)) (node (lf 1026919682362613892) (lf 16980336797) (lf 9482761497348356702400) (lf 108860778528776)) (node (lf 11879702697) (lf 57731273498665) (lf 3162463) (lf 1343524))) (node (node (lf 13892837519) (lf 1630403) (lf 1153054011731804336) (lf 138551552344108)) (node (lf 86441664369572614550798358) (lf 122609976533143) (lf 141304358985967) (lf 1135039060579942512)) (node (lf 89464347826474012186542088) (lf 9371954918371161194654) (lf 3260687) (lf 118756785979406)) (node (lf 1515687) (lf 132506789404841) (lf 3375481) (lf 1441840))) (node (node (lf 117108525703317) (lf 4899528713) (lf 16980549861) (lf 900827140340645946)) (node (lf 10625756950164884652056) (lf 53332287332425) (lf 70927023808577) (lf 7379562412976084877352)) (node (lf 128654538793122) (lf 15101272225) (lf 3457321) (lf 1212436)) (node (lf 12416622761) (lf 1925291) (lf 3539327) (lf 122060286967896))))))
set_option maxRecDepth 524288 in
private def p14470 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f3c483890991de1dfa483c02f1186153c40e8907003a002444587bf00d204543ae88550bb622d43ca490781961e5446c890580d21d72461c01d1185240e16182c5117124063d588ff80de1f7a449c8930a9d0e062688381068a0a9420548fd822a001247dc5630b6d215603a8854880310042db48f989a20d02099c1150265162640e858891ef0ddc1a244bf897e0a9a47ac3f9087123ce061805091e312dc10d45f3850217ca477c02901a20142163c33101a20b1a476c563119101660c7805891d700cc12f828d0b2923a60f8849491cf064440f48e5871a09da25ac3450686120425a846691c7097c145859491a701d4469423d897a08f427448e18196014246fc5a909852376017801d0506177444a88c291b7107c2e2856091b3007401688c30a9e207446548d7814e016242ac03101aa001442a40a986ea0d02052c0a9014a07a22f2c1950bc9039607280e703d1235615d82e48be704fc01782cd0be512fe06084bf0431234e06b80b691a30df41a048cf847a12f410c45698ad203fa45fc25f117d029e2bb855e804b009405348cd807207a2465c0d500a9232606c8054904b0fe441248c782420e42462c159106500fe04e802d007d230e04a803e84e70aac13948c18316015a45fc3f90ba922f6035829691770e041a248b987fa0fec23348b7826e04ec1d081d4916b034c12e48b389a2103a21bc26b03120e9421b48b1859a09a2457c33508ce0ff415348ad881a1044268845e915709ac436881e91530ffc0bf48a78816224626984cb066a224423348a587360e5c19a83450686132c42c48a381ba0152450c4d10815227e11e84bd09dd218e1cd8862913b062c40f482b832220aa44dc3f908a2103244cc11b0305225e11c821a912b169c2a745c989821722449c81d00a9216e03a80b690ab156c02a417b822a05ea412c2af104909be16c826e8be7153c2d382688be3152405145ef805a209a2f6c119003117761d3826a8b57107c2e285aa8bb700b402a45cd855609c22dfc2ad006a018a2cfc16b009909ce1d6817481e703cc1394595855216522c3c59f0b0d15b62cf856c8ac7167c2b140058bde001208bc5db022d16a62f985f08b3317cc2e645458bba15122cbc5dd0b5115062f685408b2717b42df41db8b32076a2bdc59703b5150e2c981da822f15ec08b40058a8600122a2c545000915062a0800485c70aec171420d841a216a423c3d9108d1bae294885484ef097c13b426f84be09ba2e9c1f70dd50afe13082be84eb097c13a427184be09c21c8c263072109661f582588b87174c2e145d585560a9a19ac335112517162e285d4911f135c2104557803a026c01f44018b3e155a0c9c401032605fa09fc02f111d04e609f800b0271224e19984668ad717bc2b5489184c20a9a447c09d050200fa25dc4bb09d517960cb81e88b9308ec10d42c786ea0b1c1a1457182b620ca1b4c00f027501162e4857080870da404e80fe8003011400080428b7b17942de45698ad217b42b9445788ae223624f853890eb0cc443a45798b3e15e22dcc289111915962b285b8911b056c020488b80560142444c4b70431221e1318466910b00ac08d81368aef174c2bb45818b0217b42c4488386620d82440c58b0b6921fe08d813a90fb14fc214853c8b1717142c54009801201421b1c3ff054d0d7e1b1829d06bd21ee14f82a506b90b8e04782e28b2308f42c842018402075243cc05510ef00fc2acc5590bda153a43ac3790689213e11b82548aa717742a945f5909e17d2057c2370a52096a03fc07f015d21ce0f081dd01d117de2fb85f490e3037405b486f8216082a436c5a90bba1572435c055000602da434c07b039d166e2fb859a87bf0f7c433c14d0769219613384170ff9218e1cb846690c301ec3c3485f83ca073a42ec20d0bb1216e1f584a284e7089c05981fb010a09ca42cc2c308cd215e120843690ab081411b81c504a915be1f783eb081909ce06f81db04e615ba429c4b309cd21462f985b8909b21340504257846a095a427c5f70bbd05860fc81608aff176c2bf45a38b46178e2f285e2909b15242f4416182c21264425c57f0bb6179a0f2c58d0bc103b612180e881d703ac0f280ec8b4b04a43e3454b8a961692424c48303a9211e23c884103be128a422c47d0406128a421c07b0ee915962f9856490830e2c1da45a18b4216362f9858c8b2312f4275454d8a9a16440ed45d988ee128a2b3c5db0bb115262a48566907f12f423340a7814e013210ac4af04290576096815c8b7717dc2dd419f896613a20cec19d03c6067a41ec3ff023605fa12ec3370179096623c883c8163053c1c783b2815b02c40f080ac841709740ee825882e7082c0b9459585b209c2254c209095109ce2f2859482eb097c139417182e2077c0ba483d841a129a41dc20f095120e610784a6906f054441ac38b076520ce141882290630354417c03100a9161600f81590081151e2a38584905b0fe4153457d8b8a15f22c1c5ef0b0520ae0168056905300c4413c18f00ad13162628582904b0cec1534823805e0102410c18d02f5169e2f685a6903f00c402b451d848612cc28e481d8bda156240dc56b098b17bc2ad447388e61312168c2b905a114761ab851d09d52066217881582a20eda18ec31d1029205e17082e9011a0cba40ac08d05c51bae0f681f50dd5) (q (ReplayFast.packedGroup 6 0x26ee00f815500810fde1cb83f6916304741d783909137229444d45818886160225dc43310ae12ea44ac24d0fed16263c987e501ba1d6a120c429048213a211fc23f034107062c4805682df07040b7455781b220e2140c281005e22c444a85569177134445d49b984f616b24c9c4d1132526de00480bc92db0cec12f896c936b038449249b3829e0e3c1da42238a660f8c25140f581ea088a1c8c3fb072126c6223882711f723ec15b42bb89a224b2066c0cd00e1010e06b804280f30aec0478078898b00d4156817482f713140bd499b82ca0e7409c48e791f6239a487c3f9121d2086143801d013621da2c2c2890b091606410818d036b16040da488191020ada4b7c0c512dd25ee13f88c287ef0e6c45743b382ca0e744bd813907ee134c10141ab806a0ab412f8299133623140d5438d871a0eca498c48708cd01de16b807683a307441cf813890f70e6c49842bf84f61d0203bc077057d0b5614f837505aa21ea4d7c45d12fb0df4268897d1206102a4d6c4d108250d4e06b8353107526ae158894093530dcc22282b68b8f11143a445c1803e0564419456d907626142b685c6825f193c097865688ff098c151847e86a715ac2e08352934f103c20983fb07450cfe19f8410934b00b446142bf85860afa4d1c33106b90b2603b82c8921b243444b47ad8fee0dcc1b587ac93430a3c138499f898e119a493c0dd124d267606c882e88630e9421842918522267220cc81f083208ea43cc08b015509d6019827488070eac2014839805a21e223dc47b064a20e21aec2d905520d724cec49f07ed21661628858933700d41384405880a05fa4ccc373056d26261568988932f1194277416f829605ba45ac23304a901ce03988b4932b0f6c13b499386fa0d12218c1890861264622286f0931f035c1a9498b93160a624c6c11d072123de19888f693170b6413b487f805621fa4c4c28b02e9167e01382910b3d212e425815e820709341b98102804b0a4401240a5852202922bec371056d0d661ac853c8a8f0904119853c83570b8c00c41338a8e15f409981ab02f5261e065888a930b035c1a8498381960cdc05f4981831a107a4bfc2a5081d25f620582a5068125ee22d894492f30dfc45248978306225c0bf4963854a104209bc00d002e04da231c46108c60e8a23fc40d074611fc207491588d624520f2c1f103c924ce143893285a30bb41684593804e164a258c22512c508a611484b0893307c424c48c78562039c120806291330ffc44c44038806231a106c479041915062a0854f0081175619b85d4818f0cdc06383448a8b15142ae459584be165242bc857086525de011805092eb0a1c2ab426b84fe09aa054c331015125ce013816b023625c61ce813a814b0294026496f86e2025c07f496d85520a9a4b5c3ff0819259e01688c891a700d4471488784c2221a41dc0c511a5128623d84a08b9310fc15b40bb817617222f6c155005a007c21d80408bbb032c41d443b8a9e2074460443584fa1772218c43b053e10d20f2c96703ca23a201cc25f007217b2216c42d08620a9a244c4890102080224ac1f9092925a62b3844e839f11d40e7496788de07320e9c1fd0906074a49fc46f127d259612084ec92c713e426ec4ad09b9168e23585a2896312c426e491388aa244a0ebc1ff090e04d40eb44a788fa129a101c20303a9129e10184a692c3097c130808c90db20a4018886d0bb9158e2b185c692bf005c0bf495d822a20824adc5ef031e16224acc02b12af033c02845898b1206d24aac2a3087924a612f89288b570e9c0c685aa90b7031442d434f806a0d3a137c2a904dd253e4a7805692a70b6449e49518062177241dc00904b90da6195883a800f001c1b4494f8ac2171421048c5801e02c40ba45d7803e23122d5c5ab04d5161e2c385d6929b00cc0ba438b87160ec24a5c5c306a520ce0178283106622542ee48d781aa235c080459382c6046409b442387420e64233434f855a16d42d785c50b260d4c1a780d30596018c13b8189074a108a4a4c19110ed251e22582b692470e841cc833491db0e7444d4437806220742d3843700ad16b6491803111da16b2135c02f04d505f608d817c928b0e74209494386e20a1c04e800180020ada47cc33106ee23e24a0c33106c5027e0f7809e89b312b426c493f83e2125a466c0371199241e0658906927b0cc4154835a814f029c080493b88020ada49cc44d056d175612f85d4800310040004937806a0ab4138408d811a0b92458c02f116105861ea8160926b03742ed435786ae090c2764893805a224c020493384fe1fe243bc02d10ee015a498c39706690486090833485a30d24168492f84fa0a2439f492b850a24aa496c453122523a623788e890e300b4020481b903621c2420c3db108124ae13e87f8925300d42ca423b806209aa060c0c1047602f2493c4d706a52496063825c92470b34134c03104d1248600388e0923f04dc09d83e31089247619d80be81ef021407b80a2845b08b426d4273851e00cc139491b819e0d0a24cc46f0931246625684da922f13e411282508447088c128409f80f6027a48ac2230b47142c0fb84970b460942489c3f9081d244625984ea921f0cc415782a6921b12dc0c1490b86fa23e2444c29f10f721ec1ad824309d108ee11d8888920f0cdc1a149018e76240413c87ed0fbe) (ReplayFast.packedGroup 6 0x97c22f816f0746118c2348487090a08341e381790cf61ad414b80490252184c0418842841b0e941dc87f704be192432388cd0c6618ec2798509078a1244247864b0c7e169411b84eb06aa0a5c024863d0076180c0dec07b014105e61e383c90d4d05be1d083a502ce0ee44e388f1081207143fb826304c205bc41e8911107e108c0de88cd05820f1c0d2868502f21f320dec4e5026e07140fe825482df059c09b83b9138e10240e287f7085205bc0fe88b482df23341e386e311c61b920b3c409074a1fdc151829b041a0e9c0b787c102ce0ee43d786eb04fa21fa0b3c43d07721fdc12f87af0cca0f2c1e281670dc61b9427c84f70d2a1b1c08881bc8f83097c3f647af84be012c14b416f874e083420483a5077207143fb82a3002e097c0b889010f821f840b7842902fe21243e8416f84be0e941dc82a3053610f40b7820500d6012c3d78665049a0f1434a4901838a0ee40b8820d08121fdc480804b04fa1992480c3b902e21bac13e804b10fd21260c389010096194a332c6a70d5213cc35543a78772071422f42c1858219920e4c25f0fd20e9c3f041c5838a21244b881c90fe5233646686488393097c3f683a70fe907164d989c30812097c424826312e20ec43fb81c90fee08340e288aa8393271c0e488aa938f098c00b800d123e11e623c83a29387212412f826312e20ec44d987f313861b3412f81c70c860f4c351806d052d270e42489c3136527161dd86a69387097c03682970796071c35083bf0c7126ce1518933081d26be15185d9094626b623c840a93431a9c1ea863892e324cc22a885e92670a8c131829b112122ae45586d8920319741e2865891e3197432c83c70c5d169632986390d4e19cc35183c70b49238e27c8694919b18dc285864691571b5c285869090ff1a24353850b0d5121263fb845b05460984206840f10c612dc259884903460a8c14d825f0fda01b42fa890100d21a943ae844511561fd242fc2a3081d11fe23f86df0dba142c349484d92660afc39f48498546005c0c144fb89f6140c28a86e48d331a64281850f0dcd1a6637084f90dbd13ee34c84fb0d2911fe23f86970a0e1a5223fc5150a1e1b8a185c47f0966108a17bc2f706160bd435f42f78d4e0bdc34e430d8c120c343534419903a169c20c470f802e00344b84541822a05542a0470d8d3e0bb4181870b8d3a258430447098d5e1ad4383c26104be0c3417b860b011a1ab2043c08703f60bf442684968e0b00cc4d0466f866e22fa32ac4850ca9164e0ef81d50b2516863f48565844e1d920a1c3d102850bce2d08220858319bc285866c833f146c0cf42b987b60e2a050c2b901421594160424f88d6142424b41bd846606f412d409f85e6021c04f42218442093a111c479044508ae4668276808b02cc0224149829208aa21cc3e5052505462198151087116764d983b504c60062266c3f908a210ca263c45913590e06268845d135e103c4bf83a111720b0c48542278316063c3ec41ff844e07fa1b7c1c301d9078645d845910f60e02077c1e103ba03ba113c2270e0e13cc382422789fe13e438541ff8e1e1c24285870c83870ccc14e83f683330a8c00b817f038608cc1058253032a077c49681a0832f07c442f4195898e1334443411f823e0654454400f87fe0acc0cc88a90302003c00b806301760d8a064c3ff082200ac445883d1132046c43f819711e204f406481ff1091085e0aa801f0ab1037e1b78926808b089c10b80df008a16722d1c2210b4500de01b892111c50cee19d80bc938300cc147804c937f01b43ef48b3921a103a438c5050371024e0118092904f116445941b5836a22c22acc02d10e2156441344a18646128223ec2b900f60b02190c3210941028e04380a28657083c195420388fa080a050c08705e6028225cc4b910a6103a21ac03108691296279869886570cac25249bd878a1b42115c22b010a15324cfc26305460e8c4c4c459081d24be11b84ea8a4b08dc292825a82c7009c0b143cb925e0f2a4aac80104f61fea0b1c163023124f6151841086970d2c11784dc8c33186400c491185362552114c30109fa08a20a1c1f9028517d639d827f0fd908a624985f504510e3e1c780b105160eda08cc11902750f2e3a2827f0ff508fe1c983cb047d0f36151840a87970f441e58644847f191c36e83cd0da101760a5805d047d09d616583a504e923a61b687f090af215c48848ab806222aa0c9c3f901960cdc22a88e10012103c00581930181230606c8058905b12141d144b98972139a148c4590521165622c82e286bb052c0d040ed856620b201bc37506620b642ca835d127a00dc076446f88de23a441bc8df0bc10b9e1ff818085c70b8c45c84cd0736104a171c40d081e0e6c1cb899e84db130444b409385c60064136809305cd048e0a7838f024516ae0c5817b9182061c0bd444381ba224a0aec4430b5502a616280a88287050c0d2815c885f10bc41b4215844e085242fc46f10be23a22a0c02f04fe15024aec88b019e01c2411c01f02aa208a48dc15502b61f1a2b4c0d70ad103d60fa80f491b70de448d48b1830e257219ec3991161088e104822283a305a40e84077867a01da46ac0351311023e04788d4896b0a9425a45ef8bde063c46d4133830e04ca48dc331123522ae21c843303120e94455456990760db406280950ad1))) (q (ReplayFast.packedGroup 6 0xf601e806302a6071432881ef0e1e05b4006803d0ca2018c0f7807d03621a4c3fb82a3002e060c057841111c22432057c26304c20f8c204839b0d2a1a5c41f84a4813f098c12f8427102902160978129025a19d203ec1c50fbd0116499893c807b07143ef87f7049a1eac03e8063035e24cc04f87f7008a1a640cf80af07da0f741f1803d010a1b9c28286c8810b144427c86ca807b0424125824d03e6054c006801104be02cc35486d90c56043c0a28615009a00f4042873f03b609ec2f840b3849607cc27c86db0da618b4087814508e20e1c30b8395010a16642a1404580fa018c0d98933048e054c3fb82a30542098c006826100220054022840b08fe1b7c1cd83e90a2220fc35286c50d060434084810f0c3602f43138611009a02cc01e872e808b01f4031893308a20e9c3fb824d0352091c131825f058220641208965115612ac25e8347028a074c07983170a1605a41aa86850c521afc0868089008a1872079c6e30d0e1b240868109021e187c31580f30c29074e28885170dc501f63fb8063035224cc12381c503a601f4160830b08fd01f60e987f7049a027c3da8063035e06a4499885f0cbe144442281c503c601f4185866283c70da4107866b09461184120407d908a018c0a9809f001a004403e84a10642013434f860d007a1d1203ec09f038a003400a80830f0e01f4357807b0c1901f603e830b0cd101f603d807d021a18020e9c09f0fee018c0d78933001a00540cf80af108a197c28884f90cfa1b2c190836901061adc4308616833f13fc330419b85e21ae2088c7df0e7605543df40639266018a083c2a30819018e0f7811100c502be37284f90dc5018e03180af03de027c3fb826304be18dc32488cd03da143c28888190c8a18fc321845107da09041f1835712ca18e423086410c420d1c1aa832b08e20e1c31e8603072a099c04482fb0b9616ec1694063815e07bc0e287f700220a6c08386370c62096c0cd864903da143c28886450c7e11441ab806283371fdc0e281ef015e041c31b825b033611dc0cf86450a0605bc325419f8fee07140f780af020e096c0cd8017001a247c0b6862e833718c431b801105362334323851709fe145431f864b0c8a1474228806380c604f2083c25b020d05a63fb83170a1613e41ab86e482930a8c1f783eb081504f62d0813d044e06443e6413d8eb206343ad4107827a1fdc0e281ef015e00340a48051020e1f7c0b687ab049a19420a4c0110536018c0a4816902db1f7c3e781870f7d05a6328865d0c9a145432d87df0eba1144113413d83de05a41ce8017001a05b409e848311de07520c2c7df049a1eaa0b6c39d12790446151840f07ce24f2057c0af040a0714088825482930a8c2b74111838a078c10582050222042c445411180d605b2057c1ef038a098c00b800d04be04440a480af08a2102431786410276074c31981310f7a09540f183b703fd02be0cd864b029207143fb82a3002e004414d86450a0218fc0578233046a08c447a863100c6061420d85a0833705240e2884e829304440f781c50fee07741048647041605243228513047d0526228819f0c9613f411f411183de027c0e287f704c6097c324811108a20eec32384f30a12192c31f823709d213b41ab84bd06aa188431a863d109e077c0f5820703fa0edc30186330c860bf424c85df0b36052410a863102ee066a1ddc1ef0fee071408883a785460f8c20841118c92191428384f50a1a191c325863f0412044429243178a161444363430b8852117a057c1c5015d096e151895e847f044431f41ff8c860a8c00b8011053608cc11b8235046218c4325891100c6061420e856483df1fcc04fc933013d059e21283b0815f044412d40a187a60f5c368409f84be0ee413181c502ce08fc04f80af01420ec421383b5084a1fdc0f782c103fe06943ef41ef83c6077c12a40a187721fdc12f86d711561b64248848f091a0f441eb84f30a121b3435186db0d8610e411b8329052e0c7c18a860f00761ac435d81110142096c03d81fd0ced02be04f823f02ce0ee40e287f703de1b5c45586d90c8613cc28482050db61b0c08880ae83df098c12f81ef0761088e131825f0d9a219c32041ef84c6097c43384250c8e1924279864a813f0ee4151826304be027c1da884703be176420841ed8c9213e4325409f8772211411f8167002e003433b809f0812217409d86590c8604a43df409f877221140b386770fee003400a825f0db211d404f86db09f213dc34886c309520da41908327062e0bac30780830d621a8c35d81ef00f61e0414180a0813f059c36c823f07720714151809f0d22088c208409f908a19dc23a87f7001a098400a825f03da144436183690642183c04186b110d201ec2c787790a92093404f86bb062e0d54170423f8fee11241dc8167038a098c12f86d510ce0ed40ef81e3135e08fc18582550d25059e0b389b28617091c3fb83a70772098436e847f0da20c2c27d43a7848e0ee43fb82610916145427f847f0d9e0c2c370416f8966221a0b3c16702de0ee449e885d0f5e083610689bd0d4108361de89c482df059c1dc81c5002e003449e813b02de083432083bb0c8e211431981310f7d08361dc83bf078e1b4442285d90cea0824094868f035e1ef20b7c657077e18ba0b3c3a502ce0ee44e388f108120714131800d002a) (q (ReplayFast.packedGroup 6 0xa8c131825f081e11741f28205052e1f9c175803b035e126c2f3857f02be04940c383a30fae121c0b48065033203e2023c05d1366004401e84f104c6097c0a7840907ca081414b86490c8e0bac024846b0926180c2f085a9008e0e8c24284870c7618cc03d809e80bb004401e84f104c6097c1dc89b3029e102410282970c92191c175804908d6180c0f181fb0bc216342d4804707461214243863b0c6601ec0e74047807a13c41308423002f12ac2614011811a00f403f8047002214cc298801680230234131825f00220f7c0a980fb077207142048011011a054c03f86a7008e1aac059803d09e21aa4256805d0a6e03d4104868880bb01fc353801102a603ec1dc808d04c6097c1ef81c5009a19cc0f886a908d6011c35584ad016600f4278869f010202441758837092d011e03f808d04c6097c00883df038e054c07d83b9007a13c429485210a4e146c34481c50d4e017435481f7008e05cc2358653009a05c40a58673024a199c0e681a705e501fe12f80fb04fa1fb2026c13500790046008804d00fe03ec05083d702f21b5a050c647078a190a026c25f007a023407d807f01420ee4026407f81f60ee4046803d04be18e4353817907a21a8c350804d88a60e2a008c08d007a14cc03f8531002e00f4046852b01f60ee4150800d0022097c1e5819b009a0c9446840fb811a00f422c87f2811b00f40b3837d011a03ec12f87f904fa075c0ed408d81f6041c130825f02520524046816d0d6a0c3c305416d860a0c1c309414982920c1417786be82931ad417c86ac8253059c07d8107007a0a8c291852d029205b409486ad035a05bc0a841ad8d6e0a8c14d825f08662194358412985de0a8c0cd81db025205be1ec840a82531b04151829b08661aec20b812882db1acc17786bc829300f40b3852d01f60034130801104be02340d6819b009a05240ed416781f6041c01e81f502da06fc0b3816f0a3202420dfc1f50fdd066e12f892a82db041c0b6416f82de0bfc17a86ac82df1ae417786ae82db0a841a0412984be1ff413d880281f7041c130825f0d361a94094816d0d4e07ac23681bf0d3e066c44380fb065a07cc40b816f096e0d1c35582290cfd03ee15080fa837f06fc0b686a7020e1a6c10387ee82db07d409481070d360a84106816d110e03ee07d84b3068103ee34f803d0d56024434e80fb06921ffa106c6a5007a13c429a85230a5a1a2435586a9044a083412c86390366083c3518417078624644b485fc841f0f640a8420d807a14b41e6412985461184106812913590836083869b0d4e08341758206841b1a940f581f5100224cc1cd83cc83eb24cc0f9c107007a0a8446841eb8d4e08544d041e58f6a07661b6880683af00f413082e2837f0df401e4107837e121408341bf807a221c264885e835b097c426419789c2218a0b4c25f1179059e130825f033605a40b386c705da023435f414f87e21eba0a1c695035e191a094c477110d03ee150829b09c20d6a07cc6950c6e19c4328812903c90286131825f0772028410681c50446219c1e78646813f191c0cb8632811706b4110407f8a4200f202ec6a70d121a7c28b87f70a360a841a0869f061a1a9c34485170fee146c354846b0c12078c2f5854b0bce15fc07e81f704c6098448a85a304a2188c333821f10fa19fc02e883f090a027a00bc6890d3e1aac28287f7002e065429e40178a0a1fdc29586a9028617fc2a585f90b5212b400b800d00220054239869b029e245c07880fb01f203f430c86230c120c94107808b00fd053e0f981f50c7218241f7847a828712c40a783470692188c0f5869c81031a9c235803d09e20bdc34e8349028617ec2f185bd049e124c49f81e303b20834339860905a2075c040869a828712b401e84f1037e050c26c86670c46105402e421584c6097c1dc83c110ce1a8a09ac487026a267a0a1c22f069a137204fc6a70c721a841e88017001a04ec329812d02861f1c333809f07e903d60a980b305d613c429b852f0a4e1a2435486ab03ee11ac2568225092e177c2f585f70a9612c426d81bf082a199c02e8623069a1a7418c80f50c11082610a81bf0412199a10ac03d09e211ac46f85f884130894256803d09e2098412f84b109b60d1c20a82e100ba1a741a68622840f0bc4184870a829b098c12f814c83370bac0b3816912c20c040cd415184c6097c0a883b0840b097c22c8292839307243f341ff846208620a8c2a3001a004414d801504be05442ce843283530fa40d441ef84c6098449840878c0e19c434a868d010e1a2a0f6c6dd0d7a184433c80870d6505360a683e10769059e0b4816706120c0c363416785d618340b3861281230a84130829b04be0b84172809106c1021e03d808683d7098412f809105d1078e0fd849683b7097c4aa41d3833a08e444c41c5841a088c35183cf0dad06fe20e822c836300f4130825f01220b94174837b06b106a61318478821b0ccc086419f854a22220b6c2eb0e1905a6175870882cf0c04383415d850605720a7c4f7069504c60a7838e825f0dd44d1405d837e0172087c45b0765043623282d48217097c19480490529021604286410c6604c431740dd81ba1e32079c26104be0d5418a82e08167098c12f86a307be18e2057c25f07da0c9c149407d84c6097c0b3403d807a0714006820b02160142031c0650e65) (ReplayFast.packedGroup 6 0x2b43e487c302160a5404e87bd088e1bc209bc13701f904fe19882b1010504de099827f005e1eac47787c902531f0c3e58775025225d2099c7ab02660ffc09b813f104e057c1ff84d1081e10fc413814f11de09fc0a1814b0aa616cc0ec82b6829700bc13f801711861df209fc13f028303cc39d413f91de1eac13f802f028604fc0a08151029605120a8c02f04fe1fac4d485b30aa6230c3bc414381421d7209bc8ef07fe1f1c41387750f921d5c3e580650e6609fc017813082671efc09b8143026605440afc76302a701943a24133829e1eac13f802f0266054c1b681358fca04d43ea4153829e05440a287e682a30df4268849f08b214fc29c823709de11941714133803e053c3f489bb0aaa154c2d9813306da2022099c2b7087e25f41c981330fb1053e1be84d108ba25fc20789030681050e3d5814300da04fc0a4c0690e4d04fe477827f005e04fc034874f1186154c2d989a90ecd050e09b87ab028605220a5c37306da202a0a4c14902961ce40a6c0650eb5052e223814b0e9201943b3414b829a052c2c185cf00ca1d8409e888e829b1d0c39b818d1162161c447414b91621cdc032875882931d940328746828709fc017814102860dcc1b687eb026a1f720a1c27f005e05040a187eb028b26ec223893a828709fc01780b30fbd05063f48141101e02ce05989ba82830dcc1b68812826f1eac09b80a90286050426880fb08ba269a0a0c06d0152050415887248287050c07d87f2828702a41ba820b02820ac40ce813d0ece06141b987148153134c05441418662020c086c10d117104de4828136827f01a43b24137805e09fc16387ab024a03ec3eb87e7101a04d62238046824b04943f587790fd204c64618129880226a2092c12506e61fda092c9bb0aa616cc49c87f6821701a43ab41078012030207ec0630ead03ee1ba84d111f2116424f85390586065c4be40f9806216aa07bc27f06e204fc15b84190a9d03d600f85f281e701943ae40ed82aa250a064c3a9072102ce2008938812711343c5400d801a024a057c00d01d9028e0068824814300344d5409f801a243a048c00d07ed023600688ae811700344a04087801a12fa042c00d06c5020e00682a68033003400c40818ee61ecc03a807f9036228a030c26d0305016e006802b107a226408d80c900c2016c1b1801909820af4211407d87fe22ca024c00d07f203b422882b3121e01240e183a90816228442b84cc80f70034017827f0b5e16cc21b805d0aa60a74157842d096601040a981cb0a3e24ba02ec02f103a169c02b843104d5013601588ef021e05944cd88ed073a0a5409d820302620fca024c00d07f20acc1b788a6808f06340aa8187036901162248998807b003411e890f0b21005e13f8822802b0a244a340118e9a055c39a400d92660034008801510be0fb405782a1001a0044253832306810056008885f029e003400881370f7e06a4042400d802200f427882a304be0054499800d002e042c022840b0a760ae41ed80f309be0a5c149888703de00ec175831f08d2021c2e980470092184c33d81bd0d69012600682a312660114205803d002a14ec12f80110572137c0f78017021613c41ed8293063e0a5c01d80f3110e11a404385d303da0bac217814d092e17ac2a5804907aa022c31840498bce159c2ef8047001a0a8c4998045081600f400a853b04be004415c84df03de005c08584f107b60a4c18f8297007603cc4438469010e174c0f6838309c610544208141100e1fec3da844f059e09242a640478022005c4998015007a011429d80f304be0034151840b07b60a4c18f82b909be221c234810b052e00ec27881ef03da0bac4208141029a18f435f805d02c10116006803d04c6097c22984590761005e0068933002a00f429f853d08b201f2006c933002a0034008803d09e2097c36b86d90d2211ac0fb80170a7e1b0c102845905d60a5c24b803b009217a4307854901fa03dc051862503621aea00bc00d0dae005434881f712661b642358011007a13c400b82050a4e0bac36d8497095a20da00bc00d0022042c30786d7002a1a440fb89330db211ac01e84f10546102c29d80f30d760bf424b85e10b52011400b81ee808b003436b80150d2207dc01e84f112661b6423580110216183c29d80f30d760bf424b85e110a20a8c205825f0cee011423e8293063e1ac200ac03d032a00f415180150a52103a022c00d002200f4278826304c20ee41cd83db107e1b5c36c86770d0212bc2374015802200f412f80150216012429c8459052d005601e82a3131200f4131825f002a0ec42298150802b004412f829305d6003401e84f10dae1b6436d860f08d612b441b81e2801b24cc0068047002200f427882a304c6097c03f865d0cbe0114207804d08d60f94243862f052e0e8c0a281f9092a00ec092884a801b24cc03d8011007a0a8c006801504be011420783e5029e0a5c09b8049133e1214041407b808e004401e825f00fe26cc0a78459052e1e1c02481950c9e011409b8605133e01ec32a407f808e0e9400889b3029e23c202ec63d03661a32023c045002200f415182a104c6011c0a9805d1266103c496845d07ca08140e48143034a14dc336854700fe0e8c242890a80ff04dc0fe82a3081e00f400883e508ba05a4129405d808e05141e3893303f2054c008803d09e2)))) (q (q (ReplayFast.packedGroup 6 0x1e742a98453013e16cc3cf879906d6005200bc0cf1116001400b802100a2006c005807d0f361e3c033845102aa1d4c2ac879c8043019c00b80cf111600143a987910bda1e3a00bc00500d61cba002c017019e222c0928075004200740ad85711066153c033881d011200143ae4089812e027c04487590a821d5a044c935113a1f52010c12500ea033c445806b00ce1c9c0028737006222740958732802f033c4458067024a033c035802100a20ffc005817f031201f421f80050eae1c9c3b18155005e005c22888270aaa1d943b3858b0b8a10844388144800b033c028800b07fe060c109817f0312006c0bb807500d600c440f855b0aba15ac00285530b2e08ec1348147071202e404480db0e76005c43b8117013215ea010c12500ea01ac050875900421d5a050c11d024a01d403581a30062028444e855b0aba154c0948733003a044402040a18f761f6439b84470141047609280cf00d604743ac875700ea01ac010c0210a821c9a08ec09f023a1f1c3dd889d103a1f142d781e102321f2a08ec03100ea008408e80210faa04cc39b4125819e222c03388ef0e9e04c41ff8124826705542214125819e01ac4778051001605fc0c48125103d04c603588ef0eee2274092c55d0aa60492095c55b0253008447e41258eea005c395407f806201fa08ec89d022a151208cc36b127104361b580b281ef23241b6881d0b5e251a07ac7bf0bae1cea066c3f908aa10dc1578798816b033402840ad8672020a050c217008e1d6204bc02f0fb21f243b2843b002d01ce0268072812715ac05a404d88b60132039c0a100c71eac445839d11de131c437813700c60a5405680730fde0dc413d82b70dda025c0494073873a131c09b888b018623bc3f785b70af20dc4082809d012e1ca2031c071073a00ac47084c711de1eac03980f50fe2043407b8062821b0db42fa82b70203111c226880e81f704ec09c8119023a080c1db83f507e609e42e440f58b6e15e41ce84c7026e222c061802b11c21fc41b6810101ae1e52039c2b10662020c05480fb0219012601f809f00ba1eac02487ef13721fc2024c09f00ba1eac0398049024a1d8c40380f502a501263af80491001049e1fc88a081ef1de43c985690fc901763d580f711de027c3df805d024e201c4ce855b0abe15ac2bb82bb025601b40c9872d10761cc2093c05d025226742ad855f0ad615dc093812b00da064c395883b0e5d049e22884d106fa049a095c0d906da014c095802300e104ae09b88f30201024e04987788253027c3f8405d813e09fc00f805d100e155c04a878680bb007c13f805d0aae02543bf405d88a209fc04f80310f0a236404a897b0f3220e42a780cb066e034c02e89930b22260a093c97d08ae0e5c43d84df10b2242a07bc0f702be0496024875c81ef1eac47780f7013e01a43a7819301fb1d842b4875281ef01cc477802f04fe1eac07b87630296153c2d3826b074a027c1fc82b3015e201c19b836d024a10fc21984d50f360d4c3c340f7813e01243b0874f0eb60db42b480b30ea61d9c0658337132501ce3e380490ead018e0a48738807f018c3d580730fea00fc07b806d11de02b43a28741052a1cac22d837104f626e404b87430dde1bc41bb85c681ef00c43f7837104f626c43ef403f8f5600ec13f80fd11de02b4093801f007e00ec14a8128807f09fc01f840101ed04a601887831002230c04a845b0a9e1064378412791de09fc01d80310f8604a414a83711372027437783770f89029e00588e080e7018c03987bf014e01b439d40a78fe61eac3fa8053021623bc050802312ee23840618137024e1fac3c98373106203540534127888e063c41485610b1606dc0dc877f0f2a04ac0938854821713441be80fb093e116415a853f12fa14e411b8997012101ce03180310f5609fc085801f01fa053c039813107fe23bc13f80310efe230c04a854f0aa6155c41c88770b4e10642d980d3031209a44d482b703020b2c4058365007a0d7a098c8ef003e09fc01881310f161ddc47389a88263230c04a8553129216cc4d487da80e723bc00f8789101a01cc46c809508b625ac3ce8557019620241ba88a480e7007c3c487d911b2230c04a81150f3a154441c8005019601ca085c27f00621f2407e814f11de1f2c098877481fb00ec050c05300e1018e3d5813301fa0ffc477806302161344413840f087e1174050815f024b09fc49d814a81430dc41b6876901422042085c7ab021604941b8827b11de03cc05687270e560a540508097070a1bba092c75f00ca1d02085c8ef0f5600ec13f802f015a042c1b8809d052a1bbc0a1838482171eac402875f06e602cc03487e280c723bc3e388270f921d5c03187c304f600bc09440fd826603f408580f3026a049409a88ef015a1eac13f801f02a217cc0b080690ec10546034875e826b23bc05687ab026a1d043a387390e8a1cdc395844708b2061c04b86e8826b1eac13f8165003e05442f981351011054647781510aa2160c40187d311621f8a0b2c8ef015a1eac0b0c377052a1fbc1b8809d0ddd0546017827f002e230c3bd4137912a1f7a092c06900da1c9a085c141005e09fc3d58125021601a43b14125807623bc056802f04fe1eac085845b052a01a43a787650ece1d7c04b8990821723bc09240fd82661f1c09b80fd04fe00ec22c87ab11de) (q (ReplayFast.packedGroup 6 0x614022405d917e0aac04f83f908aa244c15d8891075e12ea02ac2ab07f211441d684ba808b0a242258044809b00d4262831504ed00a601480b4809300d44c584c4808b22040dd400380ca000a020c5750ae615ac40e886a80071d7401e827300d619bc04f80eb0f561fcc04f866f0066000c13c85cd05961e543f8836d0ada2422001c09f004619bc4df879501aa01042d885af0ad62074465800311e602da020c44b008a0adc2be836d0ffe202c14684530df100fe0778256807b00143f640258b3e0094100403b81b20372017c18b030e0702010c2c311f1005e2298126802b0ff4056401187f62632002c26511de004400a802b11c201b40028279021e0f2a00ac01100d200bc4778011002e099400a87ab009209f4036800500421c9c04b874e805f00441328015009209f40c9800480430cdc03681930042157401d882e8043154c2cb89510f1226943a3401784ca033c065804904fa001200ac06f002300443ef401386e6235c3c94011802e03cc008827d04ca005c03580490f56004c13d88ef1116030c0658021002a20742d7802f0fdd00c622387f4805f1fcc03587ab00a6008c0b5810b073a1fdc1b980fa8043014c010880d0f0e1e6c414889901aa01d42ad82130125008608d802302d604ec442839f03aa164c0ee81a1080a086c0be4017802209942fa4013802209f4132801300d6012447687f2802b20c444e87908027004413e827f057e1d14476805d019e0dfc44d40118022004c0a680150026001406588ef04ca222c00b80670f5601243bc873911ba1fa200bc01100261d6a00ac0130022001419b80af0eb5004e00280cb12ee0014065888b0026004400280cb066e099400a8049077205c400b845f09a20d141b289470b66154c07a401784ca0ee414b844b0e02055c48d8732802b23bc1328067009a005400b837f0041005e0658337020e0d12009c017000a032c4bb8005066e02bc008800511de028c00980218e9e1d7c3b082810e4d004e00280a30022032c19b89930e4e1d5c0178767021a1d82008c005019625dc029807104ca0014029801300c60044065833711761fac01087e5002b032c19b88bb06f221d446d80e1002a132c05f803d03fe0d7c18981128043004c008836b00420adc22287e8804300c402985af103a04f402b40138022001405187e5000a032c4458265002601ac02487ab002200c419b85ad00421f8c22489930fd50086464836d11f5004e0298071000a028c00880cb00620cdc45d87eb00261124020803e80270014051801100421f94065833711de1ce43f3877905021f8c1bf8343068a229424082c3002500fe15b836b0fc90086002833707f2020c05180110062032c02880090016097445480d3021210ac02a896b0aba165c13487e70fca0b3445287e28027132c060846700260322008c005019625dc01080050196222c029833704ca00fc1dc844b10da05c414b80110e0201c445d845e80230ee40ad801080c70134038403f800a032c445805304ca00fc026806301f21efa031c7d90f76085c39b404d81960cdc0428009136a0ad2010c005019625dc002803100a6008403840418b5e207402a803b81a626da010c0cb066e22ec03580a31116002412e80d300aa157440e85530b5e008408c874313761f12010c74913761f2a00bc987000900564da837901c2247404788cf06bd001600b8005002a01a43a940158042005c47780150f5600ec020807b0edd010600a87ab000a0084017801711de1dbc00e897b012a153c2ab80cc8077013413280150f560014010803b002e010400e809510ee062403180730f4620f44a4879080c7005c03e804d84ca00543d58021002e23bc024804d00c601ee46e879c80c71dac2e08770809b005413280490f560014010801711de115404f83f912260aec3b6801d012a01ec2ab80450f410086002806d0e5e005e026800500da008400b806300fe01a403680630112025e46e8764811301b4031872680ff01b4034809f01fa1c9a031c0c500ea20c446c807f0aba20742cb85af086a01143a3809f05761d2a026c00511de0134034874e809b008400b88ef1062157440e85970b5e10d4022878905761fda002c0050fbd008600b802100c603c4132804900da01a4026876280c703c4132804900da013402088d90e79010613280f1009201b402688ef0f0d00860028021029a008400b80f104ca0124002804100c61f9a010c005002e23bc418855b0ad6035442d8778802f1eac00ac8ff000b00540108089007600143d581a311de222c038805b002e025c46e87f4812f1e240ae87768113008400a803b000a09940d1807100a6010403187f2808301c44458017815e248c00b4021802a001401d81a304ca01240ad83b902e20a5c3d588ef00421fd446e877e80430994024844b0e021eac0d18453026e082c37f4015802a0084397806500821d4c436879c808300143d5809f0ea600c407b87988043008400a8005008201943a880050f5601f43cb803113621e6c1b9839d098e1e7a03ec8ed0f350106132873111da01ca010c0150e5e001413280490f5600840328752804300c443680f70f32027c3ce401787f20cfc0574015828200143d5883101aa156c2b5885b1211001600280cf00d6068c132888b002e0ee42258125052e05c4397802f02b6007441980410e02) (ReplayFast.packedGroup 6 0xc01a82ad0056005402480b10032008414c803f126d00563e7800b0012222c0338035055a068c469801f0b6a16dc2e2857913020e9413b82dd0b2a00543f780510f55007e469800b0012005400ec2b7050e1fba00ac39d055a0054001803500560d9409f84c707f6067c16f82dd007e023401c81d101ca07a446388828013000c21f8097020213444a24001805e000400581a3000604f40048757005a015c2ae8553003a1f1c2dc8029003d0076004875700061f2400584470bde0e9401681a3027a015c40e85af003a016c03880cf03c1007600e87c3051609ba00ec0030f92111c143857d006e1e92004c00b0012068c001813d0eca1f64016817a8013002c0aa8447008e1d64031895a800300bc00087bf00061fd40058003012e0072000c02f00160004145893705ae00243df80030fea007602387ce8013000c2ca810080031efc00580090062000c0aa801d050e00040018031003a0a1c02387d500fe0d9c06782b703c201cc3ed401d8fa6011c4014001813e00740004031800600c200ec09d00ce1eda004c00300a6002c0d1806711a6011403f80550f861e94143809d06e215f42db8331009e15e447787cb003a1dd4081824d01a6041400480bd018a1e3a02ac155008e01bc4a187b6808b000c21f8069020101064b18340807f23bc4708078805f002c0d18003007e00a4017802b023620f403081d300f622da017c05d0116002c0d183ff00aa118c00180450196017c19b88bb08be00bc020880e808b002c0d18045112d0176005800301160ffc41387f50083000c080875d0fe201043fb405b82021d5c3e287c90f96010626b8074807f002c0d182ad010a019c02d804110f6246c43d811f000620d42628299006a0ab413b82db06360ccc045831d04f2002c0d18171012e0cdc01f805d0312179409084870422091c0dc858b0b6a01de15b88e90f5501be3b288d3100500de154833101060fec00a80cf06f222ec01b819e809f134401a82ad0006008447b806911de032c22c8299009e005a034c4d1027e23e41fd8413012220b2028c09d0039010615683ff00aa10442018890807f0ab42df808501760b9a01bc2dd0969007606181370209002e3ef800b0e75006e06a896e8017000c034803d00361fd4477806f003a1d74065888b006e0cdc01f8041001615742a989a505121fcc0658037066e264c22d8050801700b42ed805712ce20ac0698189001501063c2899312ce03641b6878b0abe135c4a5403f805a032c19b87a50012264c12e87b901a600fc2ed845b0aba1ed42a98584803b01bc477801d007601043a787530eaa15a43b04041805a176c2ae855f0aa615dc2e180411116030c03b8081012a269407f82790512043c0f240818f0a1dbc1c080df0f1501de040878c80831eac02087c50f1e15a43ba4041805a161402088070f3615a43c3404180821fc42b4879480831e143b7845b06da037c4c7878b09aa13441be888c806f032c03b82a905b20dd44b6892111ca12d200ec2a905b20cc409780a1006e020c4398243045603a40f3838c80371d7403787ef11de026c00d801d003e1dcc445808f06e22384061876f01aa010204dc28711de026c047883910ee034c06a80a3032217743ce40a381a6177401d808b0f21026e14387730f6e208404d8949107206243d3808b1152029c01d401f803e00743ba4021855a0cc4054812f0142005404188b901ce00842744091855a00d404882dd132a24da050c37512a5010602080fe80a300fc3fb400b80a20024005833b11521f5204fc80906ce200a04cc00308bd005e13888c5002d022e154808a812f111c225880c81271f9c14287e2811f025404e87828113032c19b8907068a133c16480c0810f05ac4e0407f8f4e1eec07687d2801b0a3c382894d0246003203dc1df034100fe01f87f080bf032c19b8977001201c412e80e300be0214043403f805e13c4001803f0346113403d824d00fa135c10584b90e4101f600187f480f700bc3d5403f80fe0dac01784f100061fd426b80890f5200fc03d820b026e1c8444f83570dee260c06b8792807f1ea4001875b01b2082c09b807d0dee0d5c01f408980d2000c01787f509ae01fc278806d11de12e43d5875d0e761dfc06c80950df61bcc0778878807f1bec01f872080ff000c22287f480fb082c09b871e80f70dac27880690fd2135c25c872280e711141b584d7069d00be03387f1005e01cc3ae806b088a135c39d8075831e00b44a7407380de1d6c03784f100d6033c01784d7088a0dac001873900e61e4c03a800902122492017c95900de000c3b280030fd21f24226806b019e0dac3a3802d02aa02cc0178289050e1f64406880312f225aa03ac72310a6031a039c9350ac6249a030c1d306b900de145803680bb0a94030404d855a0132008c399002100de494803680ab22b4001c0050fda015400183f9067a0aac448841080ab000c1d0833d066a22fa01dc03b0ec21ecc06a8798807700ec3aa80d70ea5005e03c8018801f00d4262827706220a62001c0050fda027c15588bf0666000c02a8091002d000e3df80030e76003c3f98289117e0fe42ea800300ba01cc04f80750f9e17b43ae40758512056400f875b0b12224a039c061008b002c4ab8070801f003c02e809f05761fcc0ac87df00c6019c0224063830e1f3a022c7f70f5a))) (q (q (ReplayFast.packedGroup 4 0x36000800d053e209a00ec01701e20ffc02f8827007603ac1058137070a1bd200bc0f106e2007a005c00100660a3c04582a90e0a05d40918023001500263f98017007a002400e82b701e2014c02f803b0021007613c82850126003c3ff40118b5e16dc40e857900b200443f14017807a002402980030116067409e80f1002e026410581370e2d005e000803305520cc404188ef0046022c001837701121c7400b840700961c6c381812d0df900260788371003e1f8c400808b00121f4a00dc06d000100663d5806b0001005600287fa8023000401188ef11c21de400d8792801f0db400088c101b2063c2b0855f0b8a170c20f827506a100260ab8008801700fc00c4001800200f2004c115030e1602000c73b0002002400581a312b9002600187f5005e00043e7800b0012222c0338003006a0ab40158015003a06ac01085b50b8a26041d2801104ee013400782d7011a0e842698040804300d4156802b01a2032c00b827900ed007600a87cf0016002444580c300ce00742da85b70b8a15e44c083a511aa032c3f787f10f56010c3ca401d8016019c44582ad003a235414583a5075624dc4c082cb05b60b5c2e885c301a2032c04681d1058a1274055832f06ca1fc43d589850f29007600e801f050e0d9c2be87b2803f1ffc1b687b0802b) (ReplayFast.packedGroup 3 0x4004800b12e606740b5839d003200340c7888b11de04e4263820310de04dc38c8001000a009c3f787ed051e021c3888489060a1c4a006c00900160e74000801b0032009c44588e10186131c3f581370022004a005c00b001a006c00c80010fce005422388eb051a003c403400b801a110400540118012014c0018189107a04f2006c7f30882006c00c80010012009c47087ef06e20a1415b801101aa1e52004c0030fea002422389bf0001002603e80090017006c00c80010fbe002c01e828d001e1fc2005c00111d600f2004c01b003203c402980030f7e00f4004800b002e00740ce813d001a082c09b83850e29)) (q (ReplayFast.packedGroup 1 0x24005839d000205ac148800300a6006c4b9819d003203c4013888b11c221bc0b18139000e009405284610152087427380eb0489001600180530036) (ReplayFast.packedGroup 0 0x201943ae807d000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14470 : (runProg 6 (evenMask 217) (s14470,get4 s14470 0) p14470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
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
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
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
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h34 h38 h72 h86 h94 h98 h104
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6493 u30 30) u34 34) u94 94) u98 98)
  have u89 := (R (R (R (R Z6494 u30 30) u34 34) u94 94) u98 98)
  have u59 := (R (R (R (R Z6495 u30 30) u34 34) u94 94) u98 98)
  have u123 := (R (R (R (R Z6496 u30 30) u34 34) u94 94) u98 98)
  have u40 := (R (R (R (R (R Z7689 u30 30) u34 34) u94 94) u98 98) u104 104)
  have u46 := (R u40 (R u38 (R u37 Z1907 37) 38) 40)
  have u54 := (R u40 (R u38 (R u37 Z1908 37) 38) 40)
  have u6 := (R u40 (R u38 (R u37 Z1909 37) 38) 40)
  have u70 := (R (R (R (R (R Z6982 u6 6) u30 30) u34 34) u94 94) u98 98)
  have u110 := (R (R (R (R (R Z7691 u30 30) u34 34) u46 46) u94 94) u98 98)
  have u118 := (R (R (R (R (R Z7694 u30 30) u34 34) u54 54) u94 94) u98 98)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s14470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7750 u34 34) u98 98),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z1423 91),(R u101 Z2742 101),Z4052⟩,⟨Z501,Z1827,(R u121 Z2978 121),Z4496⟩,⟨(R Z801 u8 8),Z2235,Z3272,Z5378⟩,⟨(R (R Z1092 u69 69) u86 86),(R u110 Z2477 110),Z3517,(R (R Z7248 u34 34) u98 98)⟩⟩,⟨⟨(R u1 Z43 1),(R u27 Z1558 27),(R (R Z2830 u39 39) u53 53),Z4192⟩,⟨Z589,(R u101 Z1898 101),(R Z3099 u123 123),Z4568⟩,⟨(R u65 Z875 65),Z2261,Z3295,Z5749⟩,⟨Z1199,(R u118 Z2585 118),Z3615,Z7391⟩⟩,⟨⟨(R Z164 u8 8),(R u91 Z1597 91),(R u40 Z2865 40),Z4292⟩,⟨(R Z669 u69 69),(R Z2141 u34 34),(R u121 Z3150 121),Z4648⟩,⟨Z936,(R u110 (R Z2376 u102 102) 110),Z3317,(R (R Z6841 u34 34) u98 98)⟩,⟨Z1234,Z2652,Z3752,(R (R Z7522 u34 34) u98 98)⟩⟩,⟨⟨(R u72 Z336 72),(R u101 (R u65 Z1703 65) 101),(R u121 Z2931 121),(R Z4368 u86 86)⟩,⟨Z754,(R Z2217 u123 123),Z3240,Z4720⟩,⟨Z1014,Z2432,Z3388,(R (R Z7132 u34 34) u98 98)⟩,⟨(R u91 Z1381 91),Z2683,Z3859,(R (R Z7643 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7761 u34 34) u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1427 91),(R u118 Z2790 118),Z4084⟩,⟨(R u27 Z531 27),(R u40 Z1837 40),(R u121 Z2982 121),Z4516⟩,⟨(R u72 Z812 72),Z2239,Z3276,(R Z5463 u86 86)⟩,⟨Z1148,(R u57 Z2503 57),Z3545,(R (R Z7255 u34 34) u98 98)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u27 Z1566 27),Z2841,Z4244⟩,⟨Z611,(R u101 Z1995 101),(R Z3103 u123 123),Z4584⟩,⟨Z894,Z2267,Z3299,(R (R Z6753 u30 30) u94 94)⟩,⟨Z1206,Z2621,Z3645,(R (R Z7424 u34 34) u98 98)⟩⟩,⟨⟨(R u72 Z185 72),Z1614,(R u40 Z2876 40),Z4308⟩,⟨(R u70 Z702 70),(R Z2167 u98 98),(R u110 Z3187 110),Z4668⟩,⟨(R u27 Z954 27),Z2388,Z3337,(R (R Z6847 u34 34) u98 98)⟩,⟨(R u72 Z1247 72),Z2657,Z3763,(R (R Z7529 u34 34) u98 98)⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),(R (R Z1787 u33 33) u39 39),Z2946,Z4388⟩,⟨Z771,(R Z2222 u123 123),(R Z3259 u123 123),(R Z4962 u86 86)⟩,⟨Z1030,Z2442,Z3441,Z7154⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2687,Z3863,(R (R Z7650 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7823,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1446,(R u118 (R (R Z2804 u86 86) u102 102) 118),Z4108⟩,⟨(R u91 Z557 91),Z1864,Z3070,Z4536⟩,⟨(R u72 Z823 72),Z2251,Z3280,Z5532⟩,⟨Z1164,Z2537,Z3572,(R (R Z7322 u34 34) u98 98)⟩⟩,⟨⟨(R u1 Z101 1),(R u91 Z1580 91),Z2852,Z4260⟩,⟨Z617,(R u101 Z1999 101),(R u57 Z3118 57),Z4604⟩,⟨Z901,(R u110 (R u101 Z2304 101) 110),Z3307,Z6775⟩,⟨Z1214,(R Z2641 u123 123),Z3690,(R (R Z7446 u34 34) u98 98)⟩⟩,⟨⟨(R (R (R u70 (R Z298 u69 69) 70) u86 86) u102 102),(R Z1629 u30 30),(R u118 Z2886 118),(R Z4328 u86 86)⟩,⟨(R u110 (R u70 Z715 70) 110),(R Z2193 u59 59),(R u118 (R u110 Z3198 110) 118),Z4684⟩,⟨(R u91 Z980 91),(R (R Z2404 u39 39) u45 45),Z3352,(R (R Z7057 u30 30) u94 94)⟩,⟨Z1348,Z2662,Z3822,(R (R Z7588 u34 34) u98 98)⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z1813,(R u57 Z2951 57),Z4428⟩,⟨Z777,Z2226,Z3264,Z5017⟩,⟨Z1038,(R u40 Z2453 40),Z3465,Z7186⟩,⟨(R u27 Z1398 27),Z2692,Z3874,(R (R (R (R Z7692 u30 30) u34 34) u94 94) u98 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1495 u89 89) u94 94),Z2813,Z4152⟩,⟨Z579,(R (R Z1870 u98 98) u104 104),(R Z3076 u59 59),Z4552⟩,⟨(R u65 Z859 65),Z2256,Z3291,Z5539⟩,⟨Z1190,(R u118 Z2574 118),Z3578,(R (R Z7357 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1590 91),Z2856,Z4276⟩,⟨(R (R Z644 u5 5) u45 45),(R u57 Z2067 57),(R u121 Z3142 121),Z4624⟩,⟨(R Z931 u86 86),(R u101 Z2316 101),Z3311,(R (R Z6819 u34 34) u98 98)⟩,⟨(R Z1226 u8 8),Z2647,Z3708,(R (R Z7452 u34 34) u98 98)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z1656 u94 94),(R u118 Z2896 118),(R Z4352 u86 86)⟩,⟨Z733,Z2201,(R Z3232 u59 59),Z4704⟩,⟨Z1005,Z2427,Z3382,(R (R Z7097 u34 34) u98 98)⟩,⟨(R u27 Z1365 27),Z2675,Z3829,(R (R Z7595 u34 34) u98 98)⟩⟩,⟨⟨(R Z455 u89 89),Z1818,(R u121 Z2974 121),Z4456⟩,⟨Z787,Z2231,Z3268,Z5273⟩,⟨Z1044,(R u110 Z2465 110),Z3475,(R (R Z7228 u34 34) u98 98)⟩,⟨(R u27 Z1403 27),(R u118 (R u101 Z2729 101) 118),Z3882,(R (R Z7734 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7752 u34 34) u98 98),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z1424 91),(R u101 Z2745 101),Z4060⟩,⟨Z509,Z1828,(R u121 Z2979 121),Z4500⟩,⟨(R Z802 u8 8),Z2236,Z3273,(R Z5424 u86 86)⟩,⟨(R (R Z1093 u69 69) u86 86),Z2480,Z3519,(R (R Z7250 u34 34) u98 98)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u27 Z1559 27),(R Z2831 u39 39),Z4216⟩,⟨Z590,(R u101 Z1899 101),(R Z3100 u123 123),Z4572⟩,⟨(R Z878 u89 89),Z2263,Z3296,Z5849⟩,⟨Z1201,(R Z2591 u98 98),Z3616,Z7393⟩⟩,⟨⟨(R Z166 u8 8),(R u91 Z1598 91),Z2866,Z4296⟩,⟨Z671,(R u110 Z2144 110),(R (R Z3180 u30 30) u54 54),Z4656⟩,⟨(R u27 Z941 27),(R u110 (R Z2377 u102 102) 110),Z3319,(R (R Z6843 u34 34) u98 98)⟩,⟨(R u72 Z1235 72),Z2654,Z3754,(R (R Z7524 u34 34) u98 98)⟩⟩,⟨⟨(R Z352 u69 69),(R u101 (R u65 Z1704 65) 101),(R u121 Z2939 121),Z4372⟩,⟨Z764,(R Z2219 u123 123),Z3245,Z4724⟩,⟨Z1018,Z2433,Z3390,(R (R Z7133 u34 34) u98 98)⟩,⟨(R u91 Z1387 91),Z2684,Z3860,(R (R Z7645 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7762 u34 34) u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1428 91),(R u118 (R Z2800 u102 102) 118),Z4088⟩,⟨(R u91 Z544 91),Z1852,Z3052,Z4520⟩,⟨(R u72 Z817 72),Z2240,Z3277,(R Z5506 u86 86)⟩,⟨Z1151,(R u121 Z2516 121),Z3550,(R (R Z7256 u34 34) u98 98)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u27 Z1570 27),Z2842,Z4248⟩,⟨Z612,(R u101 Z1996 101),Z3105,Z4588⟩,⟨Z895,Z2268,Z3301,(R (R Z6754 u34 34) u98 98)⟩,⟨Z1208,Z2623,Z3649,(R (R (R (R Z7434 u30 30) u34 34) u94 94) u98 98)⟩⟩,⟨⟨(R u72 Z186 72),Z1615,(R u40 Z2878 40),Z4312⟩,⟨(R u110 (R u70 Z706 70) 110),Z2170,(R u118 (R u110 Z3192 110) 118),Z4672⟩,⟨(R u91 Z967 91),Z2392,Z3339,Z6877⟩,⟨(R Z1249 u86 86),Z2658,Z3775,(R (R Z7530 u34 34) u98 98)⟩⟩,⟨⟨(R u72 (R u70 Z390 70) 72),(R (R Z1788 u33 33) u39 39),(R u57 Z2947 57),Z4396⟩,⟨Z772,Z2223,(R Z3260 u123 123),Z4988⟩,⟨Z1031,(R u40 Z2443 40),Z3443,Z7174⟩,⟨Z1394,Z2688,Z3864,(R (R Z7651 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7848,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1447,(R u118 (R (R Z2805 u86 86) u102 102) 118),Z4112⟩,⟨(R u91 Z558 91),(R (R Z1865 u98 98) u104 104),(R Z3073 u59 59),Z4540⟩,⟨Z826,Z2253,Z3281,Z5533⟩,⟨Z1178,Z2541,Z3574,(R (R Z7333 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1584 91),Z2853,Z4264⟩,⟨Z621,(R u101 Z2000 101),(R u121 Z3132 121),Z4608⟩,⟨Z906,(R u110 (R u101 Z2307 101) 110),Z3308,(R (R Z6796 u34 34) u98 98)⟩,⟨Z1219,(R Z2642 u123 123),Z3691,(R (R Z7448 u34 34) u98 98)⟩⟩,⟨⟨Z300,(R Z1653 u94 94),(R u118 Z2887 118),(R Z4332 u86 86)⟩,⟨Z724,(R Z2195 u59 59),(R u118 (R u110 Z3201 110) 118),Z4692⟩,⟨Z989,(R (R Z2406 u39 39) u45 45),Z3353,(R (R Z7058 u34 34) u98 98)⟩,⟨(R (R Z1355 u89 89) u94 94),Z2663,Z3823,(R (R Z7590 u34 34) u98 98)⟩⟩,⟨⟨Z406,Z1814,(R u57 Z2952 57),Z4432⟩,⟨Z778,Z2227,Z3265,Z5053⟩,⟨Z1040,(R u40 Z2455 40),Z3469,(R (R Z7192 u34 34) u98 98)⟩,⟨(R u27 Z1399 27),Z2695,Z3875,(R (R (R (R Z7693 u30 30) u34 34) u94 94) u98 98)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1496 u89 89) u94 94),Z2815,Z4176⟩,⟨Z580,(R u101 Z1894 101),(R Z3077 u59 59),Z4556⟩,⟨(R u65 Z862 65),Z2257,Z3292,Z5566⟩,⟨Z1196,(R u118 Z2578 118),Z3589,(R (R Z7358 u34 34) u98 98)⟩⟩,⟨⟨Z141,(R u91 Z1591 91),Z2857,Z4280⟩,⟨Z660,(R u121 Z2106 121),(R u121 Z3143 121),Z4632⟩,⟨(R Z932 u86 86),(R u101 Z2317 101),Z3312,(R (R (R (R Z6829 u30 30) u34 34) u94 94) u98 98)⟩,⟨(R Z1227 u8 8),Z2649,Z3716,(R (R Z7491 u34 34) u98 98)⟩⟩,⟨⟨(R u72 Z332 72),Z1657,(R u118 Z2898 118),(R Z4356 u86 86)⟩,⟨Z738,Z2205,(R Z3233 u59 59),Z4708⟩,⟨Z1008,Z2429,Z3384,(R (R Z7108 u34 34) u98 98)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z2676,Z3830,(R (R Z7596 u34 34) u98 98)⟩⟩,⟨⟨Z475,(R u40 Z1823 40),(R u121 Z2975 121),Z4460⟩,⟨Z793,Z2232,Z3269,Z5309⟩,⟨(R (R Z1065 u5 5) u53 53),Z2467,Z3483,Z7231⟩,⟨(R u27 Z1404 27),(R u118 (R u101 Z2732 101) 118),Z3883,(R (R Z7737 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z7753 u34 34) u98 98),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u91 Z1425 91),(R u101 Z2746 101),(R Z4064 u86 86)⟩,⟨(R u27 Z518 27),(R u40 Z1835 40),(R u121 Z2980 121),Z4504⟩,⟨(R Z803 u8 8),Z2237,Z3274,(R Z5461 u86 86)⟩,⟨(R Z1094 u69 69),(R Z2486 u104 104),Z3524,(R (R Z7252 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z63 65),(R u27 Z1560 27),Z2837,Z4236⟩,⟨Z600,(R u101 Z1901 101),(R Z3101 u123 123),Z4576⟩,⟨Z883,Z2265,Z3297,(R (R Z6737 u30 30) u94 94)⟩,⟨Z1202,Z2594,Z3619,(R (R Z7401 u34 34) u98 98)⟩⟩,⟨⟨(R Z167 u8 8),Z1603,(R u40 Z2867 40),Z4300⟩,⟨Z672,(R u110 Z2155 110),(R (R Z3181 u30 30) u46 46),Z4660⟩,⟨(R u27 Z945 27),(R u110 (R Z2379 u102 102) 110),Z3321,(R (R Z6844 u34 34) u98 98)⟩,⟨Z1245,Z2655,Z3756,(R (R Z7526 u34 34) u98 98)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z1765,(R u121 Z2940 121),Z4380⟩,⟨Z768,(R Z2220 u123 123),Z3252,Z4728⟩,⟨Z1028,Z2435,Z3433,(R (R Z7135 u34 34) u98 98)⟩,⟨(R u91 Z1388 91),Z2685,Z3861,(R (R Z7647 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7764 u34 34) u98 98),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z1429 91),(R u118 (R (R Z2802 u86 86) u102 102) 118),Z4096⟩,⟨(R u91 Z548 91),Z1853,Z3063,Z4524⟩,⟨(R u72 Z818 72),Z2242,Z3278,(R Z5507 u86 86)⟩,⟨Z1152,(R u121 Z2525 121),Z3564,(R (R Z7297 u34 34) u98 98)⟩⟩,⟨⟨(R u1 Z89 1),(R u27 Z1571 27),Z2847,Z4252⟩,⟨Z613,(R u101 Z1997 101),(R u57 Z3106 57),Z4592⟩,⟨Z896,Z2270,Z3302,Z6760⟩,⟨Z1210,Z2626,Z3651,(R (R Z7439 u30 30) u94 94)⟩⟩,⟨⟨Z191,Z1626,(R u40 Z2879 40),(R Z4316 u86 86)⟩,⟨(R u70 Z708 70),Z2175,(R u118 Z3195 118),Z4676⟩,⟨(R u91 Z971 91),Z2401,Z3341,Z6879⟩,⟨(R (R Z1329 u25 25) u30 30),Z2660,Z3776,(R (R Z7568 u34 34) u98 98)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z1811,(R u57 Z2949 57),Z4412⟩,⟨Z774,Z2224,(R Z3262 u123 123),Z5002⟩,⟨Z1036,(R u40 Z2444 40),Z3449,(R (R Z7177 u30 30) u94 94)⟩,⟨(R u27 Z1395 27),Z2690,Z3866,(R (R (R (R Z7688 u30 30) u34 34) u94 94) u98 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1469 u25 25) u30 30),Z2806,Z4116⟩,⟨Z576,(R (R Z1866 u98 98) u104 104),(R Z3074 u59 59),Z4544⟩,⟨(R u1 Z836 1),Z2254,Z3282,Z5535⟩,⟨Z1186,(R (R Z2562 u34 34) u54 54),Z3575,(R (R (R (R Z7343 u30 30) u34 34) u94 94) u98 98)⟩⟩,⟨⟨(R u65 Z127 65),(R u91 Z1585 91),Z2854,Z4268⟩,⟨(R Z639 u5 5),(R Z2009 u104 104),(R u121 Z3136 121),Z4612⟩,⟨Z924,(R u110 (R u101 Z2310 101) 110),Z3309,Z6804⟩,⟨(R Z1224 u8 8),(R Z2644 u123 123),Z3694,(R (R Z7449 u34 34) u98 98)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z1654 u94 94),(R u118 Z2889 118),(R Z4336 u86 86)⟩,⟨Z726,Z2197,Z3211,Z4696⟩,⟨Z1001,Z2414,Z3357,(R (R Z7072 u34 34) u98 98)⟩,⟨(R (R Z1356 u89 89) u94 94),Z2665,Z3824,(R (R Z7592 u34 34) u98 98)⟩⟩,⟨⟨(R u1 Z411 1),Z1815,(R u57 Z2953 57),Z4448⟩,⟨Z783,Z2228,Z3266,Z5261⟩,⟨Z1041,(R u110 Z2462 110),Z3470,(R (R Z7205 u34 34) u98 98)⟩,⟨(R u27 Z1400 27),Z2697,Z3880,(R (R (R (R Z7695 u30 30) u34 34) u94 94) u98 98)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1498 u89 89) u94 94),Z2824,Z4180⟩,⟨Z583,(R u101 Z1895 101),Z3092,Z4560⟩,⟨(R u65 Z866 65),Z2258,Z3293,Z5568⟩,⟨Z1197,(R u118 Z2580 118),Z3595,(R (R Z7360 u34 34) u98 98)⟩⟩,⟨⟨Z161,(R u91 Z1592 91),Z2858,Z4284⟩,⟨(R Z666 u69 69),(R u121 Z2109 121),(R u121 Z3144 121),Z4636⟩,⟨(R Z934 u86 86),(R u101 Z2320 101),Z3313,(R (R Z6835 u30 30) u94 94)⟩,⟨Z1232,Z2650,Z3719,(R (R Z7502 u34 34) u98 98)⟩⟩,⟨⟨(R u72 Z334 72),(R Z1658 u94 94),(R u118 Z2900 118),(R Z4360 u86 86)⟩,⟨Z739,Z2207,(R Z3234 u59 59),Z4712⟩,⟨Z1011,Z2430,Z3385,(R (R (R (R Z7118 u30 30) u34 34) u94 94) u98 98)⟩,⟨(R u91 Z1379 91),Z2678,Z3854,Z7626⟩⟩,⟨⟨Z478,(R u40 Z1824 40),(R u121 Z2976 121),Z4468⟩,⟨Z796,Z2233,Z3270,Z5333⟩,⟨(R (R Z1089 u69 69) u86 86),(R u110 Z2473 110),Z3495,Z7234⟩,⟨(R u91 Z1421 91),(R u118 (R u101 Z2734 101) 118),Z3884,(R (R Z7739 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7759 u34 34) u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1426 91),(R u118 Z2780 118),Z4080⟩,⟨(R u27 Z522 27),(R u40 Z1836 40),(R u121 Z2981 121),Z4508⟩,⟨(R u72 Z805 72),Z2238,Z3275,(R Z5462 u86 86)⟩,⟨Z1096,(R u57 Z2490 57),Z3525,(R (R Z7253 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z64 65),(R u27 Z1565 27),Z2839,Z4240⟩,⟨Z606,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R Z3102 u123 123),Z4580⟩,⟨Z884,Z2266,Z3298,(R (R Z6738 u34 34) u98 98)⟩,⟨Z1203,Z2600,Z3642,(R (R Z7413 u34 34) u98 98)⟩⟩,⟨⟨(R u72 Z184 72),Z1606,(R u40 Z2869 40),Z4304⟩,⟨(R u110 Z701 110),(R u110 Z2156 110),(R u118 Z3186 118),Z4664⟩,⟨(R u27 Z951 27),Z2382,Z3326,(R (R Z6846 u34 34) u98 98)⟩,⟨(R u72 Z1246 72),Z2656,Z3757,(R (R Z7527 u34 34) u98 98)⟩⟩,⟨⟨(R u72 (R u70 Z381 70) 72),Z1773,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4384⟩,⟨Z770,(R Z2221 u123 123),(R Z3258 u123 123),Z4732⟩,⟨Z1029,(R u40 Z2440 40),Z3437,(R (R Z7136 u34 34) u98 98)⟩,⟨(R u91 Z1390 91),Z2686,Z3862,(R (R Z7648 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7768 u34 34) u98 98),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z1430 91),(R u118 (R (R Z2803 u86 86) u102 102) 118),Z4104⟩,⟨(R u91 Z554 91),Z1854,Z3069,Z4532⟩,⟨(R u72 Z821 72),Z2243,Z3279,(R Z5508 u86 86)⟩,⟨Z1158,(R u121 Z2529 121),Z3569,(R (R Z7310 u34 34) u98 98)⟩⟩,⟨⟨(R u1 Z92 1),(R u27 Z1572 27),Z2850,(R Z4256 u86 86)⟩,⟨Z614,(R u101 Z1998 101),(R u57 Z3112 57),Z4596⟩,⟨Z898,Z2275,Z3304,(R (R Z6769 u34 34) u98 98)⟩,⟨Z1212,Z2632,Z3689,(R (R Z7444 u34 34) u98 98)⟩⟩,⟨⟨(R u72 (R u70 Z284 70) 72),(R Z1628 u30 30),(R Z2881 u54 54),(R Z4320 u86 86)⟩,⟨(R u110 (R u70 Z712 70) 110),Z2188,(R u110 Z3196 110),Z4680⟩,⟨(R u91 Z977 91),(R (R Z2403 u39 39) u45 45),Z3351,(R (R Z7043 u34 34) u98 98)⟩,⟨(R (R Z1330 u25 25) u30 30),Z2661,Z3820,(R (R (R (R Z7578 u30 30) u34 34) u94 94) u98 98)⟩⟩,⟨⟨(R u72 (R u70 Z393 70) 72),Z1812,(R u57 Z2950 57),Z4416⟩,⟨Z775,Z2225,(R Z3263 u123 123),Z5014⟩,⟨Z1037,Z2445,Z3463,(R (R Z7178 u34 34) u98 98)⟩,⟨(R u27 Z1397 27),Z2691,Z3868,(R (R (R (R Z7690 u30 30) u34 34) u94 94) u98 98)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1470 u25 25) u30 30),Z2811,Z4120⟩,⟨Z578,(R (R Z1867 u98 98) u104 104),(R Z3075 u59 59),Z4548⟩,⟨(R Z852 u25 25),Z2255,Z3283,Z5538⟩,⟨Z1188,(R u118 Z2568 118),Z3577,(R (R Z7351 u30 30) u94 94)⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1586 91),Z2855,Z4272⟩,⟨(R (R Z640 u5 5) u45 45),(R u40 (R (R Z2036 u8 8) u39 39) 40),(R u121 Z3138 121),Z4620⟩,⟨(R Z930 u86 86),(R u110 (R u101 Z2311 101) 110),Z3310,(R (R Z6808 u34 34) u98 98)⟩,⟨(R Z1225 u8 8),(R Z2646 u123 123),Z3696,(R (R Z7451 u34 34) u98 98)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z1655 u94 94),Z2890,(R Z4348 u86 86)⟩,⟨Z728,Z2198,Z3219,Z4700⟩,⟨Z1002,Z2418,Z3359,(R (R Z7085 u34 34) u98 98)⟩,⟨(R Z1357 u89 89),Z2667,Z3825,(R (R Z7593 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z450 65),Z1817,(R u121 Z2973 121),Z4452⟩,⟨Z784,Z2229,Z3267,Z5264⟩,⟨Z1042,(R u110 Z2464 110),Z3472,(R (R Z7217 u34 34) u98 98)⟩,⟨(R u27 Z1401 27),Z2699,Z3881,(R (R (R (R Z7696 u30 30) u34 34) u94 94) u98 98)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u27 Z1554 27),(R (R Z2829 u39 39) u53 53),Z4184⟩,⟨Z588,(R u101 Z1896 101),Z3095,Z4564⟩,⟨(R u65 Z868 65),Z2260,Z3294,Z5734⟩,⟨Z1198,Z2582,Z3613,(R (R Z7361 u34 34) u98 98)⟩⟩,⟨⟨(R Z163 u8 8),(R u91 Z1596 91),Z2859,Z4288⟩,⟨(R Z668 u69 69),Z2112,(R u121 Z3149 121),Z4640⟩,⟨(R Z935 u86 86),(R u110 Z2365 110),Z3316,(R (R Z6839 u34 34) u98 98)⟩,⟨(R u72 Z1233 72),Z2651,Z3750,(R (R (R (R Z7512 u30 30) u34 34) u94 94) u98 98)⟩⟩,⟨⟨(R u72 Z335 72),(R u101 (R u65 Z1698 65) 101),(R Z2910 u104 104),(R Z4364 u86 86)⟩,⟨Z747,Z2214,Z3239,Z4716⟩,⟨Z1013,Z2431,Z3386,(R (R Z7130 u34 34) u98 98)⟩,⟨(R u91 Z1380 91),Z2680,Z3858,(R (R (R (R Z7633 u30 30) u34 34) u94 94) u98 98)⟩⟩,⟨⟨Z498,(R u40 Z1825 40),(R u121 Z2977 121),Z4476⟩,⟨(R Z799 u8 8),Z2234,Z3271,Z5363⟩,⟨(R (R Z1091 u69 69) u86 86),(R u110 Z2474 110),Z3512,(R (R (R (R Z7238 u30 30) u34 34) u94 94) u98 98)⟩,⟨(R u91 Z1422 91),(R u118 (R u101 Z2736 101) 118),Z3886,(R (R Z7749 u34 34) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14470 ok14470)
