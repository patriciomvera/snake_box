import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s22099 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436636262) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 16643981408) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 8707854076080038838292) (lf 13490512009) (lf 13490512009)) (lf 8389599349)) (node (node (lf 900812294652502148) (lf 1135014319756378152) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 25841409253391) (lf 1112473780288176148) (lf 25841409253391) (lf 25841409253391)) (node (lf 66526426882073) (lf 8117360116132747804708) (lf 66526426882073) (lf 66526426882073)) (lf 139104664527069)) (node (node (lf 119307280507029) (lf 1144021520621748288) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564839) (lf 120955406614536) (lf 1564839) (lf 1564839)) (node (lf 70925010329681) (lf 129757271130206) (lf 70925010329681) (lf 70925010329681)) (lf 3227925)) (node (node (lf 88521357582479) (lf 136349911810076) (lf 88521357582479) (lf 88521357582479)) (node (lf 1135012671697289372) (lf 17180917772) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 16040943787) (lf 3375461))) (node (node (node (lf 1335435) (lf 83572212629528) (lf 1335435) (lf 1335435)) (node (lf 10920724719606218145828) (lf 9371720694350722990108) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 761869) (lf 96767358402586) (lf 761869) (lf 761869)) (lf 16443547861)) (node (node (lf 1204243) (lf 1135001673426501676) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651726) (lf 1112510065246175268) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1117012018962530504) (lf 114360618450986) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 9445881518900173848766)) (node (node (lf 7969822186296669536392) (lf 1135024766928781398) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8120639513) (lf 972858889278226444) (lf 8120639513) (lf 8120639513)) (node (lf 15504023779) (lf 9445795936206219739228) (lf 15504023779) (lf 15504023779)) (lf 3162411)) (node (node (lf 1318945) (lf 11275075624) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 6493947546356924235790) (lf 17114341567) (lf 17114341567)) (lf 201218077802542) (lf 3375481))) (node (node (node (lf 1105927) (lf 85771235885084) (lf 1105927) (lf 1105927)) (node (lf 1342097980676988962) (lf 1144000075715575836) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 12544308438262711230484) (lf 90170691190816) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 13872528070710259286072)) (node (node (lf 83418980840616371454885892) (lf 864790093830291508) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953460911) (lf 14765416540) (lf 12953460911) (lf 12953460911)) (node (lf 68725987057693) (lf 140749300564016) (lf 68725987057693) (lf 68725987057693)) (lf 141304358969537)) (node (node (lf 18143888236557) (lf 1144040762276560998) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104749883086422042) (lf 10737680396) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1099008066820260004) (lf 3359035)) (node (node (lf 106113677910173) (lf 116559910174766) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575585) (lf 8117540248023215046670) (lf 12953575585) (lf 12953575585)) (lf 1958065) (lf 3408255))) (node (node (node (lf 40134926082057) (lf 86870747512862) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403964965) (lf 135799618306060) (lf 59926403964965) (lf 59926403964965)) (node (lf 103367511432038939215151126) (lf 7969930276531855818784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16846250171)) (node (node (lf 10671562903) (lf 1135014320964337722) (lf 10671562903) (lf 10671562903)) (node (lf 134702591025317) (lf 792708304429219848) (lf 134702591025317) (lf 134702591025317)) (node (lf 1576329145255452702) (lf 129755660517446) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 3227913)) (node (node (lf 121506840682645) (lf 136349643374616) (lf 121506840682645) (lf 121506840682645)) (node (lf 12550774941) (lf 1062942977795899404) (lf 12550774941) (lf 12550774941)) (lf 1892521) (lf 3342673)) (node (node (lf 1351717) (lf 13422559304) (lf 1351717) (lf 1351717)) (node (lf 1468220762355195910) (lf 8707583860102396117012) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1007699) (lf 13087703092)))) (node (node (node (node (lf 286739) (lf 16913031292) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 138553766936676) (lf 11745435815) (lf 11745435815)) (node (lf 14564270217) (lf 6493974574551758274586) (lf 14564270217) (lf 14564270217)) (lf 8389566565)) (node (node (lf 3020136461) (lf 878297596391964716) (lf 3020136461) (lf 3020136461)) (node (lf 97318524477583) (lf 16577101844) (lf 97318524477583) (lf 97318524477583)) (node (lf 66526963769417) (lf 120957285662756) (lf 66526963769417) (lf 66526963769417)) (lf 9445872513900345131228)) (node (node (lf 88520954912905) (lf 1144024269602144328) (lf 88520954912905) (lf 88520954912905)) (node (lf 2023591) (lf 140746616209416) (lf 2023591) (lf 2023591)) (node (lf 70925010313305) (lf 8191327260602071187536) (lf 70925010313305) (lf 70925010313305)) (lf 3195163)) (node (node (lf 122608365609119) (lf 94568603549726) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362592315) (lf 990910671452045324) (lf 4362592315) (lf 4362592315)) (lf 1941613) (lf 3539301))) (node (node (node (lf 1597603) (lf 1143997877564981272) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 837755299040804892) (lf 11879653543) (lf 11879653543)) (node (lf 1712328) (lf 114359544709146) (lf 1712328) (lf 1712328)) (lf 1040503)) (node (node (lf 14161191059) (lf 878304193596047406) (lf 14161191059) (lf 14161191059)) (node (lf 26941189365801) (lf 16577331248) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832853203) (lf 7969930282029413957674) (lf 14832853203) (lf 14832853203)) (lf 70927023841377)) (node (node (lf 32437539397651) (lf 126456924258400) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711622837) (lf 720660604922314764) (lf 16711622837) (lf 16711622837)) (lf 1603345246266892386) (lf 3359023)) (node (node (lf 53328528793625) (lf 95669054717996) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819226783) (lf 7969759129850410778638) (lf 12819226783) (lf 12819226783)) (lf 16040943791) (lf 3473785))) (node (node (node (lf 2617368583) (lf 1116999920441557020) (lf 2617368583) (lf 2617368583)) (node (lf 129204361732267) (lf 9298113870836938735660) (lf 129204361732267) (lf 129204361732267)) (node (lf 134705007239381) (lf 7969759139746015428640) (lf 134705007239381) (lf 134705007239381)) (lf 9445854497302812229816)) (node (node (lf 99516071190661) (lf 1035926879670681652) (lf 99516071190661) (lf 99516071190661)) (node (lf 483379) (lf 16577822828) (lf 483379) (lf 483379)) (node (lf 138553297944788) (lf 8117540266714912718896) (lf 138553297944788) (lf 138553297944788)) (lf 17249018049)) (node (node (lf 51129237069837) (lf 1144052853146370172) (lf 51129237069837) (lf 51129237069837)) (node (lf 16845889723) (lf 1153009474127265804) (lf 16845889723) (lf 16845889723)) (lf 13208400238163494748198) (lf 3375425)) (node (node (lf 88521290514584) (lf 116560312827956) (lf 88521290514584) (lf 88521290514584)) (node (lf 12953460897) (lf 5903651739295679725588) (lf 12953460897) (lf 12953460897)) (lf 1941713) (lf 13087473688))) (node (node (node (lf 9740205152083657170950) (lf 774711504212951080) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59926672416781) (lf 96760446189580) (lf 59926672416781) (lf 59926672416781)) (node (lf 122609976631495) (lf 9445705831228323332128) (lf 122609976631495) (lf 122609976631495)) (lf 70926889492573)) (node (node (lf 14429642899) (lf 963875882702389312) (lf 14429642899) (lf 14429642899)) (node (lf 134702322458773) (lf 1062924286097981448) (lf 134702322458773) (lf 134702322458773)) (node (lf 140202699579551) (lf 122059750096976) (lf 140202699579551) (lf 140202699579551)) (lf 3195149)) (node (node (lf 1302559) (lf 92369446043676) (lf 1302559) (lf 1302559)) (node (lf 12953493661) (lf 972874282441244684) (lf 12953493661) (lf 12953493661)) (lf 16711983273) (lf 3359063)) (node (node (lf 55528894341157) (lf 14227865684) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 96766955749396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056437) (lf 13087801408)))) (node (node (node (node (lf 1204357) (lf 756688309610414104) (lf 1204357) (lf 1204357)) (node (lf 11745419399) (lf 864774697781821464) (lf 11745419399) (lf 11745419399)) (node (lf 1925339) (lf 8707583863400931000346) (lf 1925339) (lf 1925339)) (lf 7852564533)) (node (node (lf 148437156880390) (lf 878307491996762156) (lf 148437156880390) (lf 148437156880390)) (node (lf 105015105904783) (lf 1112511164086730778) (lf 105015105904783) (lf 105015105904783)) (node (lf 103972048137830297584074776) (lf 8707854084876131860516) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 115457138711704186634616894)) (node (node (lf 119307280490633) (lf 1117009268907638868) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825639465) (lf 972855590743293964) (lf 3825639465) (lf 3825639465)) (node (lf 53332287299617) (lf 8707854109065387671632) (lf 53332287299617) (lf 53332287299617)) (lf 3178785)) (node (node (lf 122606218043535) (lf 10603986974) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341807) (lf 1153040260453302284) (lf 4228341807) (lf 4228341807)) (lf 16980484331) (lf 3211631))) (node (node (node (lf 1409359877) (lf 756690508633669660) (lf 1409359877) (lf 1409359877)) (node (lf 12416524453) (lf 9150449837458353291292) (lf 12416524453) (lf 12416524453)) (node (lf 14295916691) (lf 8117540254620284813338) (lf 14295916691) (lf 14295916691)) (lf 2089207)) (node (node (lf 7748434236364146507923) (lf 954870335063883822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681343016) (lf 1112511165563125808) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16846151899) (lf 8707854088174666743850) (lf 16846151899) (lf 16846151899)) (lf 70927023611969)) (node (node (lf 120409073901723) (lf 138551552344160) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416524441) (lf 972862187813158924) (lf 12416524441) (lf 12416524441)) (lf 1603345246266892324) (lf 3244337)) (node (node (lf 53330676293661) (lf 109962706092076) (lf 53330676293661) (lf 53330676293661)) (node (lf 70922862469153) (lf 8117360104038119899150) (lf 70922862469153) (lf 70922862469153)) (lf 140203773485231) (lf 3219847))) (node (node (node (lf 10134560903) (lf 1144021518205829148) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695816810634) (lf 1116988373153349678) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1098999269854716114) (lf 7969786161343779700768) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 8523833403)) (node (node (lf 7822122132367603810436) (lf 1135014320561684532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466515) (lf 1153057308789440600) (lf 1466515) (lf 1466515)) (node (lf 138553297895580) (lf 8707854091473201627184) (lf 138553297895580) (lf 138553297895580)) (lf 3318163)) (node (node (lf 51129237020685) (lf 92369177608216) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 990882084149297164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040911015) (lf 3547567)) (node (node (lf 105563922071704) (lf 125356808634426) (lf 105563922071704) (lf 105563922071704)) (node (lf 141300197695649) (lf 7969687075554907602964) (lf 141300197695649) (lf 141300197695649)) (lf 15906513073) (lf 13087522846))) (node (node (node (lf 92919001325701) (lf 837761898996252712) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739125925) (lf 135802974158860) (lf 130303739125925) (lf 130303739125925)) (node (lf 9076770979996205891734) (lf 6494019616045590200356) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14020088513050675347548)) (node (node (lf 1253401) (lf 1026926277485690944) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 87970057289736) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139652943757470) (lf 120960775323736) (lf 139652943757470) (lf 139652943757470)) (lf 3162383)) (node (node (lf 52229017165839) (lf 102265050841116) (lf 52229017165839) (lf 52229017165839)) (node (lf 16980123805) (lf 1071953475719790604) (lf 16980123805) (lf 16980123805)) (lf 1646761) (lf 3211615)) (node (node (lf 125905424130181) (lf 139652204838996) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535120453641) (lf 114359142055956) (lf 44535120453641) (lf 44535120453641)) (lf 2056439) (lf 14228676692)))) (node (node (node (node (lf 1204359) (lf 864774700667502616) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 6420241642551826022428) (lf 1384489) (lf 1384489)) (node (lf 761937) (lf 6494019610548032061466) (lf 761937) (lf 761937)) (lf 16712114357)) (node (node (lf 86871016292486) (lf 107213927219244) (lf 86871016292486) (lf 86871016292486)) (node (lf 131404458745999) (lf 1112511164489383968) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311441666201) (lf 8117360119431282688042) (lf 119311441666201) (lf 119311441666201)) (lf 140203773386943)) (node (node (lf 119309428007049) (lf 117657073090646) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543129) (lf 738671705165299724) (lf 4362543129) (lf 4362543129)) (node (lf 106390194929471083827036192) (lf 9445723876413158424664) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3375401)) (node (node (lf 8191210140627843104918) (lf 139648580960286) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 1153042459476590604) (lf 8523341855) (lf 8523341855)) (lf 1135037413930598572) (lf 3342703))) (node (node (node (lf 10000343173) (lf 878297595318222876) (lf 10000343173) (lf 10000343173)) (node (lf 6789194545579406164104) (lf 9298059818845317169180) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1744981) (lf 8191345245313766752282) (lf 1744981) (lf 1744981)) (lf 13872528070710259515480)) (node (node (lf 46732801187861) (lf 1135002772938129454) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369129474381414440) (lf 13959618640) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 9224371956933029675162) (lf 118759067680816) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926620958785)) (node (node (lf 8043618171440365453450) (lf 1135032463510175844) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 1153006175592333324) (lf 1531963) (lf 1531963)) (lf 16443613413) (lf 3473717)) (node (node (lf 10625756967207516225564) (lf 125355869110316) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11806492703664705503264) (lf 120955809267726) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 17248936173) (lf 3441021))) (node (node (node (lf 11208351879) (lf 837756401438113822) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131685) (lf 1135017065582428232) (lf 26941055131685) (lf 26941055131685)) (node (lf 1098999269653364884) (lf 118757993938976) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980598971)) (node (node (lf 7822230220957885309060) (lf 878307492936286266) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11363716797751741530132) (lf 1112518865231642718) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 69825498701855) (lf 114362497499206) (lf 69825498701855) (lf 69825498701855)) (lf 3547567)) (node (node (lf 10537361557) (lf 105563317338136) (lf 10537361557) (lf 10537361557)) (node (lf 16980123835) (lf 891806189405683724) (lf 16980123835) (lf 16980123835)) (lf 15504023753) (lf 3342663)) (node (node (lf 11476967587) (lf 12885688384) (lf 11476967587) (lf 11476967587)) (node (lf 1859779) (lf 6272613642368306118676) (lf 1859779) (lf 1859779)) (lf 17248690353) (lf 13087637548))) (node (node (node (lf 900803497552822404) (lf 92368305651752) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433647) (lf 129754385448972) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 8117333094534983532580) (lf 53332287348821) (lf 53332287348821)) (lf 16980599005)) (node (node (lf 48930482233353) (lf 1116999922857476160) (lf 48930482233353) (lf 48930482233353)) (node (lf 2023609) (lf 8117360100739585015816) (lf 2023609) (lf 2023609)) (node (lf 53332690051105) (lf 122060555403356) (lf 53332690051105) (lf 53332690051105)) (lf 3293455)) (node (node (lf 88521357615255) (lf 117658213859356) (lf 88521357615255) (lf 88521357615255)) (node (lf 16979959965) (lf 14764703756) (lf 16979959965) (lf 16979959965)) (lf 16846266603) (lf 3375457)) (node (node (lf 8412490009117514285188) (lf 138552827412566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 7969930269934786052116) (lf 14027399367) (lf 14027399367)) (lf 1859795) (lf 1597536))))) (node (node (node (node (node (lf 155653) (lf 16644137080) (lf 155653) (lf 155653)) (node (lf 3154452519) (lf 16912449632) (lf 3154452519) (lf 3154452519)) (node (lf 14564335817) (lf 9445723839029763080212) (lf 14564335817) (lf 14564335817)) (lf 8121131109)) (node (node (lf 1171595) (lf 1144006673658003496) (lf 1171595) (lf 1171595)) (node (lf 61026049810447) (lf 1112477078823108628) (lf 61026049810447) (lf 61026049810447)) (node (lf 66526963769429) (lf 8707655926492527198244) (lf 66526963769429) (lf 66526963769429)) (lf 16980549869)) (node (node (lf 88520954929289) (lf 109964249792584) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564823) (lf 122054918258696) (lf 1564823) (lf 1564823)) (node (lf 53332689952801) (lf 130857722298476) (lf 53332689952801) (lf 53332689952801)) (lf 3277077)) (node (node (lf 122606352326807) (lf 138548935098396) (lf 122606352326807) (lf 122606352326807)) (node (lf 1135009372759752860) (lf 990900775847247884) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 15772442795) (lf 3391845))) (node (node (node (lf 1597579) (lf 1116976279800709144) (lf 1597579) (lf 1597579)) (node (lf 10920724715757726105608) (lf 783712103512260636) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 892941) (lf 7969786158045244817434) (lf 892941) (lf 892941)) (lf 16443547829)) (node (node (lf 1812111379) (lf 1144008872681259052) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 12013879338) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1117012018962530456) (lf 120957688315946) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 9408965512754617893054)) (node (node (lf 7969822190145161576584) (lf 125353654517856) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953526453) (lf 990873288056143884) (lf 12953526453) (lf 12953526453)) (lf 15772459235) (lf 3195179)) (node (node (lf 35736342749213) (lf 136350717116456) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325103) (lf 7969714093854136991758) (lf 12819325103) (lf 12819325103)) (lf 201219084509230) (lf 3408249))) (node (node (node (lf 1006706695) (lf 107212853477404) (lf 1006706695) (lf 1006706695)) (node (lf 1342104577880981547) (lf 9372062967922403770396) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 121510599237843) (lf 7969732118148251156512) (lf 121510599237843) (lf 121510599237843)) (lf 16712114393)) (node (node (lf 99516071190675) (lf 878307492533633076) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460909) (lf 16577691740) (lf 12953460909) (lf 12953460909)) (node (lf 68725718556701) (lf 8191246178216592326704) (lf 68725718556701) (lf 68725718556701)) (lf 17249067201)) (node (node (lf 51129505521691) (lf 1135043458626453624) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124557991190806554) (lf 891800691847462924) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1892455) (lf 3391803)) (node (node (lf 106113677910169) (lf 11677728814) (lf 106113677910169) (lf 106113677910169)) (node (lf 17248559295) (lf 8191327224318187470862) (lf 17248559295) (lf 17248559295)) (lf 17248936145) (lf 3441023))) (node (node (node (lf 9740061028098481635332) (lf 1116979578335592478) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926403964941) (lf 98416625664012) (lf 59926403964941) (lf 59926403964941)) (node (lf 122610110882003) (lf 8117540257918819696672) (lf 122610110882003) (lf 122610110882003)) (lf 16846119099)) (node (node (lf 10268893319) (lf 900827140743299136) (lf 10268893319) (lf 10268893319)) (node (lf 12148056213) (lf 9126903816) (lf 12148056213) (lf 12148056213)) (node (lf 12913288357932668993566) (lf 130855172161606) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3293449)) (node (node (lf 14832378013) (lf 138548666662936) (lf 14832378013) (lf 14832378013)) (node (lf 16980074669) (lf 11811553292) (lf 16980074669) (lf 16980074669)) (lf 2040037) (lf 3375445)) (node (node (lf 29140078370853) (lf 136352864600136) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575462789314) (lf 8117306064141126238228) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 811091) (lf 12483387450)))) (node (node (node (node (lf 1161947396767268868) (lf 17046790270) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 15503532199) (lf 138555109113976) (lf 15503532199) (lf 15503532199)) (node (lf 972891882211819656) (lf 87971265249306) (lf 972891882211819656) (lf 972891882211819656)) (lf 8389566549)) (node (node (lf 1206988891270258692) (lf 810742500255236140) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 105015240155279) (lf 1112518860265586708) (lf 105015240155279) (lf 105015240155279)) (node (lf 66526963769369) (lf 129753378816036) (lf 66526963769369) (lf 66526963769369)) (lf 2089087)) (node (node (lf 101715631349909) (lf 116557561462868) (lf 101715631349909) (lf 101715631349909)) (node (lf 2023575) (lf 8117540244724680163336) (lf 2023575) (lf 2023575)) (node (lf 70925010313297) (lf 8707836094666878156880) (lf 70925010313297) (lf 70925010313297)) (lf 3277083)) (node (node (lf 87421577519247) (lf 102265185058846) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592303) (lf 999917870841004044) (lf 4362592303) (lf 4362592303)) (lf 8389501029) (lf 3359079))) (node (node (node (lf 7158066364012550996100) (lf 1144021517937393688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766217) (lf 9150422815860589019164) (lf 11342766217) (lf 11342766217)) (node (lf 5839167571) (lf 120956614574106) (lf 5839167571) (lf 5839167571)) (lf 974951)) (node (node (lf 10403111059) (lf 864786795295408174) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622125) (lf 990888681219186736) (lf 35737416622125) (lf 35737416622125)) (node (lf 16846135515) (lf 8117540263416377835562) (lf 16846135515) (lf 16846135515)) (lf 70927023841345)) (node (node (lf 1270031589472165906) (lf 136348770959456) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12953526441) (lf 738675003700232204) (lf 12953526441) (lf 12953526441)) (lf 13134604257418382426148) (lf 3440943)) (node (node (lf 53330676293663) (lf 98967589650476) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325167) (lf 96766553096206) (lf 17114325167) (lf 17114325167)) (lf 17114718439) (lf 3506553))) (node (node (node (lf 4764852231) (lf 1134992877333479452) (lf 4764852231) (lf 4764852231)) (node (lf 129205167055019) (lf 9371909854331165917228) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510599237781) (lf 8117333092335960277024) (lf 121510599237781) (lf 121510599237781)) (lf 2056315)) (node (node (lf 117110136316053) (lf 1116991672963498036) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482931) (lf 16577839214) (lf 1482931) (lf 1482931)) (node (lf 121510666338460) (lf 8191327243009885143088) (lf 121510666338460) (lf 121510666338460)) (lf 1157564759124410560)) (node (node (lf 18143888187405) (lf 1144052856904466556) (lf 18143888187405) (lf 18143888187405)) (node (lf 12550758555) (lf 792723697592205324) (lf 12550758555) (lf 12550758555)) (lf 15504007367) (lf 3408193)) (node (node (lf 864779649745649816) (lf 116560715481146) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17248559281) (lf 6051225691885624573972) (lf 17248559281) (lf 17248559281)) (lf 1941681) (lf 10470121500))) (node (node (node (lf 9740205152083657170948) (lf 878296496611885096) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59926403915789) (lf 96765009592332) (lf 59926403915789) (lf 59926403915789)) (node (lf 118211661586583) (lf 8191345248612301635616) (lf 118211661586583) (lf 118211661586583)) (lf 14020102025499227619436)) (node (node (lf 14429708439) (lf 963877535526600768) (lf 14429708439) (lf 14429708439)) (node (lf 9002839869819446395028) (lf 78074452492296) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139652943790294) (lf 129756331606096) (lf 139652943790294) (lf 139652943790294)) (lf 3244301)) (node (node (lf 18144022454287) (lf 94568469331996) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980123829) (lf 990888681219162124) (lf 16980123829) (lf 16980123829)) (lf 15369576617) (lf 3424599)) (node (node (lf 99517145063587) (lf 125358553464916) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035945575395639430) (lf 7969786154746709934100) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2007267) (lf 13422911560)))) (node (node (node (node (lf 1335429) (lf 774702708119928856) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 7895918118056491204636) (lf 15503581351) (lf 15503581351)) (node (lf 1794187) (lf 7969732114849716273178) (lf 1794187) (lf 1794187)) (lf 16980582645)) (node (node (lf 148437157003279) (lf 954857688331354156) (lf 148437157003279) (lf 148437157003279)) (node (lf 131404458746027) (lf 12013797408) (lf 131404458746027) (lf 131404458746027)) (node (lf 136903762043093) (lf 96768432144426) (lf 136903762043093) (lf 136903762043093)) (lf 141304358985951)) (node (node (lf 101715631349897) (lf 1135023663659057236) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825639449) (lf 990869989521211404) (lf 3825639449) (lf 3825639449)) (node (lf 70925010280481) (lf 9445723872015111913552) (lf 70925010280481) (lf 70925010280481)) (lf 3211553)) (node (node (lf 122608365592719) (lf 125354929586206) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341791) (lf 999920069864292364) (lf 4228341791) (lf 4228341791)) (lf 15906726061) (lf 3260783))) (node (node (node (lf 2483101701) (lf 774704907143184412) (lf 2483101701) (lf 2483101701)) (node (lf 11342749833) (lf 9371810766343270563868) (lf 11342749833) (lf 11342749833)) (node (lf 14698602707) (lf 8191327230915257237530) (lf 14698602707) (lf 14698602707)) (lf 2023655)) (node (node (lf 1220629) (lf 95666840535086) (lf 1220629) (lf 1220629)) (node (lf 1369121227842879528) (lf 16577511494) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14967070875) (lf 9445723851124390985770) (lf 14967070875) (lf 14967070875)) (lf 70926889590881)) (node (node (lf 6862900449933387776138) (lf 139647305891936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622825) (lf 990876586591076364) (lf 16711622825) (lf 16711622825)) (lf 15906676963) (lf 3309873)) (node (node (lf 53330676293657) (lf 116559775957036) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806208975238511067168) (lf 8191147080333092323342) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 140203773452463) (lf 3375485))) (node (node (node (lf 11208302727) (lf 756691608145297438) (lf 11208302727) (lf 11208302727)) (node (lf 8633913990596238000266) (lf 1135002771931267118) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 990910679573217428) (lf 8117360113933724549152) (lf 990910679573217428) (lf 990910679573217428)) (lf 17114833147)) (node (node (lf 7822230220957885309074) (lf 1144013270727770164) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482805) (lf 1112511168515915868) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 8781641067768174051376) (lf 1826911) (lf 1826911)) (lf 3416479)) (node (node (lf 88521223397525) (lf 94568200896536) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953542837) (lf 1153011673150554124) (lf 12953542837) (lf 12953542837)) (lf 15503777959) (lf 3162439)) (node (node (lf 1335331) (lf 136351925076026) (lf 1335331) (lf 1335331)) (node (lf 9445602264933327044768) (lf 8117261028144852451348) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2105553) (lf 11275427880))) (node (node (node (lf 110511187370117) (lf 864783496760524840) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906218155) (lf 135803645329420) (lf 15906218155) (lf 15906218155)) (node (lf 9076798002144061472918) (lf 93469494558756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249050875)) (node (node (lf 18143619751945) (lf 1035933476740448320) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564857) (lf 90169080578056) (lf 1564857) (lf 1564857)) (node (lf 53332690051161) (lf 122060286967896) (lf 53332690051161) (lf 53332690051161)) (lf 3211535)) (node (node (lf 52228882915351) (lf 105563585773596) (lf 52228882915351) (lf 52228882915351)) (node (lf 12148121757) (lf 13288128524) (lf 12148121757) (lf 12148121757)) (lf 1117019166727536808) (lf 3277151)) (node (node (lf 125906229436549) (lf 14362083414) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964745) (lf 118757188632596) (lf 48933166964745) (lf 48933166964745)) (lf 2023635) (lf 14362435670)))) (node (node (node (node (lf 1335431) (lf 878307490654584856) (lf 1335431) (lf 1335431)) (node (lf 31339370061861) (lf 7822194192156302082076) (lf 31339370061861) (lf 31339370061861)) (node (lf 893009) (lf 93468823470106) (lf 893009) (lf 893009)) (lf 16980549861)) (node (node (lf 95667109314694) (lf 1026927928967725100) (lf 95667109314694) (lf 95667109314694)) (node (lf 7010555477762724118670) (lf 1112485875990003748) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 136903762043033) (lf 8191147095726255112234) (lf 136903762043033) (lf 136903762043033)) (lf 9445881521099734106334)) (node (node (lf 6789122479188201341064) (lf 117660831187030) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8120705081) (lf 792714901499052044) (lf 8120705081) (lf 8120705081)) (node (lf 106390194929469984315408416) (lf 9445732883612413182040) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (lf 3408169)) (node (node (lf 8191210140627843104910) (lf 94569274638376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575611) (lf 1062971565098647564) (lf 12953575611) (lf 12953575611)) (lf 1957999) (lf 3482023))) (node (node (node (lf 11074084997) (lf 810733704162213916) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 963856088607408156) (lf 1400875) (lf 1400875)) (node (lf 51133264076821) (lf 8707854079378573721626) (lf 51133264076821) (lf 51133264076821)) (lf 13872528070710259515448)) (node (node (lf 83417800140907063963435012) (lf 1135014320159031342) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 16577593424) (lf 11879702701) (lf 11879702701)) (node (lf 1810525) (lf 120958090969136) (lf 1810525) (lf 1810525)) (lf 17249067261)) (node (node (lf 8043618172539877081226) (lf 1144039662764933220) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11584834533905444192282) (lf 738678302235164684) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 15906676901) (lf 3522869)) (node (node (lf 10625756967207516225560) (lf 136350985551916) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 96718788228421268019740704) (lf 129751902421006) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16040960177) (lf 3539325))) (node (node (node (lf 13355835527) (lf 864777999202385950) (lf 13355835527) (lf 13355835527)) (node (lf 26941055131661) (lf 1144031961552781398) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098999269854716052) (lf 120957017227296) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 17114816747)) (node (node (lf 1237015) (lf 102263910301754) (lf 1237015) (lf 1237015)) (node (lf 12416622757) (lf 1153057309192093790) (lf 12416622757) (lf 12416622757)) (node (lf 69825364418591) (lf 118760544075846) (lf 69825364418591) (lf 69825364418591)) (lf 3383707)) (node (node (lf 121506572230805) (lf 109961363914776) (lf 121506572230805) (lf 121506572230805)) (node (lf 12550840493) (lf 972870983906312204) (lf 12550840493) (lf 12550840493)) (lf 15504023721) (lf 3178833)) (node (node (lf 15235063971) (lf 136352327729216) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 87970862596116) (lf 1630279) (lf 1630279)) (lf 1153052362329948336) (lf 11678081070))) (node (node (node (lf 900812293645844612) (lf 107213658783784) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 26941189349391) (lf 140754065293324) (lf 26941189349391) (lf 26941189349391)) (node (lf 66526426882133) (lf 8707628904894762926116) (lf 66526426882133) (lf 66526426882133)) (lf 17249050869)) (node (node (lf 84628054252200188107210772) (lf 1135012668542779456) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564851) (lf 108860778528776) (lf 1564851) (lf 1564851)) (node (lf 53332690018385) (lf 129757136912476) (lf 53332690018385) (lf 53332690018385)) (lf 3326223)) (node (node (lf 88521357615247) (lf 10469769244) (lf 88521357615247) (lf 88521357615247)) (node (lf 864793395117523100) (lf 14898937868) (lf 864793395117523100) (lf 864793395117523100)) (lf 15906726059) (lf 3490145)) (node (node (lf 8412526037914533249156) (lf 139652339056726) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912455614601) (lf 8117540251321749930004) (lf 114912455614601) (lf 114912455614601)) (lf 1728691) (lf 15301959780))))) (node (node (node (node (node (lf 286725) (lf 16644595832) (lf 286725) (lf 286725)) (node (lf 6912548903) (lf 17046683744) (lf 6912548903) (lf 6912548903)) (node (lf 119311039013001) (lf 6051252716781923729434) (lf 119311039013001) (lf 119311039013001)) (lf 8121131093)) (node (node (lf 1269899) (lf 1144021519011135528) (lf 1269899) (lf 1269899)) (node (lf 91277957943850287122169894) (lf 806237801720135700) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 66526426865737) (lf 108862657576996) (lf 66526426865737) (lf 66526426865737)) (lf 16980549853)) (node (node (lf 119307817394327) (lf 1117002671837872200) (lf 119307817394327) (lf 119307817394327)) (node (lf 2023615) (lf 129751499767816) (lf 2023615) (lf 2023615)) (node (lf 70925010329633) (lf 140753327095916) (lf 70925010329633) (lf 70925010329633)) (lf 3408153)) (node (node (lf 105014166282383) (lf 139648446742556) (lf 105014166282383) (lf 105014166282383)) (node (lf 1135012671294636188) (lf 1153030364848504844) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 16846250155) (lf 3424613))) (node (node (node (lf 1335443) (lf 1134990678310223896) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 9150368772665060474908) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 8117360110635189665818) (lf 1712209) (lf 1712209)) (lf 16443416757)) (node (node (lf 10134659219) (lf 1144021519279570988) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 16577282090) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1117012018828214424) (lf 129753781469226) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 2105473)) (node (node (lf 7969822190145161560200) (lf 125357412614240) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416622761) (lf 999880487445102604) (lf 12416622761) (lf 12416622761)) (lf 8634112179769926238370) (lf 3309867)) (node (node (lf 53328528793629) (lf 138549740404776) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325087) (lf 93468018163726) (lf 12819325087) (lf 12819325087)) (lf 1648386740300070958) (lf 3424633))) (node (node (node (lf 4764803079) (lf 1026927927893983260) (lf 4764803079) (lf 4764803079)) (node (lf 1342104577746755618) (lf 9371729710346070769708) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 119311307530389) (lf 8117306070738196004896) (lf 119311307530389) (lf 119311307530389)) (lf 17249018073)) (node (node (lf 99516339658901) (lf 98965375418420) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460905) (lf 16577708126) (lf 12953460905) (lf 12953460905)) (node (lf 139103053766869) (lf 7969930285327948841008) (lf 139103053766869) (lf 139103053766869)) (lf 17249050873)) (node (node (lf 15944730714125) (lf 1144050654123114616) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325099) (lf 972865486348091404) (lf 12819325099) (lf 12819325099)) (lf 61029808365639) (lf 3440955)) (node (node (lf 106113677893785) (lf 125356003328046) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744801) (lf 8707836058382994440206) (lf 141300197744801) (lf 141300197744801)) (lf 16040730801) (lf 3539327))) (node (node (node (lf 9740205143286557491204) (lf 1135014319085289502) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 135800021008396) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110881991) (lf 8191327234213792120864) (lf 122610110881991) (lf 122610110881991)) (lf 9372081034554964132026)) (node (node (lf 14429659287) (lf 954868683447631936) (lf 14429659287) (lf 14429659287)) (node (lf 16443154597) (lf 891787497707765768) (lf 16443154597) (lf 16443154597)) (node (lf 122610245099679) (lf 118761215164496) (lf 122610245099679) (lf 122610245099679)) (lf 3326217)) (node (node (lf 14832345237) (lf 139648178307096) (lf 14832345237) (lf 14832345237)) (node (lf 16980074653) (lf 891809487940616204) (lf 16980074653) (lf 16980074653)) (lf 1876169) (lf 3391829)) (node (node (lf 55528357437477) (lf 138551887888456) (lf 55528357437477) (lf 55528357437477)) (node (lf 963880284776317062) (lf 93468420816916) (lf 963880284776317062) (lf 963880284776317062)) (lf 111830139851395718072385586) (lf 13087752250)))) (node (node (node (node (lf 1106053) (lf 17047249022) (lf 1106053) (lf 1106053)) (node (lf 11745419427) (lf 139654620758136) (lf 11745419427) (lf 11745419427)) (node (lf 1794243) (lf 7969714100451206758426) (lf 1794243) (lf 1794243)) (lf 8389566517)) (node (node (lf 1171471) (lf 878300894926897196) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 1112477079225761818) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526426767385) (lf 8117540260117842952228) (lf 66526426767385) (lf 66526426767385)) (lf 70927023726687)) (node (node (lf 119307817394325) (lf 1026937276360065108) (lf 119307817394325) (lf 119307817394325)) (node (lf 9076653869361316282518) (lf 792711602964119564) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010313249) (lf 9445705857616602398800) (lf 70925010313249) (lf 70925010313249)) (lf 3408159)) (node (node (lf 105014032031887) (lf 105563719991326) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592287) (lf 1062968266563715084) (lf 4362592287) (lf 4362592287)) (lf 68726792429613) (lf 3424615))) (node (node (node (lf 1089541) (lf 711654512359882780) (lf 1089541) (lf 1089541)) (node (lf 97318121808009) (lf 9371783744745506291740) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430150867) (lf 129752707727386) (lf 14430150867) (lf 14430150867)) (lf 974935)) (node (node (lf 14161207443) (lf 878307492130979886) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622121) (lf 990888683031461936) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832853147) (lf 8707836073776157229098) (lf 14832853147) (lf 14832853147)) (lf 70927023808609)) (node (node (lf 1270046982769180699) (lf 136352529055840) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12953526425) (lf 792718200033984524) (lf 12953526425) (lf 12953526425)) (lf 1603340847750594596) (lf 3178801)) (node (node (lf 35736342732825) (lf 102266124582956) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325151) (lf 7674638246268285353998) (lf 17114325151) (lf 17114325151)) (lf 16040911023) (lf 3539321))) (node (node (node (lf 4765048839) (lf 1135014318951071772) (lf 4765048839) (lf 4765048839)) (node (lf 6862972516324592599178) (lf 1135001672419639340) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134704738771093) (lf 8707628902695739670560) (lf 134704738771093) (lf 134704738771093)) (lf 8523849851)) (node (node (lf 117110136348821) (lf 1116999922052169780) (lf 117110136348821) (lf 117110136348821)) (node (lf 1532083) (lf 1112510068198965328) (lf 1532083) (lf 1532083)) (node (lf 138553297944732) (lf 8781623053369664536624) (lf 138553297944732) (lf 138553297944732)) (lf 3195139)) (node (node (lf 51129505521685) (lf 85772107743256) (lf 51129505521685) (lf 51129505521685)) (node (lf 16845856939) (lf 11006148620) (lf 16845856939) (lf 16845856939)) (lf 15504007335) (lf 3440961)) (node (node (lf 105563922088092) (lf 117660227125306) (lf 105563922088092) (lf 105563922088092)) (node (lf 17248559265) (lf 6272586620770541846548) (lf 17248559265) (lf 17248559265)) (lf 17248919761) (lf 13087506460))) (node (node (node (lf 92919001325703) (lf 783718703467708456) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318390292645) (lf 1466380) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061571270) (lf 8707854082677108604960) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14020102025499227619420)) (node (node (lf 14429642887) (lf 105562445185088) (lf 14429642887) (lf 14429642887)) (node (lf 516153) (lf 81372987424776) (lf 516153) (lf 516153)) (node (lf 122610177982622) (lf 130855843250256) (lf 122610177982622) (lf 122610177982622)) (lf 3260685)) (node (node (lf 52229017165851) (lf 95667980976156) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953428125) (lf 999895880608120844) (lf 12953428125) (lf 12953428125)) (lf 2040009) (lf 3227993)) (node (node (lf 99517413531813) (lf 136353669906516) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 8117360107336654782484) (lf 1646665) (lf 1646665)) (lf 2007251) (lf 13423370312)))) (node (node (node (node (lf 1597573) (lf 783709907374686232) (lf 1597573) (lf 1597573)) (node (lf 15503515783) (lf 711654509474201628) (lf 15503515783) (lf 15503515783)) (node (lf 1925259) (lf 8117306067439661121562) (lf 1925259) (lf 1925259)) (lf 16712114405)) (node (node (lf 1215997190170861574) (lf 963877534184423468) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 131403384971407) (lf 16577200160) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441764505) (lf 7674638261661448142890) (lf 119311441764505) (lf 119311441764505)) (lf 141304358887647)) (node (node (lf 119307817394313) (lf 1135023667417153620) (lf 119307817394313) (lf 119307817394313)) (node (lf 8120639541) (lf 693635708220506124) (lf 8120639541) (lf 8120639541)) (node (lf 70925010214945) (lf 9445732879214366670928) (lf 70925010214945) (lf 70925010214945)) (lf 3277089)) (node (node (lf 7010483411371519295630) (lf 136350046027806) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341883) (lf 1062970465587003404) (lf 8523341883) (lf 8523341883)) (lf 16980484325) (lf 3285391))) (node (node (node (lf 1409392645) (lf 878296495806578716) (lf 1409392645) (lf 1409392645)) (node (lf 12416589993) (lf 7822320292945868685340) (lf 12416589993) (lf 12416589993)) (node (lf 14430134419) (lf 8707836064980064206874) (lf 14430134419) (lf 14430134419)) (lf 2023639)) (node (node (lf 29139004497941) (lf 1116988374428614702) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369129474381430828) (lf 13959299123) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14698569883) (lf 108863462883376) (lf 14698569883) (lf 14698569883)) (lf 70926889590849)) (node (node (lf 8043492070650799079562) (lf 139651063988320) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622809) (lf 999883785980035084) (lf 16711622809) (lf 16711622809)) (lf 15369789605) (lf 3326257)) (node (node (lf 10625612834976808796184) (lf 117659287601196) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 11806492703664705568816) (lf 108861181181966) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1144045712696983726) (lf 3391869))) (node (node (node (lf 13355786375) (lf 774706006654812190) (lf 13355786375) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 954873078608461896) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9003002018649834406036) (lf 8191147090228696973344) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16980599019)) (node (node (lf 7822230218758660702340) (lf 1144021519816441908) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11363446580124630417428) (lf 1112518865097424988) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 69825498701911) (lf 9445723854422925869104) (lf 69825498701911) (lf 69825498701911)) (lf 3449251)) (node (node (lf 10805813403) (lf 95667712540696) (lf 10805813403) (lf 10805813403)) (node (lf 12953542829) (lf 792726996127137804) (lf 12953542829) (lf 12953542829)) (lf 9076870067985174806694) (lf 3227975)) (node (node (lf 2885984291) (lf 138550948364346) (lf 2885984291) (lf 2885984291)) (node (lf 1630403) (lf 8707556838504631844884) (lf 1630403) (lf 1630403)) (lf 2105521) (lf 13087604776))) (node (node (node (lf 110512261243017) (lf 878307491728326696) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906218149) (lf 135804182265868) (lf 15906218149) (lf 15906218149)) (node (lf 9076798001593970114710) (lf 7674611236765148987428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139105067180253)) (node (node (lf 48930482233365) (lf 1035935129564659776) (lf 48930482233365) (lf 48930482233365)) (node (lf 1515687) (lf 93467615510536) (lf 1515687) (lf 1515687)) (node (lf 53332690051153) (lf 129756868477016) (lf 53332690051153) (lf 53332690051153)) (lf 3244303)) (node (node (lf 52228882915343) (lf 109961632350236) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980025517) (lf 13959299084) (lf 16980025517) (lf 16980025517)) (lf 16040960235) (lf 3318163)) (node (node (lf 6641602578041397330052) (lf 125358687682646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933703852041) (lf 120956211920916) (lf 48933703852041) (lf 48933703852041)) (lf 2056419) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 900803497686532120) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 774704904257503260) (lf 26940786647049) (lf 26940786647049)) (node (lf 663565) (lf 7969759136447480545306) (lf 663565) (lf 663565)) (lf 16980549845)) (node (node (lf 95668115988618) (lf 1116987274916986924) (lf 95668115988618) (lf 95668115988618)) (node (lf 8781505959783715651750) (lf 12013830180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307448473) (lf 8707655929791062081578) (lf 119311307448473) (lf 119311307448473)) (lf 9445881521099734106302)) (node (node (lf 7969714099905612644488) (lf 1117010364661170262) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3825541145) (lf 9932275724) (lf 3825541145) (lf 3825541145)) (node (lf 1859683) (lf 8707863122861712195676) (lf 1859683) (lf 1859683)) (lf 3424553)) (node (node (lf 8191210140627843072142) (lf 102265856147496) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575599) (lf 1153051255569743884) (lf 12953575599) (lf 12953575599)) (lf 69826438291503) (lf 3359091))) (node (node (node (lf 11074183301) (lf 864776899690758172) (lf 11074183301) (lf 11074183301)) (node (lf 32438747504683) (lf 9371909845535072895004) (lf 32438747504683) (lf 32438747504683)) (node (lf 12544308438262711230546) (lf 9445723842328297963546) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 113643749955258445950812216)) (node (node (lf 83418980732527781374738436) (lf 1144021519413788718) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783081) (lf 14496981080) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725987057749) (lf 129754184122416) (lf 68725987057749) (lf 68725987057749)) (lf 141304359002305)) (node (node (lf 1286173) (lf 1117019164512288870) (lf 1286173) (lf 1286173)) (node (lf 11585104751532957909034) (lf 765699900402040844) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16443547813) (lf 3359031)) (node (node (lf 10625756967207516209176) (lf 138550008840236) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11806492703664302850080) (lf 130851414065166) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 2105583) (lf 3359103))) (node (node (node (lf 13356032135) (lf 878307491057238046) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416811) (lf 12013600776) (lf 59926672416811) (lf 59926672416811)) (node (lf 1761367) (lf 129753110380576) (lf 1761367) (lf 1761367)) (lf 17114816731)) (node (node (lf 5838725143) (lf 1116994971498381370) (lf 5838725143) (lf 5838725143)) (node (lf 12416622741) (lf 666607512983797768) (lf 12416622741) (lf 12416622741)) (node (lf 1576329145255452758) (lf 120959567364166) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3178761)) (node (node (lf 14832345243) (lf 116558433779736) (lf 14832345243) (lf 14832345243)) (node (lf 12550840477) (lf 990885382684229644) (lf 12550840477) (lf 12550840477)) (lf 2040039) (lf 3244369)) (node (node (lf 11476983971) (lf 138551351017536) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 7969714097152671875092) (lf 56630687899719) (lf 56630687899719)) (lf 958563) (lf 13087653934))) (node (node (node (lf 7379454317793297612932) (lf 1116999921246863400) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026184060971) (lf 12013649934) (lf 61026184060971) (lf 61026184060971)) (node (lf 66526963769431) (lf 96768029491236) (lf 66526963769431) (lf 66526963769431)) (lf 141304224653533)) (node (node (lf 88520954929301) (lf 1135014321366990912) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466535) (lf 114358336749576) (lf 1466535) (lf 1466535)) (node (lf 70925010329689) (lf 130856648556636) (lf 70925010329689) (lf 70925010329689)) (lf 3178773)) (node (node (lf 105014166282395) (lf 125354795368476) (lf 105014166282395) (lf 105014166282395)) (node (lf 1135012671697354924) (lf 15838576652) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 16040943843) (lf 3514795)) (node (node (lf 8412526040113556504708) (lf 15301640288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270279) (lf 8191327227616722354196) (lf 14564270279) (lf 14564270279)) (lf 9224480056518695862450) (lf 15302418532))))) (node (node (node (node (node (lf 286727) (lf 16912572540) (lf 286727) (lf 286727)) (node (lf 6912598055) (lf 136354743648356) (lf 6912598055) (lf 6912598055)) (node (lf 14027399305) (lf 6272613645666841002010) (lf 14027399305) (lf 14027399305)) (lf 8121131061)) (node (node (lf 1400971) (lf 783720902490964012) (lf 1400971) (lf 1400971)) (node (lf 97318524510351) (lf 12013699092) (lf 97318524510351) (lf 97318524510351)) (node (lf 66526426865689) (lf 114360215797796) (lf 66526426865689) (lf 66526426865689)) (lf 16980484317)) (node (node (lf 119307280507017) (lf 1135017070347386952) (lf 119307280507017) (lf 119307280507017)) (node (lf 1368215) (lf 130851011411976) (lf 1368215) (lf 1368215)) (node (lf 53332555800657) (lf 8117540284307098763344) (lf 53332555800657) (lf 53332555800657)) (lf 3162395)) (node (node (lf 122606352326799) (lf 92369580261406) (lf 122606352326799) (lf 122606352326799)) (node (lf 1564735) (lf 972891874627551244) (lf 1564735) (lf 1564735)) (lf 9224444023324234498218) (lf 3457381))) (node (node (node (lf 1597587) (lf 1135014318682636312) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 9371729701549977747484) (lf 11342766245) (lf 11342766245)) (node (lf 184724396580936) (lf 8191147086930162090010) (lf 184724396580936) (lf 184724396580936)) (lf 991351)) (node (node (lf 10403094675) (lf 810743599766863918) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 12013928496) (lf 1450033) (lf 1450033)) (node (lf 14967087323) (lf 130853293113386) (lf 14967087323) (lf 14967087323)) (lf 70927023841401)) (node (node (lf 32437673631771) (lf 126453166162016) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 1153002877057400844) (lf 12416622745) (lf 12416622745)) (lf 59930162520101) (lf 3326251)) (node (node (lf 35736342749209) (lf 139649252048936) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325179) (lf 7674611224670521081870) (lf 17114325179) (lf 17114325179)) (lf 17114718443) (lf 3449251))) (node (node (node (lf 1543626759) (lf 1116978478823964700) (lf 1543626759) (lf 1543626759)) (node (lf 102816082665643) (lf 954857685445673004) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510330785941) (lf 93469226123296) (lf 121510330785941) (lf 121510330785941)) (lf 16711884985)) (node (node (lf 117108525703317) (lf 1026927929504596020) (lf 117108525703317) (lf 117108525703317)) (node (lf 434227) (lf 15839158380) (lf 434227) (lf 434227)) (node (lf 139103053717661) (lf 8117504237917893689392) (lf 139103053717661) (lf 139103053717661)) (lf 17249050817)) (node (node (lf 51129237069845) (lf 1144050657881211000) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325083) (lf 990879885126008844) (lf 12819325083) (lf 12819325083)) (lf 13208400242012121219110) (lf 3350935)) (node (node (lf 864779649745649816) (lf 138550143057966) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953526433) (lf 9445705821332718682126) (lf 12953526433) (lf 12953526433)) (lf 2105581) (lf 10201686040))) (node (node (node (lf 9740205152082650513412) (lf 1144001176099864606) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926672416805) (lf 135800423710732) (lf 59926672416805) (lf 59926672416805)) (node (lf 122610110881943) (lf 8707836068278599090208) (lf 122610110881943) (lf 122610110881943)) (lf 2072701)) (node (node (lf 10671546515) (lf 954870336271843392) (lf 10671546515) (lf 10671546515)) (node (lf 16443154581) (lf 990866690986311688) (lf 16443154581) (lf 16443154581)) (node (lf 140202699612319) (lf 120960238452816) (lf 140202699612319) (lf 140202699612319)) (lf 3178765)) (node (node (lf 990879889489084564) (lf 86871887822876) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953493677) (lf 936845484885409804) (lf 12953493677) (lf 12953493677)) (lf 1876137) (lf 3424597)) (node (node (lf 55528894308389) (lf 139651399532616) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035937878814244998) (lf 7969759133148945661972) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2023669) (lf 12886040640)))) (node (node (node (node (lf 1138821) (lf 711652313336627224) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 139654889193596) (lf 15503515811) (lf 15503515811)) (node (lf 1925315) (lf 8117288053041151606810) (lf 1925315) (lf 1925315)) (lf 7852564565)) (node (node (lf 148436083138566) (lf 864785695783780396) (lf 148436083138566) (lf 148436083138566)) (node (lf 131403384971431) (lf 16577151002) (lf 131403384971431) (lf 131403384971431)) (node (lf 103971162662587912732344344) (lf 8707836070477622345764) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 115457138711704186634747966)) (node (node (lf 101715094446217) (lf 1117009265149542484) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543157) (lf 9529573388) (lf 4362543157) (lf 4362543157)) (node (lf 70925010280529) (lf 8191345275000580702288) (lf 70925010280529) (lf 70925010280529)) (lf 3440927)) (node (node (lf 122606218076303) (lf 117658348077086) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523358271) (lf 1071975465952673804) (lf 8523358271) (lf 8523358271)) (lf 7315693613) (lf 3162479))) (node (node (node (lf 872488965) (lf 878288799225069596) (lf 872488965) (lf 872488965)) (node (lf 101716168319113) (lf 864776896805077020) (lf 101716168319113) (lf 101716168319113)) (node (lf 14698586323) (lf 7969930273233320935450) (lf 14698586323) (lf 14698586323)) (lf 2040055)) (node (node (lf 14161240211) (lf 900815592314437678) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 1112510066051481648) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967070931) (lf 9445705836725881471018) (lf 14967070931) (lf 14967070931)) (lf 70927023808577)) (node (node (lf 1270046982634954770) (lf 138547794247776) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 16711688377) (lf 10334978060) (lf 16711688377) (lf 16711688377)) (lf 1603345245797105700) (lf 3211569)) (node (node (lf 53328528777241) (lf 105564659515436) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581121) (lf 7969786151448175050766) (lf 1581121) (lf 1581121)) (lf 17114718383) (lf 3187075))) (node (node (node (lf 9597689991) (lf 1144000076588236828) (lf 9597689991) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 9372062976718496792620) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134705007206549) (lf 96767761055776) (lf 134705007206549) (lf 134705007206549)) (lf 8389615675)) (node (node (lf 6641530511650192507012) (lf 1135006071473012788) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466531) (lf 1112511168247480408) (lf 1466531) (lf 1466531)) (node (lf 1135028616763703452) (lf 8191345257408394657840) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3219847)) (node (node (lf 51129505521677) (lf 86871619387416) (lf 51129505521677) (lf 51129505521677)) (node (lf 16845856923) (lf 972867685371379724) (lf 16845856923) (lf 16845856923)) (lf 16040911047) (lf 3522881)) (node (node (lf 105563922088088) (lf 12483035194) (lf 105563922088088) (lf 105563922088088)) (node (lf 106115288670369) (lf 84672327663636) (lf 106115288670369) (lf 106115288670369)) (lf 17248919729) (lf 10604339230))) (node (node (node (lf 110511187370119) (lf 810740301231980584) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234469) (lf 2023436) (lf 11611234469) (lf 11611234469)) (node (lf 9076798002144061571222) (lf 9445723845626832846880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020102025499227553884)) (node (node (lf 7895918115861830975622) (lf 107215269396544) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516135) (lf 84671522357256) (lf 516135) (lf 516135)) (node (lf 139652943790238) (lf 140751448047696) (lf 139652943790238) (lf 139652943790238)) (lf 3293453)) (node (node (lf 52229017165847) (lf 98966515908636) (lf 52229017165847) (lf 52229017165847)) (node (lf 16980123821) (lf 1062946276330831884) (lf 16980123821) (lf 16980123821)) (lf 2039977) (lf 3162463)) (node (node (lf 125906229469349) (lf 138552693194836) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933703852103) (lf 8191147083631627206676) (lf 48933703852103) (lf 48933703852103)) (lf 2007219) (lf 14228217940)))) (node (node (node (node (lf 1138823) (lf 810731505138958360) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 9371657643955939688476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128657491771530) (lf 8707601877799440515098) (lf 128657491771530) (lf 128657491771530)) (lf 16712114389)) (node (node (lf 96217938911367) (lf 94567328907308) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384938639) (lf 1112510064977739808) (lf 131403384938639) (lf 131403384938639)) (node (lf 136903762043081) (lf 7969786166841337839658) (lf 136903762043081) (lf 136903762043081)) (lf 141304358756543)) (node (node (lf 119309428072601) (lf 1144030866671910996) (lf 119309428072601) (lf 119309428072601)) (node (lf 4362543145) (lf 720657306387382284) (lf 4362543145) (lf 4362543145)) (node (lf 106390194929471084095537184) (lf 8191345279398627213400) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3326241)) (node (node (lf 8191075032088930599054) (lf 138549069316126) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341871) (lf 1071977664975962124) (lf 8523341871) (lf 8523341871)) (lf 16980484269) (lf 3309935))) (node (node (node (lf 2483134469) (lf 783712106397941788) (lf 2483134469) (lf 2483134469)) (node (lf 12416524425) (lf 900805693824106524) (lf 12416524425) (lf 12416524425)) (node (lf 14698569875) (lf 9445705827929788448794) (lf 14698569875) (lf 14698569875)) (lf 2039929)) (node (node (lf 46732801155093) (lf 1116999921649516590) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369129474381430824) (lf 13960110160) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16846119067) (lf 114361021104176) (lf 16846119067) (lf 16846119067)) (lf 70926889394241)) (node (node (lf 8043618172539944263818) (lf 1117018065000661092) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9150449853405299277976) (lf 1062934181702746124) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 130307497681061) (lf 3391797)) (node (node (lf 10625756950164884652056) (lf 11543511084) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11806492703664705568800) (lf 114358739402766) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1958125) (lf 3416479))) (node (node (node (lf 10134610055) (lf 783713205909569566) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 9298113886230101524552) (lf 1417261) (lf 1417261)) (node (lf 1098997070630109332) (lf 114359947362336) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16980599003)) (node (node (lf 7822230220957683957892) (lf 864793392365174842) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11363716797751741530148) (lf 1153057309057876060) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332690001951) (lf 9445795912016963928112) (lf 53332690001951) (lf 53332690001951)) (lf 3482023)) (node (node (lf 121506840682651) (lf 98966247473176) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953542813) (lf 11408850956) (lf 12953542813) (lf 12953542813)) (lf 1892581) (lf 3260743)) (node (node (lf 11208532131) (lf 116561118134336) (lf 11208532131) (lf 11208532131)) (node (lf 1728707) (lf 6051252713483388846100) (lf 1728707) (lf 1728707)) (lf 1712305) (lf 11543863340))) (node (node (node (lf 756688309476966532) (lf 954855489308098600) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062946280693907620) (lf 135804450734092) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1777753) (lf 7969759141945038684196) (lf 1777753) (lf 1777753)) (lf 16980599021)) (node (node (lf 48929945329673) (lf 1116998270033264704) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515671) (lf 96766150443016) (lf 1515671) (lf 1515671)) (node (lf 70925010329693) (lf 140751984918616) (lf 70925010329693) (lf 70925010329693)) (lf 3260687)) (node (node (lf 86441664369572614550798358) (lf 116558702215196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980025501) (lf 14496235532) (lf 16980025501) (lf 16980025501)) (lf 15906726115) (lf 3342687)) (node (node (lf 8412526040113757855906) (lf 136353804124246) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 119311039013063) (lf 129752305074196) (lf 119311039013063) (lf 119311039013063)) (lf 2056403) (lf 1138784)))) (node (node (node (node (lf 1204363) (lf 963853892469833752) (lf 1204363) (lf 1204363)) (node (lf 89462576903014139050622984) (lf 9297933718055750565916) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 893021) (lf 8117333089037425393690) (lf 893021) (lf 893021)) (lf 16980549813)) (node (node (lf 783713206178758790) (lf 1116999921515298860) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781442908838841073806) (lf 16577232932) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 136903762026649) (lf 108863060230186) (lf 136903762026649) (lf 136903762026649)) (lf 9445881521099733975230)) (node (node (lf 7969822190145161576596) (lf 1117010368419266646) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8120639529) (lf 891794094777597964) (lf 8120639529) (lf 8120639529)) (node (lf 6913040483) (lf 9445732885811436437596) (lf 6913040483) (lf 6913040483)) (lf 3457321)) (node (node (lf 8191210140077751713934) (lf 117659019165736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 7969660050658608447502) (lf 12953575583) (lf 12953575583)) (lf 201219084509286) (lf 3252619))) (node (node (node (lf 90169886703749) (lf 954848892238331932) (lf 90169886703749) (lf 90169886703749)) (node (lf 32438747488291) (lf 1116978477548699676) (lf 32438747488291) (lf 32438747488291)) (node (lf 12544200349672429731860) (lf 6272631663363885400096) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 13872496543863466033208)) (node (node (lf 83418980840614172431630340) (lf 837768496066019380) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11879702697) (lf 16577658968) (lf 11879702697) (lf 11879702697)) (node (lf 53332555767837) (lf 130853695766576) (lf 53332555767837) (lf 53332555767837)) (lf 17249067257)) (node (node (lf 18143888236565) (lf 1135033563021803622) (lf 18143888236565) (lf 18143888236565)) (node (lf 11585104751532957909018) (lf 792721498568917004) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 134706081079461) (lf 3424567)) (node (node (lf 88521357631641) (lf 139649520484396) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575601) (lf 7969930266636251168782) (lf 12953575601) (lf 12953575601)) (lf 1958097) (lf 3383707))) (node (node (node (lf 1122313) (lf 963857191004717086) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 16577003528) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721031) (lf 140748226822176) (lf 52232775721031) (lf 52232775721031)) (lf 17114816699)) (node (node (lf 10268893331) (lf 1135009370007896122) (lf 10268893331) (lf 10268893331)) (node (lf 101716973625493) (lf 738665108095467528) (lf 101716973625493) (lf 101716973625493)) (node (lf 1576312652513853470) (lf 122059079008326) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 3211529)) (node (node (lf 10805813397) (lf 10201333784) (lf 10805813397) (lf 10805813397)) (node (lf 16980074677) (lf 999892582073188364) (lf 16980074677) (lf 16980074677)) (lf 1892553) (lf 3293521)) (node (node (lf 15235113123) (lf 139650862661696) (lf 15235113123) (lf 15235113123)) (node (lf 1468229559387750471) (lf 8117288049742616723476) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 958547) (lf 12080734260))) (node (node (node (lf 900812294652502150) (lf 1134999474403246120) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61026184060943) (lf 16577052686) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332287348761) (lf 7969786163542802956324) (lf 53332287348761) (lf 53332287348761)) (lf 17249050845)) (node (node (lf 84122774184073) (lf 1144019867797536832) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466519) (lf 118756383326216) (lf 1466519) (lf 1466519)) (node (lf 53332690018337) (lf 140752253354076) (lf 53332690018337) (lf 53332690018337)) (lf 3195157)) (node (node (lf 122606352326811) (lf 126454307012636) (lf 122606352326811) (lf 122606352326811)) (node (lf 1135012671697354908) (lf 15972810764) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 16846282987) (lf 3539297)) (node (node (lf 8412526040113757855876) (lf 15435874400) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 119310502125705) (lf 8707836061681529323540) (lf 119310502125705) (lf 119310502125705)) (lf 2007157) (lf 15436177510))))))
set_option maxRecDepth 524288 in
private def p22099 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc41b580cf06b2204443c883110de1ab405a8883063a0e8432983c701dd131e20984c70996059438e481d8fee1ab4405471d8542131c20984c9099620741b883790e3920761508637098e128c20984c90996008400782571b0220741b881f510da20ec35c88c111ca21cc40c88ff03c602dc3ce8bd710d306a442d483b88ee20ea263c2a108ee110c2258449098e058c6c886790d0e21a40e8486d8d5a1abc47648698542189c010800f08ee0dac1b7835907920f041e381f510d220cc4458813016a0b1c18a860705b21cdc36987a30c7d21a6150847710d21ab441dc83b10f121a66388087010611dc07782a91b1a234c45387058b5e0a7a077c0870042005c408887110de220c41886310d3e02d434e80ef0b5616bc10b886d061a08f454245218e3e1e6c3d444c7810e00840078d91098e19e43438521102221e441886b9035e21cc1b5836f10de21a40fa80b517ae2c5c12f8bd88a43148440b8705118a208444b8841016a0dbc47681ad17b51c1618f86ad0d7203ec1b788331026222c0d780b517b503ee04280831182223c47f8819107a0b1c3038363016a06bc46b82d917921cdc09386d310b61c141d6819501b603ea40bc36b06ea1c7644786b9112d148618f8257102e0b2c1b5835f1156208446d88ed10821abc0d68389055e24cc1d986310e9a17f436a871d0a420bac63882f30b821a72290c31f0042003c0f081f90a42249c102822091570b2c12b8021001e1ab435c88ff1032235c41e8631035e17f445582eb0a6a07e2455c631010e021404182f305ee1a740ca85af10b622ac093823d180d205e12b8021001e07d441d86b91b1a23041ac8816907736344624817810e1ab46c68817117e20ec46981af0c620e8434e85af114e08f461f8c4d04d62cf26c8c413099a23ec1b688a110fe0da46c7487f90f21acc43f4d8f9b1a233e46286b3119d363618f8627058e181c0f18d8b8c7e0b5c6c4cd7f0f4523ee47d892f0d6a23b247dc6b30d7223ea450c8970d6622826c2c0e103370e7c0ca4197832e0c0c0cd4ce39b0a0544594c14716510c76042831d19c535ee3188d7a8beb17d4344479d875a1e726c3c6d90e9d338e0428d86863b0c746714d87863a2f4a6c2c085168e2f7c0a28c0e903b104c042816706ee13223cec085010603ac40e45e58db61e742f24d838b2a1a226c0c41302c6132a6bfc7b70e6d35f632f869e8e7b1b6c39e82f08f171efc3c54d6d8042005c34e869f0b5e16ac2338d6c9af70e843298d770d3d35e60a78bc881df007c00b8467030603ba6bbc413010a020c0118021002e003c2768d59038606526bac62305d535ce204811500f935be24d84ec9adb085c1864ce39792053c58a431d85762c5c0a18b22857705240a08bde85430c7415087db0b820aec401481d89d2067a3ffc2cd0c62197c2fe42bb8fa60aec00780170ada1ffc03e808701062bd45758283160d1ffe15d856d0aba35d215dc0170ada15744a28d77103a126c3ff82ba976b0bec2fe47ff810e020c3f987ff07ba338c5da8283193d327647881e5111d207664e881c85d70b2c175431d85420c7264ec0610f8d31c60438c7116df2dbc64e826b16a92dbe12f826116dd337e1c8823d1907193c19ec2c9067931c60438b4b99062d2c1318c708fd709dc1b381fa863b35b418e45ad881201ea18ec31d0b5a021c0418017001e01dc3ed8aeb15ea09ec57b45ad802e003c401856d093625146b9431d810e020c00b88030fa61f6c2ae856d0ffe25143f580610f8e126c3f983dd176a327c13d8cb485430a842cd8d6f0b6e16b42d7831d0fa6337c40187c70ada35de03087ea99bf1ffc4058413002e35dc4a28803093613ac3f587f30fee13541ee8cde9aef15b4401431d9006158c2b68d750fa61fec3ff862b040a348c3c586db0e3235dc18e87c69aef021c11181e103ca09dc3eb4d75802e2514007849b1ae701ec3f587ff0fe635c61ee8afa9adf17041504d6b88462c12150cd6b054235b62ae88029ad7200c15dc56d0fd50a860438083053e0aec15047698f7e1da26b4c6530d390aee2b1880285430fb4153857305760b043ff800f004207e41f6801700f61f4c102862b0ff61f9c3eb831703ca088438c82a10a3e1b6c3f9878b07ba1522150c49b0f8e0184579429f853e0c041504d678af6358a6b2c10d02c207426b1c08703b2093a6b0c1d7042d1c0e3ca87029abf10b422b4d41895a04d21ddc63501ca10b4237412587160eec1788d410e91047609282f70239357623283e4928b0f541f3445b928a24ac35888f688a7114c2f6845a9ab717a42fb84509ab3038406f84ed082600aa6abc0cb08ad34ae041809a8e4b020c04c809b00f601e407583a9066234aa391c7af0e411b3e367872304811b4636887249aab15d420b4d539a5e09026a8c7b10e45353e02180909a9b012c6a5c27f012135260488d2f9a5e1c8a6a3c04500cd351613e82409a87184c32447538f5e1d4a6a0c7bf0e7934fe39087af0dcd34f602580909a7708cc03d4d398dce34de3d786f09a6b040c1864d338f5e1c1a698c7091a5f1ec4379477d897a182c336477b8efa1dea696c42b08c134ae319820b061916ce31885b30aab084c2aa4d2988da11d407284a49a4f0c3c16381e905ad08d6072846e845308d4114830c9a4b0c3c1da4d238a3e151a31cc6270c71) (ReplayFast.packedGroup 6 0x119c0cd47498342104c660874f09de207443086a910cd1ca61d086c307a506a60d08413010a020c3fb872910e220943a487c7035221dc3e7839f0e9e065423386c309d51d2641287290fee199c209874910e6125426487ef097a32ea439c4131aee0e842754749904a21c439481a110e61d22412c1a1010a020c0cb882490ef020c0d08085010e06a43e7839f032a0db41ab830701d61f5c3f1829b0fe61f6c23f823d192d21ce196886d018e047a438c66710df104c3e584cd105121b60118021001e005c0728d588e931fdc333841309921fbc25e8cc90a22331a394c08303421fdc3338413010a1f9c35b87370e5206cc0d88cc10d96065c41887c70f9613ac070849b0e92047a429c08501062ebc0b58c22905302144148b2d029e309219fc2c9024e0cfa41dc2c9067d20c6042808305ee0bcc0ca474f810a020c3a748298282050c5b54749810a020c0708195070e065c269880b0ea218a432686910e921efe3df87bc904b1f3c40ec08501062074613816b17652076042808302da05c45d047fb91f623da3efc17502551eee18183d281df0714324856f01dd1d46042808301c203140ca87df073e34943f3474f873e0f4c17b81948e57003c00f872b03a11d363aa879f0de91c1604380830e091d063a787510f751cde0d0808500460084007801701061ca40cb84e9075a06546ac87f703661f1a394c7cf03561fda38fc7bf0e811c760d5880e834f069c0d988608db705245e746d782ea302a369c2ab0fb517ee30e8458863b0c743e545c197b62c740a08bce8b7714cc2fe451d9b1220421d9c40508510e4622185fc850b186c6c141e981de15bc042801f002e003c23b85610ae2251414285e70bda17fc30e86850c3e12942508d290a3a0d641b7837101ae0e443ce81e9119624ac1d988dc8723104c277839103860c720f4c5670fbe1fec3eb82c703d2151a1d9c90f10c60ecc42345478c4e0c546c5428581de0a14195851c850b03bc2b782850c62151a142c0ef0ade0a142a3c81d1005116e08680ce87230e44423428588b6008c20a802101de159c2b085250ae2104c00b800f0ca60a142e085b70a3a1a241b78371074207f426583d3088617f417e8239022a01e2142c6530d3a0a145da451d81de15bc150445b8046105401080ef0ace1584292856f08260b2c1b58377038a194c2fe82850b6e1a2422184ca850b194c20987a5050a1a7216cc56703f90a8616c8802838b071422d40ef854203bc16cc2d90fed03be15087f7020203ec07784770a3a0dac356888311a60dbc3a6451d86e20cb420986311af60e8432984950f3a1a741e98831099616ec34441018fee0a8408082d98d721f9a0e2c86d0a39040607780fb05420dac0e281c306b20dbc3e582d9021a104c23b8495099604043ef8d8d0fad0b666bd881c8203021443c887710de214c1d9887081f703bc150862708ee23ec43f871d065a0c7c31883a1105220ec394810101f604340e188310a8e0c3416585fb119e1164303863f0f461b4c39b82d88a8f0a8438e80ef11f60cb41d080fb038620c4086883b0e521b6c318887f063e189c2098021002e11dc10b85470d4213b424a88250aae18fc3d186d30e6e1b5c46782d9858e0b6405c87ee8daf008400782eb06ce07e207dc0ef10520a8441d8729020223ec38e83a101f61b6c318887f063e0cb43138021002e11dc1e9831d054e0b0c45083830596032c18688250402085c2ab863f0f521b5c38f822103ca1fea080c10502020c72394c8410d66212a18ec729063920ee15088fb10fe11dc1b4836d1b1e2282418c631082617a42f7869f1ada13b2414c2a108ee3642412c6010c0a244a39dc3a701f51b6636c873a90230b1c16c47a58c62194c34d47658f6e1d92394c0b3010a338c04287288e9b3634451472b86d6033a394c14b027e0534599465f8f7e1e82263c79b0e3d03ee0438085059a197c1a840ef8fee0a84359880701f603bc1b787d6876702e425f812717a503ee15086b90d5a03bc2638637003e003c23b88fb111e21cc47f8597063e194c3448379102e187406784a301f61e740e540ef854203bc43683b30a3b23fc35c893287670a8407788fb098e11dc329851d10f2208447682af063e189c6c688c50c3e1a241af83770b2a236c4208923071206b430183b30c7e1b563a685ab8f4e1e9228ec2a111f6095c23b86b910e614746c688c08a3b0c7c32986310c4e104c23b82cb0c3e1a242c48595193a23c4301863f0f461b4c3c1852b0a3a147c2fe88f30b561a7434d8285875a118c27640ef898e0a8423b80ef0e3a1ca4359828506d20d4c36a884a8e530a84077887f08ee131c6c7871d06d20d4c36a88408e3b1c7449986a7125d1c7635986ad12911b5643f8087010a1fdc359882511be06bc36d88b9047a1b541e48c4b180e052459e46db810e020c16087048dab021c04282a9047a326460c814916a9151e01080170b5616bc10b42859b1e21fa077c4770542131c12b8021001e0dc41b5835903ea03bc2a382851b1a22fa2a3c00f003e033c1c886d50d5a20842a388c48dab20a44698547816a078c38e439190821ab442742858c620e84329869d1b1a166c18f86270b5616bc46488a7040a0aa411e8391050a1ca439586db0daa1e843c6863f0bba151a38ec08517c62f2c0a48b1881df003c00f82a1098e)) (q (ReplayFast.packedGroup 6 0x21ac44882ad111120964ef89d90d5a276a238c63508e1208e2fe880f07b2105a383c707017a1ebc37e47358e8e1cd2035c00d00d5208621685fc8dff006c0fc406b803607d2034c7b10dfd0006035800100d1207e275863501d611c2380c79f0e011dae3d3876a903b07640fd481987b2160c20b48158b0a160c2fe4813894e133238bc7470e2d203e2bf857d0bf9202e02080648ff707ec16f830c8f8b009c20b47c383be09523dec3d90bf91e762c084168f1b07640fa475187da10a238ac7950e291c8639087af0e591d3e3c687a70f851d2625384ee8e770a542c08d628e6f02140538d408e67020c02780988e17160412a469f8c6a18c4275469582c60742339c02f00cd199e3ca870a8bdf2d042888b768b4f19cc33d85fc87a309bc0ec81f8878b0f141e8830c8a1f0b44167802a8a0f16bc36544f38eea1cca24bc18709d9119e233849709f6141c68f449788ce344c2798d1488cf13f428785091a1d0e9e2bd8416850306040c2830c83531044276419f8b4e105a092c0e908dd040631883a71af903ee318869e81b70354209800f003e04f4233849701b60b74067810b099a199a06dc0db08ce04f407d80d5082613340e6866681b7021c24b80fb027a035423381a90cce17bc34a82e301b60e941c082770b8e03ec09e849701aa119c0d486670bde1a54173810081b7125c07d813d01aa119c0d486670bde1a541738101010e125c07d813d01aa119c0d486670bde1a5417180db07021cdc13b40db81f604f424b80d508ce06a433385ef0d2a0b9c06d81019982040432f40db81f604f424b80d508ce06a433385ef0d2a021c042835b0106067c07e83070536036c17186a5050229ac5348b0d16aa2db45b5812518e217342dc8b6716e20a0c27a88b285030354043808302922ec45568c991556320412f8125911e204c44383190502049234ac085001e007c041837f019e0e9407e819e8bdf035423381a90cce125c09e80fb010a021c0c486950bde17a4173835106fd1cde2e6873716d610645b3473782921074663469581aa119c0d4866702d2125c09e80fb01061a5431786e10c92074407881090ba6201c3fb84c116d62ec46648af9198e010c01783f5011e1c7603286f18de21ebc36e46e1821a074234ac1a901f61b8434a865f19811a560438b5501062c3407d86cb0e0a1a5438e8b708dc3119c07d8087010605245d88c990dc2330436587050d2a334c38ec2830fb51b8607d865e8ccf2cfc0a48c52835304f40d4449788ce04f420984971636051c2668b6a8cbf23ec401449788ce04f42098149028a13345f64467827a021459681a9084230920d4c4130999040631786490ade04020cdc25f0fad03ee40384670352330407d8413010a003c043801f0fee1aa4405873b0e0a1f8c3ed8497099a1f2c2608b6b184a32640a2823d03362fb43eb81c306ce033a24bc08706da058c3eb823d192a142c64c41e983d2215a240c79f0dc1119e2148807035233042b688030d661fda0d4c3cd01f5066e3e787db0fc6049c11e87cb06da1f5a07dcc4f01ab035440380fb06e2066a07dc1a90336068443784670336068435e80fb1049119e3a787ce83d3215411e8858835306a43e581a50fed06a60cd80d506e2201a07dc41309de03ec275419b81aa201c3f3846708ee066c0d081a9106207a466080850106104c0cb84eb01d606541d2838709a6191440587e3100618a4328831b0d22190423fc65f0f79119e0cd81a1035220c40f481a1010a020c209819709d603ac0ca83a5070e134c41887f70fce202c3f181b1036618a432887cb0f8e1a4408f87c51b0e1d420f4c6a5038a07a41f3c62f1a8506a60cd841308cd03be19a8d4281ab03bc06a88ed0e6e03bc06a88ed035224cc35581a78ba6330206ac1a101aa021404181a70d863614077841310c213bc40e41a781aa0cb40d083e681df03540d080ef034e0cb41f3c3d307421d220d3c1a101aa03bc66086b70d52069c28986670826216c3fd881d1ade214a0d3c085010603843a78195075a23fa077c5d30351035607783e70f3a069c36187f701de0f9c3ce81a7074203540d08cc107a61acc289832f10a6218a1f3c0ef01aa06a40d08085010e020c24b83ad032a0c1c14d847f10422464459871d11da16fc3a786c107ce1204495471d8e6e03ba23fc0ef092e068406a81a908fe207c39b808701060eb40428195060e0a6c40a88190b7e1d3c36083e708fa208a23fc49701de03540d481a103661c742df83e70a26122c23f8cc1123a1b0447443e7810e020c1f3471d810e020c1d68085032a0c1c14d87da892f104c276882481df03540d08413010a020c07784eb032e207442f8861101e219c23f84d5199503be07781a1082603ec233c4ef10490f9e64b8baf0506333207dc08501060e7c075819481df03540d481a10826021404181a7032e20c427580eb0ba618d401180171982071407785ed08e20fe42ae83e681ab199c0d08413010a003c00f808301f6069c0cb883108ce13ac31a8497198203bc0e286170c32132406a882902ce2104354884e892f199c209846701f6069c0d080850106065c27581a90d96125c214446781f6066a0d3c46711da069c410446788ce1c7440c4467836621a20cdc7370fcd03ee0d08667104a066c361872919820cac07d419b8826021404184ef09d6) (q (ReplayFast.packedGroup 6 0x37162118dc3883a33aa6e0c41b1719199e47681450cce1bb40454dbf8c4a0baa385c9b7136a11f44dd43a587520e943854dbd8f061f026ddc67f09a136e63df87789b6f10745b94db59b5e36ce20d8db1883a2df26d7cceb1b5b108c5ba4c4f8c0e313a6d5c71f0f6536a602180669b4f108c5364da5807a033a6d1c0a5019d368615a8c9d1a791f7e4998d310fbd367e2118ac69b3b05a4276479d810e1e725f1c27f17c504c6208813104a9366e00e80989b331a342704d9788be365602583e09b2715ec1294d918312073a6c7c68d1481362e02c82809b0b05ec04c4d83827200941294d81808a0f826bec26312d535ee1a581389aef158c0fc4d6f8c0618e26b6c4b3026d0836015850f041a0c3232bc42d092a11c232ac6550cae105a347c3970d1d35a6006801b03f90a6614c81850139090e13e82428a9f100402a854e9acf181c31f4d5d8ca220ea6acc60b098619b26abc05b1a55354e326868e9a931aec1d585af11050ede355838f076d0e361c683b6833f067c34e4d43890618f26a0c6b5063618f436ac6d5076d34fe32980fa9a73129c20b4d35875a1a8a0d4c1a909d60eb434e4c19898e1ce23d8cc190f6134b60c381ce8e371dbc38d4d298822132a693c44308922472692c4ad0271041608b81050619230646086dc9a47061c04c4d158df61d82455c0a31155020604087609a2719f42644d0f8eaa1d7264ecd370e59024e0b88092800f09ec69b87231a96001c64e4ce38966067247bc58111ed06460c8809899a712c42c28416999b102403f4ccb860e0672664c6fb15f1331e13f8092993b0974120424586720912392c055128a1c941f24c7180aa0f541ff8d5c989f0c5431d48bf82d6012c05188be989b1334265861d0caa17f261fc3d507fa3572611c0a310d130661d28138910f35244434be382d6024c5ebc5a1179f1dd437c48ab809605ac00588aa90c703ac23941198456218a083c119020e0c32144c099051234aa5e5c44712392f260ec827103f1213e146884e85130ea41444435886a11c25dac15b014e04e25d8c4a709912e86179819890d305b4095418d831a21a245fc8bf0255043e087887096e307741864b678506243c6978092967b1c5437b4b1982d6023a586c0a301792be60b8808e84db076413681f8955b1a0422784ce9557077c2924a8584120a72535c24f04a608241d182a294d309ec04849db8e061bb24a4c61906521922464c03b119124ce0ba8092925707ac0154927819e18940684733830e1cca491c09b05021cca48ec5790aee17f248cc0a3028a1f7a487c25f110d23fe22f83e0910f075444348fb90ce17f42bc841691ef0a5412a40d9804a07e2069c0d90022034a478c53f0a6e23c225ac4b50bf92186340867510ce21842fe48f38a7214cc478c867099a132c33a839091db051445c48e5806e07540458d3f1a89231613d88e50de61ba46a888c5011523a669c808a8b7714e42dd48e584f634f246fc09900ae0c3246ec42d08dd236e143887891af044c69a48d383b2094a467c4df0ee61d5a465c7530db923261198076918b001412048c19a6e023a45fc6670dee023a45cc0a3025522ae379808e914f354c04a48a38c421162450c1d50481223e0218d4a9117054c3d848878506090243bc3b70e861d2a40cc1d700551ede01e88768f6b028c09747b1814e04d23d7c043011d1e9e07e810b06191d063a0866c8f3f016c04f454f8a9e25123cdc05b01311e5e043805507aa1e5a392c04f0e491cae0af872a8a8f181c2a343a7810e0e9a15dc14505751e3e3128d568c5718ac69145498c5615221a1c2c906850cee164833a88c318b423046918c5a34b231ec6270c79190631386408c77189c31d463f8c4e18fa314c6290d211a3e314868e86830b241a042d5858e0b5216bc2c705ad1e16043881885e31e9c17847678f4e1e123a3c7a70ecd1c9e3a387268df71d1c37d400b8f62002a3c3c79b0f0d1e0e3db87b48edf1edc3c147438f6e1d0a3b6c79f0ed91d563cf87548e7f1ebc3c746cd8f5e1dba178c73f05e1002e366800a832f0214041819681df18bc0774125886a0492441c6311ad104de0428136826702140994139810a04e209dc0850275094e0438252849b021c12643eb87aa0faa1f1c3d507c5027e041809e8d3718c434d4351859a0d42351c6310d451a76318869c84a3021c1284255810e0952127c087049d04d604281348d4318c435040b185a202c2324c62f0c911556319855490ff184469343e987aa0fa21f2c3d507c914961ec8524813b020c04e40998106026211ac635046911b631a846c88eb18d423a446f8c6a11ba239c63508e51f0e04387c2877712541dd487984e2359a3cac7930ee71e543b94877861a042c16f80ce90cf12ac433479780760764015428985120c323bac7750f2d21ce34685a2892f129c24b487180a2014c186470b810e1c2a42fc4a709d91b9601880f700c902063a386e480ff01fc00680808ce701143394297808a217a0ffc231061907de0ff801303ed026e0418059052e026a437c42f097121a60c5830c90cf12a42fe4863846e0c32384c7b10e111f0e2c187c290ab020c259818f10a91ba63d886e890c30f5c20b485f81f20fcc032485b91de240435688f890b3129c2654855826a006404c48538cba03ea427c291061920c607c80649053) (ReplayFast.packedGroup 6 0x38441d88c5d02c616fc6818001177609fc021812b1c3102262df8d031c3a32f40008bbb111e1bcc384827f0086174c6828e1116fa19cc652808902d23864405812b958e2b24345868d1a02129c2758785099a132c34286791041022670e8cbd048616fc6818001177609fc15a8673194a223c3798709008638440738c2d025631740b1808912ce05d470c8d010d161d22044c08916f904ae5dd8b7d028205ac405896681cf12b40ae8d8a8003174c68280011c22090c70e8cbd16fa0f8462e83b10ce6329439d81690e6234ac13c82b504ae02240738011002a00f45fb80f3036a1c4c384812b1c46202c6168411049604e2073ce1d197a090c2e98d0507c231741d887311a5609e415a8257056e086439d83a90ce63294146800103b2020c0fa82b905b6039c1e987e900551cc62e98d050002387465e83e118ba0ec43398ca503b21cc239dc5d31a0a000470e8cbd07c231741d88673194a076404c8731801a015c02c82b887c3174c68280011c22090c70e8cbd085215942b8840307f233d467083e101320274006801b04f207e412b82b5075e058c0e643e182d2061c68084fd07c1000600084288573090c5be8e1d197a2b1c5648673194a0ae4645826f1c4a1b8e186884f068a093215cc21d04ca0ae2339c2431c3a32f45be825b0dc515f602d802a84872df4121842119f5090e707872d0d9a34dc3978d5116fa387465e841d19d638245dd86730e621cec0448243185a05040a28c5d17ee06140c382e31a0222e45638ac91b9e3754682810d0f4e33d404d857c9173112c2df8cf51a02340c2e98d0509fa36622bec4fd1b32340a121c13d01062b1c56484ad02f631740a58bf7014e0b8c01e813901ae0ce41a5834f089e111c65285fd04860f64681857d082d1cee39886731c3a32f45be872f0dd21cb469b8e0f1c122eec384802f158e2b24045825704b632940ec8e230b0a160c2078411101604ac616834b0272062c12680af109e17f416d8685070504ae0ec808311da04b40958bf70672028401e824d012e00aa398c6731c3a32f45be872f0e5a34dc7078e0917761074675873109021c2439d880b82ca05745fb88ed18591cee5be8967005e04f44058c5d029605047108bf68ce72df420e8ceb1c3a32f43968d371c1e38245dd8731090200bc0b4873b027a19cc45c84ad185a050462e880b8852072404c83ed01e2202a45cc0831b36105a339cb7d0112387465e872f083a33ac3968d371c1e38245dd8d51082222e46528e27048619ca713c13d02d20ce40938137185922e6208813d02d209bc04e824b026e30b409389ac8e77387465e8b7d005e1cbc37481690e5a34dc7078e0917761cfc3848ac71592022c12b825b194a076439d8d031c4622e404f824d001a015c02c8345061a389616d823103e922e6208816904f2168c34584ef1a0213644bd816302ba22e462e4e2383b237ec1298c2d067204bc0518bf705c600f470dc2d903e93826021888f1a9e29a46818279194a16047044e0f96fa000420e842919d5362e1a58136993b223c13f88c1993a0aca2dac40f0b6922e60b68c2c8dc7387465e82b504fa19ce2df8d0287ef386c67d400180023792085c13f117100067118e1d0ae20fb46458033197a08745638ac916fa09944cd8277084233ec1fb8bf702ca25a408587310902019c0008673008603c40d78ce1177631743cd8d57030207441e3884e821700cc70e8cbd043a2b1c56482b905660ebc0d8827918ba07340e88169021623045dd8d8b1a550fde1f68e1d197a0994019821d07ee1b7c37186e909e6022c15c813d029605141d78c5d185a07340b4817b1c1d0fde1f680010ce603dc67083f719e9388e2b88c8b1c3a32f410e89a08d9f075415986cf0e5d380602d8e009c3338640484e1d9c3a2df2710c7371859387e207802a9c3b175c6e14e1b883233aa37fc00d0dfd386637c87750b4509b601d826c9c2f1684393c7270f3138561fd8e1380aa2512708ccfb08422df2707c8c117751a561e486949c1b106467d4179815605e409a4e0b85c607d2704c26f1ac5381e11281d703e9381613a857b1bf5380e29f85370bf938063af875b0eea1b3427084dd02d2117404f83eb04f2150c2d24dff864e032c0904dfd840a15226cec03d05c607ec01282cf03ae1eda2a4c51f0a9136561a582508f8b021425b834f0f89332613888d2919f07e40fb81db05ca17f23accd97009633243ac43e187e6011422f88cf07c1023e3a98d3700963654047845d1b3937ee0ec834b04a537e62088591099d37de1fb84289beb0ec428981bc9be7076412643c58132073c02b80590789344e0c3879a8bbf129c6894441894e0e9a21fc4410bbe10fa348c0dd0d2137c625e860b088137be18a863c9bdb08846f5c5210c7d37a60ec81fc9bcf122431f4de59b6233aa040c081084d378e1ea84169bc3016c1f24ddf81ca11c26eec04511fd376e3b787a28f8b1f1409c4dd9804a07ea6ebc45d1b2902de4a6896f016e25da3d7c1750f5d37560b280d29ba70eb435048c1808623040334ab7883a2ada6e8c163070136fe1fa83f319b1336e66d83f119c91c760658dbe81bf038c06f802a8527010c38e8090851f0a3c149830c9b9f058c6dd4dcd9b962df2001c9330fbe1bcc00186e90115199e01a86669b97106c5ba4dc981d200aa6e3c4231859)))) (q (q (ReplayFast.packedGroup 6 0xa9416e87c70fae0dd41b3835b100e036c3f387e30c920c641c4864f0d4a21dc41d4065802e021c0a48cab0e060b8c646825f001604f404280650fae0d9c0e84065804230340a48c62804305040a78c30802f021400b802106ce03140328141054a1f5a062c021018a0d9c00b80871892066c0f44021818a005c005808700421f1c3f381ad1892097c0f44021802e031416e80210c4a04f4209884b099a05041ba867f18d2192440b40db8fce201c3eb88030c020d6c6a083890fc5031600b813d0016104c39584cc802f002c0428017018a04a41b58367079208f406d4129810a031409e81d0818b03140a0814517b903165e8814b1819008609e812e802f02140438be7028a3072005c00b0042021c00b40bb8eee24bc261890a8043008405d87d701961fbc06281bf06ea04a440384c3171100860628021168a02ec19382e3169e09641308b69171a07142e78b90838b1a9417383c90c920a82062c0bb018a13e40e287ca89f3002c04288b8854b097c1718c1283d30b8c62141c58292002c094841d1a0d04a605d80c5019604ba032c085010e30740a08b5a804306fc00580850042050445c4021837e002c05d80c50196104c0428b871662050c5c484cf0d0e370200bcb5b083a32a2005c085001602ec06280cb0042003c00b801f025e06fc0328c30801702ec06280cb0042003c00b801f037e002c0978b8900cb1fbc25f8696801706fc0e280bb018a032c0788087010605240f48109025e2c2c5e08cab085200bc02182e307da323403281d504be1b7c3eb800b06b604a43f141e9825e318a0e2c1c5010a020c07081a1032a02ec06283a9019604bc0f481410f9507a6043808316b62c445c48143106e09ec1418b690b8a2e3a0e2c1c509f202ec06280cb0826021c26581e9168a3124631814910821ddc17183751886097c41941e98826132c04181e916222e240b58143105907a620984cb0106050428d8841105a2f040d5850d0eee07a441e82a5178d13e60e280bb018a032c2098085166230342658c31029e210441684f9035614343bb8c33107a30dc152c6bd09dd071605d80c501960214043812f038a2cc460e8c310f961fbc261880705c6304c12f88c4838b02ec06281bf0f9e073409383530fc506fe05d80c50f9504be20984ca817704bc04282a517a202ec0df81c50da630c40a887ca825f04bc19380e112250a960df81c5010614641528b9e8a330c9c28c8303024223b40974519825e0c9c28c89128e0705140a48bfa8da7104c266836b039914660e2808701060c1c369829b0a320384043814517ce2fac13d886d10ae05d45fe46d381c202ec0df83c90e061f3a28cc1bf0f9502ee0df81c5064e047c07085190176146c5ee82a5828a1f2a05dc12f05a603c40e281bf064e047c181830701c2146405d8083084617445e240bb854a021c041829b01750a9604380831892146c5d440bb81060a945cf8baf006a028c0a2825b0176276c04542a58a362f7462881450549146e0a0816b105914660428bd1181a052c3e542a584f620da11ec25b0fad06fe0978327010e020c11e81bf023e0c0c18382a4837f0dcc1ae836906ee071409784250042003c00b801f034206fc3f187cf0726201c3f387d70d2e193c35b86d30a36146425e84d309ae1fbc1dd87f28da71de43bf871f1b0e0cf412d83b8847b0dcc1ae836906ee04bc3f18021001e005c043801f100e1f9c3eb87db0d2e1b4c11e86b7192e176465741e983d22e8c0b68bc283d305d40b58c64838b04bc1938085010e020c5908b5b16222cc40e2811f168a0c0c18380e1027e05ac416835d06e607a4152c29b0b8a0a920e2c08516622c84097832708261c1409e8147171213341af836b06ea19fc1f38b91038a3524410886d12270484476c407085120860428b3101062c440438b5b171634fc0ba83ad03d11c163e580851662020c588808716b604bc010800f002e007c1bb836906ba0dcc0df87e30d2e1f5c40387e70f9e1adc11e817517222e2c2ec8704825f02140978b311642104c410813d028e2e24266812f164202145988821028e2e240438b5b064e0d7c1b5867f17220f9c46287e3038a08f46a487da918b0dd43eb4705882606fc3ed870509dd2086410812f170e1f2c0b1841917112086042812f16622084193811f168a03840b587ce825f021409788b9883a30ba32fc6490cbd212e0438085183a104c266861f0d0e0dd433f8c35186e19241318817902e2272381c169039904be04382d301e22084097841d17f104be01a80a3028a02ec37e87031a661bb404582570846107421088ed025e342c6548d0702d60ce412d8c61198a0f243438dd09043020c588841d177d202e12d88c48eef1ddc25f84c112251dde41f84bd10951cee1ea83d71bbd1a5e3fc87f70055062634b818909dd1cc62d2879509b900066f28001085119ce37d877680033794000840716090f860aa813485730b8c6d2424380760b6c11781f480f301e42b88076836b07546a2400196fa00046e1412b895a35ea044c6850bf9000670882431c3a32f45be8ac90b7e174c6818d0500022eec021888f04fe1bcc6a88089076231740b1812b194a0a7c12d890f0566386464582190d161a3435786ab0d6234045298a51094e13bc27581830d0a158c26581891b3a124c6af412b9c3a32f42e98d050112) (q (ReplayFast.packedGroup 6 0x33aa705c5cb19d5292e3468a4a9c13107455d4ab7956e29b2271c68d09fa117c2714e07883638326fdc41d19b11a5620e84210d2a339a6f7cdb719b137b65f8841d163937a620e8b4c9bcf17440004dd5969a374620e8c869b97385c4504dc19b762d34639c26318e536ee135826116ad36e620d8dac9b3b22340f3889a9b3703942394d979b2e36662eb8dcb0846365e2eb8a658b963792531ca6514c60c323b8c7090ee21382529c14f14a512d603984b497ab05040a58bd4983f05040a78c1e86fb35d41be4d8b81c206626c4c687192d19e633f8c96811319e4044417982c205e2671cce3027135ee2258c6887f701541fd83e49af30c1c17a811e9acf0834108830c9abf05a40734a5b88be13f43468a5a9abb31b40a48c10983f307c12f8c149a8732c412f8c909a8310041f24d3b9896097c6224d2d8d0e16620bac1751b312b1e3438ac6821f00e403d810f00fd342e4a486490c2a07ea095c15d025534061f386490c2e133a3fdc03d178a006c02b87fa985f0b2c6174cdb8d4e08f21e7c68b104a1abc3588a008517244c1458187180a348c02c83ce99a70c7c6f643cf820a237c1e78d2c87d301541f44cc98bee1a22662c61b0d1132be2a5882084db08b41364695822a1a52243c4870c7d32b6012801301ad222e5e7887282fb129c0474179895a05e40b0803d010a12b444580a702f912d628788d6827712d409d4cab8dea1d546cb4ca989920e462248390992f12b40ae84cc973f056c5cf4c8d85a607d2641c15f1b3908be027811300761ccc1ea8af9161608ba5dfc4ff177d31fe0278c2c98f7013c089892298ef05942684b0d86962c32634c1651b751c961ff872498cb10246164b8782ae2e1a630c3a3048e0a72628c44b09a131261ec81db0055310e256813a987f186c2a04c378c5236e428b4c3582c61342619c17b181930be191830c985b00ec69d4c2384ca096c63d4c1d828205145f04c139aae084c3f34c0f81521142606c83d069605542088136980b18d431884f0823325143cd8553030a060408c88d700fd1af635e888297fb091c13b422f81060f546ab879b030a0a041068213024a0faa089c03b022608ba251c62f094515662ac83ea97f310b42384beb87421a825f3c0a50dc504b60b4812c97bb07ec01280d697a70ff44a242db83b209bc16d81fc86e70dcc0fd4bd186060c1c14e4bc785ea0a72055c0ab005506ee1d8851503752f1616582cf03f503fe01c80ff014a03425e1c2951a552f0622785fc82b3056409c4bbf88be2e2a5d7c1d9175d2ed601580a5109d2ebe13787f6975305942654ba387460a72528c4e90d95249e1378926831f063c528813a971f07645c741ff844e07fa5cfc4ad099d2e3e1a5826f049915462a88d608e0f03cc3bb813f01461c1a398c68d0e612e2e0b684de970f12b409b4b4f989a105a3f3c79b0fce355a5a2c27d0b412c8658884cb0d0a219a588c4cd09a211244334b0d895a2ed2585c083009e00ec28742bb85762c2c0a58151181d2c2e15d8d7917a5036600880d88323015c0c8428980b20a2257cc6330c6a016c1f54ac79bf21662249c493085a1142555c2d1059a04e2529cc4502923012528c019013108be117807693b7029c0ac803d05c6035a25ac4b7096924be1af8598924f00f41718de88da710442cc417d82fa1b4c3db4913830e0272485c015005207d2472c2db03ed237e14088de918b18d4075830c91731a1c0b188128f4b0b8c0fb466f8f4a19ba43bc25b11c908f618a823c817704f405d486d8c06379a3f7cdbf19b5151e3028d42858f0b1c2a347e384e21f8a2e2c2730fdd11e623c85c48a37125428d484b8076381a0cdc38f033501261ca8048907b09bc6fd4837862a359a419c3951ab91ed60a387b4905b15ec66448218b062aaa38ec3270e39195e0728656824b18d40924819941a277c35a8a0e902f0ec415a4807873a0a8a3f9c6870fe5200e0438cd28fef00f4705473782b61cda3f9c4ad02ba133a1f0c155068e05f4099417f82fe12cc1f047ef8af60d1412847e787520a723f1c03b046607643e9c53b03f106de07a81b68f9f144421347cb8b561d123e3c04315f11ef602d8c3e8eff105c3bcc3d70f791dde09f8c228ed303cc3a5c13f16191cae2bd824e8e0b10b4236470384ca022a11ec23d1b12313a36fc0a702651b4e1ea805d10311a460728495023d19be350810107420e022d8c5b1082d197e327866c8b9f05140a38b948b8b135c348451b885a1e3a28cc58d0cd513e618f863a803f0e5400f43198ed21eca152c71f19050a863068810847b181c16b41e98d72071624581bf8c0e37ba0d6c3ab0d41066e355812f8c9a18a2094c3a306a1036e3c187a28017002c5bb40c58c023502032c3ab1a7d0126328862880430c9431181ef05d5007e32884d90c51005e023804905e1002e00b87cb00161054043801f06e60ddc1b4835d0fae201c3f387e30c9e0e2419e87430e9600841348265055e32b463b87d303de1662010c7c706320ed435b87f6803f005c3e5801f06e61f5a00fc26304b6097c00f8c8f0b9631fa00fc25b04c6005c3e5800b0f8e0b6c171837706d20d7417288070fce1f8c32783190712007c1da874b0f0619bc33584bb0c16114c3f7401f8d4a197a00bc00b010a003c043801f027a005c0108065183a30c40a88bd1124e) (ReplayFast.packedGroup 6 0x17242db83d30386003c0fc871d158e004c438807b0802042408a856d05d617b42f48ddf0d3a085c23384db1a3633dc4bd4013801e0d9c67381f90e3a0dac19383010b8e0f4c0e18369158e172418482cb007e0f5402e8553128a0fac2b683fd0242030c1738599082a10442bc891d041a067c2348467002626844db89c3055232ea01fc36b06ce17241b483270602171c1e981c319ce003c0fc871d158e16dc01f80c3021a25242058573041e085434b8467042e1a7432e85f70a1500fe1b483670e3a2b1c19383d303860dac17585ed0bd2186434e821708ea00fa10bc6d309dd00fe27884db145a004e4c78e5d12ee27ec4bd400f864e0c041b583670b8e0f4c0e185b706d2339c1848353059600340078013002a032404c803f03c20b94416803b053e048410b84770aba1534513851b1b9a11642fb842f0d3a13b426d8cf908422dea513c5c90b6e0a7c5638a3b131e286c4b68deb147100fe1b58367064e0c042e383d3038603242db85c906d2339c38e82eb158e17b42f486190d3a00fc03981150ae6154c6ef84f1186e289c68d8cf7931e345a673cce7044e1c72673c36718120da456385c9147530de4bd89831302339c3598cf698130da41b58e5f06d6263a513c4d31b36136a27cc64d09b20e6461b433f87260cfa1a1c4d9073204ba0b9c9770c0a26020b7c64f0592189c101831f09f21e8438f87bf0e7a04bc6a9816f02e6302413e8342944b260c4c286a71301288e5138a250d5a288a6f5c2a912d134663df804899a70aa46694a17863e151a4fdc4bd13f61acc3548a4293f7347c4ccc97b12ce13644c2447f88fe01224c7c13d142e3972423c6b31a31136e26d8847133213544c7484789ae13644fd4841873a0844617450b9bbe13b2233c4670a1506560e18194907f211c005883f090621020fcc1d703f1339e4ba8977090a2602669c20319a528e64b4897712da26041018e1d063e18146f54a378dbe070c144819489b728144f984db132128d651a8a39097a28da516cbd3172506561cf81948a4318c41d08c2e843f0c7c10f85210c79084e1ce8633042630ba0cacce3032928ae0a0896a945328a451586ad1459338e6718132947b01646954a3b96f210746734a17898613044f44a159c3a180429086389427284c50a8a3b09b6290250ac4d909ae28f2509ca151426135450b4e6180b2026272fce5d12f612f44bb4e5d930627bc25f8a02943f38940004a1d88462de250dca1d143e12f450d4ccd822a3332388cd330e2206da2bfc57f082d0fa622e854307d1396e0b88cc69cb3196c34d4e5782ca2b1a727c2e31095390e10482a29c5318940fe4d5581063552698c67d09a111ce3cd809900ae11ca680c32f1a0131462bd825094d300cc03148a18a1a144c2828d168eff09ec5348259114119d633a85910d021dfa48cc187032202746278c5108e11ebe48c8d310f5d343e68784268e9704540e4444988922ec2083c0f50e9501fe03f807b00a6041a6a3c431085e04e2628c5f7095e393c2774c4f89da13c42588e4e8cd7193c3358dab10752dbe1048e42877b0b2c192830c87730ef417683b889eb181c28e8c4e88cf134c23384f496972dbc5a54725806608746a342cf859e1c922a8c2270aa11c1e0188706836b09640da47b1814e1ec2328c3950ca10b8611882e097a710747144bc582c23142249c05b17a510d630b849281d303a421a48cf978a233a626c4111899395632d841697af223c13f8bd69bbb0fcc6ee429981360a6446f453380aa30b2033c033043a019a1a7c533069d394e38781769ca3100c214410b82161bca611c2691845234e13788d286e70dcc0fc4e4f8b5e0eac34e4e4d870a091c1bf45f58c3617d42a04e4b8022006403d4e498036004c03d4e4784ca09a46484c7d98fa0002722cb7908762c72721c3a9118931f6135826918f923060008b6304ce2d3227fc8c1012106de27f81b69ba70fcc0228ddd11961b923cac5050d1a26446e98a048b3f1e542cf415b8896056a720c3c703a1056e256815b0995056625b81589acb35940b08aab06d6314271fc02f01153436027809e976b020c0ec8bb49a0f1ad411e4c1985ae306411140e3807a0b8c0fe40e181c2038c04c44f59a0e346427a8d0c9a37119c4f98a0108f627a2684c3cf1409341e27b85011a0d142e2338d1b1a12142c68b4e3d8aee149268acd4b1a2a109a697cd2b07520262328c651067930d602d894495570584086844b01a5228669788a08afb033c06b810d08a10b463438c34859f020c16782d107aa15f20abc157155538ee39082b280e301c4036802a9b2703e44af42cd84e60b3c1668d929c73087412c899a953b087454e4c43859a0b4462144b3883a29b20c7c4b3031d38de0ae8aab895a2aaa71ac0d1064e035a1a7c53911f50566053834f02b138ce075846e8a7b05345bc413581b204d2170c2e10a7a07da718c5cb1b6538be20c8b789c5b106c5be4dcd888623ea6d6cdcd1b59118e23181a899d733ac6e6c41d0b963732715c41d16811dc60b687710eed382e20e8ae28eaf117c6ee868d0eae1dcc26e4dad9b5a382a714c42119cd389e05381589b5b175c6d64e258846107c5bc4e2388462b8a710c41f19cd387618f82209c2f107c6444e11883a2dfa707c42115851c262e58b7c82171c240854e0d923a34b2675c5cb0846))) (q (ReplayFast.packedGroup 6 0x151c176833c821f0d9c1b48353021e163410a86df026e04cc6b68c010822009468e814b0852094c6368d1119620f241e6850104b6335210ac36906a630ec18c81410a160b8c63686b312560f241e68cd6821f281c4e889930d661804327833f1b56197a03ac1d7001e0d9c1b4835306d60c9c3178619021e263c03a811b05d60f240e183c1185e089c06c813304c2085218ccc010b9e30ea130ccfb04d232ea10ac9ad12d626240938c2a80eb0dac1b48073021e01d44c7849b08ee18bc0eb800f06ce0d4c05982e3042a26d44dc89bd135a26cc4db862d08561824164864f1be2322467d87630a4e179210ac2e3018603240eb800f06ce0d4c495821504221484617839f077e13c426d8cce842b0b8c06481d7001e14646a1826b1331043e039807500e618641b3832702222a4417540758c3218bc19382cb0c920f341e1811f024630bc115810e80e715b41b4836b131e01d41e48073042a12640eb8261080a28ea130c99907920c9c08d82e301860d9c1b483bf03ae003c1a9836b059609842908c2f08f22b541358a7684c30844144831904c209ac6a14261972a09845ae4289851206524ccc3c9064e046c17180c306ce0da41df81d7001e0d4c1658c45154232445a88c2f146e084460a8c79028235f203ac2150932075c1b4836b131e01d4290899903860f0427884db15a630ba4ccc36b06a60d9c10a849906d2263c03a852108f226640eb800f064e24ac17184090235272e56a826914ed11e64da89bd135a26dc51688c5137e1ecc26a8d1880eb0dac1b48215131e266424c847703ae003c1b38353064e0c0423c83d30d4a01d449589b9136a26f44d988c5085618243dc8747087901d60398367064e0b8c0fc8075023511e61b58369042a263c4cc849903ae003c1b3835303860c645bc826919f50c664da89bd135a26ec4b589b3136e262432786b31ab20c6423c4073864e0324039811a9333075c1b4836b131e32ea10ac999042a075c1b3836906d6211a4ccc9991812272c50d4415882a334250dc1d7001e0c9c090812305c60f246408cd104d62daa4e5c9991812075c007807500e6365c6688b6b082b098c1358c9907a23202108c41503ba08441264999842a075c007836706d20dac193899902420b8c4e5466b9436291c3358a4c948f130c2608a46933326641e081c3042a0d9c1b4835306d601d40398a4901b207e40998a4f8a4216e46174a4986ce266408483c10386068410a81d7001e0da41a9836b064e0bac2f48a489397272c423c9bd1376263c4db82e5108d29264e58a4901f635b44c789ad12d626241728127186129264c784f8945b1acc3548a4e89f326f44dd89bf131226dc17286a709f12666153821503ae003c1b3836906d60c9c08f83d305c60e7c4cc89cb931e24ae723892a9333263c4cc89b712d606944c4499985ca318a10ac1d7001e0c9c1e6811f024601d4361821492572e541338b50842b0d9c1b482e307960f341a9836b131e085220ac1dd082a094a335c4bf1491085610a8b9516a22dac5c4826705c9085610a8c5318c6311413282e5936e26ec24189b2842b1a94335821502820b94462826b04ca3342462c9bd135a26ec300865e8cd7108c6484415882a387a0b7c9a9137a26b44dd8989137e266c30086a702dd08361ce820c8a9b15340008dbb18e515365a68dbb00011496460851998462d2a0ebc36906d60c9c268871d019614646ff811b092a070c1a98b87079a0f041b4836b03ae148461784f1144d075e1b4836b09a2189416584cd03ae0c2420888670a9a149228cc36906d6134438e836700761464112c22503f114661b4836b06a60b2c290851903860f0446b83cd170e16e66028a268a330da41b584d10e3a00ec0658367064e047c221849f093a1464209840d095a12ac0588217119e18cc2b9451986d20dac2664217807601b4495400f86ce0da41b586d3099a085c165832706d60d4c1b48367001e14844e58a2d0da6389c09c813700320e7c4628c2f09d6179c0ce82eb1b2e20b41e98d2b0b720a7210bc2cb064e0dac1a9836906ce003c29089cb145a1b4c335821712ce26644c1897112fa25ac4c2897b0c9e0e4c30486a90a3236f4314466b873e23142758198842f0b2c1b5835306d20d9c0078521139628b410b44678cd626441c989ce842f162419385cb0b8e17241e98387073e085c56d894908ce19aa56dc11108120aec548871d131e2de2335c991140628044e78a05024e1804353866a958f1bfc03d4a91846628e637f8c2c945b1b4c0e183c111ae0f3409b8217144d272e007852106d60d9c369836906a6272c0e183c1079a04dc10b8c2f144f18bc31a84db15222b6c4fdc99d0a15272e193811b01960dac1b38e5705c6003c1b485cb0472171c2e483d3073a17144c78bd315ce2dac5ae8e3916a1003e2e5800e85130c24144401380b2004a4c7c98f1cbd270e4e18149028e2c9a4e1cb99028a300a4cec51b0aa6049c419c97b0d66260a2a9c9d50d66273a28dc9910d66265a285c98113a6049c4ca44ed92f61acc4c042e58f721ecc2d5871f05ca20cc5068a05134e285c4f842e593a626744e58a17139d08564b4897d03ca25aa009c3010612004a107cb791856050462d405d98d62e4c0a08c38807f103c2cc401381060834695400f86d20c9c1b583670602339c18482cb0b8e) (q (ReplayFast.packedGroup 6 0x25dc4b4898302e626044b8897b0cbe036c50b407f801e002c03f81f303de01ea0a1c1431926098c5b1414384ba09a45ab40bb9c1229ba03fc32700160b8c00781f303de01d41e183cb06ce0da41a9836b05960064029804f10e214840ca8ce30c6a301403f8a13156216f4151821e801701d41e183cb00e6003c311836706d20d4c1b58327059635d438e80c318d204440f5800b02de006c029806f009e01544388521032a338c31a8c050ba6171c2de8143054609340c6400b810e20fc00580bb028e224c44b8483113907ae1ec85c70a8106360a3847882df003c1938d750186032401585670aca39220a1c6350cd606340a1826d02de284c56c416f84d609a454d414394ea29cc1f78a7080eb05bc193814305c6047c10a8073001e0d9c1b4835306d60b2c03a8305073e0e841ce83bf1be607fc00c8133017e12ec26888f10d2208340f58478841b02fc25d84f109b611e45cd8b5f04ba2db20ffc1f303fe01ea03ac32700ea0da40a1816f05c6047c00781f3042a0d4c1b582cb00fe338c72581ff893a1344087407f823e02fc268849d00f601fc029820d03fd05be193814305c6047c00781f3042a01cc1b3836906a60dac165816f0d22127403a807b1c9606540298055026614842788a13044a0efc513807e844b0f4c1ce8df3043e33046138cc316da2fbc5d98c9b18aa28a45118035047e22aa10fc96d1bd625aa0b7c32702ee0c9c0a182e3023e11dc0f0821500be01cc1b3836906d605ba03acd9700ea0f4a0b7c96d12d2260c0b9898112f625ac15482030d66087a0a1c00f042a159472482cb064e0d4c1b4800f1aea030c064836b06ce01cc10a871d02ee09346cb83d3060a004c1cf83870e5213440a1822512d5050e1b5836706a605bc1b4836b09a2050c0a34225931e051a10bc6310b7108562b3800e841b08340a0814515050836540814b151907ae106826303d508361068141028a2f62106cc0702962f32105c6a7134d08062e287c30a8107fe5318a67027e29820f5cc1d17aa30420ebc71f19bd05de1ce82c107a5053618f84850c7d051e0a38b5116d609645ae4147828e099412d8c78828f320412f8c988287051c5a08143165d051e529814f0292097c603411587421b041e9410f85ca2d0429e8b1c817f0aec0a68b33164604fc5a340738ac6003a036c26904c63262016cb2f16f2051c58e400f864e01cc065800f093e047c1e68948801f01cc065871d06ce0c9c00783c90236047c01d822d093a2b1a007c0730e3a0784065800f06ce0da41a9836b064e00b40368dff023611dc24a81a103860f3405f40d981ba135c08740bf817e036450189d5132e27e426b812707260374087c1770e1e1c343b5874308c2178419f40d9898227f44c889b713e6273c50086030b1a049c1c9862d01ba0b243278467107614843a282010ece0bc4295831f0a3e268410589fe817f25f44b58983130225ec2c686b308422e72036c02d06d20d9c039871d019618940eb836b064e0b2c05f80d9023e127451c831d00da10c422c406d80da07ac01d82170d2e1f34260880881b30f0408a88d70be6115205fc03b044900b61b380730e3a075c0078353064e0b2c01680bf01b2089c4e5826904b6085465840d9817e00b41b480730e3a032c31281d7001e0d4c1b58327007637fc08d8459093a070c1e68d47021e03641348cd5133a3092087c36906d62604505810f1401036618c88331a4102fe039871d06ce0d4c1b589b9017e036401d8dfe81b307fc03986250e3a0d9c1a9836b064e07e406c85210c6a11e20ffc3670fae1f644dc80730196189438e81d706a60dac0f580bf1bfe11542188070817f26ec13089bc805b10ac039871d019618940eb8327059629dc5b5802d017e036411981ff0782046a06cc3670fae1f641a9836b0596036437f81f9189208342908c2f070e0e7c1e0813b02dd02fe1b389bb13720dac4de80730e3a0d4c01d8414805b075c0078b95005a09745ae402d83ae29dc03986250e3a10e41b3836906a60c9c07882d3059637cc469839d04262104427828f0b0616146178b13172e17f41048d47085a0f4459983eb005a028c5c180bf1a9a34dc37e442b80e6032c0eb800f17da30042158269164510ae03980cb0c4a075c1b3842b093a11545fd842d0e1510ae1b389bb13720dac4de80730e3a0d4c54884159bfe098623b8260880b1acc4db418d880a28d2009c6df1c4e06540c6840d002505360a68b29162d05360a68143162901ce1b4836b131e01cc0eb8b78880b101426184bf14b1101652b84c114a90cf64c78b9485db19b406d863e85cb0b945fa814b18b50b960a7815117b509b60a78a5304d6357203ac39f073a3432039c07506ce0da41a9836b00e619ac17289bb137226f4130c9b70d660984462407386d20dac4c7807284c3036c6b7421591a637cc10a83d0844f3344557841504c632644698df3042b16041ce8209109e0a8a039c1d7001e33ec135826300e609846448ca304da2662039c353001e075c039807506d20dac008813304c230ac1e5850b133a33fa039c07500e6075c007835306d60c9c0e1839f19f609ac13182150b1a27945018a0b13de122430182270c7221b4352831f07a60b144d242278f521e8c3c387650a5e178c21e421593fa281c4f589d114121acc300864f0cbe1ee43d985ab0e3e) (ReplayFast.packedGroup 6 0xfa28cc0130b9202ec135450b91f21acc477448d8d6a123227fc46110ea13e644086b710f513c6207802909e113d6272846089e309cc12744ed96c6108465d44e9802a009c06b890d118e21140a880b91639139647e89010d5223ba26dc6b70d5624d226bc631096f194c3bc44a1881e09ac1398598893f203440486a71009127640488050d6a1fa224ac4610052005400e8027101220143598696815702ac456448d8d6e24b2243c7ef15f62bfc1f78afc890711dc1eb83d5100a122c23e87c91bbe1fd223cc029002a0074013869688cf00746954461970210746778b81084617246824293805e0a4a1f1c3e319dd115621d87f08887020c258857e887f0bdc3dd443d80aa3502144c165051110be1a582731b0510b60698c0f019d10ae5bc841916e910562108b00805b00b40a8c1510db62fd2209ce0f14dd101665f833d17790f8e20e8b8087a318bc25043cb883a33ba010c6010c9a00820e2c321016a181c28e81c4848707641378242815722ec35a88b680a3021402880aa878710bc22843bf873e0e7404e42bd8c0a121a06fc39d057a0f4a038c33101be01c409043b787160ed20cfce55033d0e4e2e082c9168204fc597438d8c0e122c05a851d106d0e1e223844f10450d06132825916ad0cfe29685dd0a610cf613d827f194d0cee2118000866b09f4439431d84ea383218cc4ab099d0a261718cad05110bc646f81051c810bb65888b2108860222175c26504f61b3a172c867169d0b4e31a863307c50b2616485c9028a371a164c41d028a30a2147c2730af60e9c1478d2c82a305140a88c2a85771a1c4798b110a9638f400d8944856302e4408428f8952104c1a7428984ea038a136c31509e909ae33b86830ef107ae0ee828d0e55065612c81ea80670874019819484c314140ba424d89ca38ca11fc2070b3a18aa116c203055a0882114c055080201f2113c267043a3272112c32b041208e2061c2690186317210fc585069a234a108c0a90421085620e8c56842300f40b282e3088e035a061c0c304ca14ec6204201895e105a061c25b04ae0804061842118950836697829c8187095c132825b0402030c2108c448187095c132825b040215ec6b18927105a381415d8167041a07dc10883590185084e1098a3114661ab451742138426290c3588a3e84271abc35c8a40818735242b7896f130a25cc061898084230e1419585c702ed083612b882d0af624ba100cc470af634b20ffc411155a2f2a0f9c27f0d1a16920f7cd2f033107ae13e8dca834738ec0da4195808636a43788d4a831b00f45da41738636068c1c641478d72051a0b7c2e3007a2f720a6c1b109821d041db4147863606c436a8546826f185c19a849f0c9103b630c832905d50376301848d0c7d036e0768dc88017037c00540d989fa0362063c0c7023503661f9875681971a343b840c984d20002061c6af047901ce0c3874880272adc2e4801280db1c84158405384fe13fa010c4c10cd9004e6d38d9f14f1003e27483ad01d603ec2fb84748017014c005807306d20d4c1b583270596008408d80c90196030c03683cb077e175c4c780d9002630bc0078289166627ec5cc40d98c622a5c56b8acd0a2a01d65008a030d4e2812007c2cb064e0dac1a9836906ce01cc02980210016046c06480c300da0f2c065898f01b60b8c007801301b201d460f8d3a80eb0efc1b4835306d60b2c114807481b725ac06e8ad718de004c0a08c3c80db0d9c1b4800b064e008408d80c905c6030c06580b3024611dc0298073001e0d4c1b5898f00da03640a389b3137a26b44dd80dd0c0a197c3dc8747087d0366311836706a60844617839d040101b631a8631155e29dc550826508f100861e683c103860f24029800b00e60d9c1b4835306d60c9c0108dff0242032406182e30dbe211c4c781470422293a010c1c300a601cc007832708ee04346ba80d90c6a125424c8021079a0f041e4836706d20d4c1b5807501b627ec1b5836706a60da41e483c1079a008403a80db01ba263c165806d16d62ccc6068133026e02bc5ae84b704ba380c19e406d931e05346128c0d026604dc057806d096e380c668414d84d2096c0a68a0b13aa26944f7899707260cec18f86050f9618fa0a6c16f0aa61acc300864f068226844f489e10f9605320b7c9d313da193c1a0860b1b5619c206ec9bd080a26ea06dc98f034233044e18b99187a30346b681371966214c12d84f880eb01d4276898281b3003c193810d1aea07840108477079a070c0d0805300e60d9c1b4835306d603644c1898112e225a44bc896712d61804313831f059203741c9863f19a61e844b6873d042608144bf40d981b2273c4e989d5139a262c2a984c109ae270c61e8d6d1a3d036606c8991130e26544cb851b063e1304300864f05d90366093839302de036406d8a0282df27e406dc64f01b5014e005800f06d20d4c1b5832709a21c740658dff0236070c1e083cd00a6133206dc127067e1d142d580db1402280c4d0831f0c0218fa06dc39301b2267c4fb89f9063e01fe359864080a72e1c25388530b720b2c29a8b108017003c00583cd02120c9c6ba81f300420f040e1836906a60dac2b282cb00f6392c0298871026614842dc4075931e036a005c36906d60c9c00582e3001e01fc03a835300e607bc08f849d09a21a944c7810f01b7))))) (q (q (q (ReplayFast.packedGroup 6 0xf6422a8c3f124a1ae449b445587b20f5c317826a85871ff401182c309290f2623083110d6a20221b9c3ab0b5e390a1a6c58b000107960f2831181561fa216cc029002a158c2b7837283cb118401181e5058b00043348a1c85830f54670866919b908b60308d7083cb1f34014801510120ddc1bc81e505b2103c011837900520d94129854d0fb1079620788090f9a008c1bc802906ca094c1bb82c108c200540fa85f50a9a227c446886b06361abc30381e5114a0b5c6a487391112131c11642c185822022161c3d90c2a1502160c7cd0046103c01480150c261a2432c837706f2094c16081fd0586153444d42c386ee0de401480150c260b040fe80010b1e15bc43581e51c2d0b061ec85410ad2242a135c01301110886543808883af050c65e8ca504b62df208ac41f197902ae1888023022a075c230840d004e11541b680aa83af00042078029054e0b0c16082c5049e1f6440287d50fba37046dd831f0406242c110836b06a61c6440481d70fc9045618880230002103c0148015065e15bc0bb8115058635dc127826a822b0c4400e832f02ee34ac2b7855d0ac6008c000840f0052005408a83d30b6a0e6c12a814301be1fac444431187920d340148563002a15bc1b381fb06de15742b684290faa0c443fe43c980460f221a6c023069a0f261e484558fb20e7e000840f0052005401f814311a60d4c70d439d807e1f621a6c2c300461184206802706ce0db41aa836f02720e742ed802706da10341aa813906de0d9c1e082c30026103c0148015003a127c266834d0c6216bc12a802d04ee033c2a887a6873b0f04230840d002a0f5c01385bf099a127c1a6869d005a17a42be434d909a2124359884284d737043ec40ab86ce0d541b78139002a009c40288090f9a1a9c1c9880d019e0cb4394403f98fa2302011c0ab0b960f5c00985b7004609ac1cf839d053e0a8c1398479061200fc1a685ba873f09ac2db85cb09e21152135c02304d602ac23083d907ae0e7c1aa803f0a721ffc24f439f804609ac2db80ab0b960e7c23c8467073a2f1c0bb4479881e00a41398252873f118424f801d1a462faa036c39d0539008e2e48013015601b410c840d0046165c2ca839f06d6079454f8c870cea1064644426b802618bc13580270156158c207859906aa10341b68139002618bc23c87790c32185c3218d0109d20cbc0368219002a00a4685855d0ada1724188c8090fc21fb44008205062111e60558563081e166419785b70b96103400e835504e619943948beb1a46115614f80df0fb90c461ea83110c1a079c6428c8707e230621cfc029002a1f4a055c0ab0fd107966ce81e303ca231a19ec41d196d0c8610a8b4085fb252c358893083ab136c40440ab88c202ac23c86b710110376246833c815701b42e580ab05960ebc10c840f00520dd41af826b04a60c141848aa90b6e0abc14e8828815701b410c85cb08c203740ea80ab05fa09ac55383b115250bf655483b1152902ae10c8015003a02ac03b41d583aa09ac5548a5f043a2a7a055c4550d0e1a0c10c83d706420424228839f04d602ac17d82fd154e2adc55e82cd08760ab42df829d116111563438ac1158609aa1cfcabf08aa2a22190c015003a35ca0eacaa7153a297206ec029002a14ec0fd406d83aa0e7c03640ab950e09aa036c1d501563524190806d03aa02ac2c4846107b20f5400985b70b2e155406e887d127a15c4482826b07aa18d455983dd123d03761eb831b0d5e221449d88a5128215c4301851f121214a43c4876f0db21e8c43f80dd0c7e23544158477090a1e3c48b43218b2a0752036c1d5015601b423088750ade352442d42ab92021ab447740dd86420372112c3dd11d507560368461055615bc0ea8461055615bc28d84a1044a251c35589428943172c05582ab0b6e159c00986310756128454244f9996e101620e8b62855701b427f40ab80da1184055887509f2118403680ab05560e7e317839e855721d443e86b910f502ae27880aa844b1ad43578597129502ae0368461044a22b4155856f01550aae23082ab117a18c41cfc01304d50aae357856f116d089603685cb08c208941cf856f05550e7e2e5801d0c620e7c135809f154e2a8c13d8a7c85570aac48080130b6e158413588f50b3a2b2a1cfc5b705350aae1cf86af0026165c13582ab113d0e7e009859704d62294155c2ab15510a6e1d68882844b01b4230856f044a0a6c19ec9430d7224c214dc48d08c1089623081d58a1623f206fc40501be0cf41418c9281bf2e9413e8baa80db1f5428c851b04ea01b45a685c91ba101b628e80270faa146428d8355081a0db409c827304ea095c2e583d500da2a9c65a8c931842075406f85b7197e08942338baa844b012c14188a71152049c41c40df86560e74104822501bd01b628e80270faa146428d8355081a0db409c827304ea0cac2e5806d15462d5c60d839f078214841048225853608944918a848a430f5464f851b04ae119c5d2804b0b6e014c653439f8656007462383d301be05041cf882f013e05ac5d2406d8faa146428d825706560ebc2e5801d0a420f4c06f839f013e16dc03645218b6e0f0428d827304ae0ebc542846700db01b45bf82eb177901b60da827d00d914763ea85190a3609cc13a85cb060a0c2455485b7153e2a9414e8a6f08ce0bac53f451b8ace) (q (ReplayFast.packedGroup 6 0x202400786a5003e1f540148015003a009c15584770b8e1914402831f0c821e843d187ad0f7e1e0c6c38203142a1a5c0f186c3101a04dc3e881010fca01240f2c4d309aa07b43fa41019012003c361880d0d4a008408041e38052009c00a801d0d2e007c3ea8805063e003c352826b0fd207943f281e107720edc0d887dd0f9a2ff41ae87d903c61f820f3c7d50fc2079c3fe420989b21f42102c01d040906ae00786a503561fa2103c20704fe09f45d34207975a0a0c64a40eb88e203ac27741ed87ae0f54075847483670824695410186ae1f3202ec029002a007401387e90d2e06cc3e4401f8202007c00786c31019007e0808809001e16f4352801f0736159c2b0826b0c9a017472188010ffa1f7411f859d0e9e1a3a02ec8090202007c195801304d60074695809903da2dbc123800f081a1b0c27585c7079a0e7c1ab834b112a226441a84cd09aa130402e401f8ae2040419585670ade1584009800f0d4a1b0c4068207127e241c4a1893911c224c42448d6f0f421e2c3df823f0092007c45d84d510ca2dbc49042078ae215bc2b381010656003c361880d0d4a19342b080130052005400e802710021fb440287fd0fca1a5c24483951ade1e843c587bf047e18a409b87dd09aa1f445b787f483db00746958d2f150a16f4007410184d6003c2e381ed02020e72102c20d053d04060f6800f0b7a171c352856f04d600743f481011a5634bc1048a8518c208ec404822d035720143f2831b0c760e2415287a082031fa40f6800f0b7a171c35285670ade15c42b0826b0052005400e8027101220043f688050ffa08b418d863b0f421e2c38f81010fba081c1c5854907ba1fd434b820509061f440d580c48203082408082a3053e0e8c406823b0ca21f92102c00f07ae0f540758a5108e907b62b7820503da1fa440487e103c2341c402420583c2159c2b78561001e1a944048801100a1ff43f487d90c020c6c2c6851f0c76376c2954203801e1a941ec83d505de080c102824d0fba200440685550b36354a155c3d50816121c3f6426b8baa003a126c3d907aa080c10287dd0b662002116c3d90bfe18243008541126d089600a801d0b59080618382f5024507961c483b481db12a407641a9882206a20eac57b085d05e61eb820082af0a3451e4139894e2ea209bc6a90685049e219824c821f0e8435e4101857e0dca037c06f096903b62fb846281bb01643fd40ab82ae05e203ec3d70c2e1162011c3d70c4a1162007c4610156003c01181d509c9008e011845501d9008e076861300fa037409e8023081e1a243e2802c80fb01f407680dd027a0054013813680fb037409e80ab00461184207840d0052009c03e835f027204041ba8253005a043c171854d11221ac444c410180fa03b4165846680fb0404230800f05fa01f2080c461001e136c03ec00f015613d2007c0ed01ba04f4055802308c210341ec83d7004e0f54080807d11fa079430c87ff0272236447784cd09820b0461581270ada157442e88e311ea003c11241e581da037409e8015004e079409bc0d7026e033a0f2c0ab020201f446188fd01da037409e83d907ae08b41bf87ff0c2e239c26181e4820303b4309822080fb03b406e813d081a0054013807d04d604dc26780d7020109ae06e813d00fa005401380cf020208b620684cc8203040406e407d81da037409e802308c210341ec801507ae007401383d50c3225243ff8139099a15bc2ae856d055601f401680d1086a09ac4138921120e2204116893e8557037409e840d099a03b4011846107aa04dc24d826b124224544838931127e0f7425f8cdc84d71adc160891b12060f74494417f890a216a076c46101da02ac24e40ed84d603b40bf802701ba04f4206835f02720b0c016417f80460d7c0558461081e00a41ba82e3021e094c2a686af1121043e165861f09ae103c014837505c6094c2a688a481db037409e80ab08c2005401383d501da035c067861d0cae043c225817f090a0886318865300261de20bfc8eb11de11f43568abd157e12dc480410f81ba04f400a802701ae1874055802308c21a243298485055503b606e80ab07ae03b446183150c0e043c0bf87a31afe0ac42fd88e682ff0c5441b847708a6239c15e847b10361cec475410f88c202ac00982ab0c620c3a076c46107b20f5c35780ed0c3a115c22c84850c62194c009839081db037407682210172040608780dd027a1034013802d027205fc080422181ba00b40118bf701ba04f4206802702720d2c1a3836317ca043c58e817f04c634fc45240ed81ba0f641eb822101da02e648b80b911a908861ec83d7044109ae06e80ab08c209ac47c422195120882161c2cb07b20f5c0448a8f15120514537426b827a103400a8027090a24b4318865300261de430e861f0996035c48888cd097e079605c8bf481db18c413540dd88c2079418880ed08f20372076c7cd05b207943e682c305ae059407642d785860c443e68461100a1ad41bb88088587008c16182d7091a0f241a6894287930f24246c46106220b5c0f28479890a18c423c4485890a24d4357892c890b1ae4358894685af0b5c31781e508f30f641eb826a88cf18bc187c3d907ae022216bc2c30622119c468830f0c2215bc44081e70aba24fc28f852f0f121b6416b44678586008c1a642c38622079401184610586) (ReplayFast.packedGroup 6 0x2e0407a83b103760adc0de8169043204f409a839285cb113c5e540ed85b238bc2598b0f094e020c0768b7c82b308444ed815917810b667168e2f00ce14ec2ba822a858312a470142bf8d0e059413a82e307060e141cd8350857b0214256817284d7380c115c2751a59013620d8b7d0b6e38b45bf8e2b009a38bc2e580670a762c3c0258b631a96171c37c822305c901365bf8e2f1c56013411582e5026f0fc409b875b0ea637745bb422b9c5e172c026808309660a3c5bd80670a76171c1f88b810a02109c111875e802300446ec42238eea2d8c5c082ab066a2d5a0ffc57903fd0136046858907b638ac033853b15c61ccc6cb804f04661f8c63f840911920fb40788d9b0b8e08ac5bf8137009a2d8a09bc42709f62dda026c06703c21d7c3ad875d0eea1d4c3b6826b08be04dc27d848f0922267c4fa83df009a183c18f85450a561c6c111426b97220cd45ad42378af609cc6ca422b961e1ccc5bd40b996f22d5c0f18b7a80cf38c4202841d05820f6c15e8b4d1c5e2dfc0338b7707de106c5be822b01722b8c3998b7b08be13ec21383110ebe1d6c5c087750d9a21cc271827904d502e61f78045017204dc22e849716f508ae16c8b0e80cf2dfc5378a6d08362df40338ae3057e333411b822b0502058c3a542bf96fe29bc5368b0f1a9a1bcc6a881b5057d019e1f8804500ce02e4019845d161e125c5bd83158a020ac2188c67d13e61c14236830f8952132217ec29105df061468640b98172232c6c042c1883a0b0216cc2d905cb22e45bd42d9809604da16bc6dd0dc90a2645c8b0283ff12c40b940158d0e09d41448d2d02ca0b5c17185c7070a07fc118801485af09d43d2400f83b2090c5c7800f109d0b0e2e38948857b0af4160c41b0b6e2df215ec41b05790afe1128b56857b2d345be8e2f16fe38ac6cb8b63057a12cc5378224857b2d5c1a081b504fa1c8c39688170563171c5c041d5895a0752155c57b04e634b20eac15d03a90a966cb8b62851f129c076c69f02e60a3c2e380ec8543349c264408184fa06d4393887280cf0204033428f8d021122076c0ed123909ae0b48d0c84b30fbc3e7424d80961dfa123c58702e508fe14a824e834718cc317857280a3068c25c400f801e0142116c00f08850896007828e8443003c172419f801e067a038c00f00e108260078d668017003c00540db801e036a102c00f1aa90636007818c8407003c1a7406f801e01ba0f6c00f1615079e00788fa83cb003c2d841e3801e11020dfc00f0f3906ae007850e8347003c32a419b801e34e20bfc00f100505ce00784168057003c015414d8292302a0a3c3450522094209bc3ef09f6343c47f412f84fa087412c81a28203054c36f40fb801e0e9a068ccb9197610ec5f440cd89a605c43ca40c78d0e2e7a062c00f10a6395407d40b987e21c9203fc00f010e105c3c2869f189901f62118cbc80bb09541ad824e8093020c043829e805310745bb402787e22b8a010c63507a1007e63380f317fd0076189838c802b0c141e9400f801e1fa40148015003a009c34b8021003e031c35c80488043008423040238c6a128a010c01f0cfe01742308023003e1b1435d807d003e0d940148015003a009c34b8805090620343f280210fc211fc0df407d86ee007a02ec00f00ba1fa403f87f880bb007c30980c70ff1008e00f807d0cf601f4007802300ba0744009801f081a135c3fc880d0172008434f8a9881730f641eb85a680fb1fe4230800f0046074402e801f002a009c06686b90202034402486b1001e01f4009801f09ae04bc428891701720312097c40f07b20f5c16584d70bfa1f1405f88508203118400f861d018d033600787e8818b12fc5ef407d8c5e18c40bf4023802600a40138015003a1a5c06280c708c2003c3f487cd0362007c20683d907ae169c26b862f0d3e20344028483071e00840a38acf15321fc4086802300f9031e00787e9003e1ac4110880c818b003c3f4801f0cf6184c230807f8d72201203ec01507ae009c22c845b08a10126309880480430794104400f803e1b1c007401f803e01241128021003e005400e804900f615b44024021803e1f5418f80210c6e003c1d786cb049a007c024805f0052009c00a801d0d2e202403b873b0fea11f403f87a9098e088c03d840d07ae15940f3878f0fe2132403e40218c6e1fa4010800e80fb12f46784049801e007c0148015003a009c35287d51012012435f86c90ac61a5c40687e90ffa0c5c30480c50f821e0c6bf864d029a01f43e640c5826e078c0cd407d8cda1df425d87f100fa02cc06682a10fc10126080801f0faa202409787dd0d4a00a400a801d004e201418f86010c761e8c3d587ad0f061dec6c380210fd201243e681730fa20ea434b85070d96120c0d884c10cda145c32584d30d4501263fc801f0faa0404404812f0fba00843f482af0fb21a944028601063e18ec3d1878304d6141c1b084830fd2201430087e50356193c1c4823b0efa03141028bd10fe2068402e82f5018d008635288051012180400f87d5063e18ec3d087bf0052005400e80270d86203434b813709061f440f280490fca0d543ec8601063e18ec3d187831b1a00843f083690f9904be3528029002a007401382ad0fd21b0c364880d0d2e20141cb8483063e180431e87a10f7e04dc09781e383ca1f42080c00f0ba6))) (q (ReplayFast.packedGroup 6 0x1542008db31c6202342db81e301be25142a180b98172081a117c41d168200a46d984250453172c00b42079b6616dc5a68b571b962dfa033c2e3042205940334201810a0e820fec5030052396c0b8827f0df21bdc3ba87730b420fa426f41e581c6156c3fb4029883600a20eec061129900a6014820683ab164c4d441b58e5a205a014c0291c1506b605f816712990246679850318b100a66d881ad054e00a40ea85b701be3844048841d161e2dec0218e190d1a0ac2048c1ad03aa00a42db8e11054e037c14f81fd07b61074587804301222f5c70c86f909e629bc3ed81e10a76171c4e28b81067e10643c08b790f16129c6fe8345056e1aac4e3402983aa36c42db8e11035a06d40f2827d0052124c1fe85430b8e378422e841d16f62e042808730805307741fa802883bb10745bb8b7b09f6109c17782b0836b16dc04681ad054e1ef40da87e7040210740ee8b410bde364a0dac425036a0d3a0fec1d51b6206b42db81fc84371b4c26441fd9c2237a409781e5883a2d5a0efc68d06e507560d681e51b6212cc2db804303be10745bf8a6f16f6352c0fe86f707ea1dcc5bb841916f207542e382bb165e2e041308b4083fb16dc5bf8043062a34520f2cdb104b2109457c8225069d077e21281e3069d077658787bd16ed0746138882d10f22f240fe81eb07460ef20dec2ab01f6087c16041b5836a01ca0ddc3eb0abe0f920dac08303fe16dc6ab83ab0b8e1a720c6c03d10f207f416f818c835b38c420241758106129c48981e500e505160b18858811302241c0413b80b6020c10184690ab2378208ccbaf0725044e0738b5a82070a0c43940798cc201e200fc01f01f20e5a03cc66302e501be16682730af608dc1a58253004a07740ef82a3100e0c1417983a902761a0c1be8598802f005c5b1833d002f005c03c822f035a107403c804f002e31941178733069a366c0378abb19d233646508ce50692096c22f8ced07a2176c1e48cef04ea292a037c07905fa005c02781130106004c0818027074e01ba081c07905fa005c02781130106004c55d806f98fe0d34119855f020601bc4278d6080f3005c03c8027071636da03cc34f002e2dd45db811919da09fc03c829f1942096c6da85c719de058c13a88b90cde29143468ce8823316dc6d740798fc636d200bc07902ea005c5a68b570a9e10045bf81950a86384a023c5b716fd005e0ba8013023210740ba8079034206f46508c87156a2ae45db854f05d609ec67682190436243c6da835d16ce21dc1148d5103a2171c1cc8bf10f22011c00b8cef028a21cc7294175835a107403c81750e6633a46da85b70b8e33b4677868d036905d620e8bb70376336203cc01302ea046403c43d18b8e36d203cc079035b0b3c5ba4079883a321c1328175009e2f0c676873319d236d41a780790b8e2fc467781ad0d1a058c0ea8273059228820bac34f02120f441ea8b4d161e2dfc6da81e30b8e2dec0ba8b8087ab10741e8c34f1b6a2aec11241098b6e36d203cc04f0072042403c435786ae24ca114c039021208a2011c5e70be6116401143cf8af609cc53543c98c620d240d643c18bf6187466443b9878e0f0418643b791720d3a0aac15503990ed625d834e86230b9c1884119809e100457c8118840f107416741d1840e221a0afc10d02be07421d7c0f301f22fca1d6c2e3009e020c01d81d904de090c015884b17cd003e01d800e874f2be455943a1814e31240ac439f846608a21cec3f71c0e38821cdc13f0fbd0b3e0138b72845f1e6c0c0803b059e08ba0a9c15303910e5e07b8be0872b0dc4099438f90c611ca146c28d05010e3637886e4871710042994221889e111c1104389914638a422c43839cb21a6c32e817286b7167c26e41b5990e328413e81b485df14043468e00835b1a840d682ee836b0d6c0da437384fe010c70c417584fe140420e868d10e61e443c98d510ee606d40ba84e116ae357c59742bb82c60aea1aec283121e0d6e39385a286af19cc0ba434f97a610aa0acce3702b101fe253807e869b013c464434983da31ea11fc581047d0d1e2258c7685770ff415d4345802619d2112c2cd04490d0e6898918868325241f3823103ed0cd619181f6862f0c5c4f2431f904a0f3c68486b91419082e4d2820b13450c6e1d680c4862f278c35389e68623113406942d9879e20620fec1d904e207f2150c3ad1a7d07be0f7809884b3107458741a38072068a126c41d1c5d03f601e82e302be03f46d142238a7e17f2106c1710dad04060bd8100837b099412d8c74837732841268c8683470214053802a826f006409940ed9c8a2dda05ccb6306822d32033c0890bfa0c341a48382804f1074013404d841a34aa013c41b0e12009c09b80b9009601340d08b7716c617bc1f78d14804f106c384841b00ce009c05c8137009601345be85c716c62e0428a8d1480cf106c71784b300ce03b45be413785b22dfa09acadd1bba2c9205cc41b01720b64026806716fa2dfc5bd8d9716c604d409b8b7715c609643f1875f16ae1dd413e8873056104d6033853b05b22dfc02685031c5e12cc2e382230ebe109c1f88ae301db102429d823303461a1c13a822b0da60a8205cc41b01da38bc25384d305b212ec02681a10966019c5be8d970a762dfc2f78b77054a02e41f7827d084e1d7c3b084f30e2e09d400a85c7163a) (q (ReplayFast.packedGroup 6 0x1c2e4807c80a301440b940c785fe0bec0ce8c42810b12b4042817305ca031a024c5b7000f021c0038d0308460124043c087000102ae253881f0e91021e2df8db880fb001c126404996fe001e09285c9000d00a606a8b40800f00a40038320806710845a0400782fa36e46f280071bda03d405584f904fe00a42cd808d008e01240a5807d147600cc01381e303360a7c048825b03a901f623b84bb0876114c4e0895d1af20a8c18182f3023d001e09285c9000d0056043857b1bc5001e0928007015600a402383b5147600546ea80f704ca2c341398165145608ba024c0490fb5001e00385c9015613e2003c0ab08ee023408a807d000d04560558114802b14ec55b801482332f4c2e4811882d317445824113829e083a055c0ab1bce044a0a2c83d045d044e0558a648207052c45f40f79baa024401b8b67121e097c0b4816b0da208bc37787370116052c6f640db9a5a0b9472b40ab884602ac06d80468157023423b8006805300a4210817f00c71724023402982fe17240ca81a1011a11dc0c1802902fe05c451d8027017602e40da8d4f0dea1d546ee8def036e13e40318ded0156171c117814507c5018e0d0808d005205fc017853b02e2009c0da8d4f0dea120437c8775008611dc07b811300c60fb410c85c707c607cc08185430122081c13881f6836f172c0bf41b584f20a0c0cbc879012106560bf85c9045205fe000841f0342023423b8423030505c60b8817d8b920496046833b024905c6046812508460edc6f24143883e3792037ce0500dd033635280cc81fb03f4641400f83da003a09ac1ed075903362cd80cc824b11dc003804701bf107c09240db8ba2036a029c5c919f500a6029802901be23b409a84211912172413d4135969a2b8c11381258b922df206fc0df005213b206fc0530052049406f411988420462092c4210ba204662118cfa822703dc14940df80a6174423b800701b7107c5be4053869e00a602985c908ee00a42eb80df01b611dc014807d044e000203fc859088e01fa06fc5c911da35aa029c4770052085423b802901be03a40218dd5067a099410e805281d3005c05c40e5802e085206fc5cb08ee371401440db8846322a06ac42318b900ce0b88e5b167a06da003cb790306011c01985c9161e0734003408f84fe222c72d400796ee001c09a8b7301aa001c2eb84290ae2174c25381350b3603940be808f007a1cb406d80df03ae0aec5b140e583fa2b8206ac75916f5001e58785c90bae001c70a85d30a8603545b48b8d172209fc2d08be30f322cc439a86fb102e331c12e8169022503560038e150a9600ec1cf83fb0466101c2eb81a10b36099c13f80d5024a08d43cb85f709520a7c2c38173010a065c0ca40d584fe03942a585430ba60b4c0d0859b08d2155c2ae80e90092035445a8489116503a600984a704fe166c0cd85a10f321bec66381690e92067c32d82f30b0e17f408f82e91039001e5bb82330bae00ec133827f000e2dec72d86f90dee1dd43b9887316e62efc5c08679165d001e5be827f0b36174c0748b8501b62d64003825d0369036e253808703b205fc0b981a901b62fe45d8885906ee0de43c640e9894e09fc0d0804b1a7a38645c086f70d160ec4289871509d61d246d080e902d2050c09581190371099e2eb8b62832b215c0b8826681ab166c06a804904fe22ba04ac873179e0252019c047030606542e485d7161e0a3c21483ed00650a3e5708adf039a2ba41588ae484cf05ac59a4195808e060c1478b0f0b922d8c15b827f080e0fec70a85d305a6150c2a5829b04ce2e740ca8b9b1cb62f3c0f94195832a2d840438a79033611a46268be302ba2cda133c2670b421e6439a82bb902e2e0214dc27f16a6168414d87990e6a1bec40b8cc71abe149215bcb63169a2df45b982b184ce09fc6d083b1054b174c5c0429b97c62caa147c5d7008d09ee580822719f5060e5bc8029968200a43a88046826b2ddc57183f316e5043e13f828316a900a65878047026a175c5bb81610b3600a45bd81cd16c609ec5b94029839a129c2e9810f005105f6253817d030607f458f417d80862d9458d817d05ad09ee6558d4c83fb09fc0258d4d1c321bd434587551bae13aa09ac1fd0bae2c3c13d8ae3039a2ddc1478b1f163604d43a6888e851f2dcc6e98b7a84f707342cd84a70ba600a40b1810e839b0fe4214410f899a0a6c08781cc80672d8c0198b4c804f009c6744259804e2eda129c02719c909360138cec845f009c61441fd91da011a0c1c043071a223a0a2c4fd06ad04ee2ec8b808173009c57e4091804e3282023c02716e900a6253874909d6060c5fc8144804f1074023841d084a0d3c2128029054a0a9c00b8091081207f46d984b30b6e2c3c7158083051e009c5bd8b730a0610f461a845d0a86171c5c0868d06b50246717822f02760244014824d1b2e36cc5bd8b63004e2dcc200843d186a11742a1825316ae09f45a280b90f2600ec1cf877307762e2c3f98b2e84a729bc1128db2827736cc014824d1b2e020c25981e303fe29bc5b18b5704fa009c5b98401087a04ec61a84690a8602e401d823304ea233a126cb0f03fb10740fe4207858615ca0fec02903fa0e2c16741fd883a07f4023c0471b6507f6126841d1c6208bc01482cf0802081c0fe40918342144404841fd96c607f45bd42078052) (ReplayFast.packedGroup 6 0x5046dc80051bc902a66da82d117a501be6dc8de50fe62f4a020c2530082016c6df8830800b01bc0d080bb156e03dc153800504ae0994134825b1baa3794048857b028e14ec0218007018e08ac2e3810b07a625ca002c005017203dc71f86ef09e636e40928de5015202b4087809104e60a9c0f5899b04720cc44a980f3019902b61598053824a09340298de4815336e4092824d1bca001405c8e3f0dde13cc10e8dd500860ad4029c27904fa065a021c3b10b8e0f8a001c003161d003e0018aea800b0424002807b001e011c1a78165027a03dc6cb8017156e02ec04880530dce108c07a8de500863752029c1651bda05741178d97002e0c84699877700a5010e13981eb0af6013c041803b03b2042c121821f00561b8c0c7822b015a088a007c04700f603dc6cb8017064202a46f6814b000a0244021822f0176003c6ea82651b8a09cc4b54043800a02440218053804e1084211805303c63792021c0a91bda365c00b8321049a010c211834f07c634c46f240a9800a03dc6cb8017009e020c01c80ff0356039408a802501520c8405d8047012208bc0a0811101a60b9c40a813a8223011c03d80f71b2e005c19080bb000a024409a8dd501ea1bb438a80f102220d3c1298df518d20f8a09dc2dd109e017208ac039069e035c07b804f010600ac072807b000a365c00b8321008e024411781d902823754132896b06ea1342072c0f7009e020c01c81ab01fe00140d180a71c6a0d3c25687b101762dc4048407b9b2e13e2002cd9709f2093403d8047079609f4023825b069e03941d882b508461cbc3968de50dd2354439f8d4510e60014013808b094e04f434384ce81cb011c6cb80e481833234060407b9b6a0d3c3f98047069e365c00b8db50bbe01ec10a822f0282043a03dc0471b2e005c10a80471b6a096c1a7823b045e009c0b6866700f637b2087cdd510ee0932058c5b7028500462f6801105d202c2085c83d02cd040e388877681ef000c12c40e791b613e2066c1eb133608e4192832b066626ac4d7817f1375031e29d817c817b045c04ac3c7039d024e00c800d019d023e01880bc811b02e40138ded0e0e08ba043c00308462eea036c003177501560c383430852244c7308c4f053a01b424c8d9080a738940298a3a8053000c5dc400784622392001c19d0052000c0038b7b008e129c07b808716fe10a46fb83ed03fa2dca025c17902e500a60018b631b32042a003c0f7000e012c153805f005206746bd81b68097000c023802901ee040c08a800700aa000c5bc815b1aca2cbc5a087c70dee1dcc130813a800f03dc003800307662b8a014c007036a042c2c485d7033a0744049810f0206174c02580950052023426980c701ee021c001808f14f60574073409580062cfc0668cc08097000c0258b3f165a010c660404b841a000c13f814503722d0c5a4804b012905160018c0b011e2ce2073c0e706960bb40c687c2821f021c0018b7f0006175c08740938bae024c0818003021f2d8c07b811f0ba60512049c08700062dfc0e885d70006043c0498b430096386434685d31691024e2eb8093011e000c15240938006043c59f80930df21dd443981a683a337dc07b41b981460e6a0dbc08700062dfc0a28b62836b000c58e41a9882215dc2bc85911951067602a800316f106561c8830f0722380c10d418f8bf217ac29b831c8207021c08140bd81e602f20c6c3a919960a8a0bcc1a902e213aa075c5f7096205c407584ea82e312c432d817282d717e42c381788217042c000414580062e040ef8ae2822b000c5b1410b8b92001a081c00316fd03de001817081bf017c6f684f901e6011202ac00301be001e0238003867617240018421000e0cec02a8a3a81eb00dc38140cb99123814651407b82ca0afc34383188007000c6f64007822a001c2e4825280ab1a1c1a340438a0a032a001c18d000600d408580f500aa099402182150296022c3738d371a9a37ea021c003042a042c02a826501ea010c07b8003006a052c04586e71a6e02e4638816a80ab01ec02a8dd480f7042c0018215029601ec6f7880b012101ee0a580f50216010c07b8003006a02e40488c7104b623a40b540558006023408582a7008603dc04381d90846085408180b91bca015401d83ff079e01ea081c4231bde3794081857b028905ae1908e5b004d042e6e2806f8b9613e2021cdc519d6010c3738d3701ea223c27c404399d6010c04380030166023419084f90296042c71f822f00de096c048410b82d6042c58c40038846000c0c68dc2800706342108a3b117206340018d89045e1ebc013418d8b920cea001c18f0006101c214818e8007063c0c685d10006065413c8087031a02cc046806f05922bbc05187df051210520cac18d04e6021c583818f006a314443c82370ba20ce457982c915de2bdc132808b014609fc37387df1a660a243da8b008007063c0438b07031a2bd414185d115ee096c2108b011b120a24164800315dd063e05c80f70d2a005a0c6c4231b86001c2118cf508460ecc582418386c2063c0b34045817237546f7821d008a29a2097cdd5025e02420bfc3b104d905f601e818d00ae07420b8c00716ed053621181258b6e379208fc3b3002d044e107811302990456003842319e903de003825281eb0934043c5b7010d01f630e83c2809310ec5ed40078092)))) (q (q (ReplayFast.packedGroup 6 0x404029415783de014a0aac23f00a5053e6cb81d6829b365c542414780e621820a2c22d00a5050e6cb843e827f01cc1c3413b80e6067a038c07300e104d6178805282630efc029400b80e6002a096cd8500a504960ab80528237081402941199cc2014a01fcd97007d045614c805281a3365c06840e181c2014a088cd2f00a5043e6cb8ba282170644029410780e6080a06ec0dd00a50416619805282072be402940ff8926014a07bcbc300a503d66cb8bd081e7365c3f3805281e3237c02940e78f3e014a072c6e300a5026e04d805281bf215402940db8502014a02cc05900a5015e02b8052819b365c65e40c780e605ca062cd970539025e04b80528183365c1e940b99b2e09da059c29100a502c66cb8238809f013c029409d813a014a04cc09900a502b66958052815705ec02940a98302014a051c18500a5016e02d8052813f014c6cb809e814309944cd409f83f21bfc026409580a6365c18380570099024602980590365011603980530636011404e408f85ee2e82046c79b00a5022e4a6895f03622562042c97503ba25a202ac05500a5020e029805703160262019c03318b501e61ac83948093316c0248c5880e7020c029c0f70b92014a01ac13f006901b607c8df480cf17e42f5845680ab05ec0aa40438dc234ac04c83c7051900a603c83508007010c03380430052010c001842300d9012e253804b01d605ac02a406d9172010c036405588e202ac181869c8087061c0098191122630140468043017a213a021c08d011601cc042804300a90236042834280e70214021808300e605c401b407380e60d3a042c013011a061c02185d3011e0d3c3a48693094e021460280831a26244c1438191078a11c432b85f90bbe091a046c1870ba60d3c042808d02c619fc1e68dcf1172072c38e8657070a0dfc5fe879e811f02140c38c0508ca023c32b83c4811f061c6028085011e12641e2408f8ba6023c25385c70739023e32284a5030e30140c4810500b2348a046c187180a02140468d130322004c1e28091031217640474091895e10a424c8470811f348c00d800d0032244c0c881871cc2010c0418105053a08243d38071064e09bc0fa408d956e01bc0428d130cae061c60283c48117004c1454085830e217c2e9834e808705d402181870b860d0c2148913180a004c6278499012a0a62040c6130d1100d60b68102801f020c1a284c88013002458385bf01710026571811915c635ac0048af514be0892004c08d15ee023c007808314be2974343808115e20214577814110ee2bcc13a818f00122bb401a80a301161b9c3758d330e0221a458181ff1762065421c810715fd0206343808d15ee02e452f8a5d051217340b18b09099a020420884ab095209ac579408f94be2974134825b04ca2c1457a81bd15e502160468af7095a0214134825b160a03ec57a40859ad612b45788a5f14ba021407d8aed15ea052c01a808b0dde13cc0468af704fa0ad41d886791611023605c8e2302d1021e14a8bc3013a006c02b83a50262066201bc69d032600da00bcd97002d019e210800280bb108c5b14053810e000a022c3ab0189010669a86a3006f0eac04e402f80b6304c1f5402b89960dc42644009831e036c108853f03cd001e0238009000e024412d826314ca13e2003c00904ae0c8401580b9008203cc05980371baa01bc21c80f700a609a46f28e050a76023415580070322046c0d64009869e00ac05c802f064201040a58e3f0dd601bc21c8701011e1da4117800901421bbc368804480a703dc0738db4808b04ac0ae8091048a3492020c321005602e401b8dd501762adc6f68041084228ec0228e3f084605046f2822f031e0562022cded064200ac2108a3b02ca01bc2278447089600dc6ea80450816121c6cb84f904b625d40638090808b095c07b808301762adc02e40419bda00ac05c80371baa01bc07b8083064202ec55b86eb09020104022825700a637bc5e98447089e017602e81d903b602440f382631bc90176171803d03ea038c0f2856b1869014e6f6832100de00ac05c86eb090200bc14b825308960d3a020c03d005e02ec07b814f028228ec117844b00820802022c0371baa01144b5816517a5011613a8dc48057042401b8dd500de0c840158ded008a0c0c18082f301762adc2108a3b089e108c6f28275031e019a022c0f71b2e13e46ea803b009e093405d81350122096c13e8421147605941008423045e37940a082751c9e0a7450c402b864200dc6ea806f1b8a1624059803b01ee013c21c808301762adc13a80450122076410f802b08620e2470182aa808b365c27c8053006a052c01d825b01161bbc37584f30da21c040568241043200240e980c0808702c451d40379b5a011c6e280a9008a09e427c832104ca031c01b808b0dde13cc02182b4808b02a4022857b1b89011627c832104ca02a4063803701161bac24081e1008a017412882731b89017627c832104ca02a4063803701161b9c69980f706720d2c117812d013d011627c80f70032003400d805b009e093c12a805d008a02e41b080f1019e037a063c141029e052c1178a3b161a37b2054c1e1064202446cb84f9015237b4023814b018d02a60488d9709f207841908047015208bc0a080c7829a043a054c0bb156e108451d8423010a3792037c047000b01bc11780a90642) (q (ReplayFast.packedGroup 6 0x2402d820b043a00d421680cf0c4200440184035800a1a94012836d01be00bc1b780c1065e0cb40148a250012016c105821d007a00c603a8113000a2cec2868b788057026400c8078804b00ac4df8025135e1ac44db4025805626fc01286a501820cbc4dd86ad136d00ae3528029808a021c34c813b0b5e139c04e40278b6e021a012c6a50006009402289be804b001400f8003136e009467c85bf0d1a33f2012c01f0006142427b8e5119e5007e1da8005147500760aa801b01ed005e05581370259001e00380f6801f00140018172800f006c0b44005800a39440464005800a2ddc002802700b6003c003816502ba2c74597803516f6129c15280390062017400781650162009c07c813d0a260ec40368a110e2600ac03484390ed10016002833a801f003c00e803900ba03840748331064e0bcc17a80b1013e004c1bd8385002e01fc58680a502ae362c006809d1c6a092c00f401780b600140a78029135e266c15e82ad135216a4087400f803a00e402e80e101d20c9c17982f9013e02c4002800f0172084401e8025002e216405280d6802f004c227880f018e0af42628016804b00e402e80e101d20cc417982f505f202c400280c501e6013406e809d0096362c15e852302b1003e00e803900ba0384074832705e6027c058801300fe2c340078d8b014a003404e8e350492393400fc4c5018d007600e801f004e0104012801300ba001402984a70272051434f813e80a701cc05282b9017101061d78038804b001c00e8005004a02e4214801300fe010400385d3161a007c01c802701f20074009856d0aca157c410805306ea0d9c16c84d115a2058a029c01d0026017404980d3001e0c2c0b14025803a001c13782e3012636940568111004a053421485650199009e02e8b4100ba001406a401f804e007c00e867f06de256403b895b00a615b44b040778ea2001a029c05d12be1ae462f4027803e007400389631026174c02e8039008a2594029802712b1014e02e86ab18bd007e00f895e804f016c01780c1065e0d9c1b7895112c2255c4b1821d19b5007e02e80a7129a00740d8808b00a60dbc0608813004d0076044808f12d6007401c805d015e01dc05d800501420b8c211801e81430174620407780b6078410e80a101220c9403b401d8072017404480af00b6023c4b589ab019202d40f0821d0142024403b8333137600744db40c9800e26ac4b586a5085226dc2b681c5137502d6044808f12d626ac05a831305aa35fc3d180c9135e0e1434280e70c9203d2073c9af135600e4073899b066603d64dd81e9136d039e10c8061066e15b44d840c980ba030419789bb058e122c4db40bb835e26da044c08912a5023e02e8039011e02be07a8b76811f00140a7803900b6004c02e80c304d2099407c801f011e323a044c00500b6022415782a912b22554064803900b6087402e8b771682029c0bb832f064625844ab823d0a26257a053c5d3000d0226003805b00ba254404482690ba62d0402d802f12b20ec45c0408992a225340028b7d00ba001462e814f00b6004c0a58265028202245ea8c17011f0b8c6d2807f01490226009805d000a12b433c812b06962c343c2802f015e2a2c044400780ba001a046c0051b6901760028001000a36d421185bf16fe000c5bd8b77039a174c0ba8b73008a017201cc08d01ce10a2013cc97011d003e0568157049205b2002c0050b9202ea002c5c9000a004c00784ab035212a4135805b0b6e093411280a6801f001400981a9018d00162e480070b9200142e482530206000c00785c91bde17246e98026801300e400441038b92023207fc32f0181036e4b289610d4e258a039c073037d030609880c0805f04c401740218026100c01084a50c8e036a059c0b301460272075c9c9016a2572033c14d03ed017652d8b80809705b4075804b0b0e19fc02e8067176103d607c8b40813f0cb40744015829a027a007c0030b6e0054007405f80be0482074c05f024502c602f811c80ef017c058400980ee0022073c4070011036608f8008807300e4004403b80760022027c04f0011010e0098042814f04bc04640a18142016a052c0a70149021e043816a80fb131403e409580ae210203bc04f00ed02360748006800b00146f6402f8656030200ac08d0206049c112802e801f16dc0818015001e00bc04a88dc819b00f417181fa808301042c2865d018d029600c80a502ad021e0b8803680df1a94037407b8156054a037c04514b5016e02d85c900f501760b2867f1025016e02e80cc808f031c08d857b009900160028def000e04241a78db502c200140ad804701fe2aac5e2844b0a9634a41658146808f0584001805b000a056c00981bb008e02a423580e7020e03d465780fb10ce113c037404791ba11bc6fc8433018d005e014837e800b001c1a78db91bca000c0138017001216dc2e3824d008e0f8c00280d90896094a029c1a1010e06944ec805312bd021e4c6894f00a704c419680c0808301040294073810e014a017cd97005e014a014c073005100de01b805280bb365c02e404d9b2e013402940438086014a007c00f00a5012e039804a81d701cc075417180e605c20bac38f00a5047e6cb811e82e7060c029405180e60142074cd9701d105b6039819a82d701cc1c1416991ee014a0b1c0730441056e1d380528203) (ReplayFast.packedGroup 5 0x3ec416887907860d941af8359012e035c0358071038d0096002821f016600d434480f10c360b6a010c0050d4a001c10f81250166095c0098021006a1a2417080f08043001404c80a90d4a001c00b821f024a02cc12b80030072004c07d882d09720d941ac85f3086e1edc2ca802d0682084a00bc005003e1a94003801702be009417a8117017a17241e08020804b007c00380270026009407880b30045009e35285c90069009600f8007024a008e2e4814e802f001400b80030072004c098837106d60f1c01281c3001e0c440698093088a008c18485f1006a21bc0234023800a000c0098043029e2474028400f800a004c06c802d004604d4048800e804b00140018119039203c40868635158a00b45094017815600ac02a4007803e3944003400f88060212004c0030c62003a003c02500120db4002802708a600240038031002e03b44bb8005002600b4096808300b20ee200bc005000e000c013803108a60024012842119e233e45fa84fd006605441aa801680670d9c019832d016d00ce002800319f2004c352811502d6363c67e4031800a104a013c005001200941b38007004e16241b7836d06aa0404018862f0c622b0c5378a8f02922892018c005078e04c400980f10122046409281c30172034c07e803d0c4210b2013c36d0d4a04c41b38013004e070c19680e10132046400c830d06de0d540998216804f001400180d300f6356c43780010b26031a007c11502d50026004800700061a940228010801300140128597143d001e004802500b6001c00780270762277400282c4804f0014019400f804a002400386a5004e0042003c005001e1a941bc8375000e03bc1f380d301260bd46ad807d008e0202003c6a5001e00c418f800506ea0d8c1bc810b002618c40138653006e1a2404d8699000e187430d830d0172034c198816e806b00142f385f10d1100c60078031000a1a9418f80110c2603bc4a483e706f20d8c17b80d30126055c6a3845080631a94022400f80621a9401a800f008900d601886a5008a001406f80bf006900e603282a1013900d6002845312e625dc06883b1009100c60088379000a1a9401880d100920ec418f897313b203bc0d789588063001422989f113ae1ac44f440118022277c4ee86a913b100460088a0f0d6e2812008c6ab0d62280a004c0250d4a0db4060802f06ce0dbc197832d0052004401a8031000a002402d820b00ea08744508c40806b00c40528da4806300142298a2500ea263c450804901d62f7a008c0050d4a009401480c1065e0dbc1b680df144a02fc00286a5004a0db4017836f01820cbc1968029144a037c1b3814301a6))) (q (ReplayFast.packedGroup 4 0x1e34191800b01821fdc1b4800301e204140078ac502b62b2c31a806f157d00263528029002a003401d803d03e20024197832d0416159418b806101b5006e0028099002a04b40e0802d144900260028099002a004c35280c1025a0704004802d0ac6289200cc0070a76053a00ac01f000e008c00d80151682004c0038257024a005c0ec80210032016a010c303060a0bcc0724019803200140418125000e095c00b80130d4a381410f80350d120b841864019800a001c12b86a50762005c00a821f0042059c05f8973003200bc1b5882d198a07da010c005002e087c3528285124d006e002800700b6096c00a80c3076209a400b81e1084233ec65180cb105a044c00cc36506b225ca00bc007007e172400f4015800e007c00a85c9007d00560038015025a02ac082801900b202740a783e10b6e031200ac0070042053c2ca8005000e095c35280170042053c00d80ad0222009400180390b6e0d0400a814d007a07dc016836b042500961bb85b70b2a019a00dc6a5000e005c010814f0cee000c01c8257004e006c01283770b2a35a200dc01b0a76038a013c36b0a7635a2012c005005a001c12b86a5004a028c1a8837b1292084a012c04f00ae02740e3812900be0c9c1bd4021800a1a94003801704ae004c09281d90042006400680250d06) (q (ReplayFast.packedGroup 3 0x10840008003003e00142e68cfe800f00145bc4003802e001c00f80230016000c003825700260494059800d0c5e0024078833303ed00363528029002a0b64001800704ae00346b483531be600140038257000600346b486a503b200a40058015012a29bc0718369020a0544512400d8d4a00a40058003124e006a005c003000e095c00a86a5001600a416c80c1005e0cd2005c6a501fe00a40054003802a1a9401480030021002e00a8010801318bc19480f08007001400c8125000e004c35281310012002c017832b000603c402d8a6f0be217cc0828269097203ec564400b803e04c4352800704ae0764092801d0026) (ReplayFast.packedGroup 0 0x420f80010846001a000c00100c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22099 : (runProg 6 (evenMask 217) (s22099,get4 s22099 0) p22099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h94 h98 h103 h112 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22099 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4032 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R (R (R Z4886 u8 8) u72 72) u112 112),Z936,Z936⟩,⟨(R u116 Z1854 116),Z7280,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z193 u72 72),Z4308,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1160,Z6172,Z1160,Z1160⟩,⟨Z2233,Z7506,Z2233,Z2233⟩,Z3201⟩,⟨⟨Z595,Z4552,Z595,Z595⟩,⟨(R u91 Z1387 91),(R (R Z6842 u34 34) u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2443,(R (R Z7760 u34 34) u98 98),Z2443,Z2443⟩,Z3415⟩,⟨⟨Z755,(R (R Z4765 u8 8) u72 72),Z755,Z755⟩,⟨(R u94 Z1550 94),(R (R (R Z7000 u34 34) u70 70) u98 98),(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u101 Z2742 101),Z3775⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4094 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1011 u52 52),Z5101,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u38 (R u37 Z1914 37) 38),(R (R Z7333 u34 34) u98 98),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,(R u121 Z2980 121)⟩,⟨⟨Z406,Z4362,Z406,Z406⟩,⟨Z1198,Z6380,Z1198,Z1198⟩,⟨(R Z2270 u112 112),(R (R Z7589 u34 34) u98 98),(R Z2270 u112 112),(R Z2270 u112 112)⟩,Z3262⟩,⟨⟨Z615,Z4644,Z615,Z615⟩,⟨(R u27 Z1404 27),(R Z6910 u70 70),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2516 121),Z7841,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3517⟩,⟨⟨Z777,(R (R (R Z4792 u8 8) u72 72) u112 112),Z777,Z777⟩,⟨(R u91 Z1586 91),Z7056,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R (R Z2829 u39 39) u53 53) u56 56),Z3858⟩⟩,⟨⟨⟨Z88,(R Z4162 u112 112),Z88,Z88⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z5177 u112 112),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R Z2143 u34 34),(R (R Z7401 u34 34) u98 98),(R Z2143 u34 34),(R Z2143 u34 34)⟩,(R Z3077 u52 52)⟩,⟨⟨Z484,Z4426,Z484,Z484⟩,⟨(R u120 Z1236 120),(R (R Z6546 u34 34) u98 98),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2345,(R (R Z7651 u34 34) u98 98),Z2345,Z2345⟩,Z3297⟩,⟨⟨Z673,Z4708,Z673,Z673⟩,⟨(R Z1472 u30 30),(R (R (R Z6936 u34 34) u70 70) u98 98),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R Z2592 u98 98),Z3589⟩,⟨⟨Z806,(R (R Z4817 u8 8) u72 72),Z806,Z806⟩,⟨(R u94 Z1635 94),Z7152,(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R u120 (R u116 Z2892 116) 120),Z3882⟩⟩,⟨⟨⟨Z161,(R Z4226 u112 112),Z161,Z161⟩,⟨Z1102,(R Z6036 u70 70),Z1102,Z1102⟩,⟨Z2193,Z7461,Z2193,Z2193⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z544 91),Z4508,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1348,(R Z6719 u70 70),Z1348,Z1348⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z7738 u34 34) u98 98),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3353⟩,⟨⟨Z710,(R (R Z4748 u8 8) u72 72),Z710,Z710⟩,⟨(R u94 Z1534 94),(R Z6968 u70 70),(R u94 Z1534 94),(R u94 Z1534 94)⟩,(R u120 (R u116 Z2680 116) 120),Z3696⟩,⟨⟨Z883,(R (R (R Z4861 u8 8) u72 72) u112 112),Z883,Z883⟩,⟨(R (R Z1787 u33 33) u39 39),Z7199,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u57 Z2924 57),(R (R Z4000 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4044 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z967 91),(R (R Z4892 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u116 Z1864 116),Z7295,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u38 Z267 38),Z4316,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1180,(R (R Z6196 u34 34) u98 98),Z1180,Z1180⟩,⟨Z2240,(R (R Z7525 u34 34) u98 98),Z2240,Z2240⟩,Z3205⟩,⟨⟨Z602,Z4588,Z602,Z602⟩,⟨(R u91 Z1391 91),(R (R Z6847 u34 34) u98 98),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2447,Z7798,Z2447,Z2447⟩,Z3443⟩,⟨⟨Z760,(R (R Z4769 u8 8) u72 72),Z760,Z760⟩,⟨(R u27 Z1554 27),(R Z7016 u70 70),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2753,Z3783⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4118,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z1022 116),(R Z5131 u112 112),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R (R Z2059 u72 72) u102 102) u103 103) u112 112),(R (R Z7354 u34 34) u98 98),(R (R (R (R Z2059 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2059 u72 72) u102 102) u103 103) u112 112)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u65 Z441 65),Z4376,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1202,(R (R Z6456 u34 34) u98 98),Z1202,Z1202⟩,⟨(R u101 Z2307 101),Z7605,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3267⟩,⟨⟨Z624,(R Z4656 u112 112),Z624,Z624⟩,⟨(R u91 Z1424 91),(R Z6917 u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R Z2562 u34 34) u52 52),Z3536⟩,⟨⟨Z784,(R (R Z4799 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1596 91),Z7100,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u120 Z2836 120),Z3862⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4180,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1072,Z5479,Z1072,Z1072⟩,⟨Z2155,Z7416,Z2155,Z2155⟩,Z3101⟩,⟨⟨Z499,Z4450,Z499,Z499⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6560 u34 34) u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2376 u102 102) u112 112),Z7667,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,(R u120 Z3308 120)⟩,⟨⟨Z680,Z4730,Z680,Z680⟩,⟨(R u94 Z1477 94),(R Z6945 u70 70),(R u94 Z1477 94),(R u94 Z1477 94)⟩,(R Z2618 u52 52),Z3614⟩,⟨⟨(R (R Z825 u72 72) u112 112),(R (R Z4829 u8 8) u72 72),(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨(R u94 Z1646 94),Z7173,(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R u120 (R u116 Z2897 116) 120),(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4254,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1111,(R Z6053 u70 70),Z1111,Z1111⟩,⟨Z2207,Z7473,Z2207,Z2207⟩,Z3172⟩,⟨⟨(R u91 Z554 91),Z4522,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1353,(R Z6728 u70 70),Z1353,Z1353⟩,⟨Z2427,(R (R Z7743 u34 34) u98 98),Z2427,Z2427⟩,Z3373⟩,⟨⟨Z724,(R (R Z4752 u8 8) u72 72),Z724,Z724⟩,⟨(R u94 Z1538 94),(R Z6975 u70 70),(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u116 Z2688 116),Z3716⟩,⟨⟨Z901,(R (R (R Z4869 u8 8) u72 72) u112 112),Z901,Z901⟩,⟨Z1815,(R (R Z7228 u34 34) u98 98),Z1815,Z1815⟩,(R u121 Z2931 121),(R (R Z4008 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4058,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z979 91),(R Z5005 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1901 101),Z7304,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4328,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1188,Z6276,Z1188,Z1188⟩,⟨Z2248,Z7554,Z2248,Z2248⟩,Z3234⟩,⟨⟨Z606,Z4612,Z606,Z606⟩,⟨(R u27 Z1396 27),(R Z6894 u70 70),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2453,Z7805,Z2453,Z2453⟩,Z3469⟩,⟨⟨Z768,(R (R (R Z4777 u8 8) u72 72) u112 112),Z768,Z768⟩,⟨(R u27 Z1564 27),(R Z7021 u70 70),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u120 Z2781 120),Z3820⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4126,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 Z1030 116),Z5145,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u121 Z2100 121),Z7377,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z455,Z4388,Z455,Z455⟩,⟨(R Z1223 u56 56),Z6476,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z2316 101),Z7620,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3274⟩,⟨⟨Z660,(R Z4668 u112 112),Z660,Z660⟩,⟨(R u91 Z1428 91),(R Z6925 u70 70),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R Z2567 u34 34) u52 52),Z3547⟩,⟨⟨Z793,(R (R Z4803 u8 8) u72 72),Z793,Z793⟩,⟨Z1626,Z7112,Z1626,Z1626⟩,Z2847,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4188,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1092,(R Z5569 u112 112),Z1092,Z1092⟩,⟨(R Z2164 u98 98),Z7427,(R Z2164 u98 98),(R Z2164 u98 98)⟩,(R u57 Z3118 57)⟩,⟨⟨Z507,Z4464,Z507,Z507⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6652,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2381 u102 102) u112 112),Z7675,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,Z3326⟩,⟨⟨Z689,(R (R Z4735 u8 8) u72 72),Z689,Z689⟩,⟨Z1499,(R Z6953 u70 70),Z1499,Z1499⟩,(R u116 Z2627 116),Z3620⟩,⟨⟨(R (R Z829 u72 72) u112 112),(R (R Z4843 u8 8) u72 72),(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨Z1651,Z7181,Z1651,Z1651⟩,(R u120 Z2901 120),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,Z4266,Z181,Z181⟩,⟨Z1128,(R Z6068 u70 70),Z1128,Z1128⟩,⟨Z2220,Z7489,Z2220,Z2220⟩,(R Z3183 u30 30)⟩,⟨⟨Z565,Z4530,Z565,Z565⟩,⟨(R u27 Z1377 27),(R (R Z6783 u34 34) u98 98),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R Z7748 u34 34) u98 98),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,Z3382⟩,⟨⟨Z733,(R (R Z4756 u8 8) u72 72),Z733,Z733⟩,⟨(R u94 Z1542 94),(R Z6980 u70 70),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u120 (R u116 Z2692 116) 120),Z3752⟩,⟨⟨Z925,(R (R Z4875 u8 8) u72 72),Z925,Z925⟩,⟨Z1825,(R (R Z7249 u34 34) u98 98),Z1825,Z1825⟩,(R u121 Z2935 121),(R (R Z4016 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4078,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z5088,Z989,Z989⟩,⟨(R u38 (R u37 Z1907 37) 38),Z7320,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4344 u112 112),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1194,Z6332,Z1194,Z1194⟩,⟨Z2258,Z7572,Z2258,Z2258⟩,Z3257⟩,⟨⟨Z611,(R Z4622 u112 112),Z611,Z611⟩,⟨(R u27 Z1400 27),(R Z6903 u70 70),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2460,Z7822,Z2460,Z2460⟩,Z3508⟩,⟨⟨Z773,(R (R Z4783 u8 8) u72 72),Z773,Z773⟩,⟨(R u27 Z1572 27),(R Z7026 u70 70),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2804 u102 102),Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4136,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1036,Z5155,Z1036,Z1036⟩,⟨Z2117,Z7383,Z2117,Z2117⟩,(R Z3073 u52 52)⟩,⟨⟨Z478,Z4414,Z478,Z478⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z6539 u34 34) u98 98),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2325,(R (R Z7645 u34 34) u98 98),Z2325,Z2325⟩,Z3283⟩,⟨⟨Z669,Z4688,Z669,Z669⟩,⟨Z1447,(R Z6931 u70 70),Z1447,Z1447⟩,(R u116 Z2578 116),Z3568⟩,⟨⟨(R Z801 u8 8),(R (R Z4807 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1630 u30 30),(R (R Z7131 u34 34) u98 98),(R Z1630 u30 30),(R Z1630 u30 30)⟩,(R u120 Z2887 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4206,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,(R Z5772 u112 112),Z1096,Z1096⟩,⟨(R Z2168 u98 98),(R (R Z7446 u34 34) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z3138 121)⟩,⟨⟨Z511,Z4472,Z511,Z511⟩,⟨(R Z1330 u30 30),Z6680,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2392,(R (R Z7733 u34 34) u98 98),Z2392,Z2392⟩,Z3339⟩,⟨⟨(R u94 Z703 94),(R (R Z4740 u8 8) u72 72),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1530 94),(R Z6962 u70 70),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u116 Z2676 116),Z3651⟩,⟨⟨(R u65 Z862 65),(R (R (R Z4852 u8 8) u72 72) u112 112),(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7189,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u120 Z2905 120),(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4286 u112 112),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1148,(R Z6090 u70 70),Z1148,Z1148⟩,⟨Z2224,Z7495,Z2224,Z2224⟩,(R u94 Z3194 94)⟩,⟨⟨Z583,Z4544,Z583,Z583⟩,⟨(R u91 Z1382 91),Z6823,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2439,(R (R Z7754 u34 34) u98 98),Z2439,Z2439⟩,Z3388⟩,⟨⟨Z751,(R (R Z4760 u8 8) u72 72),Z751,Z751⟩,⟨(R u94 Z1546 94),(R (R (R Z6995 u34 34) u70 70) u98 98),(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R u101 Z2734 101),Z3758⟩,⟨⟨Z932,(R (R Z4881 u8 8) u72 72),Z932,Z932⟩,⟨(R u116 Z1850 116),Z7265,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u121 Z2942 121),(R (R (R Z4024 u8 8) u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4038 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z941 27),(R (R (R Z4887 u8 8) u72 72) u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u116 Z1861 116),Z7282,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4310,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1164,Z6176,Z1164,Z1164⟩,⟨Z2235,Z7509,Z2235,Z2235⟩,(R u94 Z3202 94)⟩,⟨⟨Z596,(R Z4564 u112 112),Z596,Z596⟩,⟨(R u91 Z1388 91),(R (R Z6843 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2444,(R (R Z7766 u34 34) u98 98),Z2444,Z2444⟩,Z3417⟩,⟨⟨Z757,(R (R Z4766 u8 8) u72 72),Z757,Z757⟩,⟨(R u94 Z1551 94),(R Z7003 u70 70),(R u94 Z1551 94),(R u94 Z1551 94)⟩,(R u101 Z2745 101),Z3776⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4110,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1013 u52 52),(R Z5108 u112 112),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u38 (R u37 Z1915 37) 38),Z7336,(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u1 Z411 1),Z4366,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1199,(R (R Z6410 u34 34) u98 98),Z1199,Z1199⟩,⟨(R Z2272 u112 112),(R (R Z7591 u34 34) u98 98),(R Z2272 u112 112),(R Z2272 u112 112)⟩,Z3263⟩,⟨⟨Z616,(R Z4650 u112 112),Z616,Z616⟩,⟨(R u91 Z1421 91),(R Z6911 u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2519 121),Z3519⟩,⟨⟨Z780,(R (R Z4796 u8 8) u72 72),Z780,Z780⟩,⟨(R u91 Z1590 91),Z7075,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R (R Z2830 u39 39) u53 53) u56 56),Z3859⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4164 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5191,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z2144,Z7404,Z2144,Z2144⟩,(R u116 Z3092 116)⟩,⟨⟨Z488,Z4428,Z488,Z488⟩,⟨(R u120 Z1242 120),(R (R Z6548 u34 34) u98 98),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2348,Z7655,Z2348,Z2348⟩,(R u120 Z3299 120)⟩,⟨⟨Z675,Z4724,Z675,Z675⟩,⟨Z1473,(R Z6937 u70 70),Z1473,Z1473⟩,Z2594,Z3591⟩,⟨⟨Z809,(R (R (R Z4819 u8 8) u72 72) u112 112),Z809,Z809⟩,⟨(R u94 Z1636 94),Z7153,(R u94 Z1636 94),(R u94 Z1636 94)⟩,(R u120 Z2893 120),Z3883⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4242,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1105,(R Z6038 u70 70),Z1105,Z1105⟩,⟨Z2197,Z7468,Z2197,Z2197⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z546 91),Z4516,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1350 94),(R (R (R Z6721 u34 34) u70 70) u98 98),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R Z2407 u39 39),(R (R Z7739 u34 34) u98 98),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3357⟩,⟨⟨(R u94 Z713 94),(R (R Z4749 u8 8) u72 72),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1535 94),(R (R (R Z6972 u34 34) u70 70) u98 98),(R u94 Z1535 94),(R u94 Z1535 94)⟩,(R u120 (R u116 Z2684 116) 120),Z3707⟩,⟨⟨Z894,(R (R Z4865 u8 8) u72 72),Z894,Z894⟩,⟨(R Z1812 u103 103),Z7209,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u57 Z2926 57),(R (R Z4002 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z4046 u8 8) u72 72),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u91 Z971 91),(R (R Z4901 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1866 u98 98),(R (R Z7297 u34 34) u98 98),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z4318,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1182,Z6224,Z1182,Z1182⟩,⟨Z2242,(R (R Z7528 u34 34) u98 98),Z2242,Z2242⟩,Z3211⟩,⟨⟨Z603,(R Z4594 u112 112),Z603,Z603⟩,⟨(R u91 Z1392 91),Z6863,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2449,Z7800,Z2449,Z2449⟩,Z3446⟩,⟨⟨Z761,(R (R Z4772 u8 8) u72 72),Z761,Z761⟩,⟨(R u27 Z1558 27),(R Z7017 u70 70),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u38 Z2770 38),Z3784⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4120,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 Z1025 116),Z5135,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u57 Z2067 57),(R (R Z7356 u34 34) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z443 65),Z4378,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1203,Z6469,Z1203,Z1203⟩,⟨(R u101 Z2310 101),Z7612,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3268⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z4662 u112 112),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1425 91),(R Z6918 u70 70),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2563 u52 52),Z3539⟩,⟨⟨Z787,(R (R Z4800 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1597 91),(R (R Z7108 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u120 Z2837 120),Z3863⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4182,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1083,Z5487,Z1083,Z1083⟩,⟨Z2156,Z7417,Z2156,Z2156⟩,Z3105⟩,⟨⟨Z501,Z4458,Z501,Z501⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6564 u34 34) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2377 u102 102) u112 112),Z7668,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,(R Z3313 u112 112)⟩,⟨⟨Z682,Z4732,Z682,Z682⟩,⟨(R u94 Z1481 94),(R Z6947 u70 70),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u116 Z2623 116),Z3615⟩,⟨⟨(R Z826 u112 112),(R (R Z4840 u8 8) u72 72),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u94 Z1647 94),Z7174,(R u94 Z1647 94),(R u94 Z1647 94)⟩,(R u120 (R u116 Z2898 116) 120),(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4256,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1114,(R Z6055 u70 70),Z1114,Z1114⟩,⟨Z2211,Z7474,Z2211,Z2211⟩,(R Z3180 u30 30)⟩,⟨⟨(R u91 Z557 91),Z4524,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1357,(R (R Z6738 u34 34) u98 98),Z1357,Z1357⟩,⟨(R (R Z2429 u103 103) u112 112),(R (R Z7745 u34 34) u98 98),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,Z3375⟩,⟨⟨Z726,(R (R Z4753 u8 8) u72 72),Z726,Z726⟩,⟨(R u94 Z1539 94),(R Z6976 u70 70),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u116 Z2689 116),Z3719⟩,⟨⟨Z911,(R (R Z4870 u8 8) u72 72),Z911,Z911⟩,⟨(R Z1817 u103 103),Z7231,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z2932 121),(R (R Z4010 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4062,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z980 91),Z5065,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1902 101),Z7313,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4334,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1189,(R (R Z6310 u34 34) u98 98),Z1189,Z1189⟩,⟨Z2252,(R (R Z7568 u34 34) u98 98),Z2252,Z2252⟩,Z3240⟩,⟨⟨Z608,Z4614,Z608,Z608⟩,⟨(R u27 Z1397 27),(R Z6895 u70 70),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2454,Z7807,Z2454,Z2454⟩,Z3470⟩,⟨⟨Z770,(R (R Z4778 u8 8) u72 72),Z770,Z770⟩,⟨(R u27 Z1565 27),(R Z7022 u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u120 Z2783 120),Z3822⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4130,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1031 116),Z5147,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u121 Z2102 121),Z7378,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z459,(R Z4394 u112 112),Z459,Z459⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z6536 u34 34) u98 98),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2317 101),Z7622,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3276⟩,⟨⟨Z665,(R Z4670 u112 112),Z665,Z665⟩,⟨(R u91 Z1429 91),(R Z6926 u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u116 Z2568 116),Z3550⟩,⟨⟨Z796,(R (R Z4804 u8 8) u72 72),Z796,Z796⟩,⟨(R Z1627 u30 30),Z7113,(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z2850,Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4190,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1093,(R Z5570 u112 112),Z1093,Z1093⟩,⟨(R Z2165 u98 98),Z7428,(R Z2165 u98 98),(R Z2165 u98 98)⟩,(R u121 Z3132 121)⟩,⟨⟨Z508,Z4466,Z508,Z508⟩,⟨Z1307,Z6656,Z1307,Z1307⟩,⟨Z2382,Z7676,Z2382,Z2382⟩,Z3331⟩,⟨⟨Z698,(R (R Z4736 u8 8) u72 72),Z698,Z698⟩,⟨(R u94 Z1527 94),(R Z6958 u70 70),(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R u116 Z2630 116),Z3642⟩,⟨⟨Z830,(R (R Z4846 u8 8) u72 72),Z830,Z830⟩,⟨Z1657,Z7182,Z1657,Z1657⟩,(R u120 (R u116 Z2902 116) 120),(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,Z4270,Z182,Z182⟩,⟨(R u94 Z1130 94),(R Z6072 u70 70),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2221,(R (R Z7491 u34 34) u98 98),Z2221,Z2221⟩,(R u94 Z3188 94)⟩,⟨⟨Z576,Z4534,Z576,Z576⟩,⟨(R u91 Z1379 91),(R (R Z6796 u34 34) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2436,(R (R Z7749 u34 34) u98 98),Z2436,Z2436⟩,Z3384⟩,⟨⟨Z737,(R (R Z4757 u8 8) u72 72),Z737,Z737⟩,⟨(R u94 Z1543 94),(R (R (R Z6992 u34 34) u70 70) u98 98),(R u94 Z1543 94),(R u94 Z1543 94)⟩,(R u116 Z2697 116),Z3754⟩,⟨⟨Z929,(R (R (R Z4876 u8 8) u72 72) u112 112),Z929,Z929⟩,⟨Z1827,(R (R Z7250 u34 34) u98 98),Z1827,Z1827⟩,(R u121 Z2937 121),(R (R Z4018 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4080,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1000,Z5093,Z1000,Z1000⟩,⟨(R u38 (R u37 Z1908 37) 38),(R (R Z7322 u34 34) u98 98),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4348,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1195,Z6356,Z1195,Z1195⟩,⟨Z2259,Z7573,Z2259,Z2259⟩,Z3258⟩,⟨⟨Z612,(R Z4624 u112 112),Z612,Z612⟩,⟨(R u27 Z1401 27),(R Z6905 u70 70),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2461,Z7826,Z2461,Z2461⟩,Z3509⟩,⟨⟨Z774,(R (R Z4784 u8 8) u72 72),Z774,Z774⟩,⟨(R u91 Z1580 91),(R Z7028 u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2806,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4138,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,(R Z5165 u112 112),Z1042,Z1042⟩,⟨Z2130,Z7385,Z2130,Z2130⟩,(R Z3074 u52 52)⟩,⟨⟨Z480,Z4416,Z480,Z480⟩,⟨(R u120 Z1231 120),(R (R Z6540 u34 34) u98 98),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2329,(R (R Z7646 u34 34) u98 98),Z2329,Z2329⟩,(R u120 Z3292 120)⟩,⟨⟨Z670,Z4692,Z670,Z670⟩,⟨(R Z1468 u30 30),(R Z6932 u70 70),(R Z1468 u30 30),(R Z1468 u30 30)⟩,(R u116 Z2580 116),Z3570⟩,⟨⟨(R Z802 u8 8),(R (R Z4810 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1631,(R (R Z7134 u34 34) u98 98),Z1631,Z1631⟩,(R u120 Z2889 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4210,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1098,(R Z5822 u112 112),Z1098,Z1098⟩,⟨(R Z2169 u98 98),(R (R Z7447 u34 34) u98 98),(R Z2169 u98 98),(R Z2169 u98 98)⟩,(R u121 Z3142 121)⟩,⟨⟨Z512,(R Z4486 u112 112),Z512,Z512⟩,⟨(R u94 Z1344 94),Z6688,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2401,(R (R Z7734 u34 34) u98 98),Z2401,Z2401⟩,Z3341⟩,⟨⟨Z704,(R (R Z4741 u8 8) u72 72),Z704,Z704⟩,⟨(R u94 Z1531 94),(R Z6964 u70 70),(R u94 Z1531 94),(R u94 Z1531 94)⟩,(R u116 Z2677 116),Z3689⟩,⟨⟨(R u65 Z866 65),(R (R Z4856 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1765,(R (R Z7192 u34 34) u98 98),Z1765,Z1765⟩,(R u120 Z2909 120),(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4288 u112 112),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1151,(R Z6100 u70 70),Z1151,Z1151⟩,⟨Z2226,Z7498,Z2226,Z2226⟩,(R u94 Z3197 94)⟩,⟨⟨Z588,Z4546,Z588,Z588⟩,⟨(R u91 Z1383 91),(R (R Z6839 u34 34) u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2440,(R (R Z7756 u34 34) u98 98),Z2440,Z2440⟩,Z3390⟩,⟨⟨Z752,(R (R (R Z4761 u8 8) u72 72) u112 112),Z752,Z752⟩,⟨(R u94 Z1547 94),(R (R (R Z6996 u34 34) u70 70) u98 98),(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u101 Z2736 101),Z3762⟩,⟨⟨Z933,(R (R Z4882 u8 8) u72 72),Z933,Z933⟩,⟨Z1851,Z7272,Z1851,Z1851⟩,(R u121 Z2944 121),(R (R Z4026 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4040 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z945 27),(R (R (R Z4888 u8 8) u72 72) u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1862,Z7293,Z1862,Z1862⟩,(R u57 Z2949 57)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4312,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1170,Z6182,Z1170,Z1170⟩,⟨Z2237,(R (R Z7522 u34 34) u98 98),Z2237,Z2237⟩,(R u94 Z3203 94)⟩,⟨⟨Z598,Z4580,Z598,Z598⟩,⟨(R u91 Z1389 91),(R (R Z6845 u34 34) u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2445,(R (R Z7767 u34 34) u98 98),Z2445,Z2445⟩,Z3433⟩,⟨⟨Z758,(R (R Z4767 u8 8) u72 72),Z758,Z758⟩,⟨(R u94 Z1552 94),(R Z7008 u70 70),(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u101 Z2746 101),Z3778⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4114,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,Z5112,Z1018,Z1018⟩,⟨Z2011,Z7337,Z2011,Z2011⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z434 65),Z4368,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1200,(R (R Z6412 u34 34) u98 98),Z1200,Z1200⟩,⟨(R Z2275 u112 112),(R (R Z7594 u34 34) u98 98),(R Z2275 u112 112),(R Z2275 u112 112)⟩,Z3264⟩,⟨⟨Z617,(R Z4652 u112 112),Z617,Z617⟩,⟨(R u91 Z1422 91),(R Z6912 u70 70),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2537,Z3524⟩,⟨⟨Z781,(R (R Z4797 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1591 91),(R (R Z7097 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2831 u39 39) u56 56),Z3860⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4168,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1067 u5 5) u53 53),Z5430,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z2147,Z7405,Z2147,Z2147⟩,(R u116 Z3095 116)⟩,⟨⟨Z497,(R Z4442 u112 112),Z497,Z497⟩,⟨(R u120 Z1245 120),(R (R Z6552 u34 34) u98 98),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2361,Z7660,Z2361,Z2361⟩,(R u120 Z3301 120)⟩,⟨⟨Z676,Z4726,Z676,Z676⟩,⟨(R u94 Z1475 94),(R Z6939 u70 70),(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2606,Z3593⟩,⟨⟨Z815,(R (R Z4820 u8 8) u72 72),Z815,Z815⟩,⟨Z1642,Z7155,Z1642,Z1642⟩,(R u120 Z2895 120),Z3886⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4248,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1107,(R Z6040 u70 70),Z1107,Z1107⟩,⟨Z2201,Z7469,Z2201,Z2201⟩,Z3155⟩,⟨⟨(R u91 Z548 91),Z4518,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1351 94),(R Z6722 u70 70),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2421,(R (R Z7741 u34 34) u98 98),Z2421,Z2421⟩,Z3359⟩,⟨⟨(R u94 Z716 94),(R (R Z4750 u8 8) u72 72),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1536 94),(R Z6973 u70 70),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u120 (R u116 Z2685 116) 120),Z3708⟩,⟨⟨Z896,(R (R Z4866 u8 8) u72 72),Z896,Z896⟩,⟨(R Z1813 u103 103),(R (R Z7217 u34 34) u98 98),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u57 Z2929 57),(R (R Z4004 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4048 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z973 91),(R (R Z4902 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1898 101),Z7300,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z300,Z4320,Z300,Z300⟩,⟨Z1186,Z6236,Z1186,Z1186⟩,⟨Z2243,Z7546,Z2243,Z2243⟩,Z3219⟩,⟨⟨Z604,Z4600,Z604,Z604⟩,⟨(R u91 Z1393 91),(R Z6889 u70 70),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2451,Z7802,Z2451,Z2451⟩,Z3462⟩,⟨⟨Z764,(R (R Z4773 u8 8) u72 72),Z764,Z764⟩,⟨(R u27 Z1559 27),(R Z7019 u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2771,Z3787⟩⟩,⟨⟨⟨Z35,Z4122,Z35,Z35⟩,⟨Z1027,Z5137,Z1027,Z1027⟩,⟨(R u121 Z2093 121),(R (R Z7359 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u65 Z447 65),Z4380,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1206,Z6471,Z1206,Z1206⟩,⟨(R u101 Z2311 101),Z7615,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3270⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R Z4664 u112 112),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u91 Z1426 91),(R Z6920 u70 70),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R Z2564 u34 34) u52 52),Z3545⟩,⟨⟨Z789,(R (R Z4801 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1598 91),Z7110,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u120 Z2839 120),Z3864⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4184,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1089,(R Z5492 u112 112),Z1089,Z1089⟩,⟨Z2159,Z7420,Z2159,Z2159⟩,(R u57 Z3106 57)⟩,⟨⟨Z504,Z4460,Z504,Z504⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6608,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2379 u102 102) u112 112),Z7671,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,Z3319⟩,⟨⟨Z684,(R (R Z4733 u8 8) u72 72),Z684,Z684⟩,⟨(R u94 Z1482 94),(R (R (R Z6949 u34 34) u70 70) u98 98),(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u116 Z2624 116),Z3616⟩,⟨⟨(R (R Z827 u72 72) u112 112),(R (R Z4841 u8 8) u72 72),(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨(R u94 Z1648 94),Z7175,(R u94 Z1648 94),(R u94 Z1648 94)⟩,(R u120 Z2899 120),(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z4258,Z175,Z175⟩,⟨Z1122,(R (R (R Z6062 u34 34) u70 70) u98 98),Z1122,Z1122⟩,⟨Z2217,Z7476,Z2217,Z2217⟩,(R Z3181 u30 30)⟩,⟨⟨(R u91 Z558 91),(R Z4526 u112 112),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1363 27),(R (R Z6754 u34 34) u98 98),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2430 u103 103) u112 112),(R (R Z7746 u34 34) u98 98),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,Z3376⟩,⟨⟨Z728,(R (R Z4754 u8 8) u72 72),Z728,Z728⟩,⟨(R u94 Z1540 94),(R Z6977 u70 70),(R u94 Z1540 94),(R u94 Z1540 94)⟩,(R u120 (R u116 Z2690 116) 120),Z3727⟩,⟨⟨Z920,(R (R Z4873 u8 8) u72 72),Z920,Z920⟩,⟨Z1818,Z7232,Z1818,Z1818⟩,(R u121 Z2933 121),(R (R Z4012 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4066,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z982 91),(R Z5066 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1903 101),Z7314,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z4340,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1190,(R (R Z6312 u34 34) u98 98),Z1190,Z1190⟩,⟨Z2253,Z7570,Z2253,Z2253⟩,Z3245⟩,⟨⟨Z609,Z4616,Z609,Z609⟩,⟨(R u27 Z1398 27),(R Z6901 u70 70),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2455,Z7811,Z2455,Z2455⟩,Z3472⟩,⟨⟨Z771,(R (R Z4781 u8 8) u72 72),Z771,Z771⟩,⟨(R u27 Z1566 27),(R Z7024 u70 70),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u120 Z2790 120),Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4132,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 Z1033 116),Z5148,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u121 Z2106 121),Z7380,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z471,Z4410,Z471,Z471⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6537 u34 34) u98 98),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2320 101),(R (R Z7643 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3277⟩,⟨⟨Z666,(R Z4672 u112 112),Z666,Z666⟩,⟨(R u91 Z1430 91),(R Z6927 u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u116 Z2571 116),Z3551⟩,⟨⟨(R Z798 u8 8),(R (R Z4805 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1628 u30 30),(R (R Z7128 u34 34) u98 98),(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R Z2858 u103 103),Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4194,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1094,(R Z5754 u112 112),Z1094,Z1094⟩,⟨Z2166,Z7429,Z2166,Z2166⟩,(R u121 Z3136 121)⟩,⟨⟨Z509,Z4468,Z509,Z509⟩,⟨(R Z1328 u30 30),Z6664,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2388,Z7677,Z2388,Z2388⟩,Z3333⟩,⟨⟨(R u94 Z700 94),(R (R Z4737 u8 8) u72 72),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1528 94),(R Z6959 u70 70),(R u94 Z1528 94),(R u94 Z1528 94)⟩,Z2646,Z3645⟩,⟨⟨(R u1 Z836 1),(R (R Z4847 u8 8) u72 72),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7185,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u120 (R u116 Z2903 116) 120),(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z4272,Z187,Z187⟩,⟨(R u94 Z1139 94),(R Z6076 u70 70),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2222,Z7493,Z2222,Z2222⟩,Z3192⟩,⟨⟨Z578,Z4536,Z578,Z578⟩,⟨(R u91 Z1380 91),(R (R Z6808 u34 34) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2437,(R (R Z7751 u34 34) u98 98),Z2437,Z2437⟩,Z3385⟩,⟨⟨Z739,(R (R Z4758 u8 8) u72 72),Z739,Z739⟩,⟨(R u94 Z1544 94),(R (R (R Z6993 u34 34) u70 70) u98 98),(R u94 Z1544 94),(R u94 Z1544 94)⟩,(R u101 Z2729 101),Z3756⟩,⟨⟨Z930,(R (R Z4877 u8 8) u72 72),Z930,Z930⟩,⟨Z1836,(R (R Z7251 u34 34) u98 98),Z1836,Z1836⟩,(R u121 Z2939 121),(R (R Z4020 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4082,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1001,(R Z5095 u112 112),Z1001,Z1001⟩,⟨(R u38 (R u37 Z1909 37) 38),Z7325,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4358,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1196,(R (R Z6362 u34 34) u98 98),Z1196,Z1196⟩,⟨Z2264,Z7575,Z2264,Z2264⟩,Z3259⟩,⟨⟨Z613,Z4638,Z613,Z613⟩,⟨(R u27 Z1402 27),(R (R (R Z6907 u34 34) u70 70) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2488,Z7834,Z2488,Z2488⟩,Z3510⟩,⟨⟨Z775,(R (R Z4787 u8 8) u72 72),Z775,Z775⟩,⟨(R u91 Z1584 91),(R Z7035 u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2824,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4146,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,Z5171,Z1044,Z1044⟩,⟨(R Z2138 u34 34),Z7387,(R Z2138 u34 34),(R Z2138 u34 34)⟩,Z3075⟩,⟨⟨Z481,Z4420,Z481,Z481⟩,⟨Z1232,(R (R Z6542 u34 34) u98 98),Z1232,Z1232⟩,⟨Z2341,(R (R Z7649 u34 34) u98 98),Z2341,Z2341⟩,Z3294⟩,⟨⟨Z671,Z4700,Z671,Z671⟩,⟨(R Z1469 u30 30),(R Z6933 u70 70),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u116 Z2582 116),Z3572⟩,⟨⟨(R Z803 u8 8),(R (R Z4811 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1632 u30 30),(R (R Z7135 u34 34) u98 98),(R Z1632 u30 30),(R Z1632 u30 30)⟩,(R u120 (R u116 Z2890 116) 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4212,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1099,(R (R Z5990 u34 34) u98 98),Z1099,Z1099⟩,⟨Z2170,(R (R Z7450 u34 34) u98 98),Z2170,Z2170⟩,(R u121 Z3143 121)⟩,⟨⟨(R u27 Z531 27),Z4502,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1345 94),(R Z6714 u70 70),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R (R Z2403 u39 39) u45 45),(R (R Z7735 u34 34) u98 98),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,Z3351⟩,⟨⟨(R u94 Z707 94),(R (R Z4742 u8 8) u72 72),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1532 94),(R Z6965 u70 70),(R u94 Z1532 94),(R u94 Z1532 94)⟩,(R u120 (R u116 Z2678 116) 120),Z3691⟩,⟨⟨(R u65 Z868 65),(R (R Z4857 u8 8) u72 72),(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1773,Z7195,Z1773,Z1773⟩,(R u57 Z2916 57),(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z4304,Z191,Z191⟩,⟨Z1152,(R (R Z6130 u34 34) u98 98),Z1152,Z1152⟩,⟨Z2229,(R (R Z7502 u34 34) u98 98),Z2229,Z2229⟩,Z3198⟩,⟨⟨Z592,Z4548,Z592,Z592⟩,⟨(R u91 Z1384 91),(R (R Z6840 u34 34) u98 98),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2441,(R (R Z7757 u34 34) u98 98),Z2441,Z2441⟩,Z3412⟩,⟨⟨Z753,(R (R Z4762 u8 8) u72 72),Z753,Z753⟩,⟨(R u94 Z1548 94),(R (R (R Z6998 u34 34) u70 70) u98 98),(R u94 Z1548 94),(R u94 Z1548 94)⟩,(R u101 Z2738 101),Z3763⟩,⟨⟨Z934,(R (R (R Z4883 u8 8) u72 72) u112 112),Z934,Z934⟩,⟨(R u116 Z1852 116),Z7273,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u121 Z2945 121),(R (R Z4028 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4042 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z954 27),(R (R Z4891 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u116 Z1863 116),Z7294,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z4314,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1177,(R (R Z6194 u34 34) u98 98),Z1177,Z1177⟩,⟨Z2239,(R (R Z7523 u34 34) u98 98),Z2239,Z2239⟩,(R u94 Z3204 94)⟩,⟨⟨Z600,Z4584,Z600,Z600⟩,⟨(R u91 Z1390 91),(R (R Z6846 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2446,Z7797,Z2446,Z2446⟩,Z3441⟩,⟨⟨Z759,(R (R Z4768 u8 8) u72 72),Z759,Z759⟩,⟨Z1553,(R Z7009 u70 70),Z1553,Z1553⟩,Z2748,Z3780⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4116,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1019 116),Z5114,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z2036 u8 8) u39 39) u56 56),Z7338,(R (R (R Z2036 u8 8) u39 39) u56 56),(R (R (R Z2036 u8 8) u39 39) u56 56)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z437 65),Z4370,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1201,(R (R Z6454 u34 34) u98 98),Z1201,Z1201⟩,⟨(R u101 Z2304 101),(R (R Z7595 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3265⟩,⟨⟨Z621,(R Z4654 u112 112),Z621,Z621⟩,⟨(R u91 Z1423 91),(R Z6916 u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2548,Z3525⟩,⟨⟨Z783,(R (R Z4798 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1592 91),Z7099,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u120 Z2834 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4178,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1070,(R Z5474 u112 112),Z1070,Z1070⟩,⟨Z2150,(R (R Z7413 u34 34) u98 98),Z2150,Z2150⟩,(R u116 Z3098 116)⟩,⟨⟨Z498,Z4448,Z498,Z498⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6558 u34 34) u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2374,Z7661,Z2374,Z2374⟩,(R u120 Z3305 120)⟩,⟨⟨Z678,Z4728,Z678,Z678⟩,⟨(R u94 Z1476 94),(R Z6940 u70 70),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R Z2616 u52 52),Z3613⟩,⟨⟨(R Z824 u72 72),(R (R Z4824 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u94 Z1644 94),Z7157,(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R u120 (R u116 Z2896 116) 120),(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4250,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1108,(R Z6044 u70 70),Z1108,Z1108⟩,⟨Z2203,Z7471,Z2203,Z2203⟩,Z3158⟩,⟨⟨(R u91 Z550 91),Z4520,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1352 94),(R Z6725 u70 70),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2424,(R (R Z7742 u34 34) u98 98),Z2424,Z2424⟩,Z3372⟩,⟨⟨(R Z719 u70 70),(R (R Z4751 u8 8) u72 72),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u94 Z1537 94),(R Z6974 u70 70),(R u94 Z1537 94),(R u94 Z1537 94)⟩,(R u120 (R u116 Z2686 116) 120),Z3710⟩,⟨⟨Z898,(R (R Z4867 u8 8) u72 72),Z898,Z898⟩,⟨(R Z1814 u103 103),Z7220,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z2930 121),(R (R Z4006 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4054,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z977 91),(R (R Z4903 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1899 101),Z7301,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4326,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1187,(R (R Z6256 u34 34) u98 98),Z1187,Z1187⟩,⟨Z2245,Z7549,Z2245,Z2245⟩,Z3233⟩,⟨⟨Z605,Z4610,Z605,Z605⟩,⟨(R u27 Z1395 27),(R (R (R Z6891 u34 34) u70 70) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2452,Z7803,Z2452,Z2452⟩,Z3463⟩,⟨⟨Z765,(R (R Z4776 u8 8) u72 72),Z765,Z765⟩,⟨(R u27 Z1560 27),(R Z7020 u70 70),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u38 Z2772 38),Z3818⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4124,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1029,(R Z5141 u112 112),Z1029,Z1029⟩,⟨(R u121 Z2096 121),Z7370,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z450 65),Z4382,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1212,Z6472,Z1212,Z1212⟩,⟨(R u101 Z2313 101),Z7617,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3271⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R Z4666 u112 112),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u91 Z1427 91),(R (R (R Z6922 u34 34) u70 70) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R Z2565 u34 34) u52 52),Z3546⟩,⟨⟨Z790,(R (R Z4802 u8 8) u72 72),Z790,Z790⟩,⟨Z1606,Z7111,Z1606,Z1606⟩,(R u120 Z2841 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4186,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1091,Z5507,Z1091,Z1091⟩,⟨Z2162,(R (R Z7424 u34 34) u98 98),Z2162,Z2162⟩,(R u57 Z3112 57)⟩,⟨⟨Z506,Z4462,Z506,Z506⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6636,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2380 u102 102),Z7673,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3320⟩,⟨⟨Z686,(R (R Z4734 u8 8) u72 72),Z686,Z686⟩,⟨(R u94 Z1483 94),(R Z6952 u70 70),(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u116 Z2626 116),Z3619⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R (R (R Z4842 u8 8) u72 72) u112 112),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1649,(R (R Z7178 u34 34) u98 98),Z1649,Z1649⟩,(R u120 Z2900 120),(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z4262,Z176,Z176⟩,⟨(R u94 Z1126 94),(R (R (R Z6064 u34 34) u70 70) u98 98),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2219,Z7478,Z2219,Z2219⟩,(R Z3182 u30 30)⟩,⟨⟨Z560,(R Z4528 u112 112),Z560,Z560⟩,⟨(R u27 Z1371 27),(R (R Z6769 u34 34) u98 98),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2432 u103 103) u112 112),(R (R Z7747 u34 34) u98 98),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,Z3378⟩,⟨⟨Z731,(R (R Z4755 u8 8) u72 72),Z731,Z731⟩,⟨(R u94 Z1541 94),(R Z6979 u70 70),(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R u120 (R u116 Z2691 116) 120),Z3750⟩,⟨⟨Z924,(R (R Z4874 u8 8) u72 72),Z924,Z924⟩,⟨Z1823,Z7233,Z1823,Z1823⟩,(R u121 Z2934 121),(R (R Z4014 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4070,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,Z5072,Z985,Z985⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z7317,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u121 Z2975 121)⟩,⟨⟨Z343,(R Z4342 u112 112),Z343,Z343⟩,⟨Z1193,Z6328,Z1193,Z1193⟩,⟨Z2257,Z7571,Z2257,Z2257⟩,Z3247⟩,⟨⟨Z610,Z4620,Z610,Z610⟩,⟨(R u27 Z1399 27),(R Z6902 u70 70),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2458,Z7818,Z2458,Z2458⟩,Z3475⟩,⟨⟨Z772,(R (R Z4782 u8 8) u72 72),Z772,Z772⟩,⟨(R u27 Z1571 27),(R Z7025 u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u120 Z2794 120),Z3824⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4134,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1035 116),(R Z5150 u112 112),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u121 Z2109 121),Z7382,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3052⟩,⟨⟨Z475,Z4412,Z475,Z475⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z6538 u34 34) u98 98),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z2322 101),(R (R Z7644 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3280⟩,⟨⟨Z668,Z4684,Z668,Z668⟩,⟨Z1446,(R Z6929 u70 70),Z1446,Z1446⟩,Z2574,Z3564⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4806 u8 8) u72 72) u112 112),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1629 u30 30),(R (R Z7129 u34 34) u98 98),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u120 (R u116 Z2886 116) 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4198,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z5759,Z1095,Z1095⟩,⟨(R Z2167 u98 98),(R (R Z7445 u34 34) u98 98),(R Z2167 u98 98),(R Z2167 u98 98)⟩,(R u121 Z3137 121)⟩,⟨⟨Z510,Z4470,Z510,Z510⟩,⟨(R Z1329 u30 30),Z6672,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2389,Z7686,Z2389,Z2389⟩,Z3335⟩,⟨⟨Z701,(R (R Z4738 u8 8) u72 72),Z701,Z701⟩,⟨(R u94 Z1529 94),(R (R (R Z6961 u34 34) u70 70) u98 98),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u120 (R u116 Z2674 116) 120),Z3647⟩,⟨⟨(R u65 Z859 65),(R (R Z4850 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7188,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u120 (R u116 Z2904 116) 120),(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4278,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1144 u70 70),(R Z6080 u70 70),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2223,Z7494,Z2223,Z2223⟩,(R u94 Z3193 94)⟩,⟨⟨Z580,Z4542,Z580,Z580⟩,⟨(R u91 Z1381 91),(R (R Z6819 u34 34) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2438,(R (R Z7753 u34 34) u98 98),Z2438,Z2438⟩,Z3386⟩,⟨⟨Z747,(R (R Z4759 u8 8) u72 72),Z747,Z747⟩,⟨(R u94 Z1545 94),(R (R (R Z6994 u34 34) u70 70) u98 98),(R u94 Z1545 94),(R u94 Z1545 94)⟩,(R u101 Z2732 101),Z3757⟩,⟨⟨Z931,(R (R Z4880 u8 8) u72 72),Z931,Z931⟩,⟨Z1849,(R (R Z7254 u34 34) u98 98),Z1849,Z1849⟩,(R u121 Z2940 121),(R (R (R Z4022 u8 8) u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4090,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1010,Z5100,Z1010,Z1010⟩,⟨(R u38 (R u37 Z1913 37) 38),Z7326,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z352 u103 103),Z4360,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1197,(R (R Z6364 u34 34) u98 98),Z1197,Z1197⟩,⟨Z2265,(R (R Z7588 u34 34) u98 98),Z2265,Z2265⟩,Z3260⟩,⟨⟨Z614,Z4640,Z614,Z614⟩,⟨(R u27 Z1403 27),(R Z6908 u70 70),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u57 Z2490 57),Z7836,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3512⟩,⟨⟨Z776,(R (R Z4791 u8 8) u72 72),Z776,Z776⟩,⟨(R u91 Z1585 91),Z7046,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R (R Z2827 u39 39) u53 53) u56 56),Z3854⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z4154,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1053,(R Z5175 u112 112),Z1053,Z1053⟩,⟨(R Z2139 u34 34),Z7398,(R Z2139 u34 34),(R Z2139 u34 34)⟩,(R Z3076 u52 52)⟩,⟨⟨Z483,Z4422,Z483,Z483⟩,⟨(R u120 Z1234 120),(R (R Z6544 u34 34) u98 98),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2342,(R (R Z7650 u34 34) u98 98),Z2342,Z2342⟩,(R u120 Z3295 120)⟩,⟨⟨Z672,Z4704,Z672,Z672⟩,⟨(R Z1470 u30 30),(R Z6934 u70 70),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2585,Z3575⟩,⟨⟨Z804,(R (R Z4812 u8 8) u72 72),Z804,Z804⟩,⟨(R u94 Z1634 94),Z7145,(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R u120 (R u116 Z2891 116) 120),Z3881⟩⟩,⟨⟨⟨Z141,Z4222,Z141,Z141⟩,⟨Z1101,(R (R Z5992 u34 34) u98 98),Z1101,Z1101⟩,⟨Z2175,(R (R Z7452 u34 34) u98 98),Z2175,Z2175⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z541 91),Z4506,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1347,(R Z6717 u70 70),Z1347,Z1347⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z7736 u34 34) u98 98),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3352⟩,⟨⟨(R u94 Z709 94),(R (R (R Z4744 u8 8) u72 72) u112 112),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1533 94),(R Z6966 u70 70),(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u120 (R u116 Z2679 116) 120),Z3694⟩,⟨⟨(R u65 Z875 65),(R (R Z4858 u8 8) u72 72),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R (R Z1786 u33 33) u39 39),Z7196,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u57 Z2917 57),(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4306,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1158,(R (R Z6132 u34 34) u98 98),Z1158,Z1158⟩,⟨Z2230,Z7505,Z2230,Z2230⟩,(R u94 Z3200 94)⟩,⟨⟨Z593,Z4550,Z593,Z593⟩,⟨(R u91 Z1385 91),(R (R Z6841 u34 34) u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2442,(R (R Z7758 u34 34) u98 98),Z2442,Z2442⟩,Z3413⟩,⟨⟨Z754,(R (R Z4763 u8 8) u72 72),Z754,Z754⟩,⟨(R u94 Z1549 94),(R (R (R Z6999 u34 34) u70 70) u98 98),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u101 Z2740 101),Z3764⟩,⟨⟨Z935,(R (R (R Z4884 u8 8) u72 72) u112 112),Z935,Z935⟩,⟨Z1853,Z7275,Z1853,Z1853⟩,Z2946,(R (R Z4030 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22099 ok22099)
