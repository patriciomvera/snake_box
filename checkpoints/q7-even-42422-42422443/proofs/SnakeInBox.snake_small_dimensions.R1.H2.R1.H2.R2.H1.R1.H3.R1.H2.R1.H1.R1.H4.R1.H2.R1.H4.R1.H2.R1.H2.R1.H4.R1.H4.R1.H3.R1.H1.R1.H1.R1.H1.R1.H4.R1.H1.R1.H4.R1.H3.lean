import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s27982 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244321) (lf 1071978771869712478) (lf 57349)) (node (lf 1008911880453079192) (lf 7822194189957278826520) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557187741) (lf 135804451291168) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449976939) (lf 9445804899425009385484) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887652997285959254020) (lf 3211631) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 90068884478223274941366282) (lf 9297996777246626889772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503908999) (lf 130856649121902) (lf 15503908999) (lf 15503908999)) (node (lf 16175194345) (lf 6493974571253223391252) (lf 16175194345) (lf 16175194345))) (node (node (lf 2214797333) (lf 1116988374428614702) (lf 2214797333) (lf 2214797333)) (node (lf 1450033) (lf 9298276037806919712880) (lf 1450033) (lf 1450033)) (node (lf 712729) (lf 738678308946083872) (lf 712729) (lf 712729)) (node (lf 141303956185273) (lf 8707655920994969059354) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8117288054694580748428) (lf 138550008840236) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2023591) (lf 1112519959240359948) (lf 2023591) (lf 2023591)) (node (lf 1843297) (lf 9445372553860781031436) (lf 1843297) (lf 1843297)) (node (lf 70927023808577) (lf 9445579732637779984420) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1335443) (lf 3211569) (lf 1153052362060857454) (lf 1335443)) (node (lf 99517413499043) (lf 8855392002071987912728) (lf 99517413499043) (lf 99517413499043)) (node (lf 7084401006900703232156) (lf 1071955128611618852) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 139104396091627) (lf 9445426598155821203470) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 95667109314694) (lf 3375485) (lf 95667109314694) (lf 95667109314694)) (node (lf 26941055082509) (lf 9371972904725949218860) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925259) (lf 693631317556019212) (lf 1925259) (lf 1925259)) (node (lf 1007667) (lf 1071938082556952596) (lf 1007667) (lf 1007667))) (node (node (lf 50029859676187) (lf 94568200896536) (lf 50029859676187) (lf 50029859676187)) (node (lf 132504104607919) (lf 84671523119130) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376087579) (lf 1062939681140604964) (lf 6376087579) (lf 6376087579)) (node (lf 17114816699) (lf 8781713113267584204826) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521357615247) (lf 136351522422836) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416622745) (lf 120958292705294) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 6936696424625011425292) (lf 6913040483) (lf 6913040483)) (node (lf 141304358969569) (lf 1153018270220419114) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 11342766215) (lf 6862999529118679597084) (lf 11342766215) (lf 11342766215)) (node (lf 17114341567) (lf 140746078707754) (lf 17114341567) (lf 17114341567)) (node (lf 69826438291503) (lf 127552878624782) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801155093) (lf 11543863340) (lf 46732801155093) (lf 46732801155093)) (node (lf 130304812884133) (lf 9371972905825460846638) (lf 130304812884133) (lf 130304812884133)) (node (lf 1966304) (lf 78074452721678) (lf 1966304) (lf 1966304)) (node (lf 1859795) (lf 1062970468271489044) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 131951865233436) (lf 1286173) (lf 1286173)) (node (lf 1466515) (lf 14765064243) (lf 1466515) (lf 1466515)) (node (lf 139103322218709) (lf 1153018270757945392) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104127525053) (lf 990888685782564896) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8191210140627843104918) (lf 123159530176596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855787295844221082) (lf 738671710735466516) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 128108474425509) (lf 120955674640396) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162371) (lf 8191201142220318539824) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92368171745412) (lf 3162463) (lf 92368171745412) (lf 92368171745412)) (node (lf 97318121808009) (lf 6420241643651337650206) (lf 97318121808009) (lf 97318121808009)) (node (lf 96718788228421268288241712) (lf 120958896496700) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140203773452463) (lf 1153042460416409614) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822122132367603810436) (lf 1008889888743620632) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 61026049810447) (lf 9298276011418640646208) (lf 61026049810447) (lf 61026049810447)) (node (lf 134154714497172) (lf 999880490264281108) (lf 134154714497172) (lf 134154714497172)) (node (lf 16980549861) (lf 6493992588950267789338) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914386186389) (lf 95668786282536) (lf 103914386186389) (lf 103914386186389)) (node (lf 516147) (lf 806222408020246540) (lf 516147) (lf 516147)) (node (lf 105785658228184424664121374) (lf 129757942448236) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358887647) (lf 8781650066171335786528) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10625756950164884652056) (lf 5829873772398985314328) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221977629) (lf 846761396367941658) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638257831) (lf 8707709956493916209164) (lf 15638257831) (lf 15638257831)) (node (lf 3293455) (lf 8781713125362212110384) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286727) (lf 3375401) (lf 140753059414144) (lf 286727)) (node (lf 6644129827) (lf 9150359763266782461976) (lf 6644129827) (lf 6644129827)) (node (lf 103916399599773) (lf 1071944679626792992) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040960235) (lf 6493920524759159963662) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828892453707914) (lf 3342703) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1417261) (lf 8412580083304722071596) (lf 1417261) (lf 1417261)) (node (lf 15436791942) (lf 1071978764487606323) (lf 15436791942) (lf 15436791942)) (node (lf 16175194289) (lf 8707583860102396117012) (lf 16175194289) (lf 16175194289))) (node (node (lf 88520954929289) (lf 1008911878976176192) (lf 88520954929289) (lf 88520954929289)) (node (lf 62126769446959) (lf 135800423866400) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510256153) (lf 120957017587744) (lf 6510256153) (lf 6510256153)) (node (lf 1121531563521933496) (lf 8191201130125690634266) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8117414157133615890572) (lf 105564793733166) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362543157) (lf 806229005224329230) (lf 4362543157) (lf 4362543157)) (node (lf 8657838113) (lf 8191020978444014092300) (lf 8657838113) (lf 8657838113)) (node (lf 70926889590881) (lf 1071977668599988260) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 9150593950447406153752) (lf 99517413499013) (lf 99517413499013)) (node (lf 9298010295745849426076) (lf 103366105989162) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 139104396091565) (lf 6936696425724523053070) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1812111379) (lf 3539325) (lf 1812111379) (lf 1812111379)) (node (lf 59926672416781) (lf 9372062976718496792620) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679501) (lf 792710509358350348) (lf 1679501) (lf 1679501)) (node (lf 2023669) (lf 8191147083631627206676) (lf 2023669) (lf 2023669))) (node (node (lf 85232590831888008332066826) (lf 123155503644696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1080961229026328744) (lf 87970058002464) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14967087323) (lf 14765064234) (lf 14967087323) (lf 14967087323)) (node (lf 70926889492541) (lf 6493992592248802672672) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 105014166282383) (lf 131953878499386) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711688377) (lf 127555362471950) (lf 16711688377) (lf 16711688377)) (node (lf 15772459235) (lf 8781370831999322030092) (lf 15772459235) (lf 15772459235)) (node (lf 141304224751857) (lf 1153024867290284074) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (node (lf 11745419399) (lf 8412580074508629049372) (lf 11745419399) (lf 11745419399)) (node (lf 12819226783) (lf 120958090633264) (lf 12819226783) (lf 12819226783)) (node (lf 110621361578709332567638062) (lf 8191147080333092323342) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 83418980840616371656237074) (lf 12886040640) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1062952877965025444) (lf 7822284277342989189172) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14698602707) (lf 999877191729397774) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 8781650059574266019860) (lf 2007157) (lf 2007157))) (node (node (lf 15944730714125) (lf 94568603549726) (lf 15944730714125) (lf 15944730714125)) (node (lf 93091568007182266614972436) (lf 122054918258739) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103053717661) (lf 1062952875280138300) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513899808129212) (lf 8781442900588476366880) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1318945) (lf 139652204838996) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 120956211585044) (lf 1548349) (lf 1548349)) (node (lf 134706081079461) (lf 1071933684510441484) (lf 134706081079461) (lf 134706081079461)) (node (lf 3547567) (lf 9445579739234849751088) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3342687) (lf 1138699) (lf 1138699)) (node (lf 128104447385737) (lf 8855211861385427648542) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197728441) (lf 127555965780019) (lf 141300197728441) (lf 141300197728441)) (node (lf 1144046262788341934) (lf 1062977064938602510) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7822230220957885309060) (lf 1116978478823964700) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 131403519221927) (lf 8855464092651374805076) (lf 131403519221927) (lf 131403519221927)) (node (lf 14967038163) (lf 1153002877595156500) (lf 14967038163) (lf 14967038163)) (node (lf 16443547829) (lf 792718200034115610) (lf 16443547829) (lf 16443547829))) (node (node (lf 121508719730843) (lf 131952670539816) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515699) (lf 806234502648332300) (lf 1515699) (lf 1515699)) (node (lf 123710025195679) (lf 1153051256106778732) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445881521099734106334) (lf 9445795903220870905888) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10625756967207516209176) (lf 7084252369413516525592) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311901) (lf 127553684004890) (lf 68723839311901) (lf 68723839311901)) (node (lf 132506789404901) (lf 127558113918988) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227925) (lf 1062970470955843644) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 1062977070307311710) (lf 1138821)) (node (lf 1351717) (lf 7822203197156533583896) (lf 1351717) (lf 1351717)) (node (lf 106115557138589) (lf 792723697793630244) (lf 106115557138589) (lf 106115557138589)) (node (lf 16846282987) (lf 8707529813608332689422) (lf 16846282987) (lf 16846282987))) (node (node (lf 43433863667727) (lf 3424627) (lf 43433863667727) (lf 43433863667727)) (node (lf 59926672416811) (lf 9371810775139363586092) (lf 59926672416811) (lf 59926672416811)) (node (lf 647179) (lf 130857453862963) (lf 647179) (lf 647179)) (node (lf 17248952557) (lf 1044925283435839508) (lf 17248952557) (lf 17248952557))) (node (node (lf 101715631349897) (lf 1117009265149542484) (lf 101715631349897) (lf 101715631349897)) (node (lf 11216124826914795126824) (lf 98415687041036) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 991329) (lf 1071944681372106784) (lf 991329) (lf 991329)) (node (lf 8523833435) (lf 127558114033690) (lf 8523833435) (lf 8523833435))) (node (node (lf 52229017165851) (lf 131953073193006) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543145) (lf 806234502782550030) (lf 4362543145) (lf 4362543145)) (node (lf 17248821471) (lf 5903651734897633214476) (lf 17248821471) (lf 17248821471)) (node (lf 70926621089857) (lf 1062977066414997540) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 303109) (lf 3473719) (lf 303109) (lf 303109)) (node (lf 8412490009117514285188) (lf 6346391615862070296604) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 16577691690) (lf 4362592287) (lf 4362592287)) (node (lf 8855504637150434525356) (lf 8707583856803861233678) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (node (lf 59927477723149) (lf 8412580084404233699374) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449862223) (lf 127552745177100) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 9445525680646158417940) (lf 2007219) (lf 2007219))) (node (node (lf 87421711769747) (lf 86871887822876) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466419) (lf 90169081258020) (lf 1466419) (lf 1466419)) (node (lf 16846151899) (lf 130851011412010) (lf 16846151899) (lf 16846151899)) (node (lf 139105067180221) (lf 846764694902751264) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606218076311) (lf 117660629778496) (lf 122606218076311) (lf 122606218076311)) (node (lf 1531963) (lf 1112519959374577678) (lf 1531963) (lf 1531963)) (node (lf 15772442787) (lf 6936714439023520940044) (lf 15772442787) (lf 15772442787)) (node (lf 141304224555201) (lf 130856648556586) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061861) (lf 8265096193911231774748) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356162593) (lf 1062947930162167856) (lf 35738356162593) (lf 35738356162593)) (node (lf 140203907735787) (lf 9445525677347623534606) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 86321931657363) (lf 16107266160) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488437388) (lf 8265096213702441074752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 696403) (lf 1152999579060273166) (lf 696403) (lf 696403)) (node (lf 8389566565) (lf 9445804903823055896596) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477269) (lf 105563719991326) (lf 33537319477269) (lf 33537319477269)) (node (lf 103915996881045) (lf 16577790088) (lf 103915996881045) (lf 103915996881045)) (node (lf 9298167940976811278492) (lf 15571058824) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023824991) (lf 1044938478380875808) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 35736342749209) (lf 139653010145376) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311931) (lf 127553281351700) (lf 68723839311931) (lf 68723839311931)) (node (lf 1099005867797004452) (lf 8191147079233580695564) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3244301) (lf 1153042462698111024) (lf 3244301) (lf 3244301)))) (node (node (node (lf 352267) (lf 3424615) (lf 352267) (lf 352267)) (node (lf 128105521160329) (lf 8264925065921484406828) (lf 128105521160329) (lf 128105521160329)) (node (lf 141300197630113) (lf 1153057306910392380) (lf 141300197630113) (lf 141300197630113)) (node (lf 70926084202545) (lf 9445804900524521013262) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10268893319) (lf 1008893187278503966) (lf 10268893319) (lf 10268893319)) (node (lf 131403384938639) (lf 9298239993616737894484) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510272597) (lf 792718205939744794) (lf 6510272597) (lf 6510272597)) (node (lf 974951) (lf 127553683931162) (lf 974951) (lf 974951))) (node (node (lf 103914654638221) (lf 98967589650476) (lf 103914654638221) (lf 103914654638221)) (node (lf 2023609) (lf 1112485874379390988) (lf 2023609) (lf 2023609)) (node (lf 140202699612375) (lf 6051171644292049518604) (lf 140202699612375) (lf 140202699612375)) (node (lf 9408965512754617893054) (lf 1153011673150603300) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123705863954585) (lf 9150287705672744402968) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570745373) (lf 87964353118240) (lf 68723570745373) (lf 68723570745373)) (node (lf 136905372803241) (lf 1044957168736649228) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195163) (lf 8781650081564498575420) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 9445795937305731367006) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 7822284261949826400280) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472861) (lf 120957285883940) (lf 139101174472861) (lf 139101174472861)) (node (lf 13429734148749317144620) (lf 6493947546356924235790) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9961593105864873598986) (lf 3449251) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 33538124898317) (lf 9371900847131911159852) (lf 33538124898317) (lf 33538124898317)) (node (lf 1925325) (lf 1071986465699643500) (lf 1925325) (lf 1925325)) (node (lf 16175145137) (lf 120956211511316) (lf 16175145137) (lf 16175145137))) (node (node (lf 828750302635278472) (lf 1144037459983581280) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751783085) (lf 81372987678740) (lf 106114751783085) (lf 106114751783085)) (node (lf 12691900407449786155032) (lf 846766899026427940) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16980599003) (lf 1044957169676173338) (lf 16980599003) (lf 16980599003))) (node (node (lf 52228882915343) (lf 102266661453876) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639529) (lf 806241099852414990) (lf 8120639529) (lf 8120639529)) (node (lf 15101304993) (lf 1044919785340747788) (lf 15101304993) (lf 15101304993)) (node (lf 141304359002353) (lf 120958090608682) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 10000375941) (lf 10000375941)) (node (lf 3154452519) (lf 6862963500321660567580) (lf 3154452519) (lf 3154452519)) (node (lf 8523341855) (lf 129754385449002) (lf 8523341855) (lf 8523341855)) (node (lf 1957999) (lf 1044925283033186318) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 10201686040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915728511117) (lf 9150593962542034059310) (lf 103915728511117) (lf 103915728511117)) (node (lf 16107962572) (lf 666610819303374862) (lf 16107962572) (lf 16107962572)) (node (lf 2023603) (lf 8781496937186935144468) (lf 2023603) (lf 2023603))) (node (node (lf 8043492070650799079562) (lf 102265050841116) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 417811) (lf 96766150467632) (lf 417811) (lf 417811)) (node (lf 9224371956933029675162) (lf 999895883427070000) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224522429) (lf 1062937480237760544) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122606218043535) (lf 136352327729216) (lf 122606218043535) (lf 122606218043535)) (node (lf 94905178124558541550665754) (lf 1153057303823384590) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 8707601870102859120652) (lf 7852630117) (lf 7852630117)) (node (lf 9482770506747171700928) (lf 129757942218794) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 92919001325703) (lf 3293515) (lf 92919001325703) (lf 92919001325703)) (node (lf 92919941079177) (lf 9372026939125384740892) (lf 92919941079177) (lf 92919941079177)) (node (lf 70922862567473) (lf 1112519961656279088) (lf 70922862567473) (lf 70922862567473)) (node (lf 140203907735727) (lf 999920073085534222) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108525703317) (lf 711652313336627224) (lf 117108525703317) (lf 117108525703317)) (node (lf 26941189316623) (lf 9371900858127027437632) (lf 26941189316623) (lf 26941189316623)) (node (lf 134705007206549) (lf 81372987605012) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980582645) (lf 990879889286758426) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521223397517) (lf 136350046027806) (lf 88521223397517) (lf 88521223397517)) (node (lf 9002857885867424759956) (lf 135805659054190) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825364451359) (lf 127558248104030) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711704186634747966) (lf 1062970469076795424) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 53328528777241) (lf 139654083887216) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064438813) (lf 738675004706947098) (lf 33539064438813) (lf 33539064438813)) (node (lf 1612353544697692198) (lf 9445525676248111906828) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3162383) (lf 9445732861622180626480) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1155085) (lf 3244397) (lf 1155085) (lf 1155085)) (node (lf 32438747504683) (lf 8264952087519248678956) (lf 32438747504683) (lf 32438747504683)) (node (lf 9445602264933327044768) (lf 15571058807) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141303419363565) (lf 1044919785877618708) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671546503) (lf 1008898684836642856) (lf 10671546503) (lf 10671546503)) (node (lf 1071953480082833550) (lf 9150593984532266614870) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 794711) (lf 127553684701210) (lf 794711) (lf 794711)) (node (lf 2023639) (lf 6936768489915630878746) (lf 2023639) (lf 2023639))) (node (node (lf 121506572181645) (lf 123156845821996) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564839) (lf 127555362455564) (lf 1564839) (lf 1564839)) (node (lf 1144037465621479638) (lf 8190993956846249820172) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70927023841377) (lf 8707655926492527198244) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 123708011454621) (lf 7822131139562495524888) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714830349899919622172) (lf 846764694902824992) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1117020816129425576) (lf 1071984264059142156) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326235) (lf 9445795918614033694780) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 155653) (lf 3277089) (lf 1153043565162528862) (lf 155653)) (node (lf 1008911880453062808) (lf 7895981166252251250712) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139101174472891) (lf 127554086658080) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315742763) (lf 5682263785514463297550) (lf 7315742763) (lf 7315742763))) (node (node (lf 774704907278172292) (lf 3260783) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 90068884532267570048622602) (lf 7822284272944942678060) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1884374) (lf 135805659742318) (lf 1884374) (lf 1884374)) (node (lf 132507192074417) (lf 990879888884105236) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825475609) (lf 1008905281906409524) (lf 3825475609) (lf 3825475609)) (node (lf 35737416622125) (lf 9372063014101892137072) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120885273) (lf 87970057371680) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410315284712) (lf 8781442897289941483546) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8117414157133615939732) (lf 139649520484396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2023575) (lf 1153019920293822476) (lf 2023575) (lf 2023575)) (node (lf 8657838175) (lf 6493920523659648335884) (lf 8657838175) (lf 8657838175)) (node (lf 70927023743041) (lf 999920074561929252) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 729663413244969092) (lf 3309873) (lf 9445804952201567518828) (lf 729663413244969092)) (node (lf 125906229436579) (lf 9150539907251877609496) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401697964) (lf 96760446189610) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 132507057873069) (lf 6051252710184853962766) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95668115988618) (lf 3391869) (lf 95668115988618) (lf 95668115988618)) (node (lf 59926672416805) (lf 9298239971626505338924) (lf 59926672416805) (lf 59926672416805)) (node (lf 128657491853450) (lf 720652915320291340) (lf 128657491853450) (lf 128657491853450)) (node (lf 811059) (lf 1153002877057581076) (lf 811059) (lf 811059))) (node (node (lf 50031738724379) (lf 95667712540696) (lf 50031738724379) (lf 50031738724379)) (node (lf 106114751766697) (lf 135800021909530) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107586587) (lf 1153011673688178724) (lf 6107586587) (lf 6107586587)) (node (lf 16846250171) (lf 9445795899922336022554) (lf 16846250171) (lf 16846250171))) (node (node (lf 105014166282395) (lf 138550545711156) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622837) (lf 999877188910473230) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 990879888347234316) (lf 7181492323) (lf 7181492323)) (node (lf 141304358969537) (lf 120958896013354) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 1543626759) (lf 1543626759)) (node (lf 15503532199) (lf 7084360458003596869660) (lf 15503532199) (lf 15503532199)) (node (lf 12819325103) (lf 140749501890602) (lf 12819325103) (lf 12819325103)) (node (lf 110621361578709332567834702) (lf 1062927584633110542) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 46732801187861) (lf 11678081070) (lf 46732801187861) (lf 46732801187861)) (node (lf 130303739076749) (lf 9372026949020989390894) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 792711608869978126) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 1071977667526246420) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236565) (lf 136349911810076) (lf 18143888236565) (lf 18143888236565)) (node (lf 33538661720085) (lf 14765416584) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709890928797) (lf 120958896635964) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513900345131228) (lf 8191147090228696973344) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140627843104910) (lf 125358553464916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1126004373065261234) (lf 81367283351572) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 130307497681061) (lf 999876089398771724) (lf 130307497681061) (lf 130307497681061)) (node (lf 3227907) (lf 1044938479454617648) (lf 3227907) (lf 3227907)))) (node (node (node (lf 756688309476966532) (lf 3211615) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128104984289445) (lf 7084324430306089467934) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691421857) (lf 999902477677985843) (lf 106115691421857) (lf 106115691421857)) (node (lf 1144046262788374758) (lf 1044957168870866958) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7822230220957885309074) (lf 1080947482781679640) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 61027123585039) (lf 8265105231896812109908) (lf 61027123585039) (lf 61027123585039)) (node (lf 1098999269653364884) (lf 127553282048020) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549845) (lf 990882088310046746) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506572230805) (lf 102265856147496) (lf 121506572230805) (lf 121506572230805)) (node (lf 417831) (lf 1112467182681440268) (lf 417831) (lf 417831)) (node (lf 105785658228184424395685918) (lf 130857454076014) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304358887615) (lf 1062977066146562080) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 87046201075363972919820312) (lf 6346382606463792283672) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 68723839311925) (lf 120956614238234) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911075) (lf 8781496932788888633356) (lf 16040911075) (lf 16040911075)) (node (lf 3326223) (lf 9445804919216218685488) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286739) (lf 3408169) (lf 1071986468451106924) (lf 286739)) (node (lf 11208532131) (lf 9297933715856727310360) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021037) (lf 1153009474127421472) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906726115) (lf 990873291411587086) (lf 15906726115) (lf 15906726115))) (node (node (lf 7527046286980775231620) (lf 3457393) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131685) (lf 8855301941074556616748) (lf 26941055131685) (lf 26941055131685)) (node (lf 15436791942) (lf 1153043562411065438) (lf 15436791942) (lf 15436791942)) (node (lf 141303419347177) (lf 9445453623052120358932) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88520954912905) (lf 1116998270033264704) (lf 88520954912905) (lf 88520954912905)) (node (lf 62126769446957) (lf 135800692301860) (lf 62126769446957) (lf 62126769446957)) (node (lf 991317) (lf 999887087334047776) (lf 991317) (lf 991317)) (node (lf 1153058410315186360) (lf 1044938477978222618) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1302559) (lf 116559910174766) (lf 1302559) (lf 1302559)) (node (lf 3825639465) (lf 720654009127665678) (lf 3825639465) (lf 3825639465)) (node (lf 15101321437) (lf 1044916486805815308) (lf 15101321437) (lf 15101321437)) (node (lf 70926889590849) (lf 1153042461892804644) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 106501) (lf 3473717) (lf 106501) (lf 106501)) (node (lf 125906229436549) (lf 8855464059666025971736) (lf 125906229436549) (lf 125906229436549)) (node (lf 9298023808193998979228) (lf 135802302988330) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 139104127590573) (lf 990879888481452046) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5570207763) (lf 3359103) (lf 5570207763) (lf 5570207763)) (node (lf 33538124849165) (lf 9372080991117006307372) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906611405) (lf 846753704886894604) (lf 15906611405) (lf 15906611405)) (node (lf 2056437) (lf 1044931880505704468) (lf 2056437) (lf 2056437))) (node (node (lf 85232590957989897477251082) (lf 125354526933016) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1080969475564880044) (lf 135800424562720) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14832853203) (lf 122054918258730) (lf 14832853203) (lf 14832853203)) (node (lf 14020102025499227619436) (lf 990882088712699936) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 122606352326799) (lf 136351925076026) (lf 122606352326799) (lf 122606352326799)) (node (lf 12416524441) (lf 1062947927880466446) (lf 12416524441) (lf 12416524441)) (node (lf 15369789603) (lf 9445453618654073847820) (lf 15369789603) (lf 15369789603)) (node (lf 141304224751841) (lf 122060555403306) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 15503581351) (lf 9150449837458353291292) (lf 15503581351) (lf 15503581351)) (node (lf 17114325167) (lf 135804451422256) (lf 17114325167) (lf 17114325167)) (node (lf 110621361578709332299202606) (lf 1044931880103051278) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 83418980840614172431630340) (lf 14228217940) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1062946280693858444) (lf 9298023803242437673012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 127552879394830) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 9445732846229017837588) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025429) (lf 95668115193886) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916265447589) (lf 122054918463582) (lf 103916265447589) (lf 103916265447589)) (node (lf 9298167940976811344076) (lf 1071960074534895676) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9335178535360133824700) (lf 9445525687243228184608) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 18144022470681) (lf 139652339056726) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738222026805) (lf 120958292754452) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099008067021611234) (lf 1152998479011069964) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3383707) (lf 127558114213936) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106507) (lf 3228003) (lf 106507) (lf 106507)) (node (lf 101716705222793) (lf 9371720695450234617886) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115557105825) (lf 135805256826940) (lf 106115557105825) (lf 106115557105825)) (node (lf 1974385) (lf 1071984264193359886) (lf 1974385) (lf 1974385))) (node (node (lf 5838675991) (lf 783713205909569566) (lf 5838675991) (lf 5838675991)) (node (lf 105015240155279) (lf 9150611997831264501844) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134423) (lf 720660611901685786) (lf 14430134423) (lf 14430134423)) (node (lf 16443416757) (lf 846761396367867930) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521223348365) (lf 138549740404776) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564857) (lf 98415686270988) (lf 1564857) (lf 1564857)) (node (lf 140202833862871) (lf 1153052355618406510) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099734106302) (lf 792723697592254500) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88521357631641) (lf 7822122132363240767512) (lf 88521357631641) (lf 88521357631641)) (node (lf 33538661785629) (lf 1071941381091909658) (lf 33538661785629) (lf 33538661785629)) (node (lf 136905372803303) (lf 1062970467734618124) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277077) (lf 1071977670210601020) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1071984269562069086) (lf 1204357)) (node (lf 29140078370853) (lf 8264925054926368129048) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472885) (lf 806241101328810020) (lf 139101174472885) (lf 139101174472885)) (node (lf 1126030764565946594) (lf 8781316789903305113614) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 9961448981879698046982) (lf 3539315) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 33538124898341) (lf 7896161321232462676012) (lf 33538124898341) (lf 33538124898341)) (node (lf 876635) (lf 130857454428270) (lf 876635) (lf 876635)) (node (lf 16175177905) (lf 8707601874500905631764) (lf 16175177905) (lf 16175177905))) (node (node (lf 6789122479188201341064) (lf 1008923973604081750) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11216124835161333678124) (lf 135799082385420) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 794649) (lf 1153009474664923168) (lf 794649) (lf 794649)) (node (lf 8523833403) (lf 1062970468674142234) (lf 8523833403) (lf 8523833403))) (node (node (lf 18144022421519) (lf 136351119769646) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362543129) (lf 78068748468238) (lf 4362543129) (lf 4362543129)) (node (lf 15101321377) (lf 6493947545257412608012) (lf 15101321377) (lf 15101321377)) (node (lf 70926620958785) (lf 1071984265669754916) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9463472261) (lf 3522871) (lf 9463472261) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 9371657643955939688476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523358271) (lf 122052099334186) (lf 8523358271) (lf 8523358271)) (node (lf 9298240007368015970476) (lf 8781370833098833657870) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (node (lf 103915728511141) (lf 8855301942174068244526) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989263) (lf 1062926487001071628) (lf 6375989263) (lf 6375989263)) (node (lf 2056439) (lf 990895282047123476) (lf 2056439) (lf 2056439))) (node (node (lf 102815008792731) (lf 92369446043676) (lf 102815008792731) (lf 102815008792731)) (node (lf 434227) (lf 9127223338) (lf 434227) (lf 434227)) (node (lf 14967070875) (lf 140746616209450) (lf 14967070875) (lf 14967070875)) (node (lf 139105067049149) (lf 120957016817696) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 105014032031887) (lf 123158187999296) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064422427) (lf 1152999578522771470) (lf 33539064422427) (lf 33539064422427)) (node (lf 1053968771944571042) (lf 990882087370522636) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141303956250817) (lf 140752253354026) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1171591) (lf 3162443) (lf 1171591) (lf 1171591)) (node (lf 1333096278779019300) (lf 9150593952646429409308) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 70922862583857) (lf 1112518862144634928) (lf 70922862583857) (lf 70922862583857)) (node (lf 132507192090799) (lf 990895281644470286) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190675) (lf 16644137080) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 8855392024062220468288) (lf 1433647) (lf 1433647)) (node (lf 958549) (lf 693635715602530324) (lf 958549) (lf 958549)) (node (lf 8389566517) (lf 6051252716781923729434) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477261) (lf 116558836432926) (lf 33537319477261) (lf 33537319477261)) (node (lf 134702859460773) (lf 129754385678444) (lf 134702859460773) (lf 134702859460773)) (node (lf 9298154428528259072156) (lf 129757137141868) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023726687) (lf 8707709967489032486944) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 53328528793625) (lf 136354743648356) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504365) (lf 1062930883168067604) (lf 33539064504365) (lf 33539064504365)) (node (lf 1099008066820260004) (lf 1044931879968833548) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260685) (lf 1044957171152568368) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155211) (lf 3457383) (lf 1155211) (lf 1155211)) (node (lf 6789194545579406164104) (lf 8412499018511429255212) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7121298999747529801888) (lf 122060556099678) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 70926084186161) (lf 693635709294297108) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14429659287) (lf 1116979578335592478) (lf 14429659287) (lf 14429659287)) (node (lf 131404458745999) (lf 9372026969911710318676) (lf 131404458745999) (lf 131404458745999)) (node (lf 712789) (lf 846761401468289050) (lf 712789) (lf 712789)) (node (lf 2040055) (lf 1062934181702877210) (lf 2040055) (lf 2040055))) (node (node (lf 121506840682637) (lf 102266124582956) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564851) (lf 120958292688908) (lf 1564851) (lf 1564851)) (node (lf 122610245099679) (lf 639588115719241740) (lf 122610245099679) (lf 122610245099679)) (node (lf 2105473) (lf 990888686051000356) (lf 2105473) (lf 2105473))) (node (node (lf 123708011454623) (lf 9371648634557661675544) (lf 123708011454623) (lf 123708011454623)) (node (lf 95507501207548606221221916) (lf 98417028448288) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1117024664621465828) (lf 8781650055176219508748) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244315) (lf 1062977068025610300) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335431) (lf 3326251) (lf 9445804944504986124382) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 9150449835259330035736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103915996946589) (lf 999889283538378788) (lf 103915996946589) (lf 103915996946589)) (node (lf 13429788193594314407980) (lf 990876589946519566) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 81605370723245044522893318) (lf 3473785) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 59927477723179) (lf 9150548925446248644652) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679499) (lf 1112519965682810988) (lf 1679499) (lf 1679499)) (node (lf 17248952497) (lf 999880487445282836) (lf 17248952497) (lf 17248952497))) (node (node (lf 828750302635262088) (lf 1144050654123114616) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 132503030849709) (lf 81372988235796) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794139) (lf 120957286023204) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 8781650062872800903194) (lf 16980598971) (lf 16980598971))) (node (node (lf 52228882882575) (lf 105565196386356) (lf 52228882882575) (lf 52228882882575)) (node (lf 8120639513) (lf 1112485874513608718) (lf 8120639513) (lf 8120639513)) (node (lf 141302345474209) (lf 8781343810401557757964) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002337) (lf 999895880608120874) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11074117765) (lf 3178813) (lf 11074117765) (lf 11074117765)) (node (lf 6912548903) (lf 7084324429206577840156) (lf 6912548903) (lf 6912548903)) (node (lf 12953575611) (lf 135805524607018) (lf 12953575611) (lf 12953575611)) (node (lf 69826572574823) (lf 9445471634152094990350) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1220629) (lf 10470121500) (lf 1220629) (lf 1220629)) (node (lf 130304812916909) (lf 9298167915131978907694) (lf 130304812916909) (lf 130304812916909)) (node (lf 1835212) (lf 693632417067646990) (lf 1835212) (lf 1835212)) (node (lf 2056419) (lf 9445579723841686962196) (lf 2056419) (lf 2056419))) (node (node (lf 8043618172539944263818) (lf 105563585773596) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1482931) (lf 98418102960176) (lf 1482931) (lf 1482931)) (node (lf 123709890978005) (lf 127555161096240) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104664527069) (lf 1071944679626719264) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122608365592719) (lf 138551351017536) (lf 122608365592719) (lf 122608365592719)) (node (lf 105016045559963) (lf 720657307662549012) (lf 105016045559963) (lf 105016045559963)) (node (lf 7315693605) (lf 9445471633052583362572) (lf 7315693605) (lf 7315693605)) (node (lf 9482770506747171569856) (lf 130857453862954) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 92919001325701) (lf 3342667) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121824393) (lf 9298275991627431346204) (lf 97318121824393) (lf 97318121824393)) (node (lf 70922862567457) (lf 1153018270220443696) (lf 70922862567457) (lf 70922862567457)) (node (lf 140203773485287) (lf 127558113935374) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117110136316053) (lf 783709907374686232) (lf 117110136316053) (lf 117110136316053)) (node (lf 61026184060943) (lf 9150593972437638709312) (lf 61026184060943) (lf 61026184060943)) (node (lf 134155184283858) (lf 792714907404861460) (lf 134155184283858) (lf 134155184283858)) (node (lf 16712114405) (lf 1044923084815204378) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914654638235) (lf 138549069316126) (lf 103914654638235) (lf 103914654638235)) (node (lf 9002839869819446395028) (lf 140746616209459) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364418591) (lf 1062971566977810526) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634616894) (lf 1071977668331552800) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 53330676293661) (lf 138555109113976) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860077) (lf 84665818234906) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407277777123) (lf 990895281510252556) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211535) (lf 1062977067220303920) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1206980094170578948) (lf 3309933) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 58827026571307) (lf 9297969755648862617644) (lf 58827026571307) (lf 58827026571307)) (node (lf 9445602263833815416992) (lf 129757137494124) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16175194349) (lf 8781343814799604269076) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429708439) (lf 1008900883859898412) (lf 14429708439) (lf 14429708439)) (node (lf 1071961176731410574) (lf 8855464093750886432854) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120967255) (lf 1062934183582466074) (lf 8120967255) (lf 8120967255)) (node (lf 2039929) (lf 990888685379911706) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730837) (lf 125355869110316) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564823) (lf 1062947927746248716) (lf 1564823) (lf 1564823)) (node (lf 1008928926708973726) (lf 1044913188270882828) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023841345) (lf 8781442902787499622436) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123708011454617) (lf 6420241640352802766872) (lf 123708011454617) (lf 123708011454617)) (node (lf 95509714816837451367415836) (lf 120957016891424) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1117024664621465768) (lf 1153049057351958540) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3408159) (lf 9445804925813288452156) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 129757943136364) (lf 286725)) (node (lf 2885984291) (lf 8264916047727113371672) (lf 2885984291) (lf 2885984291)) (node (lf 103916399665325) (lf 127555362619424) (lf 103916399665325) (lf 103916399665325)) (node (lf 8255299691) (lf 5903624714399380570126) (lf 8255299691) (lf 8255299691))) (node (node (lf 918820095354028164) (lf 3285391) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 90068884532266470469812234) (lf 7896071249239915102252) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1753222) (lf 140752253771904) (lf 1753222) (lf 1753222)) (node (lf 17248952559) (lf 8191075026037589147668) (lf 17248952559) (lf 17248952559))) (node (node (lf 88520954929301) (lf 1008908580441292858) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416622121) (lf 9372081028500401651824) (lf 35737416622121) (lf 35737416622121)) (node (lf 794709) (lf 792721504474628128) (lf 794709) (lf 794709)) (node (lf 9445854497302812360888) (lf 9445525683944693301274) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8117414157133615939724) (lf 98967723868206) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9076653869361316282518) (lf 666610813599121422) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510338081) (lf 6936642381429482881036) (lf 6510338081) (lf 6510338081)) (node (lf 70927023611969) (lf 127558114115620) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1089541) (lf 3326257) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 8265105198911463276568) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697948) (lf 98418102239274) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139104127639725) (lf 720654008523685902) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 783713206178758790) (lf 3416479) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 33538393350157) (lf 9372026947921477763116) (lf 33538393350157) (lf 33538393350157)) (node (lf 1810637) (lf 738667313829806092) (lf 1810637) (lf 1810637)) (node (lf 679987) (lf 6936768486617095995412) (lf 679987) (lf 679987))) (node (node (lf 50031738740763) (lf 105563317338136) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030833321) (lf 87970057445408) (lf 132503030833321) (lf 132503030833321)) (node (lf 8255135771) (lf 96766150443050) (lf 8255135771) (lf 8255135771)) (node (lf 16846119099) (lf 9445804907121590779930) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606352326811) (lf 105565599039546) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526441) (lf 999897533097164814) (lf 12953526441) (lf 12953526441)) (node (lf 13060772241828668530722) (lf 1044923083875680268) (lf 13060772241828668530722) (lf 13060772241828668530722)) (node (lf 141304358904001) (lf 127555965780010) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 2617368583) (lf 2617368583)) (node (lf 11745419427) (lf 7084387479601361141788) (lf 11745419427) (lf 11745419427)) (node (lf 12819325087) (lf 846773490995847216) (lf 12819325087) (lf 12819325087)) (node (lf 110621361578709332567834670) (lf 1152999578522697742) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 83417800140907063963435012) (lf 12080734260) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 130304812884109) (lf 7084387492795500675124) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698586323) (lf 846754804398522382) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 1153042460819062804) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 138548935098396) (lf 18143888236557) (lf 18143888236557)) (node (lf 93091568025198314593337380) (lf 14765064311) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218701) (lf 999902480496836668) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445872513900345131196) (lf 1044931881311010848) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140627843072142) (lf 136353669906516) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1126003273486450842) (lf 98416223141908) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 134706081112293) (lf 127552744407052) (lf 134706081112293) (lf 134706081112293)) (node (lf 3318163) (lf 8707709976285125509168) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92369178402950) (lf 3277151) (lf 92369178402950) (lf 92369178402950)) (node (lf 101716168319113) (lf 7822194193255813709854) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744817) (lf 999902483382517820) (lf 141300197744817) (lf 141300197744817)) (node (lf 1080995317913796782) (lf 8781650056275731136526) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822230218758660702340) (lf 1116976279800709144) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 91277957943850287122137102) (lf 9150548947436481200212) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134155184283796) (lf 1062930885047582740) (lf 134155184283796) (lf 134155184283796)) (node (lf 16980549813) (lf 1044925283838492698) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914386186381) (lf 105564391079976) (lf 103914386186381) (lf 103914386186381)) (node (lf 417815) (lf 806229005090111500) (lf 417815) (lf 417815)) (node (lf 123710025195735) (lf 140753058726016) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304358756543) (lf 1071984265401319456) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10625756967207516225564) (lf 6420169582758764707864) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221912093) (lf 999883785980239898) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911015) (lf 9445579719443640451084) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 999920076172542012) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 9518673074317735018500) (lf 3424553) (lf 1153051261743923308) (lf 9518673074317735018500)) (node (lf 15235063971) (lf 9371720692151699734552) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021021) (lf 90163376373796) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846266603) (lf 8191020979543525720078) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 33538393350187) (lf 9150449846254446313516) (lf 33538393350187) (lf 33538393350187)) (node (lf 745551) (lf 1153057309192093790) (lf 745551) (lf 745551)) (node (lf 16175177961) (lf 6493992585651732906004) (lf 16175177961) (lf 16175177961))) (node (node (lf 101715631349909) (lf 1144019867797536832) (lf 101715631349909) (lf 101715631349909)) (node (lf 62126769446953) (lf 16576307242) (lf 62126769446953) (lf 62126769446953)) (node (lf 696345) (lf 127554087354400) (lf 696345) (lf 696345)) (node (lf 8523849851) (lf 8781496940485470027802) (lf 8523849851) (lf 8523849851))) (node (node (lf 18144022454295) (lf 123156980039726) (lf 18144022454295) (lf 18144022454295)) (node (lf 3825639449) (lf 806232303759261710) (lf 3825639449) (lf 3825639449)) (node (lf 141302345490653) (lf 8781316788803793485836) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889525313) (lf 1044957170347261988) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 2483200005) (lf 3522869) (lf 2483200005) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 9150666008041444212760) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 14764367914) (lf 1564735) (lf 1564735)) (node (lf 9298240007368016167116) (lf 8191075022739054264334) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5570256915) (lf 3383707) (lf 5570256915) (lf 5570256915)) (node (lf 59927477723173) (lf 7084387489496965791790) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832738445) (lf 120955675410444) (lf 14832738445) (lf 14832738445)) (node (lf 2007267) (lf 8707655917696434176020) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957988797898440714) (lf 138548666662936) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1080969475564880040) (lf 90169080700964) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16846135515) (lf 15570370602) (lf 16846135515) (lf 16846135515)) (node (lf 14020102025499227619388) (lf 1044925284241145888) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 122608365609119) (lf 138550948364346) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711622825) (lf 1071934784022142990) (lf 16711622825) (lf 16711622825)) (node (lf 15772475619) (lf 738667307521572876) (lf 15772475619) (lf 15772475619)) (node (lf 141304224751809) (lf 15571058730) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1122439) (lf 3260741) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 9298023790048298139676) (lf 1384489) (lf 1384489)) (node (lf 17114325151) (lf 127555160399920) (lf 17114325151) (lf 17114325151)) (node (lf 110621361574202983892762670) (lf 8707655914397899292686) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 83418980840616371454885892) (lf 14362435670) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1062952877965025420) (lf 8855392017465150701620) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 981902380739747986) (lf 1062927586512699406) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8121131093) (lf 1071984264596013076) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537051025421) (lf 98966650126366) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916265447573) (lf 15570370611) (lf 103916265447573) (lf 103916265447573)) (node (lf 8265136760400524181660) (lf 1153024867827712060) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9445872510601273245884) (lf 990895282852429856) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 35736342749213) (lf 136354475212896) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026797) (lf 135804451192852) (lf 35738222026797) (lf 35738222026797)) (node (lf 9003074085041039229092) (lf 6936768482219049484300) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178765) (lf 1062970470150537264) (lf 3178765) (lf 3178765)))) (node (node (node (lf 122891) (lf 3375461) (lf 122891) (lf 122891)) (node (lf 128105521225897) (lf 9371954882630858309662) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115288670369) (lf 1071960072789655603) (lf 106115288670369) (lf 106115288670369)) (node (lf 70926084202605) (lf 1153049057486176270) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10268893331) (lf 864777999202385950) (lf 10268893331) (lf 10268893331)) (node (lf 131404458762415) (lf 8855473099850629562452) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967038103) (lf 738675010411200538) (lf 14967038103) (lf 14967038103)) (node (lf 991351) (lf 120956614164506) (lf 991351) (lf 991351))) (node (node (lf 103914654638229) (lf 139649252048936) (lf 103914654638229) (lf 103914654638229)) (node (lf 1515687) (lf 135799081615372) (lf 1515687) (lf 1515687)) (node (lf 123710025162911) (lf 5682236762817187397644) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099733975230) (lf 127554355019812) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 123705863954589) (lf 7895909108658213191704) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570810925) (lf 1153006175592538138) (lf 68723570810925) (lf 68723570810925)) (node (lf 132506789404841) (lf 1071977666989375500) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293461) (lf 1153042463503417404) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 1153049062854885470) (lf 1335429)) (node (lf 55528894308389) (lf 8855220865286147522584) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557073053) (lf 846766893926080548) (lf 106115557073053) (lf 106115557073053)) (node (lf 1941613) (lf 9445399576558056931342) (lf 1941613) (lf 1941613))) (node (node (lf 9961593097067773902854) (lf 3252619) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 24741897609229) (lf 8265096202707324796972) (lf 24741897609229) (lf 24741897609229)) (node (lf 1486246157188972554) (lf 140753059078272) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 17248952553) (lf 792714901499232276) (lf 17248952553) (lf 17248952553))) (node (node (lf 720660063086346376) (lf 1117010364661170262) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11216124835161333661736) (lf 78074452795406) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120967193) (lf 90169080627236) (lf 8120967193) (lf 8120967193)) (node (lf 17114833147) (lf 1071977667928899610) (lf 17114833147) (lf 17114833147))) (node (node (lf 34636831121423) (lf 138550143057966) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120705081) (lf 98415820488718) (lf 8120705081) (lf 8120705081)) (node (lf 141302345490593) (lf 990876589812301836) (lf 141302345490593) (lf 141302345490593)) (node (lf 116061638510497148122693696) (lf 1153049058962571300) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 6420241642551826022428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228341807) (lf 15569674282) (lf 4228341807) (lf 4228341807)) (node (lf 9298226494919463764140) (lf 9445453619753585475598) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403111059) (lf 3539327) (lf 10403111059) (lf 10403111059)) (node (lf 97318390243469) (lf 9298023799943902789678) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731087) (lf 1071933686255829004) (lf 7449731087) (lf 7449731087)) (node (lf 2023651) (lf 8191201126827155750932) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 94568469331996) (lf 120407194837147) (lf 120407194837147)) (node (lf 483379) (lf 12013600810) (lf 483379) (lf 483379)) (node (lf 14698569883) (lf 846773496096194608) (lf 14698569883) (lf 14698569883)) (node (lf 141304224719069) (lf 999887084515049504) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606218076303) (lf 126456722931776) (lf 122606218076303) (lf 122606218076303)) (node (lf 67623924883483) (lf 1153019920428040206) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876069) (lf 8191093036038052151308) (lf 1876069) (lf 1876069)) (node (lf 141303956119745) (lf 127558247759914) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1237127) (lf 3195211) (lf 1237127) (lf 1237127)) (node (lf 1333096279248805926) (lf 9371954881531346681884) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 35738222010401) (lf 1071953475719815216) (lf 35738222010401) (lf 35738222010401)) (node (lf 140203907735783) (lf 8191201123528620867598) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 86321931657349) (lf 16912572540) (lf 86321931657349) (lf 86321931657349)) (node (lf 26941189349391) (lf 9150539929242110165056) (lf 26941189349391) (lf 26941189349391)) (node (lf 696341) (lf 720657313366802452) (lf 696341) (lf 696341)) (node (lf 7852564533) (lf 720660605593452570) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537050976269) (lf 123155906297886) (lf 33537050976269) (lf 33537050976269)) (node (lf 6936804533563976614036) (lf 130851011412019) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9298167940976408625308) (lf 130856648769646) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023595583) (lf 999920074293493792) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 53330676293663) (lf 138553766936676) (lf 53330676293663) (lf 53330676293663)) (node (lf 33539064504349) (lf 1071938082557026324) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099008067021611172) (lf 8707655913298387664908) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3293453) (lf 8707863098672456384560) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1171595) (lf 3178861) (lf 1171595) (lf 1171595)) (node (lf 8560118009301034123428) (lf 6862999537914772619308) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9445602264933595545776) (lf 15571058739) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1657395039200722992) (lf 6493947549655459119124) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 10671546515) (lf 1134993976845107230) (lf 10671546515) (lf 10671546515)) (node (lf 855780697969049742) (lf 9372062998708729348180) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8120885333) (lf 120956614934554) (lf 8120885333) (lf 8120885333)) (node (lf 2089207) (lf 1071941381091835930) (lf 2089207) (lf 2089207))) (node (node (lf 121508719763613) (lf 105564659515436) (lf 121508719763613) (lf 121508719763613)) (node (lf 1466535) (lf 135804451127308) (lf 1466535) (lf 1466535)) (node (lf 140202699612319) (lf 6493893502061884063756) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023841401) (lf 8191147092427720228900) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 106113677893785) (lf 6346391613663047041048) (lf 106113677893785) (lf 106113677893785)) (node (lf 95509714830349899919687724) (lf 135800423792672) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9150666052579048063144) (lf 9445732841830971326476) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3277083) (lf 1071984267280367676) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 1071986469256413292) (lf 1204363)) (node (lf 95119098552483) (lf 7896161310237346398232) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905971885) (lf 1062947929356861476) (lf 139100905971885) (lf 139100905971885)) (node (lf 13429788191944845590572) (lf 1044919785474965518) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 96217938911367) (lf 3187075) (lf 96217938911367) (lf 96217938911367)) (node (lf 59926403964941) (lf 8486529189186280128556) (lf 59926403964941) (lf 59926403964941)) (node (lf 1925339) (lf 639588122027474956) (lf 1925339) (lf 1925339)) (node (lf 9445818464107210014896) (lf 127553281277972) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1269787) (lf 85772107743256) (lf 1269787) (lf 1269787)) (node (lf 106114751783081) (lf 84671522562074) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376087635) (lf 999889286357303332) (lf 6376087635) (lf 6376087635)) (node (lf 17114816747) (lf 1062977065743908890) (lf 17114816747) (lf 17114816747))) (node (node (lf 86441664369572614550765582) (lf 116560312827956) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953526453) (lf 846754799298174990) (lf 12953526453) (lf 12953526453)) (node (lf 17248821409) (lf 720652909012058124) (lf 17248821409) (lf 17248821409)) (node (lf 141304359002305) (lf 127555160375338) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11074183301) (lf 3277117) (lf 11074183301) (lf 11074183301)) (node (lf 11342766243) (lf 7822194192156302082076) (lf 11342766243) (lf 11342766243)) (node (lf 12953575599) (lf 130849266098218) (lf 12953575599) (lf 12953575599)) (node (lf 69826572574767) (lf 792711602964348942) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004497941) (lf 10604339230) (lf 29139004497941) (lf 29139004497941)) (node (lf 130304007577741) (lf 9371954891426951331886) (lf 130304007577741) (lf 130304007577741)) (node (lf 1966284) (lf 720654014831919118) (lf 1966284) (lf 1966284)) (node (lf 2056403) (lf 999920073488187412) (lf 2056403) (lf 2056403))) (node (node (lf 8043618171440365453450) (lf 116558702215196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1532083) (lf 103363220308019) (lf 1532083) (lf 1532083)) (node (lf 139103322218715) (lf 1062946278210371632) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527037) (lf 1153009474127347744) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7010483411371519295630) (lf 139650862661696) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 138001528627387) (lf 720657312225951764) (lf 138001528627387) (lf 138001528627387)) (node (lf 13134604257418382426148) (lf 792710503452721164) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 9482770506746634698944) (lf 1153052355081388074) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 756688309476966532) (lf 3277145) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128104984289447) (lf 9372062967922403770396) (lf 128104984289447) (lf 128104984289447)) (node (lf 35737953509409) (lf 1153018270221000752) (lf 35737953509409) (lf 35737953509409)) (node (lf 131407411994799) (lf 1062970467868835854) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117110136348821) (lf 864774700667502616) (lf 117110136348821) (lf 117110136348821)) (node (lf 25841409253391) (lf 9150666030031676768320) (lf 25841409253391) (lf 25841409253391)) (node (lf 120960574963860) (lf 846758102933405716) (lf 120960574963860) (lf 120960574963860)) (node (lf 16712114389) (lf 8707583863400931000346) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506840682651) (lf 139648580960286) (lf 121506840682651) (lf 121506840682651)) (node (lf 9002857884217955877012) (lf 140749501956224) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 105785658228184424664186958) (lf 1071978766232567902) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457138711701987074490430) (lf 1153042461624369184) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 53330676293657) (lf 139654620758136) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860061) (lf 98416625795098) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257891) (lf 8191201122429109239820) (lf 15638257891) (lf 15638257891)) (node (lf 3244303) (lf 1071984266475061296) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1206988890263601156) (lf 3342701) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 58827831894059) (lf 7084387488397454164012) (lf 58827831894059) (lf 58827831894059)) (node (lf 827477) (lf 135805525524588) (lf 827477) (lf 827477)) (node (lf 132507192107185) (lf 6051252713483388846100) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7895918115861830975622) (lf 954858787842981934) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8781505959783715618958) (lf 9150666049822886068324) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510272537) (lf 1071941382837223450) (lf 6510272537) (lf 6510272537)) (node (lf 13872528070710259515448) (lf 8191147086930162090010) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121508719730829) (lf 131952938975276) (lf 121508719730829) (lf 121508719730829)) (node (lf 2023615) (lf 1071933684510515212) (lf 2023615) (lf 2023615)) (node (lf 1144037465621479582) (lf 8707502790911056789516) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70927023808625) (lf 990895283120865316) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 864779649745649816) (lf 6641602569237720039448) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557187765) (lf 120958292852768) (lf 106115557187765) (lf 106115557187765)) (node (lf 1117024664621449384) (lf 8781713105571002810380) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3178785) (lf 127558248792158) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 130857454764142) (lf 155655)) (node (lf 2886000675) (lf 8412490000317058220056) (lf 2886000675) (lf 2886000675)) (node (lf 139100906021045) (lf 135805256597536) (lf 139100906021045) (lf 139100906021045)) (node (lf 7449960491) (lf 666610812995141646) (lf 7449960491) (lf 7449960491))) (node (node (lf 918828891447050372) (lf 3309935) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 90068884532267569981440010) (lf 8265006130714777223212) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1884294) (lf 140754066047104) (lf 1884294) (lf 1884294)) (node (lf 141303419363505) (lf 1044923084412551188) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 84122774184073) (lf 963875882702389312) (lf 84122774184073) (lf 84122774184073)) (node (lf 62125695688745) (lf 135799215906830) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967253) (lf 846764700003172384) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410315284664) (lf 990895282449776666) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117414155484147122316) (lf 102266258800686) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1515577) (lf 693632411363393550) (lf 1515577) (lf 1515577)) (node (lf 70925010329633) (lf 990873291277369356) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889590897) (lf 1062970469345230884) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 1409392645) (lf 1409392645)) (node (lf 95119098552453) (lf 9150548914451132366872) (lf 95119098552453) (lf 95119098552453)) (node (lf 9298023808194401632412) (lf 103358119960618) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 139104396091597) (lf 6493974567954688507918) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 59927477755949) (lf 9298276000423524368428) (lf 59927477755949) (lf 59927477755949)) (node (lf 1941709) (lf 76974941093900) (lf 1941709) (lf 1941709)) (node (lf 111830139851395718072385586) (lf 990888684977258516) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85231410240267290920763402) (lf 116558433779736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 132504104607917) (lf 98417029218336) (lf 132504104607917) (lf 132504104607917)) (node (lf 12765696389844703002650) (lf 103363220308010) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2072701) (lf 738678302637850656) (lf 2072701) (lf 2072701))) (node (node (lf 88521357582479) (lf 123157785346106) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953526425) (lf 127552878698510) (lf 12953526425) (lf 12953526425)) (node (lf 15504023779) (lf 8707583855704349605900) (lf 15504023779) (lf 15504023779)) (node (lf 141304358772929) (lf 1062952873400696874) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 15503515811) (lf 7822284264148849655836) (lf 15503515811) (lf 15503515811)) (node (lf 17114325179) (lf 846775148047990832) (lf 17114325179) (lf 17114325179)) (node (lf 110620845065368920025317422) (lf 990888684574605326) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83418980732527781374738436) (lf 12483387450) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 846773498580074636) (lf 9297996781644673400884) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916691) (lf 120955809628174) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056518695862450) (lf 1044957169273520148) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477275) (lf 139648446742556) (lf 33537319477275) (lf 33537319477275)) (node (lf 93091568025198314593337364) (lf 16577691784) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139103322218653) (lf 127555966402620) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345000124) (lf 8707655924293503942688) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140077751713934) (lf 138552693194836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126004372998078618) (lf 792714901700608020) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307766132901) (lf 1062926485121482764) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326211) (lf 8781496952580097933360) (lf 3326211) (lf 3326211)))) (node (node (node (lf 92369178402948) (lf 3318163) (lf 92369178402948) (lf 92369178402948)) (node (lf 128105521160357) (lf 8412490003615593103390) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115557171361) (lf 1112511166368432188) (lf 106115557171361) (lf 106115557171361)) (node (lf 1144046262788374702) (lf 9445732842930482954254) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7822230220957683957892) (lf 1008892087766876188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524477583) (lf 9150593983432754987092) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 1071938084302340116) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 8707601877799440515098) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506572230797) (lf 116559507521576) (lf 121506572230797) (lf 121506572230797)) (node (lf 93696104730989123072213014) (lf 806232303625043980) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862875) (lf 1071986462813962348) (lf 140202833862875) (lf 140202833862875)) (node (lf 140203773386943) (lf 1153049058694135840) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10625756967207516225560) (lf 6641530511643681980440) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723839311917) (lf 999897533902471194) (lf 68723839311917) (lf 68723839311917)) (node (lf 9076870068535266394278) (lf 999920072951316492) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195157) (lf 127558114312252) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3457321) (lf 1153052361255551086) (lf 1106053)) (node (lf 1017911383462019235) (lf 7084333434206809341976) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115557138605) (lf 98417296883748) (lf 106115557138605) (lf 106115557138605)) (node (lf 16040943843) (lf 1044916486940033038) (lf 16040943843) (lf 16040943843))) (node (node (lf 25840603750407) (lf 3359091) (lf 25840603750407) (lf 25840603750407)) (node (lf 26941055131661) (lf 9298023798844391161900) (lf 26941055131661) (lf 26941055131661)) (node (lf 876623) (lf 129757942800492) (lf 876623) (lf 876623)) (node (lf 132507057856689) (lf 990882087907393556) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 101715094446217) (lf 1008922874092453972) (lf 101715094446217) (lf 101715094446217)) (node (lf 11215908654132681343016) (lf 135805658841139) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120868889) (lf 1062937482117349408) (lf 8120868889) (lf 8120868889)) (node (lf 8389615675) (lf 999920073890840602) (lf 8389615675) (lf 8389615675))) (node (node (lf 18144022454287) (lf 126455514972206) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120639541) (lf 738668407637180430) (lf 8120639541) (lf 8120639541)) (node (lf 123710025212065) (lf 9445399575458545303564) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926889394241) (lf 9445732855025110859812) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 172037) (lf 3424567) (lf 172037) (lf 172037)) (node (lf 8412526040113757855906) (lf 9372026936926361485336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592315) (lf 14765416490) (lf 4362592315) (lf 4362592315)) (node (lf 9298240007368016167084) (lf 1044923084009897998) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 59926403915789) (lf 8265006131814288850990) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480269) (lf 999876092217769996) (lf 15906480269) (lf 15906480269)) (node (lf 2007251) (lf 8781442893991406600212) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957989897410068490) (lf 139648178307096) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1080969475564863656) (lf 98417297653796) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14832853147) (lf 129751499767850) (lf 14832853147) (lf 14832853147)) (node (lf 141304224768237) (lf 792721498568998944) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 87421577519247) (lf 116561118134336) (lf 87421577519247) (lf 87421577519247)) (node (lf 16711622809) (lf 1071955127135223822) (lf 16711622809) (lf 16711622809)) (node (lf 15504007331) (lf 6493992581253686394892) (lf 15504007331) (lf 15504007331)) (node (lf 141304224686273) (lf 129757136912426) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663461) (lf 9371810766343270563868) (lf 26940786663461) (lf 26940786663461)) (node (lf 1581121) (lf 127555362750512) (lf 1581121) (lf 1581121)) (node (lf 132507192090855) (lf 8781442890692871716878) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 83418980840616371656237060) (lf 15033524320) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1062952877763625100) (lf 9298023806540972556346) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1744981) (lf 1071934785767456782) (lf 1744981) (lf 1744981)) (node (lf 8121131061) (lf 8781713109969049321492) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888187405) (lf 102265185058846) (lf 18143888187405) (lf 18143888187405)) (node (lf 101716973625493) (lf 15570722952) (lf 101716973625493) (lf 101716973625493)) (node (lf 9298167940976811344028) (lf 122060555747422) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2089087) (lf 8191201133424225517600) (lf 2089087) (lf 2089087))) (node (node (lf 53328528793629) (lf 138553498501216) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738222026781) (lf 999880487445356564) (lf 35738222026781) (lf 35738222026781)) (node (lf 1062977070778040484) (lf 990888684440387596) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3195149) (lf 1071977669405294640) (lf 3195149) (lf 3195149)))) (node (node (node (lf 221195) (lf 3408231) (lf 221195) (lf 221195)) (node (lf 128104984289417) (lf 7084333445201925619756) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197695665) (lf 1153024870713393212) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129856946225) (lf 9445795893325266255886) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671562903) (lf 963857191004717086) (lf 10671562903) (lf 10671562903)) (node (lf 131403519221903) (lf 9150666041026793046100) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108007568553951382) (lf 84671522488346) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1040503) (lf 999883785980166170) (lf 1040503) (lf 1040503))) (node (node (lf 121506840682645) (lf 95669054717996) (lf 121506840682645) (lf 121506840682645)) (node (lf 1515671) (lf 806241099718197260) (lf 1515671) (lf 1515671)) (node (lf 140202833862815) (lf 5903597691702104670220) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881518900173848766) (lf 1062939679261016100) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 106113677910169) (lf 8264843990133075312664) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570810909) (lf 738678303241830432) (lf 68723570810909) (lf 68723570810909)) (node (lf 132506789388457) (lf 1153042460282191884) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162395) (lf 1044957171957874748) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138823) (lf 3260715) (lf 8781713150650979549278) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 7084360455804573614104) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472877) (lf 120957285326884) (lf 139101174472877) (lf 139101174472877)) (node (lf 13429788193594314408036) (lf 5903651735997144842254) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9961593105863866925062) (lf 3375481) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 59926403964965) (lf 9150539918246993887276) (lf 59926403964965) (lf 59926403964965)) (node (lf 1794253) (lf 1071986461069115443) (lf 1794253) (lf 1794253)) (node (lf 141303419314353) (lf 846758097832984596) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 828750302635278484) (lf 1117015862219309152) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 97318524526761) (lf 98415821258766) (lf 97318524526761) (lf 97318524526761)) (node (lf 991257) (lf 792723703497883684) (lf 991257) (lf 991257)) (node (lf 16980599019) (lf 1153042461221715994) (lf 16980599019) (lf 16980599019))) (node (node (lf 52229017165839) (lf 139649654702126) (lf 52229017165839) (lf 52229017165839)) (node (lf 3825541145) (lf 792711603165724686) (lf 3825541145) (lf 3825541145)) (node (lf 17248821469) (lf 8191048000041778364428) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002361) (lf 846773490995822634) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074084997) (lf 3440955) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113757855876) (lf 6641602571436743295004) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341883) (lf 15570722858) (lf 8523341883) (lf 8523341883)) (node (lf 9298240007367613317292) (lf 990882087504740366) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161240211) (lf 3309953) (lf 14161240211) (lf 14161240211)) (node (lf 130304007577765) (lf 8412724199592309817390) (lf 130304007577765) (lf 130304007577765)) (node (lf 16175079629) (lf 1152998479548645388) (lf 16175079629) (lf 16175079629)) (node (lf 2023635) (lf 8707709960891962720276) (lf 2023635) (lf 2023635))) (node (node (lf 6862900449933387776138) (lf 95667980976156) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 417827) (lf 9127780394) (lf 417827) (lf 417827)) (node (lf 16846119067) (lf 120958091329584) (lf 16846119067) (lf 16846119067)) (node (lf 141304224653533) (lf 127554086584352) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122608365592731) (lf 131954281152576) (lf 122608365592731) (lf 122608365592731)) (node (lf 94905178124558541550665770) (lf 1152999578523328526) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315693667) (lf 1044925282898968588) (lf 7315693667) (lf 7315693667)) (node (lf 141303419248833) (lf 1071978764487606314) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1368199) (lf 3260747) (lf 1368199) (lf 1368199)) (node (lf 1333096279248805924) (lf 9298239962830412316700) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 35738221944865) (lf 1071955129416925232) (lf 35738221944865) (lf 35738221944865)) (node (lf 132507192058031) (lf 9445579720543152078862) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339658901) (lf 17046790270) (lf 99516339658901) (lf 99516339658901)) (node (lf 61026184060971) (lf 9298113881832055013440) (lf 61026184060971) (lf 61026184060971)) (node (lf 121510330785941) (lf 738671711876317204) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852433461) (lf 6493974574551758274586) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521223397525) (lf 131951999451166) (lf 88521223397525) (lf 88521223397525)) (node (lf 9002857885867424759972) (lf 130853897306222) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826911) (lf 140752253419648) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747998) (lf 127558114082848) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 35736342732825) (lf 136355548954736) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570860085) (lf 720660606197432346) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 8781442889593360089100) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 8781650074967428808752) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1269899) (lf 3195245) (lf 1269899) (lf 1269899)) (node (lf 8560118009301034123400) (lf 7084360466799689891884) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9445602264933595480224) (lf 15571058867) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132507192107241) (lf 990876590349172756) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429642899) (lf 1144001176099864606) (lf 14429642899) (lf 14429642899)) (node (lf 1071961176731410598) (lf 9372081013107238862932) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5839167513) (lf 999883788799164442) (lf 5839167513) (lf 5839167513)) (node (lf 2023655) (lf 1153006175592464410) (lf 2023655) (lf 2023655))) (node (node (lf 103914386137229) (lf 116559775957036) (lf 103914386137229) (lf 103914386137229)) (node (lf 1466519) (lf 999897532962947084) (lf 1466519) (lf 1466519)) (node (lf 140202699579551) (lf 990869992742436876) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841393) (lf 1044931881579446308) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 123705863938201) (lf 6420178589958019465240) (lf 123705863938201) (lf 123705863938201)) (node (lf 95509714830349899919687708) (lf 792721498770374688) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1080992019110461608) (lf 1062977064804384780) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293467) (lf 1153049060573184060) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1335435) (lf 3178801) (lf 1153051262549229676) (lf 1335435)) (node (lf 99517145063587) (lf 8265096191712208519192) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905906333) (lf 1071946878650048548) (lf 139100905906333) (lf 139100905906333)) (node (lf 13429788193594314358828) (lf 8781343811501069385742) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 86871016292486) (lf 3219847) (lf 86871016292486) (lf 86871016292486)) (node (lf 33538393350181) (lf 9150611975841031946284) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794187) (lf 666609719791747084) (lf 1794187) (lf 1794187)) (node (lf 958515) (lf 1062930883167993876) (lf 958515) (lf 958515))) (node (node (lf 32437673631771) (lf 86871619387416) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030849705) (lf 98416626565146) (lf 132503030849705) (lf 132503030849705)) (node (lf 8255168603) (lf 127554355789860) (lf 8255168603) (lf 8255168603)) (node (lf 17114816731) (lf 1071984264998666266) (lf 17114816731) (lf 17114816731))) (node (node (lf 88521357615255) (lf 131953475846196) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622761) (lf 120955808931854) (lf 12416622761) (lf 12416622761)) (node (lf 1153045214564941984) (lf 6493974566855176880140) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358969585) (lf 1062946276330831914) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 738671712145571973) (lf 3309885) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 11745435815) (lf 9297933718055750565916) (lf 11745435815) (lf 11745435815)) (node (lf 12953575583) (lf 130853897093162) (lf 12953575583) (lf 12953575583)) (node (lf 69826438291535) (lf 120955808858126) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46731190542357) (lf 11275427880) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915460010125) (lf 9150611976940543574062) (lf 103915460010125) (lf 103915460010125)) (node (lf 16107962572) (lf 738668413341433870) (lf 16107962572) (lf 16107962572)) (node (lf 2056371) (lf 127558113984532) (lf 2056371) (lf 2056371))) (node (node (lf 8043618172539877081226) (lf 117658213859356) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1466531) (lf 103366106611772) (lf 1466531) (lf 1466531)) (node (lf 123709890977949) (lf 1071953477465129008) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664395965) (lf 6936768493214165762080) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191075032088930599054) (lf 117661971955796) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 138001394393243) (lf 738671706172063764) (lf 138001394393243) (lf 138001394393243)) (node (lf 130307766132963) (lf 846753699786473484) (lf 130307766132963) (lf 130307766132963)) (node (lf 9482770504547611443392) (lf 990895283926171696) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 83572078723204) (lf 3359067) (lf 83572078723204) (lf 83572078723204)) (node (lf 128104447402121) (lf 9372080982320913285148) (lf 128104447402121) (lf 128104447402121)) (node (lf 70922862469153) (lf 120958896013363) (lf 70922862469153) (lf 70922862469153)) (node (lf 140203773485231) (lf 1071977667123593230) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6641530511650192507012) (lf 963853892469833752) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34637770743823) (lf 9298239982621621616704) (lf 34637770743823) (lf 34637770743823)) (node (lf 1098999269653364884) (lf 120956212281364) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114357) (lf 8781370839695903424538) (lf 16712114357) (lf 16712114357))) (node (node (lf 86322065875085) (lf 94569274638376) (lf 86322065875085) (lf 86322065875085)) (node (lf 466995) (lf 140746616209527) (lf 466995) (lf 466995)) (node (lf 105784551419033653416149022) (lf 1153043559525384286) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 115457101795695841518534718) (lf 1044957170078826528) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10625612834976808796184) (lf 139654889193596) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738221977645) (lf 792718200235491354) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040927463) (lf 1044938477038698508) (lf 16040927463) (lf 16040927463)) (node (lf 3260687) (lf 1153049059767877680) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1206988891270258698) (lf 3162479) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 90067113590792198824411146) (lf 8264979109117012951084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 178127595274244) (lf 130856648556595) (lf 178127595274244) (lf 178127595274244)) (node (lf 141303419363561) (lf 720657307058569236) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1253401) (lf 1008901983371526190) (lf 1253401) (lf 1253401)) (node (lf 1071961176664227982) (lf 9372063007504822370404) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 991319) (lf 1153006176130039834) (lf 991319) (lf 991319)) (node (lf 141303956283625) (lf 1044931880908357658) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6936696433977169445004) (lf 136350985551916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1368215) (lf 1071955127001006092) (lf 1368215) (lf 1368215)) (node (lf 1144036915530088606) (lf 8781289767206029213708) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023808609) (lf 8707709969688055742500) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1008911880453079196) (lf 7084324427007554584600) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557187757) (lf 120957017448480) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925227) (lf 9445795892225754628108) (lf 1925227) (lf 1925227)) (node (lf 3211553) (lf 1062971572614955102) (lf 3211553) (lf 3211553)))))))
set_option maxRecDepth 524288 in
private def p27982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1182468c8d70e1a1bbc03b81c900ea06fc2ab807301de06f41b5842d088a045c46388d10eb60cd41e888bb115e229441a83b9143b05146e748d180ee01d407781bd085a06fc2ab88d721a21bbc386875b108622fe45688aa8ebb0e6c22781c900ee01cc0c584310eba1dcc86490a5030a06041e480bb01ae036446288cb07121b5c1a3882908c11d761cd80910ef6106c0c5844f039201dc03990c9214a235c0c0856b01b22874466439b802e0e6c3ae858d012243243c6877b0f16234446b88d30dea41d42f584868ebb0e6c250c8bd083701dc03a83ad1dfa063c72443ad80ee01d40c881971c310e6e0e4807700ea42d40df858d01221dec46b43978de60eb4382438d8a42066409442df82ea05ec46488b9074e07d416ec37b08f109f647f827911f50496054812881d7434c03e409180ea394462e8fa118b6128403b8073012222f420d812511860b7c16e82e11fc609f445d81ed216a06fc46b86670aae15b43ae88cd115622c44568899108620bc858818121a222e4075836707360e5c1c688d3117e42cc46250d180ee01d407780d7037a2314222843f118e409446450b1812222f420d807700ea09f445d81ed037e15b44668543143b13cc465427d812222f420d80771e0a01cc6ec81451e9616647e84125812222f420d807700ea112417a837f037a04940e3409180ee3c1403a8e5103323f640c78f4b012204962c78fd0812301dc78280751ca206647ec818f1e96062c7d080731bb2127c24d8069216243442be882d118e0ecc7e4816d1d62009c03d87d71082216c04888c3143a12fa048c091024a09f220dc07500ee435420d88c90eaf10fc23c836f0379106e85880751ca243547a588bb00ee06fc2ab8c5d1f423c1424f857711ae15e421980fb037a111422488c711860ed41d982e104f21d5c7e488c11156106c45688c521b7210c81250d5a1a207ac86a50d98252435e81c87cca1ab233c28988b8a1a322ec858c0771e0a01cc6ec8141029a05140a490b11f923d2c75890d102163502869c7d710822142868c011003a080c20980dea19f112417a90cd86fe06f2865c49b097109f613e8494a163127c24d81410aa23f4250ec075216115de0e48077003e004400b8075219606fc2bb844d037a287446781dd1171432e45e81d5119d432645e81d11171431e0ea88d8a18b07440ee88f0a187112417a50a59176429445e50c19192234c3c088d6a17f051473d50bd887e11e285dc6f3075a1b642f88704a16717c4422491b88961992476c8ed12352436372835a91db42cc476482d888e24323e4c7c910590d1e1998346a1731bd438a8768a14b0734464488d8a8e07e403b80732149203e446880ea16f11e41b682f4a16b01dc03a856f037d243603b833d0e420f1a314c6290e9123b648687931231074e0e988ec86bb0cec1ae50b38efe1e0448450b18cb20be284dc077067a426a857c33b073a0d620e1c0ef087e06f20dfc1bf06f6070a856c1e121571f3c44f87fe911f1134447509b88760f02447c07700ea03ec84d4873911a21ca422c6f30dbe0e8c38247cb8f96223c3534829908a229441450a98e421db2406c8991019429e32b82fe9117223444550a588320612851c6bf07091ba6374835aa14301dc039801d002210440728180a13f1bd4225876d0ede1afc1748384a13b0514741509b8aee071a84cc33b06ad0d6e19d835aa12f42547cf82af1b79425614a82971ba93e5e1588f96a12710d413c870f076f0cd41db50919ef236bc14e8f6aa11f0a74301861a85f71c543b542f985f20de417d47eb909a22143f5508d898613823a6c52f02710d5619d83548e931d343558748a1170cf438d83c4a1131be407984c309dd41ce19e83c096031b8c3a545d58de641ca2e7c6f7048e16bc2f344df8d561af426f447b8b9e1ab42ea411b89aa382a08ac11b06de045223bc47b06d611da56ecadd16021dec5815087807620620b5c16b08dd421606c846f80e600e4042446588de11941c2508380e60b0c257803b010d420643c884b912a212a83fc4ad007205e4042507d8de60eb4385491b9236245c3c2890a9447288c1bd876e89cb0e941d5820089bb137435784e4a0f71aac35e84daa0f30ad4043507781e60462511c6f509de1af43b44a1d81de03b42bd849f004513c650e8a23144e13c45145075875e1c2a839c3af0e1128762838a2509ea287a283c4fb0a0e2872838c075014141be12585a70bcd41b601482a100fa41ae18890318f9e227c410481980e640c2140c0710501204644e88108f8b1f1440c50698c12128a833c693097d419610d884f100f219c4034813913e204a831c2db012d418604b9035a06a204a82fc533094540be014902f00f9417634084bc80fb01ac03e505b8c0e0b5c14050598db21c1a04bc06d012d415e00d801520ab09bc0305053875a09ca828c06100be413e1d58274a09b0e9c23c504b8cde1862824c6030c31411e21e82fea08b09840305043902222743e6504184d2018281fc4a70cf612f281ec7cd0fb322743ec503b82120e1281cc89d0fdd40de3f89035913e1f6a819c87b10ce1f52818c4a9010d40be10c902d8fa2201644a880481ab126425d40d181a20354011502b8dee090c1c241f5874e07d408b50298486179a813c0f309dd0976136825d070940961c483cb08c1089e10e82270045) (q (ReplayFast.packedGroup 6 0x1be437a857e91731be437a857891570dd436185e6911f12642ef86830cc92236132806290f7051438480a921b11fd644287f490b71d842be4843809a121a416c2110595208e3d3807c8f77126c3d9c341067e008a3d3d0330c351e962ef84868f4703fc0ee8063049a0c523cfc8671045007600e8013095e022a3b6d02b090d1d5e138870b821e018a384c06b004e053c03d470780c2017c1d581168ca3069c0d483848aef219c43d44a18756046224fc49d0af5118632884a2883703dc27744118dea111c85443c18dea1db21abc33d080a0d641ab83c1007a0884206c0b10045074e19e81d287bb1a1425f43b9840a40ba1d6c695097d0e6e2c7855084f3216c24a41d3888a0f020e5c6f30e0d047e379870a80d3133c2a5401180d2235400881d30392106413c8476802300440e981c9023e072c13cc39b03a607243ce83b904f1047e08f839b80d2235400881d303921ec40e5c39b117900460e980690392004400e841b07ba22ec0e781cb075a235446788b90b1a15041d3847708f2104c1bd80e7022d0f7620d81d300d20f740e483b911aa10643ce847687bb074c034888d11a90ee624f857d0f4e15e20e9c06903a6235216fc7db0427227c43b41d383a60724109846105be0ee403b8075093e06fc2bc80fb037a1114216855707ba1034208851112151046109849f00ee072403a81bf03a60b7c2bc80fb08c2076c0ee8411086314444724411822e144447480d90a0a2442206c909120a245c48c87130dda145c285875b11c2243c455811701b622b486d890287bb074c0e4821308c20b7c1dc809109361ea425f43b98ee60e4c47642df80d2235416f821300ee072403a81bf0ada11840e983b901221eac469875711710ee63b990c107271bcc82c42df83a6235c10981c900ee01d407781bd088a231c38986ef00d22354216837d037e155c230811705be02443ad858d11560eb445688bb1086434216fc7730386430213ec07700ea433a109c1d3042623240488069093e09f420d857f11ae1e0437c90c911a6070c46a427d91ee23d43c088f30de6070c864421383a6127c109857d04f1084e46490c90ee601a40e4807700e609e445e90a511aa16342188181030a10343d580bb01b2035c1e488c711a6232c46283950d9a40940eac829068d074e0ea81c9072642d403481d30f36164420d88f483ab0e4c0e490b5219223220e9c1c903a642d437a8069117a235420d856b0386234c27f88cc83a702442c485771211070e1d7905880d301a40ea81c3121215dc0ea8069038624240e481d321961c9c03b801700ea246413e877b08c203bc0de809106fa0de4342869509421eea0e1c1c900d2074c865807700ea084c3d281c304fb0754034849f11e215f420d421383a60e9c0e4847908820b7a0eac27d03a601a439381c900ee005c03a81d5037e118407781bd06fa0de43b2843f0e1107560ea8069093e126c03a82130afa12e434282f911d616147eb8f9b05c23922109c1d500d2126c25c879f0a2223ca0eac069093e126c0ea841b0afa230c288890b0f3e12e20e9c06909360f743d1888f03a61ecc109827d8b120242109c3dd00d21e8c44781d3088220b40e4801f0022238448288f10836072c473827d0ec211dc1dc821284fb01d441689050882007c00882f9118611dc109c479082a10441d2822d11f609f448188f904263daa461c49b0f671e9425c47a380d21e8c489850111c11e8e3d184f911bd1e8e1ee81dd0b12145427e8091122a1e8c48343dd80d2072424f807700ea0f742bc81bf083623bc47884fd11b10f761ee82df00d2072424f849b0f4e15f420d88f111b212e43d9851511e51e9e03b8075087e03ec0de43dd80d21c9c0e4849f00ee005c03a81d3037e11842bc86f901f606f41bc83dd0e131eec3de86850d2a128638486ad0bce121a1eec6f90936005c04888ed0e16121c2f584b883a7074c48490c511c1074e0e990c711b9074e0ee81d2872715dc46442df80d2072424f8091073615f420d88f10ef223da13cc1c900ee01d40df84a0823f127c24d88bb0aa20eb2034c06907262322034c3dd023e02441c981c908ee1e9c23c837d088210ec03488d104f2235c45d87752142234c36e870684f30ee423b82df1186231c45d8415082205ec2a188c1118a232c13c80c11d2923460e588b880d3127c08f81c90f4e11e4220837d06f60244393849b022e01a40a083ad0aa6136438388d30eea235a034c3dd023e072407f8477072616040f487ff113e1f3c16f88d1031e01a216fc2df117501a603980771b2601a4015807a91a301d472347a7823e02441d483a707ba106c46988b90eea235c2b587578a0623321eec75711790ee603a843d216d047e1c9811f11910eb603b8073143a3bea08fc7b50f4e1dcc3ab81c900ee01cc45e88d711a60eb420d86ef08721c34365858d0eb622ac45788ad114a228441a88d1030a426c45d88c707ba0cd408f83b891a30f24396475d866a0ee23abc393039201dc03a81bf0ada1d5c46688c9087e1ed40de88d301de140c45c475783920e4c1cd88c888c301dc03a843386de0dac0de439b80ee01d43ab439383920e4c048877b073642d446b439b8eba22f21c9c7730eba0e6c0e4807700e601d445e90b5037e155c46b86ef0e1a2344219875b117222ac0eb8393115a22ec42181850792) (ReplayFast.packedGroup 6 0xa54881c607040a440a2d9c0750cee18242e385b2a28f214c43151458bce1b0427740e98746072a071c0e90026038a2d9c5b3227d450e144807ca28314d43635079a0f20bbc05081a9034e194412e846d065944fe255862d0e7643b4251513d8342442289dc7cf010144e625591378e6e18b2449c7d50f9a1f143ec8892a26b002404b47718052081404090430df915c6264857109dd1c863e68080888f111c390877090e7123c140436790e60d9a899d043050144c604f804f070944be26184eea25b182433e8630a257182433b8630a08b00dc0239044a077044481d512990a21f5c03d51278f9a01ea892c0090125448e026805ea24303d407c8022a23f0f0c42386bd0d56447627085528137026c81a8280a237081414051198d82174a88bc5df090544560268022a22719ac30c506185aa4184812510fa21e0a02888c2e1040a16ec14088df0c31443e40d8278a21b177c2fb45b3841a16ca885c767070944260ab90d8a20f09bc0858064a20b09bc196510385c20a02880c20b004522d63af83b7107320e445a50ff809a018286cc0b10271433e1779070a13b177c33250958a4222122e0c521105d0436154905a820b041408683848b6717042ed85b2a0f30bbc051505b805601f2812c60305aa0a0a511c57d11cf1c8422383c2916f06641c688ad800e0252452c60105b61922451c289065d227e301882e913b014c3d2425b84b609ac1c2489989aa11fa44ac053013d224e04b8009050121be43788610e59224619e90ce90f701bc43d4885804e436243fc2a721c10e36037838c90d70a2c84a48678292427242ac6f51445145603990788a0f1454283427f80e209fa142c0710509176637885d8850f01c4143428380e20a0a37ec07120b51bb637686fc8eb71bbc3ad475f8dde1d7a3acc6ef0eb104be037812e824f01bc093412d80de04b2095c06f025504a60378128813301b404c434586660d121a4c3330691024e0368092813701b404d409580da0252217c42f204901ee035807a80ff01ac03f408180d60202423c33d11cd20e642388389083226442a47c791321f1a006c8410019206e420881a8ff321043fc47e390821f8a429c89f10a5218645288a2906b229441a4527915a149a40ec8ad1039217e43388b6907f219c41f485d910a21722d2c8950b491f0e44a87c2905f227441747c1913a1f0242cc89d10fd215e44e88608d4f224c353485591221a9a2d2c86b0b49149e42f8526892b215c24a485390aa1252418c859092920be429849486cf20c41b347c7905e0d9a006c7c700191f0e3e1800c8f831f0400650bb80ee01d40df507582b2021424b813883871bcc0e1441b8996106a17dc6f505f51d3603b874ca0df1bcc83a50298dee41ba09dc077027504de03b8136827b01dc09e413f80ee04fa052c07501491da637a8768878f0cf41e343c5867a0f123b8c6f50ee11dae37a876a827301dc09c408980e60222045c0730115020e03980828e0b1bcc38247038de61c0a3b7c6f50edd02e61a080b886b30cec1ac50278dee40a22f3c6f70bcd083e19f820e813f01d404f408780e6021a042c073010922ae37c902689df1be427746b98d7222aa3d4c7a92175220e4418865910a219286cc06b029202a486c8080a1fb013401b9044a1f7177436350ed8a5a43b287cc04d21ef042c87ac03500bd43ce1738384910f219c44350f18ea61922025c04900960e12461c073095a230a472c073095a05cc472406784de0196032800f00cd1d5e2528597097d08de01a8756845f08dc00a822e814301d402882f1014143be0d78384a1db14ac363427184e20e12474c7c50fed20ce1b3884710651ef63de88e90f7d1fc644f87f0a1d700dc1348236a1bb01d429981b521b943a66ed8f4d028a3c1a870c2a921c11f3e44f87cea1cf12a425e50e58b2612ea871c2a9051e3e9a870c2911b7d231603b88c4a1bf14a42a650dd8272006404f50db8e3e0f0286ad0310629434e8188312a1a3164c2604903808e240a83fc07320fd433e4738550a18310fc86081c482270e9c62e8112a19711dc49d50c9a192054c0a38d94a193368c0a68ed8a18f12a425f477f937a26cc3bf89b8a18b0ecc79c50c186de11ca85bc7291eb942d640181dea167115c189490988b20fe2412c84110491c2e132870a8fdf1fbc48481e2907740e441d487790ee227c46a4491892201fa858c0ef0e0d42a62c584baa14b133c2a950a18b220f7284dc4a909751f9e44f87e6a0b31a142604c5d86f611ca50ec7d31233200c0f449178202031a48ac6810971243e3e7889f0ffe243a489c0cd0fd322543f44911847e0bda487c1df0a2624121e1c33d0785242e3f78909913a1ff21cdc5290735241e251860f8c22183c36340a380ea028a482c45703c9240e01a806291f711dc166897491f30b3451d485b8b2a216a47bc7670af923d601b811104ca019a479c6ad0d761d2a478c4a511df166425d48ed8d0a1d8433348e98db21d2a473c71b07852396019808491a7124424788d291bf204443a48dd8b3a0f72092c491091a049246cc59d097d235e2c281e4907b221441e47d790821f5a401c88510052356410831290e321c444c88b091a70ecc14148d18a5215f22c6c5290b1a15f2466c6e30e89232603b80b10e99231e03a8047013d231605885330271230e0b980848aff))) (q (q (ReplayFast.packedGroup 6 0x4492932c45f24c949ee876854aa4f3339c76184a5009a121c242927900ea231c25d9071097a112407d858b04960704277852f0d7a1b0425185e70d1a184a93ccec3094a384c25990a91d9149de07d84eea4eb171c31750298bd240a2939c04d00be12140798706a4e30abc07591cc89c71b0435684e2899b14cc27480b7099949be25385910d2212e2936c1ab112949ae86b807aa2eb12a48b24ac980aa45d250bcac9142d47fe0b391fe95b71d4c3214ad195a2142c2828ada95a32b442888ad4a4d31a642fe526782aa053c7a94ac988b62b22932c58903d1495e1e1813c959311647a34a179ea6117c7e240bfa4ae285c05f80bd1591285e50b89e893cf0d0c4f3526380261d3250bca1701862862930c145234529260298484948f291c23e8a48a4bf0dec1b58118a307003c8c1525d804208ca92dc101124d496626a80cca4af27a452180c1148d495625e85ed090d05ce25681730111494e0bd80e2a4a315043718742a49f15bc909c44d0edd29d6256817d011513c627784f087b30f941f583d915890f5653a83cf146e0f2c51d43cf94ea0f3c1ea8a76a06f40dc7dc82b11f4940de14e82991fe529d651c8a7507c229f27bfc299054a289c7cf4a299efe22a651488a89eff3dfc5138dcd1f2f0a6c6de4f7f944a37527bcc3d11ef23dfc6dc82931b8d3dfe14c82ab1edd3de61e882ad05360ac46d643d187a22a3c53d83cb15010f461e88a7d07ae29da1e8c3d107c629d2513c29d1f2d036e06d8a269b6303c4076802295f3195c2434ae782ea2b9639c854e94530aa451248b7a0721f6425988b68b7f16fc8764a278dd60d6a512ca251f8a0aac7bc4a25854a0a847bf48a99152378414f8db8915f1cd4373854e89ff1c34909872d10c222ba27cc4f909fe28942888a2689ff145c2898af889f313e427f8501145122a615482a3054e36c21c7c6cf071d1f263e488a895c71bdc37a86628a1301542434507807a037a27ed15b206e0e32278c4f10a0e142427e84f715cd1426572850915f1141e28785070a062b8a926c4a51f09492e0da88c6a4930aa4337861a915b22b40944555809a12122a7c54f092e1552923c44905ed49162548084a24b0a4416a83131042207c40987d9224a4712921c145055201fa920c449089615f291fc0f901de017a91ec2d51ed9413e02f8061047e413a772cee5245a3cb291dc80303c148e601982bca46f1d4c2b0523582fa0ae404447a78f4e0202919c15d0e9948c61d9827910360a0a917c1a1013d48b60d088c6a457043c914c34d01bd489e147827ea44b1f543f0807d0002025231bc60305090af625782bc8c5f18bc24c8636a447195c910c24b0bcd1c6601187b3048a0e1238bc7170e32128a90fc3af02314876007801b04690bce17981a90145486e16b8282a43301343d25217894a166425f521580a641c2909c70d0eb11e663cc844b0cb20bea230c4610ed548463048632a41f1c541e0520d8d1a482e25384b8a3a301b40cc852123a20252904c5290945481e01482af00f920d641a880a901b20344535205905e21d430d45158076145224fc49f0af211343b551b1901e20aa83cd1b121b11a0e3419078a4071274318520182ba47fe297854ca3fb12742a651fb807205e404551f98a6647de0af90d8a3eb14bc09e51f38e4e15428f8c157034a43622fac6f30be947be13182b7065d47b63e187d0a3d706ac04f51e9893a18b28f3c18f01290ee614a83b88433081410c51e5842618628f1d03300f94786013807ca3bf073418951dd8fb2207a8edc2d50fb220448318009238947662f08384a3af1f6404c51d58a6607128e9c6090ccd47463f18278918b06d4462518f85a6463a8e7c3c30e46128a8dec06f0c0609e43fc881b237906e60dc809ea37b46f409451cd806216ec23f51cb8072057c04251c985b602628e3c2d504fd471630182910501470e16a91c18c060a028dfc13d22ce04e28dec00b0501418e25a9062a37712b40b38084871f0e3c376480d901a09528dcc37f05ed46568ca874ca36f15442a686e30e2e1b1a8dac0a9231546ce29781c52363111409e42bd857a021a8d7c18b03c1137e26f8612a35b062c04c51ab910e1f82858d0b100bd16be12385af041d412e2dd827084b7011c879825b209546a60c590d8a097043c48142718c02412a12fc25f04e1469e2eb8642a34b1f3c38451a3805601ea8d0c0a9233f009c8ced19d0e1143ce04f90f320e146763e887e9122d0bc617882f30709466e26b914ea1e71124879519982c6465e058813ca32b06cc8c9c4a3027a1c8c1e151918a52152a8c7c18b0149088e1118022a31b0dac0e0518b8322148409451898c0e0a028c3c04f00a20e12877c1b321dd4616087804aa307006c119460f8c1e45a28c0d035013145fe282850d03c145f60c58094a2f7065c2c29179a2de078440187de922f135448b5177806e017a8bac057070945be259916ea2e702a406351718cda1cb28b7c197012945b604a903d00f545ae255873b09b2154a8b4c07720bd459e2228846a2cb00cc0425163895e0b0c01d808aa2c312bc15e8088a2bf0a8403e40e98dbe03a28aec1991109456e25981990131456603b80b101be087c011515781be1bac07051558356231a8a9c39f213145463ed87cf00f9453e306860b0d8d45363759098a29702a40a4838ca293) (ReplayFast.packedGroup 6 0x2560128b7d005601b419c8337001a468c3e687c116aa01043e887e918fe0ce404a815d02c6302448b8bd4812b210c587833906620ccc123925917a900360128b7d005601b419c83370282032c5ea8c970f821f0c3e687dd00fa412c5f5800d031602542598c89034a30240a98c7f18da12942c58ff8801b032c5ea904b17d600945be802b00da0ce419b8c970f821f3403e87c30fba00340a090d90a3614cc64484b304f230f404b504b804a2df40a28c1f983e31fa64bc141004a2df4587833100822d544218c7f048e2fac0a28c1f91e23022123c485006a01dc058852f0e9a04f401180fb088a4a9412382370709032e0a0802516fa00ac0368339066e0ccc0a78155029231fc6048c6d17d612942cc852f0a9a15442678741192e3fe403e87cd0fa21f043f4884b0082032c8e68b5501fe45dc60f4ff98a5e15443a08ff8987b09ec61e4ffb807a4a527fccc97053a30f27fbc337066600a410d4c91866a0cdc16a92269227244c3e84c558fd22002012c025253e2d52012c02516a923260b188c8856b1a6425e4025804a31541448335066e0ad45be8c91183e0adc61e8c970c6e1f143ea905a9923009462a82b516fa0a240149307004a31547fc8c97187a31fc25582b516fa00a47fb8c6d05120cd419b8333100e1f1441f821b050a09fc2da85ff05a6324419a83330d1e18b439383f5089e44127fcc02518aa0ad45be802905120cdc1998ff90faa201c2dd821a9ff3009462a82b516fa00a48a14ff7804a315415a8b7d05120cd419b82bb056630f464b8c1f0c6e00a4402c7c5260d0ad61448335066e0ccc91c82b5192e307c61e86370b762054402803104353fb6249861c907b0cd419981531fed00961448c3d1fda1f143ea8025000220f49428b7c907b0ccc180808d05f230f416a802500822d5401984a9090e017c25e898500c217b41d08225259500961448c3d1fda20540368339066e1f0c1448c3d1fda1f143f09291091a00940158b7c804b00941448c3d1fda205c41e87f505aa0c0404682f9248a0a2419c833506660504096898717d610240ac8c6d18123fde22b83f29fdb0cd419b91c69f930a8c8254f818a5e05a42a94ebb858a021a72bc0070ffe1f9c0634891894a162c4484c6f98de3fda6f2c4a71a9b1a4c25e4c6f9a9a01346a68e5700c235341348f81262a37949938fc918de3aec013928b1ff249fc3e8884b1f5313548e64e57a62a37946378ebb1f52353401b8f8109aa47843e8884b251647347fc4c71894a4172637cd4d18e231bc01a8fed1cae011c46392a108924b4a7f6cfa9264e3f246a693151bca3fb4015807d0faa221c0269219090e3fec2eb84b505b64cac335868d263a191a995c4a509794ca6463924725413ea69938fc9262a3ea46f2506d85b641b2993c699097a12947f65325875e072a27ec2db09f94c5698a8d4ca4e700cc9395323900a2052833c4a720cd14f629e84a29f530a3c7d448a18f96228439653218cf618c28cac1670a5e12a40399245002646528dac143236945ce0a19172a63f1a2425e51f18a6647c28ffc4ad23fd4c763008ff8811700e4045487385aa21cc948531b8b1612e298cc69909814c5e0f8805ea19f011c8675179832e45e298acff724ab4c54254804d24a94c5601990fea62710dc38983b710721d62988c4af01154c3e0588136a61b015c880530b81e6045a984c76f08221104213465f8cbe128a874c6d5068d432686490e8838f03ec0e353078faa01f2982c44305e94c0e3698346a1331b9484c53018f5a0ea41c952ff81de06f297ec6d90e054bee0fd832e8ebb1c3c3ae52f988961dba3adc70d0eb54bde2128443078d4bd62218666a5e7204481c828304fe124c005812ca30312d48c09102a4e300ac938502d80fa40b410d52f18896483a977c7130eb54bb6375908ca5c34b8409452eb808601143e352e987460d62973c3a30dbe4262972c83d0fa54b8e3449216a5c3123404a52df85a60cb296ec6890ccd4b6e3a08632a5b30a740405075834241d496bc019013d4b56224805f00c248fc858810f047e0e12969c061247e097a968c035022d4b3e24b84ba8bab1b742ea47658eca06b42be507da0de41f403252cd8fc621a2965c24304e94b261d58384a58f105423b51dd81324774189439186220e4418952c582fa4ac2961c16701154b0610286fca57f00a48af46c78e7e1b1a95ec74f257314a495c52bba4d604b295cc58b0af94ade1028284a56b477418852b180764ac20b5c4a902d54ace01d82bf010d06ce0d980b123254ac615f808aa437181c90d52af89ce157a956c10103c11c2e01b870a9037181c10282950c8e206c14052ab81fe07a2954c2ef2429064e02181930129442605891090a6a1d34953d15709b60382952c01b0b9e121a951c6471037206c44452a1808e41c294fc03310314a763e28284a53712b40b39164a533063c0f287ff0ffa1fc43ec8099012612340038128a52f02d40cf8138a52b0d44116529384b2082c116529185aa025a947c5c90b861b1a946c1ed1129480e24b92028b4308ec2d085d8a5171a34944c4a709794a1e25387410b3205d431a85510b92170c8765285851e01f2106c231045e08341a986c6811312bc1628088a507011c85888c68a2b12a428a5281895612743108552a4f33b0c4789278a4ff0aa403e527d831e)) (q (ReplayFast.packedGroup 6 0x28a852c339066a00ac0a2926b024d4186058813ea0831944898502d80a6121a812c6f901f60e127bfc423026610aa2fac6f70be90fde22d83f69d7712c48784c97820e240a648c753130530ce60b85c718e9307e077811697a30d4411744eb81ee13aa5d6c4b323a12df601e915896ab0a448304b0da1724c221ecc2e123010f3e1ec83ce922f14848ae48a5805e245a3b8c28f0ee11d9633788a48b2b16543b24b0b87923dfa513c2a9144d2b9e01a922a92371a6c3ab486d8d1e47ba352c2912049068e2d881a28d4712bc75d45bd806e4a4a2c6c43725dd149e2cd8ae6883712b491a424781e6487a10bc4ad23f5067e25692c482af1eac0e140db8742036a090c6f90835032e0068bac811f023c06581210576055a090c1210196055e59c8b7d16650486065808f066a0cdc0ab85270b6a129c63a8741042e048490885ff093a0034123819f1665149e0658b4102ae023c3a081210c5d055e06581570b6a171c5998bd11659055e34780cb011e18bc3a08b408197055c065852716fa3132293c0cb1869055e065808f066a0cdc15d815709561d0410b85ff093a182400681210c5e16d4123819f1869091e01588150f8a212c3ea847f048e468a090c2170c12003425a849d0bfe023c3a084ab0c2a00ac03686a50d421a7c3518335066e19ac61a82e1050e20543e2881310961f543f08831110201f48d180990c920a540a081210ab2154c29384cf10da16f423f42478282429210bc08f0e8212ac15d86930c65055e63a80cb811e00ac03683370666032c64b84ab0e82055c1238289058201f43ea87cd100e221c3e287d92432003425a858f1846303416d809903161a3410b862d049a17fc2fb882f0bae191c32686710e9e1564620858d1865163e19a833704f7181c14242478196055c0478c970e821a3431741578b6a171c0ab8c1116fa30320abcb4d17a2308a065c08f00da0cc415d868f04de09ec5aa8499093a18242c78741183e18bc2da80cb0082246c5e88bef1616055c1238bd8923701b45aa8499093a163c04787410d1e0aec31785b501960104304826f04f60cc45868bf102ae2f6c123c487123605a41234bd180560cdc1998bd0819700ac19c83370f82032c4248141214a11fa2c7cb550c12003425a849d0bfe023c15d868f04de09ec19a8337185a2fec1708157050e2f8c3e287d50fc2468c04c858f12352d56347808f057620340158337066630b45aa85b50b8e305c5e8c29520592d5604782bb0d1e129c3184b4d80562d5259ec9dd137a1e2c4ef480d89564b6a13dc46b065d055e19c8335028a435a047c08f16fa2ccc0478b7d02ae30d2047cb4d17a212ac13d808f00562f7c61180770a5e0a648348b3c82af01340ab8363806e41021afcbd30909055e5e884ab169a09ec0478615005601e40368339066e0b1c8968c9106be01f458787d50f9a16d43e287c122560104006917717b6055c5f8435f805601f43ea883f100e0d7c35083630d3e0cd419b833302a61f741fd83f31822116c10b880d0e55457e22c83f497a32d3413d808f005601b419c833717c63124152807d0faa1f3441f87c10fba01045fd8b4102af02340ab891a969b2f449458b4c97a34a2c0158bd1051231d4983827b011e1f148af800d186a45de3038494a2bf12ac3048be9229301dc8a1c52f094544b614c82ab18192f4687e8bd09fef410c1424bd197a212ac945827b011e00ac19a83371fee2f6460680770a5e0a64834807d001a1f54303929c9fef00ac1558b0f00fa16d461a87d5225a3fda60fc26f0d1e00dc2e382310c5e1cdc00d8c1f00c53fde3e29149001932460158c0d0532486459ec07d001a1f5430387c509292c3e01582ab161e01f22c7c1412351125619a833705320a1213dcc2718be023c5f0852f00ee12ac19a833720d2003425a860705c20a1c3e287e1167a246c0b191ad21b104be07781c4811f00ac0368339066a023c0a6858f18c612cc0cc8521025e1fd43e987df092a01f48ad827b184d163e047814d18be3fdc2c79067192144262c99066811f3fdc0368339066a0cdc06591a30faa1f343e29039024e04b40478493050e23c46164ff786720cd47fc8ff721af063c8d1904ba1ae049a7fbc06d06720cd419b80cb23461f543e687c52072049c096808f1fed3fe60a2814d17f13fde249828717e1325e6248b7d185932466228b7d184d32263938552983f070c2fe491380560ce4199891323452df60158c9120864a1248dc91b16fa2f469458c7496fb129c4788b7d097a00ac19c869317a22fda5bec8f100562df48af87d50fa21f143f48c91183d30f622f8312983f2fc40158339029e245a5bec02b06722df45e8c14f23392df6478804d090a2fbc5e98c0292372f2458c8b7d177e246c026848517a22f4e01b82690b8e1a3490680630bfa162c2cb88ab075e1abc0e54bc38e823e0248dcbd3123600ac19a833700fa1f543e2863717852f56337864696fb2f445e18295163200ac03e87d50f8a452490c800c96ab457c1508b0f8faa201c7fb491b853a2f0a41ec26900c9068e3918612833f0b841434157806a47c40ab810b2212068c0cf90f7038913ae07984eb254d1f76152883c81970ce419b802b23da468a04ac91b0cc50096033869904de4bec260400d804a2df419c8335001a468c3e69039012a2fac093818f183d) (ReplayFast.packedGroup 6 0xd449294bd7828e2412183c2a30aee180c1838bca979f06d496b813e97970a4482443078f8a201c10c830722352f2616b8648978f18043379204976703bc05a874c974f12b49614ba388be161c0f24b9f816a04fa5cec167172f14bc2a94b9382a207a25c7c34f0459237e16b829111bd157e0c885210abd2e2e22b814707660c4c979881e970f02c40b08506970b059c5a6c52f0275170603785c091bf0d9446f8fc8967314cc8304b158b760a8c30c4b0fa36e128a584c895248e4852583c1690275266616b864688e710fc239497382ca0702481c15f261d219e0a981e48ff714bc8cc47dd80ea011c01b87b286570bac051843f065508ae433822b029e3b62115c8671ced088e11582228f870cec19f82348f83032c09e80b7229d06e602781b88e5711ac215405180a243ca350c6f70df2014c245469f895618bc94086348c633d340aa8e828b93130c26d45c3829a0554669458f85d606a405243f387e60192236c8ab0d8a40ea136c46d04da0cba24ac4d517950fee26a8e9887ef0aec3a0862e84b70fcc90a82eb05ce22540238075006a325c48187b3021e096c81283f58dee122a1f9d21505d62254867804704de09ac24384850d7203ec8154365840a46221b0cd2d0532351a19bcf2d052a3cda199c68f24e90cc62908191025506ce023803520a9033619d833d0851032e1a0833d0279023e07a80ef0a0d01a606680690512023c015807d0faa1f145c9858f174e032c90c8b14819b01a41448339066a0cdc015806b00fa1f543e687c50f820104066827f05a641c2066d28b186901a60668069011e2e7c2cc84a71bca2e5c0d98b9d054a2c1c198802b217201f43ea87d1107e212c19986350b6a2d3423f8b8f099e17242e1927a86670cd419987270e6e0fd422c8bb2836703346f2808f00d22e5c5838331066e0ccc0158b9f09561d040ba85990aa2153c24e84cf250e18d45c785b50542419423f40cd9bca023c0348b9706720ccc0158b8b03662e745cf84ab0e820d845c38145214a01ec0c887cd0fa22e8c81c87e90b1614a45e780cd0aa205ec5c24361811e01a45c58de5172e06cc5ce8b9f0e822f7c5e341b38056435a0cec15d03424b5c3a6406980d2067490b867b0d2237940d9836506720cd4015836123d6027c0c581a103521dbc1f983f7054a0534825807c87ef3794631912b18da324463743f397c22fb45f58be5054a32420cecde500d206cc0ce8c4886c306cc19c8337005601ac02087c30fa20d820d9c06911e2379462481b30b6a2c3a0d9cde51892129c03a8339066a00ac0d983f3182e0fdc31a87310946146c1fd8be325762f8c0a48bc887f70cd41998351243a26641e3844320e10fde2ff8c2c87e744c403441b3866a0ccc1508bc712e2101c4b94069894e0cc419a8333005601a434f83f7036616d45a6863100f61f543e8883f1096125423f85c90b86133c35082a50fba0fcc1fd8b0908b21c9c8768c0b0b2e152a350c5b5169a1fea318c5b5169a18c45f785c7180518c62da8b4d02a61fea0d9c3f70d3e01a42538075066a0ccc0158c410d2206cc03d87d5107e18c415287dd07e611646054631805601ec3e6903906720cd431884a30a3614bc0968be0836701a434f84a71ff21a845eb8bf90a5e05540d98bba8d4301a47fc869f07ee129c03a815317c218c48a143f780d237940158c4517ee054c1fb807a8d3f01a46f290f08c6317fc8968c26892b30543ee8bee87ef1f543e2883f092a1a842538335066618c431a86910e4e0fdc62d44958bfe1252034c4a71bca00ac34f85b518661d0459c8b4d17be01a42e38bd900f61f343e89039109611fc3958c03179f133c19c8335231604b428d85530a9605ec2c584d5179d2f665ef8bd9225a17fc303880d0cf62fac0a28c0897b32f6c0a28bf080d300ac5f78bd9028a429403d81910fa2306c425858b0a5201a423f4bdf8b6a2d343a084a700563e04267847f10a21f5c9428c0d0b8e30d259cc7410b6a129c59c8c110b8e313259ccbf718462f7c852818b118e2ce2611c337066600ac7c084cf08fe213c6118807052a086a619c69f0b6a37946248b0f969a30ca34fcb0f0d3e1d045e3469f961e1a7c3ea87c518d130b68968c2c98d3129c19b8c2d051e44b437e85ff264231fa5f4c0b102c200f41a880e6978f129c31786350d1a17fc8968c34961f379458787410c5e1a346264b0f9bca3122489c53722811fee60a85c718d11cae5ec85c717d11a862da8c45189a2c3c2e38c108d3f00ac9428c2c86c33794015836086cb0ce419a802b188a0d945ef814d00f61f543e687c5207204b42498495892a308a1b2c11d0a5e2f1c0aa891286c344ac03e419d8392023c1b283390d420d8434f8335066618540158c5f054a01f43ea87cd107e40e489e8be3029a049c09683fb07e6148422c819d0e5621843fd513d8342231c5a0491389aa244a898cde5189206846168339066a0cdc015806b051e4a143ea87cd0f8a1f0413f804105a60292896c335066e00ac1478ff725092f1e5ef913d178d310631787271bca0cd419b8333005612ac39b86310bfe44ac03e87d50f8a20fc1428c23184e457c620512ba2560a941478c26a257311414c8c22836701d44648163036543c60158c5f18922fec86bc2a50fba4b9403e50b9811e00ac2ff8b930532201424a41ab8356)))) (q (q (q (ReplayFast.packedGroup 6 0x48541fd81a903e206a401f87631ac906a61fd88490ec60cac13183fb05a600fc015869911e246e40d48c6f112a068469987211e2d0cae3b1832a8d0716ec5f0932304310cae01f832b05a600fc0158d331a4620145f0432b855e0a747b8415b82b607f2136c539094500fe1fd92a907f600fc90a82e724da22540298a49090e069c8a241f1808e163c86786a1242a0fcc24382e70d7240ea0d5c72923d906a6144829d05620cac1368329185630a41739040807f1dcc1fd8615005601e434c8849242e12f426091fb0932164c0d58895007e07cc13191b9065e0a2475e403f8d3213042c9884900ea1a8444a921500a62924243928d0352069c0f882e7024213bc89785dd0d5e1b1410785d304ba008c934803f01d2038a0d5c2ef03560bcc57186830ccd212634c88c700ce07c426046838d061afc1e043fb8ec60fec4248ae925c64022574c84907f61d8c574866b098216648044ae98ec60fec4248d6520423e9487e91e30b763e52424c7630d3213042c991110d3213042c9859923f60fec7d287630056403c6438c85200618046ab8067220e09bc42181fb03ee3b1487f85e1220a1f74009903b088604f478b43fb87f6491c971925307f6491c98f924f0c2a11ec34484c10b2616049718fa50ec63e146a8804d20fa43dc24284dd09ce2ba472d8ffd1d7e12cc7d484d5109246a457588570efa1e1c7f6855c95d32bf42858ae8a48f0fec92388f124a743f46a8524787f63e9492384c10b323e1480385bb0c0219b48ce524f8b764932923c66b1f4a0fec4788f850b76401c8f1c601233b46a430c43fb8ec61a64260859322221a6426085990ec60fec13191b90b2647ec7d2802b21fa3af21fdc6990982164c3b183fb22234c7c84fc4991f57177c88b85090cc6025427786bd07810fee1fd86990982164c2cc91fb1f4a1d8c30a802b00f23af416780249d7b355430086150e9235546a78d430cda1d4c39491f123c61e9c5828cdf19ea050492790d887f71a64260859907f618043018fb087f711ac1fd8fab0d3213042c985991f4a1d8c0158ebd2222019c88391050212044426e82d3213e491c7c48ec3233a213c7d452478cda1d4c75d8af3110211f48f251119aaa346c33691109d7b3e0c6a7919d220e213c7d48ebc9f571a6426085930b321d8c6638067220e441408481110236137484f8e5f1cb219b43a98af287f711ac34c84c10b2616643b18d291f563ec40339107220a1d4c3368109022213741fd909f15e52436213890d084146763e288070b76467291cc56b0cc53e96158829d24723e9415882890d32009426085991a8548e62359239248e0a7487e8d2ca48f0a741578f6ca4730abc1448699004a1304197859904c6346a91ac04d091148ae5a88b4f0709185e300866d0c2d489e2cc84a50aa10176026805ca43f008400a80e6a42346ac75d520586760cf421051fb892e12f27fdc425059d141e2838ffaa33b2f848ce8218a3e31ca40aa87a6a3df00ac41151ed8cda31228f5c1550101478e394814d0f4d46e623591b8a35300ac8f147638d36471a34bc6970bbe46a4284876304b9476625a91d185c2224e449807ca3531a5c8d451c78b3a130289ac07d0faa1f343e287d9226a47028dcc2b3065d46b62d386e10bf946a62ef87a50bf6142402b8701070a1d8e17687630cd1169e2fe85fb0b4e174a390c3b3029a4bcc390519d849a4b7a8ccc2d30316024a8cbc4a50b2e0f728c8c145174706445d1518b8dde1bc432151898a5e05a42a85181806a45da5c3c351170d45de02392a125aa231a1d6c4a50b2e0eb25cbc163172d457e252858b23211f760a490a50e411946023888d006e455435087dd0ca145760a281e0a087410c31b4c69808e0d8a462c16311892b960bd8ae4969b05745a640af815e31a28acc16f0a9d450e43e87d724fd43be87780a2a2831f544438998a25b0514935912ca27b21f43eb92be987b161c22f81e68c0b19cc61e451f8c0a147c41751318a5e04fa896c145231544ae393908ea0d741ac93f50f18a46228286bc5d70c8d42e60ba854e9edf0a841478f6ea167014c2439075a42a092c5845061a0c241d2852c4b10b812f1e2588bc6a0ef0ecc90d5065859205ca830c00f245d214e4298880913f01c444f465180ea485444a81a90ca21c6412581210915223601b81111119412e11f827498db1c9c2a74be5898622ac06f490b828e31b44858be4988319bc62047958ce61ca43ca45078042141a824c4d522e52e4e0808b928edf11043b74ff98946325e39183c4992317942454c7f828e31b61d9833098d302c40e04c638242039c07083a120ed316e30182910c35313622b8c4097170b5c5c54c498c02186a622c2330042039a620c2d7051a0c4a61ac15f232d30ce3e28be0985b0c1c4274c278b760c1a037c06f184d0d3e087834e984f14848a3855e98470dec8dc4c1b909e15dc30f4c1590224712608c2d7132130362dd8f2c981702d40114c0986760cfc1194c0382ee020a5fcc33b067e1ac436185cb04652fde01a8107015e03825f8c37903812fbe0b0813c97db03bc1c2434f869e141a5f5c2a7216503f608380af01f92f960c88bd697c705ec2a648a79082186c453872c97c3180c14b911a97bf43bc4644237846e47642434b8b851a2e2a4ccc60713312e3e01b8265171d2f6e010822c97b3) (ReplayFast.packedGroup 6 0x3db468f924d263e3e4c9858f8d15f21614421804d090a379448d84bd0bae139c7c88f950cd618043a985631106190a7b6d30b1f1a2fbc71c8f2d032e3ddc7b68af90fb648f404c454d8a5e058c2a64bef97de347a772c65d04962f7a5f7cf851dca468c3e9880317de3a44463818b249a12ec4788581255a3cb2772cbef1d22053c0a48ee497df06cc02392a1006a413a29bc53717dd3db63e792851ed944068808f80a2cb05648b2513585520b5489a534fa06a0a1a64dc073042e05e464d534d8fb2418a9a5c79f06252f8e2c58be2a693059486e534782ee11ba919c1a524654d1601986a2a617493425d858b1f092be67c28af91c7212cc7c6924d21512be657c92a11a3d2be69858f8d09623e4c029924d15f14d0e90a8af995f212f2985d24d112a12ec2b68a48a4af19ec25f51b188ee25d264dcc9b0aa13fe61e287251ff146160b292b0a20305ec05891850ff529160fd83a726150d161a291b104a5290e2f58703023e1ab41b685e694831374058834f00ee1adc1ea80370096290408391010709290626e80b120f6455c5c384db098a495a35bc6a90d6d0f5636286b109b50f3e1ea83cf148a29041e68a42948b0f7c1e98a44a68300f41a88234a67f0f3c99f81491d6503c607780f1013d4cfe1e78ddaa67b1dd44dd533b8352274299cc29d1a454cde8388449013d4cd67ab8de9029e3afa07bc4cb01ee02e2999c74308454cc635886c506760d0426d80e6a65f001437e53158a660cf41a09314a65b0adc13185c7045d4c9e0b88088a6470a3c6915321989e0a3c61b531d8c1212ac904531b85aa30e298ac1a5027d2d965b0818f16c94c3e1488b6ca6132dec1478c38a60f4c1c16b82db17294c1e5d782d5187d43ae16085c721d54bee19e833b133626941eb89ba96ef01cc5bb51d5853a303a879c2af21e5445619e834122612dde0199114819b05ec0664b6583160cf41a08b6116ca065c09f853316ed04de1b98377067a0d0409b91d501954bbe14c8d22a597098496540cd8e82033233ec2ef0c1219f43325115867e0d0488a52e9867e0d0401a9114979f14cc5e741d58796075421752e585c2309296fc16925ad046608c80dea5b70b1498852d78a5e032a96ac2b30e820cca39dc263056e171c199822f0bfa1cec97452d38ffa07825f7c0b1077e2fba962c72710454b0e15881aaa54744bc2a94bdf8b5a179a2e2cbdf194116fe2e285bea28b0a7403e41f1807207c288fc1a30945433e2568167237614bc0098139027a111488f5045a58a1f427f6c293194d0fce25583f29b7f1cdc3174d858e4e3e02601c191212923a60588bee87f31ca41fc48498b52184a3fcc71d0c251a0e8a7911086cb321415b8bf885d7009c7f642e7a36a157c3fc88688573181c951836484f71af43a2425b840a09ea0f8c2b9180506ce12d82e703e2411417581b3109236da0d9d04503e206cc6db458f91d2049a173c2e705d700cc0238061253e0c5c95042e79bca07c402390cf05d637f45c08b7f1b0a163c950884905a60b9c81d86829b0b07c486782eb036637e2175c2eb22aa4a8442482d3228a1a0c96942eb806208446f281f1219e4a8446381b305a60b9c17592d30b761a0c07791451086292492585e7022e15b435686bb074e0e8425d84c1078e129434d831b03021d0c2128f791b0a36fc14b92c28d0707c4032824d1b8a00c414b8682a28b4a8417388c7219e03bc421914514914b4e6f281f11bed2db65b68b6b07094b2e01b8c848d6b1ad410752c5909611fa953d2a7031204e2961c365102a212c44c4ddf9bbe051c6d245d18c6618bc30585d0a577051478a4f7f9efe060264dc6250945068664c8c9b0709056e0d0815a8b3711c42cd8202a1e730e414a8c1ca06f13547414c6b81de0702210c445078d0fce3a0918883e301e40238075208a07c495088c71bca0b9c17581b307e600d4030805f247e09ac18f8317063a428c25e84c1094a1eec8c086a90d6a083c01180d10162034c0e083c70b2210843a38f7918d50fce0f881b325420bac1738de5118e01e402390cf0d420fcc524884301de1ae42f390f30d821ab435d83a7074213bc925856d078e12ec26084a50d360c6c3a181810456108c81b8934836737944639045036609bc34c8065098203bc81085a714921abc2b684ee8e671ce48c446c78e661b1a953c13f02721004204832ea1471acc8514a3f8d5a184a1f1c3e3147d4a761d3811683e321240f852959a12051467a45c38b8633cc0a48cdca527049c095800b09260a12943c58903c90fe622d83f8a503164c0ff5267a4ce3a240a98eb6938713544e1527b889207fa935c401027d494e1bf836d022d493e90c8e64a48f02dc27042498e3209241c251d986da476291bc007024d478e15d869ea3b30dac17f51b98b16419a8d4c49d0aa5348e3038d22a1bf162c86f5185880e039a888c741095618d235bc6b709b5441e25a8521033248da34fc7410d3d43de01a8061230a0192810c3af022d08ce07481cb0db608ca615c44503890ba61748c2a9fdb053c0404fa582c243627b8c59109813af637b86f30bf5348e01591d8990f0e0c1b88116990b0cec19f822c98570bb41c24c29829e337a575c39303961b742a94ae991921fec8b38b96900b053c74743fb894a4c6a195c7ab01d106a63a7877f0f021e144e6403f87f6)) (q (ReplayFast.packedGroup 6 0x2b1a582c5bb11052bfe0a78eb295332c2c54c4af78d0244323b2c4b50ec92bd614592c095e312a498f4aef816241e2570c4a5215103f602480fc95b3003c8dd45c98dba1722199c2b7066511b607d846c912314a44484ad780ee464a3b6cac90ed92b56038910e841b30241064a61893a46da512c71d094505660ac9244943b0bd45304a1795ae12f456c8f5315aa35247f992551bc21a546378a170b122b8401a80371d6e499c5128101143a4782570cff31a922b7e42185ed21fd2b6656b8ad895bb02c483c8a4095b312ec2cc8fe895ab2b5456bc4a51fd12b5625e86991fe52b4e16a8892954b0b54259819923792a8e05082f3208108de02682369533289c7d3828f1f892a2e000800510e50d8e026836294d7025417a4a698cc6025486d4a6788be31ba516c601249128a634d859e81ab3f9406a88f11e9d0356514907f1fde37745168e5501aa3c240c781451452468c3e687d91a8a00d4026921920aa3fc47e08a65896a4722516ca290392319c63291811a8928a606a8f091d6a050c05481c9233e37749398d44943742d43ef490d8cae40a23ccc29d23a10356478879902c63ad425280770a5e128c26a80d51e9e12942a1859718de3fbc25e86991f8211dc22f89ae8f3323c4328c52f0f32194409e479980aa006405b84ef0909194602a86c5094a1942330c01900a61982362c0551492121400c866198561d32328c52f225e04842a991670e99015602a80b5090a03ec3a644e589061424897421f843e454a236c56d225d118e34a91c6879f288428b8aee863f0c7c1e78ad90f1a2bda1e7c7770f062b5a18fcaf115a61dec57942ff85523dba176c8c7008e4c5a135c65908961daa12fc38b0689006e009801900c1005600d801500c107fe15082a91f0d07e699b82f6838f13546c34025809a210c242824b04be07e42608657004a0c7c2f682fd04d610f40ff4025908607e42608657038e0a2412f804d090a0194012826b8cae092c37b849724461ae4360903b248222aa0fcc1c704be210c12586f7009a121487c84a7094a16742c984b704d6017c01b82ff03f210f417642ff90860134242859d0b26198425484a5094e43e437b824b038e12dc135805f006e019412f81ff0ca241f417f847b09ba0f3c231846d0f062b542868a1a88db28b42868aee88c7137457f847d15e90f3e1e787810f22142c57943cf879e1df42858ad2879f142c56c42ff910637ec157901e83ff013402f8037038e0a241bd836b0892110c0ff81fc84d70a2408881f7148a11b4455844b08861abc35e81cb0e86109c1ac83cf18de080659e82ff15ba080413542ff8efa1e0c3bb8ae0838f210c0268485094e129424d81c706c600dc47a805f00c21eec084876d087a1124225844309ca16740fb8593096e41f409088ab044e008c35786bd043e1d0c21583cf130631bc23182fe89cb125c260857d244607ae36088aa838f071c25484a703d61392176c1f305d913960328317059508063c88781040109ae3be877515bd08063c58b0483d7071c12f884304961bdc026848521f2129c25284a9022207ac100859d0b26291423688ab08861abc35e835b0e863fea100c24b0982195c18d82fd087a49ea0f5c1f70982195c18d82f8838f097c02684851086125c0e381eb06f60dac21e84490896110c0ff81f7098215f432b88ab0d82488c012c02505f107fe026848521f2129c25284a9092e017c10080130b3a164c09f84ef030e1abc35e835b266507ae0e3825f1086092c0ff81ed03d61304032831f0cae0bf20ffc1c704be129487c84dd1086129c0ff806504d61674328847b20fa1392330c66110a91946125826f0bbe0bf2272c4e5152e11f454f44e58a160d5628b8a00863b0ddc36284ee84d7130427285ed1b6d07fe421824b0dee013424290f9094a12a424b810903ee07d481d846d098215f419d833d262a1e642118186838f097c421824b0dee013424290f904d6071c0c581ff05da11b42c990a709810bb6026806503fa0c741d282fd0f4a09d20ffc4a509ba129c1b5843d0896110c176835503fe07f41e7859d0b2612dc4558c6f0e921abc0e582ff08c62a642858aa888c71df43c18a8c85ff2a2c551877b154909ae24b826b0892110c09d426b892e032c94b825f1086092c37b83852076019413582f4838f097c25290f909ba210c0268485094e19440e382f90f4a195c23d84c10b2628a4176c36b08c6110c48641c79086092c37b804d090a0094235920505fe1a2417684c12076164c0e381fc8ca3097c25290f909ba210c0268485094e1944012847b05fe1a2417684c10b2628a60e38a6508fa299a17fc24b05fe179c1bd843d08921b0494084ee8ca3210c87c824b05f20bd486186570cc20dac21e844314d2298c8e38a6b06aa0f3c3c18c6e84bf210c12586f7009a121487c84a7094a12a48aa922d118e06cc99b81a709de194435786bd0d821b141c2903b00ca097c1d2839f2446471c2608743251a0b2c1e38f79084a28a4783933f12693cb6015904501013a46015912908fd38e695a80969b6f0c7c8254bef8b0a4ab2441cbef1d223e14441907f1b6d347e8da814301521fcc3f488a497df02ec5f788831b6e49cc68f4bef910636dc92684bb1a3e45d4019804d03ee017a441cf85005623c44414af9a34a1f6a441d30b1f1a2fbc71c8f2d032e) (ReplayFast.packedGroup 6 0x203e35886810d86172c180837506d20cec44d803704ea0b2c4af897b101e25c244dc681169d225e1ba837306d20ddc915488b80763022431c171059120ae4d183cb1359187e3ea80eb0aee133c636861e905327344e7877513a103ae01580eb08fd17462e8847a8f5b14cc474479d8f3a05140a48e7e8f3b3b540a78e728f3718f4406479988820f023c4c22b1b2a361c0a18da2841700dc10547878fb21f921efc3df05461e1a0ffc1ff1bd60a8c6d94787852236b227fc77509fd1d6617f83de84b316ec4bd420b84b2082a028c38100a11c8625384ba8e331c6483846e180564a1414790d487430e8425f46bb8dc21aec52946ed87de438450b46e18f121de452e46cf942e37541468dc68d9b14bc2a546c9832e4492360c4af0c5915f60048ad48743125c2be40d385321c8205cc3a101a602e235dc77514a90d6602b8c9084630d643c3877514b1082e10582308ceb12d430087988c7b12648d4463b8c76377c6cc463b8c763c2c0a98eda8c7705340a28f508b57171c2fe435994ae296c3be8a5e84830624898817e81730d6435780b8847b090411e455b807649121f7cd3507de2b847df43ef9f86156c6e683ef2516285a2add2551f8514e60c788b725a5123e0cb917b1cae2fba21bd2c522bd10be0299342883300ac8a8916e812b025490743ef9f7e3f0c4788f3f00220354026848509ce210c2eb9219075a3f1c63784b10cda18043a9858700de190c77c888107de1f3c3848ea487d3065c53240f1808e028402f8061266e03c4964423d847a008a1ccc5ab00450e562c89058871f1c743b4438982f61a7a1c3c5bb07d10cb603a90688647444c25e42bd8bae40b213fc49923f9096e208844d037e071486d80f5027907c61d48aea8257151c20c874881af41fc06b832302561ca4873869b0d324022095c039057a41fc25491cb1e2600e415e907f0952472c042814101ae0c8c0b581f110320a2419683871f5e0a24254807304b604ac0c5818f112a397212dc3b30a36128c64b84bd0d361a2418d8327201a402c90a845b1cba0b84556412b871208141d984a900e604ac3fb87c504b609fc14282d30bfe3ffc80584a30d12199c2b384be871314547c34387864600e415e907f0952472c042814101ae05ac40c8289065a14547d78f870b0a31fc3f888630fee1f1429081910766081412d827f050a0b4c24785ff0ac21d3c96e900a865b3d6428a90b71e663cac76c869b1a8a180c10283b31eaa0a1429088170fea04ac0cc8e2b03663422191d07f03e212a415a8fe68633285c8628edc862f30347b1426d841e1b0435d85b104d9095e36086ad09b507560cb818f1e31035e25491cb007241fc0f882bd060202ec03980d70e92422c3b9825703aa0c5c37086d9064626ac4e9838906310c8e36c86e513410c6621783cb105243a20eac25720fe07c401c82bd0e921a6c25491cb060201cc05d908b03aa0e543a487730e2e1d2c35786c90d5a1bb444d888b0cea18e430984bf0946164429c41d58e921dcc4d481d5133e1b9418bc7170e9507561ca86cf03a9095e83f81f100720af43a4869b0ee6206428a830104ae0c5c1918ac7131226dc4cd831913720e3c44d888b0cea18f44de879b09810c663a487ab0981095e83f81f100720af43a4869b0952472c84588190a2a0c6412b838707320e2c84c89a10f5a266a18cc7490ee60c044b2896912c61e7418c896d12c210dc3ac4257a0fe07c401c82bd0e921a6c3b984a92396422c0428515060205ac039882b134a0cb445989b90d9a225c45f82570f36431a12bc9b70ee626f43df84370e26164412b863b136a16bc2c684811362156c4a881bf0892027405780228903048424080228d9b0e3c376899b0d9a03744d748b38e9212a43d584be905741fc0f88039057a1d2434d84a90f6212fa3acc7130c7a095e3ac8675111622ca06bc4a904ae276c06b84bc84af00e4254881903e20af428a92e713460d2412b896b064a12f212bc30104ad203e10a888284af02ec12b892c869312a415a42578daa0e2c10a83491056203c12b40d7807220642548085064a25ac34c82bd0a2a220c06b89a3042a24b623d89d481af035c28b892c9a8b1644863408b82ee022a6a0c2c91031319629991f7186a06dc8c291ce8c431884251407b9fa201ec5708fd880f701ec7e84661a1f2460203dc07b11e23d2a03dc07b0cc23f8a362c8c90ff6058c02a8c2a8cc319847ef4651828a1942330d2191a81024642b92ae80f701ec758809120fe3762328c8b70f9a4982048c09100f63ac42ab81c90c720fbc78292610f9a319485243ef894a1fec297816300aa128c36286510cc21c8c95184870e820fba633c191028a42b49304c658c0e3e82585c19717dd01ee03d8d4094f71b8c8464a778152052c063407b9fa202ec478927300f516b625490e487e3129c92b43e9855e3cb203dcfd11bb23d2c0a7807b23423c1203dcdd91a8214bc7a583f11ca200bc0a7807b0f9a1f648cf8fdf000e48647f184b507d2025a1f8c4a501224a8425e84a30ca642ca1f7c5ad0c250fae080917287d30b847d043e5898e131409e408b895e0b1404543e187c20f941f883eb15950f961f08a8f07de29da1f0c3e507d20f8453d4ac7873e4262562c33b073e0e120f9c43f03e607121f6c3ed07b62b121efd09721210f361e683e707be))) (q (q (ReplayFast.packedGroup 6 0x11e23cec3f302d212745fa8bf3229e1f0405b83bb0e9a4a842c5923f03891c1624e88b28d3f3cc4888849d17ea2fcc36f870502821e7434f88b3a2d6466a382cf312222182479d85ff00561c1479a90a5224d226e793820b1e624444304830105f20bdc02393368e0b1c147938f311a0618345fa804d006e3cdc134848509d20832382d1111e611b7e76a86df1dae1c141478d9105163b4c14890831db91c163828eda912f12cc16d87530c95222e99b81c0905b015c2f2848690370b5c15c47bb8586085a382c7bb1da633ac90c8edf18d21c12407d14125091eee3dd928b1db91c1670b92550e0a36423e1c5df09c91eee67587bb24aa36423dec4a920b91eee67587bb24323b7a3ddc0290dbe3b5c8a18fc88e0b348c76a46e19b62045a36fc6df0d323b6a36fc4bd094a3b6236ec5b507ed1b0e147932f250915164998941061a24ea042c03b010914f62a2853c83df07bc60f464186a200f462243a388922fb20e9c6dd264904ce09981d286b71b7c1d1835a8bdf0014040408982fa02222e9c2890b9b16d407545cb83422d0c11a932a84f3180425a8278867f0a5469141a183420cfc31c86b910850d961708029052a224a19fc3650422379419f4365a1fa084219fc6b1042208d41b4837704de169c19384c100ca22fc2ce92d0864f09bc87f41a1864e08441ba837306d20ddc6f281a12432323a193c21121fa084415f86c30d6218542e98327046a0fec63b4327846a1ac41b4826f098249a42c881ca857f013418e848485370a6c0cb8191174244545c4429b974a31cc0c7911517cd09de3b087bc84e705140c78930842308446098b3b006e08d402687bb0979084611a928904b220b41084259846a439a108cc4f2516314410886c30d62309414b85d304b108d6193823504ee3144627827305120cfc6098c25053a0a6c5b783ef00760afc2f78c84867f08d4193827718a209cc14b8c2484ef0c9c407823584e609dc11a828b0d1a30da11ac277046a1a344414277846a09cc13b82a30522303a13bc23504e60d9460e4235846a420c346832704e64c845bc423584e608d403c85cc846b190413b827305120dd41b98369067e0ddc19d86e10bde172c11a46e184e60a241ba837306d20cfc1bb833b045a172e01d930f16f509de193827305120dd41b482770b9519061398289006e3214134832704e60a24990929f16f11736154930886cb0a2c61c432784e61a4c1b283270b9a2dec14b8b6a8b9b09cc3498327042243ca193c69304e60a241938c1d25962d4a193c36504e60a2419392cb166a0d94139829d1621172e36186b10676172c11743658d32145444183650d3209cc14b8c3686cb1a643498c8e864f47545b4427384e61a6413983270366225a193c7c304e61b8436186bf0d620dcc1b4881b0d321a4c34d86b90ed61c1419392cb0b9a323c64a8b05153a2a8454f86410f0229cc1908a88864f09cc34c8693191e09cc34c87c3064e2ea41708c36864f09cc19283270636206c370869906e61afc34d876b0d260d9436186b10b9a2c141b486b10e0a2ac455f8ac10f02325240dc2730d32225a1b2c03706c91f0e13986990dc2324a2f8d2a1004a12ea139c6e104e60dd458442738f862cec37085f10dc21f0c62b881b18a218045cc84b504e619ac62788430bae17a4323889b1102304c2dd860123c9206e3e1880f8d1a313a3e1c80f04e61b8435c85e90d1a1f0c5d78bab162e2ddc44d8b61172244f445947c38dc21ae434685e90bae09cc335888b16ee226c3e18c9926362dec60e84b5103630e23e1c6e10cd6258c5bf8c210b761f0c61f496385b612d4300864711021f3c109810d1f922da2445c6e10d721a342f485d704e619ac5ab8b5305b612d4300864712c62204588821311163f24597480f86ea0dcc1b483771086203c34a922a901f210c58b86e1260e210c1ba83730dc20bf45ab8b4f0d1a2d4c407896316222cd447488df165d258e99c8b34901f2d4c5ae86bf0d620dcc1b48b3f08ea1d1440748bf8d620da40e54863a2ea218c94f4811859625ba3e1c6e10cd620446918c988be34c1c62b92e5173109ce370827306d20dd413b88bf108509ce37088bf04e609a42f88b56857f00ec15f87c291d312a4959480f88b21ca455a45f18dc222fc2f786950d1a09cc19d8487243a17c440782bf11d1203e4078c508c7f184c25145f18cd61b8445f85f10d2a1a342438041049a0dd41b982fd0c7d258616d84b51c7118fe1b986bf0ed64c1c1888993131e265c410863f042638e45d58bb5172a1dd462d492d8eea1de455c48e997322dbc6918c2484e70dd41b4884304e522fe2f686b891673f245c8489b806e3022370c6e1113520ae5e582df2521203e03d86bf0d620dcc1b4833d067611d43a28c470e5220ac97d46e196ee1a043448c4f0d0a19ec40786810cd6323c47488bf049a24b44b086e105aa0c44410881f0f9e204c3ec88b28dc32ed45c6845f0dc1258619e8c4317e6117c617831510421f3c3849243178a1fec5ee492d86ea0dcc1b4837712c122fe340867b113622fc496496197062d845b38b6508be44945b6492d8d02220c3358681101e19ec6478b79175216ec4088c3691d323c463b48bf806e2fe2408cbcb10ea21f43ec88110fae22ce545927e901f1a044078689189d203e33d8681112e203c03a80470f65) (ReplayFast.packedGroup 6 0x39047258af51cd51476312851c956b057c558c0b115de2b5a556caf51f5d2aae16b91c495532bd471f4a6788ae299a078c03301e12a9e4098af51b812a9657a8cd890db1d0431648538426423a3e5c029004e39f2347c3b107661fec36f42b78a6649ac44d4261858249d2105c26103660adc34785c710da0ca4105904685270a4c88146c18cee12ac19685bf10a5112622490cd05f9154e3f48002812b1824257832d0cee01cc98e85530b7e176c3609139012a1f2a33ec6090d1e19f457185db0aa51a7e148869e90a70b1c90145538c1201d42558553227d1a1e30382d710a63aea334c6870b5e19a2550c20d20b5276e0bc821700e614bc1abc0b1007230d409c8aef038a259407780f922ae0d5c06f40cf89aa3a9a064c77b0f02276a001c0cf0006032254fc4e70aa92a762558ae90e822e5a548c2cd14092a2e20b82cc9513436c51283c094e7009c0a4808094c301048b647c980ea0be23cec2ad0f391cb639687c92605297e8028fcb0cde401a52dc36f18b917c62e385f094af059496d4a558866307a529d1cd21022c5251bc2a70d3d27560fd904c8e774b5439d449f893a127a4dac2b113a90bb617691768e5f0bb49414399828a0e622f8c60d0e5d08fe0d9823e87db0a3483b429b83160a6a176c2ed0be10f9e1f383ec8e3714a44da41ef82021c6a076c3a703dd02e607680b887b70f6c84947b1894a437a095c7b1025515ce2648572945712bc64d47dd804e1f7239dc68f0e75275601391f0939b126453049c5829e467a4dac4a517c5147e258851e8e3700bc824419983321b7a1e5c56d0381085611d83cb0429101e372871b080e1d1238ac6d90e2a1d0a4d8c6e309c10bee22682fa935b0ecc94949ab8b024aaa4c7c17124890e66005800920721f644c7422380460e64111820e85bb0dbc16e49a985c237021f1ca3707c628ea13dc6af04f5268e2a580dd0aa12366253869111b1263e0c792e08c6318c44c7815302a2361a4d0cc6f054a01ea4b0d0051f92401a1d5c66f0552258416d800120d50d1e1d58346933f05246e746318c62368a1a7cb8f00420d3a4c7c98f15fe376a4c7c6311b41258e03b8049181521ae26284da90a310fc21e80a28ac3451c2b048278a521542230ca2508c10d168c380a4842b1b5410a834488eb0e742078474901b1bdc125838488e710cc23947cb8c1219dc331479b89ae1364483478b8b0a053c080919f000e45e2345c68b1b7d1cbe345872f0c591d6615482d5226a180c0028001050240d4948421980620862382c2e11f3d08fe950823f26511bb6144929f07bf0f7c3ac8dc710d636e2341c6ed15320a9c7cb43df8eb20f7a320c521154916964b1878a8aa716fc19645078aa618f44bd422d845a23c467a44a18faa4afa1a3c23f074508b65918b1f0292334c0a086df252a054c679834706a208b467d8741058210ac214843b090e1a4c3488479074a0e9c28344878e821e6a116c48700561b7c2d28cf1045a133c23f88510fae4514677422d85660d4401e8bd901ce487c07684a1045916961a8803d0056129493f82a901d61f543e984cf0aee1e7c40190df17b2039c1388cf701fe006467e919719fe181461e82d30316065c0528cba890f0d4c36f8b23163e16d4677848709b2190467d85a52655190616086828b4b00ac14e8cf90d021a6434a8cfd19e233fc16b927f20621812243c5b506a200f45ec80e70c8203b4250434799a633cc25286df16462c7c6768347090e16ec67c8cfb0d1a1d04316851d8e0a18f2243c48719f60abc28e84cf01d5147615784a521be147467c83ad19fe03ac28584f30a1a16943368cfd0daf1e9488b800f18c5169657d8a2b048e2bf228ec2af19f21a0434c8cfd19e244f41384487894a1d0428e863d090d14762528b23163e1c14243c62d0d1a33e21a3cced19e62c8c58f8cd30b6a0d1c4c784cf0e0a03ac14482a1101a1a4c678434799e633b42da899f197600ac2528b21163a01ac67d847b055e481c07587d50f9a1f443eb84cf100e437c67b84b308320024020902f04361e94243838b0dae33f42eb83470c0209e428f85a5104e14743e5499f894a267c6788de5097a1a6423d499f8b6a33b415092bf01d61f542678577131e33ec23d8fc9113a33f24c7c4a516462c7c3a085530b7e33e2296c52d0e2e154a3cdc80d0e0a1e6a0a4c98f0292053c36f8cf5133e16742c98f0f1e2e02ec26e84d51e22486478a8753139221542aa499f898202ec26e84d513823c4428884630d022714521884293371804417498f829e052447886de92f716fc316496da1da2c3a4b5c6f90dee120a4b4c6bd0d561c9488e496586de0dac0e2496392c62a3c3ba8a8c92c71e043bd8aa68f172aac548878b155125060bb92b09267180c14b861890370a2c40d48cd895e472a45fc717119922ce14a83d88ae715cc93b45ed8bda409a325c43f038915763a98ebb0c96124c2eb855d09ce48d244dc53302711f06154827110ea21f43ec87d720c6000493f432b865616aa3dbc1630a5e232457781c48f3b0a8c1f7469f851208346d3929f1a1d083614782a9041a3ce21a9c0b3007a05ec1a884d701cd0836147820d05423c9c2e38f36841b0a9414782a105123ccc6818f310e8218bc888860d17ea3c9c180803711361a7c0b483f30f3a1abc1a9820d085610a413287b70776)) (q (ReplayFast.packedGroup 6 0x66e22b819a97eb49840c78bf48fe70a2c3f94c37997a4c8c6814c2f828a08b2616d3231a59265e3a98996984b06d444a4c2180da18048a3910695ab14bc0b18ab08b1f0ecc142c18f15aa1f6c8f38009000e163c142447d88fa187260ec14d04590aae1558fec9837170c650814b193d2cf6656803f1aa51e763ce85bb167930561f78a2702a63d1a28ec1790a3a085a609c03900e6057c8e58083092e0d5a607c0710a4248c2606c295040a44cc82d4c0b9fba0b847ce4bf1876a2282242d08d09091fce0c783d88cef0ac433b436586ca359a1c6c0a9005a0d0c0a5838d0fe61fa492c4bd186fe2fc25a6c8051e5506960d28b4c8beb17d487d85f68887110c1e14add85c2349255ac573091741d42454a41824213bc29a81389347001c04b4249a3b20922489c19917a10d966978d210c0e0d92391d22120590f0e1e18723134520562368a488aa7154c40a473d8a662ad212bc35105822fa40b08add1482095c48983bb0e7a10a216fcfc905be299256ec35115b9023e1a8834f1f4a2bbc2de808f070909b6421804d04d9227e44f87cd25b130263948fcc8c3f0abc30f4bf982aa0e1a436ce4105ae39aa250c2a521c50c1e2dd8307094102e605c886c97ef0aa4021807c97eb40f45324bf390fe02625f6c8df1ae521fe16a82db1b9121ae43f8a990d9d03868ab886b01c10d661ac812126190e5e1cb915a80871f5402187cc97cf16d47484be58b761f0230fc5bb0c3d2f8e16a82db1f612eae1708dbc949b12149528a4c806300c45d54bdd81fe20f227ec0a9029613f25a7c163169d187e30f905a97b748646e940438f3e221c3ec8042961f059c29784ad23fe154439a8b0e978b05a42978bc497b30aa48f04b21964223225ebc2d526252f4665e819119752f262c288ac96df2dbc3ef4bc5978a232246bc02b032e0a9422b815300fa1f4c40188d6978b2bbc0978b86964314bc03b803d02c62bbc59048ad896614840a388ac978709a402e48ad915a2f5a5d5c5bb185a47325d4c60114a52e5626a8386969f43645778bf703892cf660d91cc905720ac43a80091829132e26484cb02792b2690c8de8908b2b244224acf99ca04046874acb8bbe2e52396c6d30e592b263b2855914c9279e560802722761ffa4d6c12117ca039a4bdc15113cd25b64b28c1e8ccb126433245af89661d6221cc5af09010e460c78bd686cf136426b896c847748647eb4043855219bc30082db096a1f041d590630eca29941c8864704761684021843906cd0fae01383ea84f329943f1827891ab3b0c0a48dec8e3f0b5c14786c311a91bc614c89ac8d0f02a44e24649a32242ac930438f871e1da438f84a28b47151c317453d81fe0172229c0710ce212c4343424f8a7a25ea0cdc2a5159101a616d867109621d4c03482a1257e41b43ea87cd04a2093c3cf88870fb20c4c37d864914ca114c37885a30bb2066c1b34ac9a1a6416a1cbd2cd220d08be36c822f072d26e616a8fbc93471c94839899b80ee128a484c6a121dd16ce64b89b8890f0a9c4844095812a16ca066c0cd090d225e5a78f5a80a30dd4028455d89621572341c6150d052116036899a890f05ec24346418522190210ac38b04291bee338889684f301b413c405186fe0142118c6fb0461099e03b8c64845f03a41c98267045d152e2a589a325d913c635e907b09e11dfe017802b193d06a63bf81a926761e4c4ee4397908a0e5c11749d780262f6a1e8c3d113ae1e443c189dc93b324844bf850f12ed275e4eb878113b12af652d929c957720b45644a4d81ee008a525ca4f149a1dd452549b991ce4bd483940c9967a032499e89b8925b2aec4968abc8d77113454443f58d7625121f3c6f907e90f4e0d48b3c87a326dc4dc877d13790f361e683d107ce2b2c1e98ace879b113c1e683d095bb02c401e8add01cd2b268128ac909090e762148427073a1ba2392c72507852e9601c815f26212e86226920e973304140714b95905a1992445c88b013d22b63ff87fd0fe21f644564b91806a1032136c0351721007e00f826c972316bc2064b8f832e24125c6c04108312e2622b8866970700cc52b4b7b832e47725bcc23d04e904661a0833b06ee0da408c4b778b0a242a5b7c80317dd23de23b89508333065c0cc4677804e47aa2d9c5b30ced06b60d688f6963b2c749484a6b88be0c4c8c781e4881b01dc206466594d619925b6c4dd038e24f25b5c29d16d30aa46924b67829e3a52361c7cf10261b0a484c72912112d960a78ec096a7054c5a94b5d829e3b0a5a9c14f1d712d3e0a98fea83f307e48384ac7854a0a3c7d1443b89562f0a215c4d923350f1e3a0817b05820d44214842b08760f1a33cc4ab0cf22b1a436c01324b91836306886c967f181c5e44b3b9036371a597ce370366346a590d12103891896126830d2556018a00ec1670a5e12b41f985510c4a00748df4b1d8fc20b549a54b0fa48e46fa57fc2d51de90a361468ad68c233f348418f7284ef184413b4afd9cb606cc6a84afb89aa337a56bc18f0766051c949486d8a62128a360c2c117a118462988611094519f65558dc08aff0e0c1be81bd0afd19de25586090cee19f41968ae30d8216fc4364ad58fe2204c949427f8a5222e42568073241205e43cd827e958f182489b40958c1219dc57180949583115c5c94abf94ce01ec22d83ee9573) (ReplayFast.packedGroup 6 0xf3463742ab873a17a41ce82ab006e129431c8d7d0c0215544218bc30bba0eb42738d810b1217ac6bc88ab096201bc35e852b1ada184c4cd45eb85560e741d68d810b1243f46ba845f108617742aa8d7d16c62d8425281c90c72162c2748d7305f20b5c14888ff155e29c49048477082a2732155c39d055617a62aa804d17a50aae1ce88430bba00dc5e1855521fa12940e486390bd20b6c2f588ab0d7a14ac17c8613094601dc85d82aa8bd70b6c2ee85d7094a18e42c583fb0bd618fc3e489010a2223fa31fc66b05b612d431c92090bfe191c44487e314ca062c3fc88d08bd30e7442185dd006e2f0c2aa90fd094a18e400885e911561af4295863e8bd30eb403d85890022177425286390b1648241fd85eb05f236f430982e10e2e1c7449645cf8b2e1cca1cecd7b21fa00dc0e486390aaa210c2e782f915c2120403b801121760b6c155c8eb032e0aaa14bc8ff0a0a144c28888fd11b61754480428789fa0a5c1438397a51632c2143c287193a12d46598ca9194a0a8c33782db19620eb45708cb7195e117c5bd4287850e3272155c18f1b2d0a1e2f484b50d26072465291b9195e065c2c28cb1075a329c65b860705c208141ec8099072e0a2415587db194232ac40986c507ee1d040b4828707620e722c7c1470b1d17a664e84a519621a641d685e90c2f072431c8cb3195e32dc33687530c2e1b146108ca08c2f072408a8c9f0202238c1c78a2e8bd332c42b1c69907f50a5e27e82970fe6158c6ba8d710bd21a341fd8d790962210c1d685d71b0219c440d8d728bd3158c6b88d7517da35f22b1c7f3096a17a434683fb0ac6210c1d685d70c2e1bb41f487db0fc2204c4438af50df6372a376cdf51b8619c440d46179b7621346da45638d1a0fec25a8dd1032e16142aa83ad09ce01ec3a9856310d21f8c5d580988bd31fcc2f482db096a210c1d685d70c2e1bb46ff86710ee921361f491ab0df51dd625a8b3a8ddb180433786471102084c58a461785b612d46dc8dbb0c0219bc3238889104a1bb430245e9896a1fcc25281c90c7237546d7855510860eb427385d700f616ec2c485191b06185c2c584bf0bd20be46de82e1156d185e6e886c51842364a28cc66d0b1216ec300810109aa3ea4427884d0aee221c42e86170c861dd428c47f39af618e443b8a4d14a6220c02692a5172236643f98dc494a700d4252821116e200442aa8843254a1204294920907f610ac310915e949b12d425281c90c72220c6c58dd30202135416d8555108614742eb8d9900ee14bc2518bdf1dca37141bf92531422206c261866b07f613ba43bc639009a4a9443b8b911106374c6fb8d99031e0b7a43bc8831b16374c6fb84d519210a5e2528297056a35ea3cec52f169d1e1e2c588268b4700d42aa8843009a43fc87a8ae103d707ac81345538aaa210c9528ae109010ae60b18550852f129415a84a51a9a12d425288831bee371442184bd05c20a5c2eb866b057114760c781ef0f0e0262149c1510686154c14944fd949a093c28e84fd24aa342227eca4d049e14742d184fd1c8e05ac31c84dd023638fc17c82d7131513f627e803b11d2420c84381590512495425a8d3705b616b46a98d4319ea34a46a78601181d13f692a816b19be495427e84a90f3a4c9c25e866b10ee34da3cec4fd24aa05ac254928b097a19ac34a879d10ef13545d48d528f3b3f340678c090f3913f668d816b095245d48b281710b5a3dcc7478f831efa13f477145a3949a0d2428ec24f149a368c28e90f9195914762d18dcf0a3a4a2c6f5451d995a19bc1b1851c8b4718e434c8763251643446f78deb1bce071c26e866d0ea62bcc42a8555195914763008db3038e294a127ca4d11e22aac92a85a3007205e408c824f10ee32f2127c96b095a01cc346851d241a093c2514877869249542d18d0505b605e41d684ad00e621dc0cf8ad50dbe2b0c45fc58b0f6222fc4134877869249542d18d0505b605e41d6887713b61b7c561cd1318c6342a43bc3fb0f6219ac2678c768b47495465e83ad24aa0d2464a8d051586067c43b868d241a0b0c8b185c70b4521de64b887695870b6c256863900e60e3c649868d0c72344c68586710ea62b0a649cc93192f19c43378f68992b0eb42c583fb241a19ac6828c93033e21de68782db1a26341c51b845910ee06aa649ccd509aa31da648c66f1751323e3d888270dc6321684682fa98ef34046878ba91a092aae555928b1b4d2b0e17c8ac2955735bc6368d9f194618041d68dab0ce20b6c25a88430bae2aaa636c4a505692aae32388811112204c3f1906300122aac6ce43138ce20c4a17dc2fb0af529366368a4d1ead31ce02f92a501a129366368d5118da18e46f4816b149931b64788da51a1a319683f927298c7160c1cb4c21896a160c6104a4d895201cc019804d22ca2932192c4a900664a7c25e832521fd0bee17d857898bb117c38f4c5ba54a2e42559c4771565315e79a8f2f00d23cf2628c4ad18a130261f78c0900f531462978c50818b077c62a80c4811f05840474c218a423082628c1670aa1313e0a08aef21912f2e0c7915c908b1f64422482b85aa20ac5e54c47998a0b6c6a540f781ee4c32622cee5094521b643682db05aa3eea4a1c9430a062472052cc230149310e2ef91170a1213ba61fcbeb1a8530f600c804122fa226a61cd3231a5d))))) (q (q (q (ReplayFast.packedGroup 6 0x19c59e41499bca00fc802406780ce07ec882802509790316062827918da052412781fd051609ec01584b51a0a3d1c30082af0b76210c1d685d700f619b430c887510f221f442c884b0fae190c8e680810ea6133c0a087b11e85052612781cd0b32483487c859902de129425a8639029212e4335861f06c909e606288f10c72168c686415d985a34ea0a4c02b02910316062824f02ba09e447887cb1cfa3a045de8bbb17ee3a2434683fb1d0a01a41d68e8a851b3a347498bc1177e2fda13cc24f018a057447881fd04f20a2e34683fb05160eb49918c5685170cfc797427984f209ee5f293231e7109e67a3820989aa49c20fecf2926463c9a0e6c5992631057663680c48293345c6908b31165a2fda062c0c511e2343206dc59920cd031612780c511e23d149918f36818b220c06280db029212ac3a0843b05761a4c1fb86e70ba10526127802911e20c5c7438f63094a135423f8601055e213c2bb832281b7031444180db0956353206dc24f01b63a1c7b18f5109aa2fe206dc63902ba14bc2cc84a5244e480437184e1098e0f9413d9233088e11c434d859b0baa1efa062c883049e03140a480db0dbe3a1c8dc83370399036e15d8741095611ac0ba872b084e25a421081fd0222036c37491e28293093c4788e871ec613540a48386839b245c7af40c59106093c47886df018a46e47438f51071a3d7a062ce871ec618ec5ca40b785620202041c50d0a0a2462016c4fd0416098425681c90be200b40b3852f0106085c4ed8c3515de162c413840b1121020e14381c9022a08240b3863904f202dc17c808319b2237c1458ce50316498c52b408385b6059c08084d513ca3244062818b039a2e143a68a0f00260ffc04140c585b6299414587df1a5e200c34683f3058a28542c080c513f502de0e4811502ce12b41ae828d053e062c0cb874d19c202dc2c587b11362209a14fc28b19b10a362978167095a01cc2fa84d51922285c146819701aa162c00e84a2851b0a2c693427982ce18e466d81011a4a0b8417c89e50516065c0e782791a710a2e0b383d90c2e0a241d88ba7002647d2104c5fd0c72345c17c820884f3162c509420985b6248a062c30b03cd00b613085f1005a031410b8289041209e4045828b031e33ec46f8cee85170f6416f8d2e84f3085c14480d704f20a2c0cb8cf70a52162c51582c885170f64677427985b6085c14480d70c72063c1ec8d2708ae0be429c4209842e0a2406b8cf1031e0f6469240c5842e0a2406b8b311a2e2cb467682db031e29943ed87e10426204c3cf8887018a0f240458d211a2a19bc8e086050eca3124138827904121c4436890f0818b345c676818f14ca1f6c40987f11a322b5c68a402d869200b406281c9022a0a341458cd3031e29943ed881315490a2e16d817d0c72040414f84d5192233ec16282f919de0a2c4fd429f8392063c0a189e108922792146c4b519e2336c56e851c818b12d468b8cd719da0b6c28e402d869218fc25a8639005a0fbc66e8cf3188e1472016c29f020200b429584d5052633ba016c34302a200b40808cf1051a03141c68d3d157e49bc69c429f99b6334c14f818f07b2336231fc5fd1a32345c2958cec8c2f12d430382e1040a4d3c04c435d895a0d7437286eb173917f60808cd68beb04044bd45f1a4aa09822a9c45705b614ac28992988a730f240e4818f129611cc4c4428d9f521fac0f7426184c20a3431c8ccb007601cc2a9428d8a7214540cf828d02ce458c69d8d471a5a358422b91db103e3102146c19f1a76351c67c818f14ca1f6c3f88813051a34b2295c457031e051c2954539807601cc31c85528a57286c532441b8b0a14e2130c261083614ac66545e1820232e2295c63911064a6c83f8e1d1c1e07bc3f687c51571106e130841b110634ec2958d2d095a01cc14583d9032e063c6ac84c919f114ae6b082df1922065c0c784cf1ab233e42c591fe8993162c00e9208883701cc31c80330aa503160c780a901890ab60cb8b6f07d109866f28261064a332a130c325050e106c0e480d7022a098444142878836035c867426188f6035c6b08601050e0a241308d46850f338c6a38b0502020ab45034261896a33e42c78d2c841713f40e48639050e2dd46bb8b73055614ac25389a90c2e171c3468cad006e09a42fb85fd0416373c17c863f0be249bc38086ff1bce065c2c283e90fbe200c25c805d0aaa17842fa87ab01fe03cc81083850992098462781e08c7f18e41058dcf0b8e1a3413485fd039237bc074845f0ce243ac559452b850e35dc6f5852b1b9e32b433782db0c0212d442185d70c8e220444488130fc6418c004867c8c2f0a1c6f4452b850e0aac87e8cac85570a1c6bb84fd1b660aac6e7852b0c2e379c1f48aa70fb5185e6bb8dcf1b6612d4656926f1bde19c442185d710363702295cdb31bd632b464882df038e063c1368d94855737941438db31aee13f40e48de90d320aac656851984de1554193806501e613bc01a86af2042169a155cdeb096a32b434c84c10b2237bc2aa8843064e139c2eb80350a32361a143c4fd050e0aac945852a8bd31a443ab42ab8bd20aac64e45e9855612942f48ae10a5612f41d6866b196632a46578cb70c020b6c90883e88bd30aac25285e90a561a641d686168bd701dc2978b21223e1fea2f4c5630a570aac658439d8402) (q (ReplayFast.packedGroup 6 0x234196820b094a0c8c014801104224ce41fb858b0a52128c45c806d028205140a987b107de3ba41b380b115de16c4573804b172101b60148011065a0fdc29484a5094618041918035011a082c8d187d50f9a15dc3ec842100da133c38d915f144e1c9c23e406d896a468c3e687d903261f4c401860100da20bc81c87d5110e4ce40148e910b7216dc1fd866b23163ba40c791e70a46149404c8007008a0b8c093833510821a9c41b8833076e040c22a81de884312d431c87fb02c602c40d18c3d00450fde046832d04164ce430084a5005212d403683f7028205140a983ef08423dac2dd82af240e49c43ea87cd099e15dc417861d0a363222210c029002a02345e28ee887ef0054014832d011a082c99c84a50c020fdc7b5863908423e6c3288ee8884312942f543f7a3461f4c40187d50aee16ec15783870c3a133c282850d22fe1c9c5cb8bcb032e3bf2196c08d041600a4196432380520c8c65443e3a10600b21f0c98b022e249a000c00105fb04042474117a4a60bf41bd836b022d0f66045873c871b1eec01643899aa645d40a0815f02ee3c4c2a98a1686cb220444488870f9e209491291df00fd0d8617c83df10210d760bc9174866f3dd419f8f9a86570be4508432989522b5209cc15f016204e4392890283d73d1c99c8f2e819b1a547b840c58ca233ba014c029019a0cac19480c503d634b467193391a46053c26a8d6106c23a4434986dc805303341958029065203140f586990e760fec1ab933919ca2be419b435799b21e2c69540cd86560ca4062835716a234b4691933905120d846b0869301990d5e1958029065203140f58015011a1a6494583fb06ae4ce46ad92ef0ca2285c5e28cfa86af12940468d2b0ca233bc5e28ad48667475c3e6432b86560ca41994337865203140f584b51a5e339417089a313890cce6a8928b1aa50cae0628329267234a2194d0fd00510c2e0a982b10e521e9a014c0c5061600a468d833f1a5100a606281eb002a0574194869904de1304032858101fe00a46f2833f1f5d00a606281eb0052481c33a87d10fa6212c4018fa917963a641368eec86530cfc7d6431789aa24f20aec88304de01942aa832701e600d4810880502ba2f9c934430b98da0314441830b067e34b2185c883018a07ac18b8de515c20c2a18bc0c5110600a431c92070cea1f444258fa90b463a72185cfb92022065c45942aba22210ac1c4424986520cbc21e824883d707ac0628079011a01a400a869321fa34349068263265a0cac19941eb818a01e40468069002a43f468793391a05073626a8e7682bb135474740db8a66288c59c40c5811a031428a820a818b036c1a480c481b70314046802d1aa2035c00a9272818b0234155406782c20eec57787ad259e28a48fd4015818a019c00a81c9011a13f469b93231a5103162cc80c5241a019c00a81c9011a057427e4067802a031494580db1aa1005631c81c9011a13f403c8067002a0c2a062c1c9011a031403c84fc818b072404681eb018a13f461c8d3d1ac207346a9430b86c600dc02f41eb818a07ac0e4808d09fa00ac19b830b011a072418b84fc866f02340e484fd0056005419b8b4b16922fda19bc015011a072427e802b0cea3e6a185d27f0faa1f34443830a83d70724046803f09f903160e4808d00ce0d8c04681c900ce00dc00a863900bf01342aa884321fe07ac02f40158b5a0cdc2c9920d018a0234105801518590d0e3008bd4866f023410580c5002a4c8c0158d2f166e2ccc5fb40c5866e164c046820b002a48340624337811a082c2c98015018a4c64191432d9f9a4ce47cc43239a7a0c5e99c8d24802b02340e485ad00290c2e25a88448293057c0a442bb989e18c214fc3e107c50a2e0a686f084f70c044544279860221aa127c49d14d101461b680508467129c83441fd894e0cb20a4c07706ad042e3138620818b34ec01f91091ac100560348037018a0b6c2c9810b04d2118c47a84bb002a08cc01289930a222632085c6390602164c01b804d21fe1554421888d0976434496784ed094e1a742ca86b9205503162e5806906c6013401b86390b2643f42aa884321fe223487290d1259e13b481584a70b2a1a72034c20b018a019c0858069029237940fe41499e5600a40a486990a323422085c067018a01a4105928b021507f67a081fba6463cca085cf2b0052042c0a4cbfb17fe3d645fb8f4082171a64684826f0aaa1304193806509da15ac2c880351eba137481b8a45204246b418f4069818a3d5c033c0c500ce042c0fd81fd0416093c01482791a9e0524034920d0b3a355a13cc2a120b61f542bb8fc9110e118c13c928b108640342eb86fa84f34a2c7ff424f982e30640158bf725163e1a0fec0c500ce042c0fd820b1a6e118c03d928b1f9a19b40fe41fb9f96093c7e5820b11064afc7fe8c7518f21f540218843110e40142eb88d90df64022085c067018a164c0fd82790216082c015920d0291042e16d8593097600944c685050a26262c491810b09b909e60fd8067018a34dc868928b0cd6082c0fecf731f9a180415785bb0c3221e442590f9019e47320fdc0c503f607f4127cc2d196107f60fe85930c72220c150905b0faa15dc390896083fb43e42c98721038e220c6488df683f7019c0628fca829334dc6a98b4516822fda033c0c50416052494586990982) (ReplayFast.packedGroup 6 0x3a9c755868d07f503260158049008a00a431c82e11d2a3e6426a814f05fa3e6c2c5920d1815022e75193231b1d01b674d93231b11012602286150052005431c808d009200e404580c905f2038404d82db01fa063c4a581bf08e601b44c4858114ce1a4486340fd8c72023417c82db095e3c1c22b898908ee1a4425e409b896a0fbc7cc8efb1032184430382e10766063c0a38289040a446c04d8193102d038603c808d0719032602288cd0091023e5d2815f20fe022c257917507b202c40af80390292038492f812f027101260228029002a18e4046808f05b6082c9918bf505f2012477684a701923bac3a0817b0f0e06fc0bb8eee81932fd499182db033619c47788ef70b2e4832024c08f011a082c99182db008a00a400a8077016203240b08537026e03f401a81030a5e1fec46483f315de162c09781c501be0dfc1c18049044610141554103811a00540148045011e0b6c1059323019214dc07e8161026e30c412b826c81fb18e417c8d2907e6165c2c587691a66265c69540c98c72023417c932305b6129c07e803515aa4c8c16d8ac71f46416c22b815303361f543e9866b009a1e7c40184b901920c3a07ecd291a4e058c0a9893681931604312408f808a00a400a808d011e00d410581f50192129c108874102f61e1c0df810305820d441e3834f0b7a26b421483bd01fa428a081c1030ca20cda108c4b51f323bec170818f06664982064c211011a02c40b08ae70192312c12b82668193129c0b0852f11920fcc3a08aef0b2e162c03d825b08f22bac06442679f320cfc7b941f5811a082c01483ef25de07d47cc8ee90ca22b847cd41f5811a082c01483ef25de01142538ad51f31040e770833f1dd101b6036898d0b222afa047c029008a017e9458d3a808b00a431c808d00be0b6c022808f00f2040c130802d0076067c50b845704ce09c413482f922ea01844c4883d009207d2138c0150052017c16d8045011e040c03c808d005a067c50b845704ce01cc5678ce50a56054467d82ad05c6356a133c19f0c7202340bc82f922ea099a0f0c1e113b5099e50b808d065214e467d4103808a017c16d8029002a18e4046810309ba049c7604103811e01141c4805e811f011402f808d04164c8c0478e9f01bb040c384408f80be023406e820b17ea4c8c02282671de64c8c29788c902c6032c0c58a650fb61f3c82d8289094234bc61d808e84cf017c04680dd04162fd402282db04ce3b9c15092bf1e3a1f543cf83ad1e46117c18942679192062c53287db0f9e0bfc82d4103938a1f34003934c81bb011402f808d04164c8c7d7406d931a26242c88476808b017c16d8029002a18e4046806d00f20374016819f008a040c94d8ae105f206fc06a8177832e252a081c05f00da023406e804500f200b483f819f00760b6c25a8cdd0a3a46ec67940458cde180416d84b508ae0a9c5f591dd1042207c0cb819504261f6442c861b035609c483183430eca16dc022875b10e2176206ec06d002a03749398102824f040426a83e08207017c06e84dd05b600a400a8639011a045466f810109aa0caa06ec06d00be19bc30082db005212d431c808d0952049c94f9175051205040af817705f203744c584d109a6040c7838c5f18c23e8c0c791db10560a1489283b510ea16dc22f88a682070b6c04684570a72495478840dd82ee057c05d907b210a2c0406e83c5124626544c2898702060f5c387872d1e0e3e8c22f927c824f19bc16d812705be299468d87e112821e7c61f41278316063c0cb8cf523f2353a036c05f0cde180416d84b5011a082c015810d0f820aa41d5819b10460d943ea85b906861d943cf85a10e1a1814437405f805201b402f8d3d24aa3f6a02fc06d002a017c939806d00be049c0148079011a00b40cf83ef04c2004466d810102a2099c69c82e319e2063c0f787e910020eb455f81de85c7162c0cf84ad02ce0a3658788be84cf00a403c808d005a067c1f7821782a2135401782fc824f017c0368029002a49cc69b405f8c0201b403c8029096a023402f8127005a05e410b819f05120fbc0f091751a4a163c67841e1895a099a093c06d0c0200a425a8127253e45d4144815f02ee0fbc77d858f1f31064e3fa9236824f00a469b405fa0fe00a401c86391a6e495402f406d8052004425a808d06460cb4252820b005601b40938ead09aa053c38489c505fa1f540038fd5110e210c904916d07f6175c2ff818b0cd64af4321412780da0234196820b094a00a40088639024e162c29484a3032605040a987b10aa20fbc38b86e30e72423424f4193865a049c046820b00da468c3e887e90faa15dc99c802903c20eb40c98ee903de3a520f0c0291f39064e294858b094a18e403d92c307de05a48c4873f190a1ec2093c08d04164ce4036802916ce01b4046820b0052468c3e98803024e1354754819722fd049e014808d041601b48d187d31006078499c832324e2064c09341e19fa62c2c75541939f3616140cb8bdd03c1049e036808d041600ac014828d05fa3dd2036c08d065a082c1918029042200540368c53024e14a40c987db0f9e49848d1905b1e020a2460a808f04d9064e0148011065a049c29484a5094601b41918035096a1084780818f0e0a0262093c06d011a0cb41058323005200547ea86511e0214bc464816315de071407d855480db))) (q (q (ReplayFast.packedGroup 6 0x1a142c8876111da46641d04211a0220aa44398fb483f72b240bbcae102ed0716147887282ef05dc08a81c518e2338a0e2c10109aa249c3e1877f1ab2135417e814f196105de0bb9219038a3b1c6c586511cf107160fd8a9f038907ee78c80a9138a37c20e2c4d5005e161425982fd05ce053c6cc4177a43205dc03b84a50a5e128c00d8301011a210c07291970cba05a413c82cd14ce11dc53782d51d3905de00d808d09aa01dc252852f09460c0442180e5232e193c0b484b904f20b3453384770a862a0a072c55500aa04848d98a40803700540728177003607146328d3e83d7162c45c41c583f6039400d84ad038a162c48a41c5838a07aa104c4ad02ce08242c5828c8413059c08a84ad0b161ec43c387390dc61c0c84684f883f705dc00d81c501ca07ec0bc81931a7507ee0bb81c519b600bc26a81fb1a7233c40a182fc83f7071400d80e5011a059c0f581f59886445c02a84cb185629020f5c1771a7507160728c65003705dc00d8ca902ee006c00a8bdb1bad05de0e28177002a0c941a48d62838b05dc072801b002a31b46fc419b894a05ec1a986c70f0d064e3e186d6805b129403b852f02c623243fd8aef038a04bc1c1879b005a038c5cb8597080d05de072815d8d124caa0a4c58b094a00b207ec101193d039600d801501ca03f46eb8d3f009200549398d3e81fb039400d80fd0f7a3f2a07ecbdb1951039600d801501ca03f41928dec81fb2bc456480e5995a2bc407040c9893248e200dc01b019203947ed801524323f82072c01b1a7a032600d801501921294636931f2039032600d90051aa6005490c900a805b14bc03b879b0a99006e00a80e50036004407e84a5005a498432887d10fa61fa440181ef01923f4c7ee81398b164824093c8430c9e12e2064c4a5002a08ec2c583fb075a245403d8eaf0b12210c01a8bcb0bba17b429e402d81ca006c07e801501923f742528011011a3bfc421852f0946193c1fd802d1fa61e2c75540c981ca4864093801b002a3c0c072801b01fa14bc00a8c59094a00442e5802b1086155425183ad0bba17fc03d81390b160fec274866b139a0c2c064413981ca006c07e84a5002a02347eb85eb0f163aba093c0e50036005490c8f031ef649c426a826d1d5d03f67e59219002a3f3a00dc0e5002a006c2528ae1263e31b480985a30f163b3200dc0e5003605140c792610fa6200c8bf927121fa057200dc0e50b96006c344931f09821264571921921fa2c14441847b24e21354285850d1d7e3c444e9892b020e043c026906f0f420ba43348b908037005400d9006808743f45828e908037023400a90fd0d3213042c0826f00ca3af400d91fb1e2a03fc137869900f2010c9538b5d031603b4451809681cb005407e865101ca34fc69b8d3b1a72040e34083fa81cb03f493087d310060514328818f002a45fc74892710b6a0394081868907f6356468e826315ed040e6ae85631ac5039607e818f24c21f4c401814522fe49c407080e51a3503f607e8103024e31c469d412780561a241fd8127027233e41168cf70f4a065c2598a6082731a241fd808d005a04e4344826307f6023401687a515ee0d5c02085b5053a106407584d519c1049e34483fb024e33e46768cf70f4a0abc5c64127811a1a241fd802d024e04e6671878b1ab1049e1fd808d005a1e941ab8041053a106468e820919c1040e69b80fd0b9603940818cf481cb34a46a8829d0b96098c3448ebd0bbe445c3d28af70d2e17ec00c800f0b6a091c2e480e901d6039457d41039aa21a244b585df0f4a010468d8d29055e49c42dd86030832133c1dc8c0d1a9e133412682d315ee17ec44786db0c1d03f600a80e11a7e00540468cfd1ac61a641fd802d01e735743c58ce681c300546aa40dd891a21ec93c40c982d20fba04dccdf0b16338204bd0ad00fd022e27184de80d304046734067894a2b52021c035016201dc137869920ae43dc4b18067059e0922016c3fb0d8900a63e985050a1a48ea00ac08d002a00b427e807900d2010c014808b26462a843e687d920c6010479b808d09fa0d7c0fd408b805a0054021928b1a1900a600a802d0052023427e807900d2010c0458f41009a15545e98f44811730dc6824043805a023427e8029002a010c04582db096a210c2eb932315421f5444383431e71022e00a8029005a02340f584fc808734145928b291a1e010c550406d8d1a09a441e85ab01e64082024d175007201cc92a804d18e501160268c5a805b0234022806d00f20f8c036802d05b6012401480150c72023426e812724e6337a036c02d00920234105932317ea0374739802d011a082c06e932305b601240228cd91d32025c74b83f30b02165c2c5808b00da19c41f487e10fbe221c432855c812f4c8c16d819b0ce23a741d68ea2805b01140148015011a025c10580c901360984016868d0b8e458c161819f0c5e1a2c2a38549045e11dc55f8ad08137185469b80330d46026a064c08d012e082c02480450c2a00a40648ea7019e34dc7cc81011706184414983ee819302341058045005a059c8b14097809200a407080fd0192025a07ec145029e39d2070c0c9012e032431c8029011a0be402480450282054c0a783ef1d2a3a9c1f98d230b2e162c144807b161a265c75440978092011401484b523461f343ec80970132001c0cb89c51d52) (ReplayFast.packedGroup 6 0xe944eb83df141227d45058a0d0d96065427f40998106006c00a80991bfa3b3c06280dd8d0e3c82062cecf1bfa053c0e780c508be408a04cc08300360054081824d02f2006c22f8083002a04040f9826f04ee0aa438480270faa1f343e887c50fb21fa4063818f01ba22148b980990926133c1848436818f009c15480151e4a1ce48af84cf018e002c8e18ef484ef020c00a82719c020eb46fc426f802a020c12d82678f161a1c78d425b802a07cc0808d9b083637ca126c083003600540bc81030106006c00a810103e6049438487d3100608ee93281df031e3c941d68f1e824b00540f981011b36063c0ef87ff0ffa1fc43ec812517e508be0f981f503be1ffc3fe87cf17b2366c45b8df283eb063c0cb8f1a83e7053c0a18d9a82071294041801b002a14bc0b481790206117c0e78e010f16406c0eac58b191d073e25285ce82f349e46c6813f8eb23a82081c08300360404062814f020504662c587870e72079c17d410386020234492811710fe2622062c1691275026e22b81ce8107020c081801b06020314254813f018a075404181030136006c08c8a6720fe354434089b71aae19cc6a94119807212a403986850b2209dc0bc811904fd075604184a900e6426c4218555097a159432784a2818b020c081809b0036023406241cf860207d209fd0a108ed047e180827911f1031618080c504f60b441ca8a6723610316062811f027e03246a8413f892e126c18088430aaa013497486f70bca13b43858385057604fc0c2839514ce432a09fc7670932125c05881b7027e036c25b8666823f03140f981cf142e115c01e83011086155402692190dee1794276870b2142047c3a48477203e07540c290c92662442c52541f3818a0c040f981d12142299c47d41f38602210c02692190e16428408f874914ce11dc80481d5030a432449d41d5860245a413c82cd0cb61692062c301094a162c13c82cd018a0f7453340c5894a42848d840838136020c11780c51a9e05e40c98d58818b020c11781030136006c2c28197018a285c4568cfb02be064c6b040c5810608bc04d810303e6006a041c0c50206026c00d830104f60b440ea823b195e03546ad8d1d02a601fc22b927101061f4a11dc301011a065c4a481bf2182019c4ba84571a85075600d830102060b4413d855524320c740ea8ffd243216140cb8fe704762b22062c103018a285c04d801b011a09341178d5b182616140cb88ad19f508be254822f0135093608180c5142e006c1268d5b11ae32ca126c103142e006c180855524320c7413c82cd03aa3ffc6f58585032e08ee5c490ab20b5031604d81030036031411d81f389520234609824d052207cc0c9891502f216046a78d43121633d2126ccef1a56349c124c18f179107ce6ac82d50c0607cc67c423b895208be8ba81790335031600d8103045e03140e8c301144e0a9c65540c5803608bc04d803d020607440468d291a56329c59a802d01890746180808d05aa0b344b788c106b2430c17a894924be10f449081d112e908be15f822f0206006c180921904f20b347d681d58206026c00d808d005a0752117c10300360c0416682d50522026c046823b045e019c1b98375053606fc50e423ba4322b243ac84b31ff908be04d808d005a4864081801b06020b3414881d5811a06fc180919714ce11dc0ea8a6283e712cc290857d1759040e081809b03d712a49a341cf9ac2032634080c8833707cc25d41038136006c0cd8103039e32b467a8d510ca21a046a780c98bbe12f488b80c90981073e180808d1aa202c434084bd105a47ec24c813f2139040e046809b0292006c0818cb3011a026c0a4817b15c202340df827319f5040e0bd810303d6073a081c103032507ae08687d50f8a1f341548cf90732470c69641cf82f6073c0c98cb0839f05ec252808d0a52162c38d83fb214215fc26c84d70cd608d448388cf117616240ed81cf224a372a0cdc1eb0336088e90c900483d707ac0cd801b15924864154810d0faa1f3478887c50732470c7d641eb8336026c04680b102c204dc57381eb0a66226c57788430dee2aea0f5c16101622b9c0468137006a210c2aa86f70bca13ac27783850a6a2bba0cdc09b00360c0401a88430aaa013490c86f70bca178c828817b06a226b41fd82350335052629792df005a07ac0a4421190420c42104ca3b08e628c20fdc9d1134e2f5c4c641f5859a09e44ba41f38b3e1a1425e413fa1864c1409f41e7894a1ec453d878682ef0fec2c58103232e129442181270caa48248b492b914aa10cc470811f0861026e0f381fb19be05dc25481fb03ce465c6718ce9222e1a0448a81f50b12139c1fd8fab0136334c2ff84b300dd079e26a81fb022a079c26e925a83cf07ec08a84d5020205dc00d808d095a465c0f38681122a0fec1048d691ab6177c3e1845f032e142450c81f313f1082634083fb232e1354080808d03ea06fc3e18a2113f219cc0c78cfe83eb1a041fd808d02ce07d20f3d19703f6040400d8d611aca117c2c48673041233e40c781ef18aa079a104cd6102ee01cc00d82091ab21b2469641fba4e605de0bb81fb19be486475f41fb82ee137408084d503f6045449341fba43204040bb801b03f6053c38489c50f161f543e687d30016001c3e287d910060844932822f203e088c850422f855221cc7d642238932)) (q (ReplayFast.packedGroup 6 0x6c40f285811172320411b8044825f005459c83b10d4a3ec2081c6310312022e76181010115036e00084a515aa006c00080150106003402d80db09422d4c0818ecf0202009c04087d31006499481183ad2039040e00a80010106006c006805b01b6128429981030b1204ae0958ed1075a3b32095cb530256115c03f87d31006162c08081df031615ec0f38b5300fe1f4c401810103be062c95c89c5014e239c120412b98de0eb47fa4103802a2d4c250807f0fa6200c180810308ae2e4c93c813e8207162c75c81011521036e2528ad51b1a040406d80f98b1209c206dcdfd1bc60a9c2c583011521016e00080830036005402d8ded0942225c0318015023201fc3e98803013724140cb900080c700547f5405b801a0004046805b006a02c40b188c90f6e1e7406f896501f245345be806280b7020c00a809b0002020c00d801501b612845a9805b00fe04043e98eb91d92200c5c740db8002020c00d80151b1a378c6f9810102a2115c5c9917b0ffe001c3f388a4801b03fc000808300360054046800d020e04ac6f681031fd6225c22b807f0fa6200c0f481df0b0204640c580da8257129429781630ff61edc57788470f0d00360008083002a00340c48631025e3b0a04dc5850b12406c1d6901280b700545a9809700fe065c3e98ec901aa200c560400d8002006c0068ae10b0a0c0455e809b01a9003657080010106006c00a808d12da00340cb8ec901aa37cc80b8457172642ac33b400d860225542cb8a6711ed000600081eb0106003402d80e0822f005465a405b80b6000401a912281b34aec6f6405b82f2045c000800d0106006c00a808d00b6497c97f812b1bda3c540c782730a0a03644a9412b802a07ec0958cfc80b705e408b8001001a020c00d8015020e068c06c805b1e2a063c4a985050257063c0a085570602255411e8591089e100420a812b13aa4a644a7894912b610b4220870f07b607c44ae423d92aa25442c8822f88be403a02dc00102f2041c08b800d0792020c00d8301002a023422481bd085a113421f844500b6162480780cd200d068e08b800d010600540d181fb9e2a09cc6f641a3822e00341e4808300360c0400a808d089206f4216844d087e111402d85891bda3c540a28937128e2f5c49c405b8aae068c16a822f08be016c0fd422f934a26f438988b483e320e43af41a380b626320bcc0150106003408b81f5011a06fc00d8301011a0be45f1894a822f045c254800102c211ba08bc001001a020c00d8179170e045a0bcc00d010600546aa8001020e02c40b08ae7006a023409b8077001a05e435b81a30a662bbc025c04b070a08f403041dba01649c46f641a3a11215520bcc001001a020c00d8be9022f0c040468be306c100060068083002a3b0c0068101016a0034000808300360c040468a55022e005426e84d512a6262c0c78afe8277050c78a4059810600547618083002a0162045c4dd09aa27aa02cc8d5030204ba000c00d0106006c00a807700020164254816520be022c8ba8069022a339c26a8301011a0be45f18a1080b3020c00d801500b204ea081d00b055237b202cc00d00b2040405ac4dd09aa249a02cc0830036005409d80150036020c0068001011a0c0408b80b5020604bc29984dd09aa016202dc56d0aa9016608a89af13160c0c182897712ce102402d805921622e7c38340b581da4a7405a82b6825f137418b4001801a020c0008165018f45d407040018106003400a80c70206040426a812f000245ea097c015200104662c2900082072d746f640c7802a3b0a006c00d018e12940be846e818f00340be84a50106031c2948118818f031c006817d22ea045400a808300d2037604681bf03ea247a063c0830206073c006817d00360c0404680c705ba192c5c2874d07fe004c53a40c780360054041800d02fa45d403481cf022a0316180808d05f2005404c8a0f08be35aa04cc01505aa34c2006c0830036023404c80c515c206fc06e812f0ede113c00a81f502f60f24006893112ba031c377817904e60aa478d8f25129212cc3aa86730ea2103c20b83ff0eb248948ee894d12b6253c3cf82d90da60edc18a825f106e0944975841882f30c04700867312ae1a7465a803515bd04be046808301320314570801503ea06fc0bd859712aa24c41d685851e3205146f940dd818a02640bd80830036005404681bf03ea037422f812f02f106567928651203504be498827303b604bc79241799be638042c2812f8b2e255206ec1bf12a1031e6fe81451e41031604c817b094a006c180808d0ff623240e780c5080642f43c38964818b026429b87fb00ee05ec252808300360c04062858b20be1e1c30981a3081616a49a083df126a25e40ed8974818b020c00d8301011a026417c817b0a5e2bbc0e788c9094a00545e287b7025e25941ef82cb01f62bac06280c708be075c7de82d51469031e542850315190316180808d05f227fc4fd845f13710266041801b002a04ec0628083002a026406e8dfc8133005404180c503e6040404c844f003608bc0928bd90faa1f443e987c50fd2200c0ef9265031e031a062c099094a020c00d8301002a14bc0b481cf05ba07c494e8103018a040409dcea124f236343ac8ece8207073c0b4852f094a0752062c2dd02d214bc1e4808d0ede192c09d874d07760ffc20183fd08f2) (ReplayFast.packedGroup 6 0x1e000815d011a14bc03b84a509460394421812702d2151c2a191970c9e196c23b8e871ece135418f4001801a005402c800d0036012400e800d000e000400a80630d1a3794906926f07f6160406c80db00d2468c3e98803002a063c0f2822f1f9d01a600a8f1480c700340318015200d018e00d800d0b450076000928b00c6006c003800d011a06fc06b808d05f200540fa801d10da252a031c001000e003400a81f5011a06fc03180830d2201a2041c0012416018e000801b001a005403186910b3e168c6b140638002001c00684a7002a07d404681bf0106018c0704083802a00340008007003602340df8de503ea00d42aa8843254a0be4240801110da23aa031c59700c622f44ab8083071e2572041c77d0eee256497e895a80d3018c2c4895480c70654700405b894e19ec30485690ade128c13e91d28037003402d80e10106006c0be8007001a016c000801500d2162c04580631a7d022e34990c680d3001c006805b002a01a408a80dc80b7006c04180070002016c9a2818280b7319400dc00d00b6001c041818115c2006a02dc001000e020c0c0817f0e820034046805b22be162c90685551086013424284ed24de1aac35685e706f21dac0de92b880b70034003801500b6022c73d86511d91022e006800700b600541334083801a001c00a809b22ea0454041808b0276339a041c015001a000404d800722c245d40348115011a020c0df81f505f227dc04c8d3e8137000400680070136020c26e8789002a0c5c7614083894e14a404181d48137001c006808d037e00540fa805b126207cc85f40838d22129c39b85970aa2020c8f4408f8c12129c03984a322ea14fc1f840838aa2153c45784c509c1007600a8fdc800f001c000808d011e003400a8083022a01a400e80b51d8500760008007095e01dc2648015001a020c0038001022a01a41438167095e452400e859700aa023417c80151a7e357404c80c5032e192c4fb4083a4e6001e0068007002a0166000804ba516358a022c52f00ee128c2158a9c8037045c00a80f2800f006c0068001000e016402580830002129c29983c9156205048d187d31006003400a84a70a660f2455881411bca01147e7826d241a20f422b89aa8107003406d404b802a012c03b84a720be17fc6408c831fd63ec412b87ad1f120ec414a82051fee416a025c533006a02c403b801517022dfc6f181611f4a2b9c57781b10095016600d800d0002016406d8153002a04646f291a30fa6200c04d8fce80b3001c00d8001001a00540468feb02c204dc01a80770aaa210c4b582570871001e006801b002a3b0c000800d0036005402c89c50e12002c00387d50f9a1f143ec8de51f9e07147d84059802a00346f6801b80360f2429780010956003403b84a30bfe2b5402c858b241a12ac25183c91bca155442184b924de2f7c085862308ee0de42a583c30799016600a80591be63b247db89c50e120a6400580070faa1f346f287c50fb221cc7eb4059802a12cc6f282171b1a3a84757802b05322b4a00dc0010956006c4648ad5153a0fcc23685548037003400080150036162c1f9920d1fe9006e000800d011a0164041801b01a9020e29784ab00ee128c2ff8015096637943c58eaf1d420b54147802b112501660068015011a378c00dc16901c9003681f80018106006c0708083001a012402c801b001a00040418183018d0166041801b01c200348ba815f24e5006e00080830036005402c80f900c7018c180808d05f2115c67e8d3105aa14e207cc059001a12a403980010106006c00a816701f21e1c45f832900d20454031845701fe040c4f440ff8f5e0fea07cc059001a0004041801b0602005404689db00d2045407c845701fe040e0a88ce681ff059c4f4847714b643042cb8a4118a227bc4f6930109f627c207cc01500b2020c0008d4a80b33194006c083001a038402c801b01060004006806302a6128403f87d310062b8400d845700b203e40068083002a07d407f886681f3020c00680e115c2016400d808300020034031815308ae128400a807f0fa6200c07c80ff8b0a357207cc15310ce07a40c588c900d1018e00a8d4a80b300340418116801b006c00a80830002003403180db09423fac22b8059006a06148648301011a01fc3ea87d30f3e200c07c8f15031e013410481df0f460b4407f883d14bd03e600a83911e29036e00a8dec80c7003400080830036005425280630b16036c01a80f90942040c22b8153024a3c840c792610faa1f4c3cf8803009a12e41c8812f03bd04960a98457024a144c095412f8cd61e8a095c15300fe1f4c40187d510be115c00a839103ca3c7c0c583ad25723c943a78794824b01fc3e98803002a08ea081c0151e1a285c0c7814524861f4c7fa8803075a299c9438c6e81f300546cd8de301f2115c0a3887f2531036e00d80830002003403180db094200545a9817f0f62133c081807f0fa6200c09285890a5204aa092c01507222b0473d41039d723c3450b810117b2009c3e887e922e5036e00a8de31b1a115c0924063801a0004041801b002a07d403184a101b6115c0a9890f00fd036e786865101a9018e00a8d9b1bc609246f9405b802a096c6c6400d8002020c00d8015001a016c06d81031bda225c80580151bda1284299807f0faa1f4c3e2880300c6115c097818b036e)))) (q (q (q (ReplayFast.packedGroup 6 0x4854169805300da353c25880511102221c3e7881317c22cbc28a8cad053a0a04141800507624b6441881410246146c67a922f027a34240588c2880db000466380471a6e2254524856d26322bf2028c0010c2a331c0238d37242a0b4c5a18b470aae12c40488d5700da1d3c57e869b00a64cdc44a8051149203ec277902508ca097435786bd0e020cbc3dc85a705661d2a036c001198e34a4303921505a60af43264061969a36ca023c0c700da03640238097006e18e411f806081b3000472d8363012f00043378615060218e406c80971c7e0be4431929f22ea0b5c71582c9082a264472d89890d2a117c73040d98602031204bc0010cde180471b8d77257e1f542bb8b1480db031c03680770c720c049508047266e0bdc125884280ef000472d406d8002031c03680771cba1a3400083010c7238fc17c8c1080ef031c9458c6918f631f41768f87006637ac95f87d50f8a2ab2036c66b098201b433590e680db160433883010c7201b403b8deb14be31ec63e900d118e31a4231818b0cc207fc7ac8ec116ca040404b40778cd64a22036c0010b0219c472e8e611cb635dc23185911c5601b401b80351c6e382c0a787711c7d01b60008e590962396c3388e6108c638ac6bb802b00d619ac03680770b8e09a471f86c10bee181c16b92850d86394c2eb87cd0ffe22045c4882f0ab2193203bc0011aee38dc95f87d50f8a2aa2036c0011cb238ac705814f0116386c03688430aaa01dc21c40c78602000466380c58c7242ca05ac10124c9026e01d91ba809314c4512400980920022048c6010121026603f9033145901b60368554812319b475d408d800239a2045c5852346319c3e688570a02157a034c409179e0602026c2d31211006e026801a801b01dc00684a50a5e41a202cc15307f101362c980b4802b129409c400980d249ca000c059009a002400a804b21f2000202cc009002a022c02c84dd1d86135400a80091f9e023417c8be31315022e6f2804d80b201340458090809b01640008009002a013487c8d54809b016400480151aaa01640048015009a0d8c803409389aa3b0a048c00901c1013600480151d863e2426a81da801340fc02680090952024482e8d608123022c004404d801212a4026905d1aa2022e0008069806645d489181f721350136045804d001201a4000408b801212a4000817122ea0164041d05d1aa101a69719064809b000400485ad0012000402680830076230c2ad81410f7a01a2041c0010076230c0ac87bd1e2101a67fe86411f5901360b5803b1186137425488dd11d21d2428a8c09019e271a020c18b05150076301829d1045006e00d80b50d0216747d5849909790026020804d003a354c0348041009a000401f8083011602440048c4281231abc88c408b905a177c3408af720a617ca041c01d008201346a8401d808201340008599094a24546b0804100d201340048001003a0262034c041009a01a2031c915196101360458063000243e44789219110602449384041810601340498001011a34bc04d80411ab6164c05a8d60808312cc0158001013634f494287cd0fb24a4402087a51ac1026e00d8d6081270134041809b001300ac062927f0f9a1f643ea87c50aee00042c9803f011a002405a8d5080130aa42c984a50a522454696875905aa1a948e183b1001206940498cf90316234c42d8d471aca05d4339912b07350316000808d007e164c69d80b5922a1a0424c8aca8137026c00ec0b5000200fc046801c816b34b42d78d588137000401f8d37013300fc2cc84a5122a34ea026c04d0105023e34090d0809b0134045c22300b323c4000404d800243e400088f109ba000447888f5006e4864026855521fe0f9c89181090116434402c82350ed9022e048812101160aa4047409189aa3afa047c9771196089a045c001007e3f2a041c06300d300046588681242e32b2031c00111e22b2202cc593259e06b200dc689019212f43b1909e800f17dc2fc91830cfe03a2000c001000e005400d8f5a80af1a042ef84830cc614242b8401d8d02177c3d284bd00ae199200dc0010036001c684401b8002001c90c8f56800f0054000801b000e3194688401b800e41fc003801b095a00042c5891524e6343200dc007095a01cc000801b0c1219ec0478b271656343425185bf0cf244fc2ed824e8037001c83f8001000e465c00d92731a16343408a8cd51a1e341468984b30bbe1e943e1868109aa19cc02083cf15da340c07482d50d3e2d5458e882b159a085471c401b95e2001e57080150002001c6d48f6100363d2410684b3094a00ac55087cd0fb23cec16a915b11261b7c2ff914880370054000800718da3d92003cc710002343481f9219000e00740ae801b00b21294294808d0afe162c0008f4500c6136426b83fb180a3cdc421890705aa195c14b406380022a843ea87c50f9a083438d87b10282018c79b8f510d1e1a92031c6df06323ce416a92f280b3006c0ae800700021b7c01591971ec63d7c7a28f6724fe12cc0cc85210aaa160c04887cc803b001c0ae801b003a1294294858b000202341fd8f451e6e210c0bb812705aa195c28988ff094500760008f4500021b7c106905b0f9a40e4743914b1ebd006e0008da4800f023403b852f094a128c304800d2432001a006c14900cd001e2978077094a128c003858b024d) (ReplayFast.packedGroup 6 0x4a041c1950952020a097d28b1a59049e14782d7024d00fe01f81fe811f49b4570807715c2023a00ec01d10460aa40a441278d860842084c0f903560692047d26d000a023c0ae40eb874a2b141e640dd81f204dc3a981fa81b7357c06d90192516405206dc12f191a4a8446380db1d96322c2aa884305da00dc7c785bb2006129425e84bb121a11b44e140db825e323464586611abd0226004818300f602242ff860902c2049c17c828f05ae303408482c112dd022626780db021202243a0817881b7133c07582c101b644440bc40db899e00240c180db01ba16d49478e91029e079c26b817881d700240c184a70e62022408482c1024e18d414785cc811300240c184a7054203ac2da862d0d1a0462009c4a5041a088c1168095229214bc8ca816715b246ec143808920e24cdc009869d03f2244409e836d04960efc57588490bf108b6252820d0976072408e8190841b08340f081fa84471a140ca84a50b2e12ea106c00903fd025604a8ca1039206f42548191097502560de81c9012a33c467c869909820646029889514924cdc07d83ca812b33e467a81bd16462c7c1d68cff08be083467d809519fa19c40c8420d875a33fc11691a30fa6200c3ea879f055206f4101c0530419064638f8cee828730bc6508143193d05b660d85c31955056e080845f03210416233816d020a056c2ce820282b7119c0b68105069a056c10180e3003241ec838925125ed084e15487cf04260204516814123e506866848237094a08c468582231a22068403a84bb0b2e344c1c787531392142c28684f313ba24bc12389ca846f12940d084bb102a2252118cae11a1106d625481b5179e4d2422180a281af12a49a3803901ae3502111c1a1113a34320ddc76b0376088a07fc28f01fd0276611809d111607e40988245004508be2258a8880e74a2c03986090c16002439192148447112c051421980a6122a039c4af00e6128c81f8de50012014c55a8894832b00146aa4009832a40fc00481fa841701cc03a8182832b0654945811a83c30864105819500f213f40028261034607c40cf866f034a0a9c0f08001025600bc26a855b02ce06f453b87ed0aee06ac1d680f883c3067c0d281c903c206f45c58124843716142c4812e8433082c0ca81f111be0492105c00500f213f41a48260832b18e4004418f805e22620c1c1830416065490c818e814f0aa414e81488117053c08091a3138a1f4c05388030115085e1c086b4842b01d49044191a36a06442c387ee841b16243398a6a800300042f042098002493a102c0011c4107fe0008ccc83f7000466741f5800239320f9c0011c6107c60008cc283cf000470a41df800238420edc0011c1907560008e0283a7000470241c5800238220dfc0011c3d06f60008cba836f000470e41b18002392a0d6c001198d06960008cc48347000465f41a1800232f20ccc0011c69065e0008e26832b00046bf418f800235ea0c1c001193905e60008e6082ef000470741718002384a0b5c0011cc9058e0008e4e82c30004738415f800238ca0aec0011cbd05660008e288293000471e4147800239020a2c0011c4904fe0008e068277000471641398002398a09bc001199104be0008e668257000465c412780023912092c0011981048e0008e6a823700046654119800239b208bc0011c5d042e0008e228213000471d4103800239ba07fc0011c8503e60008cd081e7000458b40e580022eda070c001176103760008bb881b700045da40d980022eba063c2a50b0a279a062c67118b9026604c8a031536143c5494099813228042818a96813313dc27a8a08812f000440385770b76180c1028219238224cc31b861d04360e2c21a82390e1e1b4c12a880910162074430917105c9022e8d7874c8033006400780de80db1fdc3fa87c50fa617bc31b40559606145c517405185520262023c011000a19ac26080010cd60fec33786710c72165c7368e6f1cce12c402380090415011e000859707f6399c90b8e350b02129402381410a86151c8d1808b0fa638844018b9702d238545608c6e808f00042cb8bb9176a485c71a84a5008e141c3a08c6f08ee2afc4d08153147618ac52340478002165c5dc8bb5242e38d41fd84a5099e15040238e15085618b42e98632808f00042cb8e670b0204046338e210aaa01548974011800a031402380010cd6485c7138e4b000200440e4866b07f639242588b9b0342129431c805121ce12e41d68d7500f60e3c33687531c9a01b4283874107de11dc55f8153149d01b600085810282468c04587d31c322a7440181691c120fbc55f8b9280a30004008866b07f639245cd81a1094a18e487384b9075a35d42a1853b0a8201ec1c784a30cda1d4c726842b1c12053c080823113e6074c52e404795c20004023807b075a392a023c0011c921d4c3b984b1094a18e42c18009108615544788d750bae139c42a8e27008e452436285ff1c12190c8d28880808f000471380111c9206fc70c8145032201bc5198a6d0bfe14fc2514005808e0014028806d1f9a4a2c7e5406d8002391c62581a105da198401980371d4e033c6e78f73070e053c4cf922d1e8101460008005036618e472d928b06c600241938e5d165e35dc01a82af0b7600fc705811b1e5a053c7154005808e34dc0028de51aa500160008cc7008e34dc694860700e2)) (q (ReplayFast.packedGroup 6 0xb465782cd1956003c65b872908b200f4026819d034211dc2c38151023e2a3c2a38a86809b004c6558c9f000232a40168caf009632cc650816d0a4202a41d9812d1076121a007c03d0026003c6508cab0002012c1668007193e32cc6538ca9052200b4657801b094a165c0ce86cd03421cd422b85850036000454a8a87022642bc50280c114f100f60098cac801f004c655800100960b340038c9f196632a46538291005a32bc08e852101520ecc0a5812d0fee1f141f68cb50d0a16cc51c8187242e05fa003c013009632cc0008ca9194e0a440168caf00ea006c0078cad094a00f465080a5059a32ac1d9804d1ff22a043948cb70b2e45640038a7e809b004c653801b001e32b4252803d19420294000802d195e14840298ca900e21c9c037804c814b00b40098caf0036329c0078cad094a00f4650852100a60004654803f196e114c052403da2022b52007c013009632cc0008ca9001e00f465288df014b32d4037c7a51961018e0098c9f0342006c08a81010b0a135450f404d8096004c6598cb503a22f1a01fc59715c9006e00d81a111e2032200dc01b005a000401f813700a62924261806e807f013400d81fb00a600fc031804b1ace0aa45ab8b59019212948168a49098604343ea87d31ac61e7c40183ad0bba35ac2c386730c921814535809505a605048a480a308da2732037c4ef01f60292026c4b100c600fc064801b005a012c02681ff0c0219bc08687d50236221c1d680dd234e1392026c03f0962018c016806f0c0219bc08687d50f9a221c852902d149202542eb831d098613bc026864680df00fc258806300de0b5c30386c3110240b486b80c9094a018c025866b0ce212e42cb8d6880df012c697403f807e2164009801b196a00b465784b1009632cc3008b110306018c8528ca1205a29242eb84c309de0d0c026c36f06fe013201fc0c90122004c267804b1966018c00d8cb5192232940168caf0b0a12c43008183019200fc26b8a49007a00b40098caf16222c4c0c1820b09ce0484277806f261a0dbc2e2403f8026012c3f280c9094a060c00d84cf0efe327c07e9173194200fc8a440c980360652031c01b032a00b40008d39003634fc258804b1a7a004c654802b11e206840318c2f012a148444f8d2480c7000403184a503e2452400d804b007f00fc5244063800207c401688c9035e018a048c8f10341006e048801b00ab22746a8401b8122465c06480970122006c0d0805500be00b4025905b1aca1f543508a490f3e0c7426184ef06de0dec07d834505a618146b040c9805a1f0a048c1ad094a04f200dc0910002006c08d40978002227469d4091805a23c435b83d515460dbc031d12f1491017e000804b00be2da4697405f8002012c14e828f1a7901660168001009634f46ad86491ad101560098cb1002622740c1402d802600b465684a50b16018c097403fa11a1aac51f402d800200b45b5805f019a00fc57081ac807f00fc2528090807f017c04b86810cd6000401f80551a7e065482d808f0462162c016860100021f543e885770fd2186c961872707de457c413817b2312133c66d83eb0129015602f808f04621a04335802d032a162c10a85ff00b21f543e985770f3e200c30d8727104e0504101403f812e00b40478231000201ec064803f10fa1f5c9218bd9012a2314674403f811e08c404b858b00be1a045af8b5b1ad6000403d866b005a155c5168727104e050481685d71a6601fc3ea87c5110e1e7c62680550dfa081c01f40c980be1a040ca409787f602460ca889d00bf2b846a84059821a00b202ac71f024e1dc490d86fd08ba11443ae8207106a094a01fc71f08a2117416b8607051e2664322848d09221f543e687c520724bcc37e858d001622c4094818d0f8d00b60258ae11aa5000602580011aa6012c0008c6d1ac10006016800125520652016d32b0d32004c6588001005a0bbc48d932b00aa017c190831b0cd6032401f92f905a60a746b28d5901221694440872710a50156000802d26560bbc34c8d62807f290c816402da42a0002003c5850341000608d81ad075a1a640d6921703421294009818301e6032402580f900020504617814f0a5e04ac01687b70ff607ec06e836f176610443368aeb00a9000634c81ad242e068425280010026060c0648137000e1c9c01f8fab0f86017c31e8f81053a05ec04a8913212a04aa01fc1a1026e03e42c381fb01ba1804258866d007e14bc0b48a59088e484c583403f8342004c0c1806b012a244c2908560800f03e400981830056001c0fd86010cda1e9c14e8124800f004c0c1802b00020f2434c80c90602468c3ea8fab0f4a177c2bb87c500be17fc14e861d012e16d40d18263000d00060098183034a0ac40648137009600ac01f81a102a602dc3ea87d30aee20fc40181ad075a03e4084845b00b2161c0fd8125076602540f4800d000104be570819481932b840ca92a90192046a02fcd29094a0ad4696404b825e066c6f281ab0342017c94585e902ce004c1cb805f207e17a494581490e3e40fc02541ab91e2066e81f819482f31a449444149829235920b3c45f1ac905263388d62818b34ac0628d5e808300ac04080d30faa1f3416987c52072010405140f7a142066a041cb0901ee0862009c083095a004c106813da0ba046a009c083095a439c47881a1085e) (ReplayFast.packedGroup 6 0x40098076807b0d74001402fa63e168a016d2550001007687c80008037058432481be8007000400180770006004e90c800a800f0d8c00040038026000c18084a511e2001a009c013000623c40cb40138006004c00e8ae1005a00bc00d88f103a6045c09d815f0c021f7436f815f027600fc2cb8199007a22043e78aa0807f057c09d852f005612941098881007a0eb40cc403d8cde12c43a98b3f0289006e0018c71003500be47881f2805b000c0098183005a07cc4728000805b000c25288ef03c2057c3de8116803b0a2400e802d030605cc0f98a37054605640cf810a805b0074013c2a901fd0076144819703ea05cc05381828027000400481830056000c570801d0d1a485c09d868d242e065c0048183108648642eb815f0962011c009401d8006006e47881168027203c0a2400380060004009818315c2076c00d81df003a07546f281c50c9217a40f3401d8036077c0098183094a05dc63685e9003a18248a4401d838a079c22f8171008e007200dc177003607540098183005631b4053807d0faa221c57081db094a210c8a49219075a175c2ff817103ce12c40238ada8037004c0c18ae103b605dc63683ad038a19240f3401383923194000400380022b842528003003618248a48639004e347c009401b8392006c0164027841204e200dc01b2432023200dc14f005e129498f9197014e02043e988032432053c00d4013a43206da001cae1004e000c08080090306053c00891a30bd227143e9821b0152200c0f49265157e0814044843a8007004c00192550305000e0138ae1002600441d684d5029e468c3e887e90202000c425818f0daa271405583390fa6200c93287cd00d6040c0b0821b01b6039402885b70a3e2b044504013894a00f40c1814f1086468c3e887e9002607bc5ef9149036d00f60e48c64804f0724013802d98ca060a013cc6d029e379404684d5008500460088162803b1c7c09f401b836202d408c40138026090c1bc838106ea43da009c01324a623c4416800a8027090c032400b800a0572003c197056a045a000c007024a001c0d68007009607fc0098183000207c4301801d034a002c095803d01f2165c33b87cd02aa129401681370036046c01385c1037a480406381a0807b19cc4da4027805a001c09b84b118e207ea005c4a5000e00740d280130306012c0ff800103e20aa4016813700362ba40de8c1d0a420ecc036812d0056002c82180b6803b012c00381ff0c06004c0c1800103e20aa400d801d0342009c07c8673035a166485c872723dd009e00e81a1000e006c29381ac803b001c0d684a5002600040c181f1009607fc301802d026e006c015811b075a03e43398649003a36140de400fa66e1c62003c00700aa0652003c001001e013402c803d19b6001c339803e800f001c0158059001e00f466c8603163200b46708b1b0002336c026805f0026009c2dc85b719c61a0490b81a120b6208c3e6903900c6334c0a18649225a2ddc19880ad17e1018e02c800700be00ac007803d19b2180c0268ce30d02485c0d088230e4e129400d8f81075a33741858ce8807f465c674403d80b2000401e8d250036018c01f8d330ce6001c47881a1005a34ac252805f0c92416c67787d522922fa42bb85ff162a345201ec06311e205ec026802d0326000469d800711e2068402c801b00c600fc016802b007a35646b288830c922fa467c4063809a006c025806700c60682033c075094a006c5748ff9000e013402f8c2f012a01fc3e687d32072200c033919703920004009804b059a001c02f802d157e11dc53e806f076634ac5d18d3280df31bc8c880d480cf00b40008d391a4a31fc1f740638142465c25280750b32485c179816f22b208d429687450d521b945cc405980963584025800f19ca34bc0168d5b000234f4026800700be006c34092170342416c3ea87c500c633ec5bb8059007e285a031c04b001e339469784a5000e017c00d806722921fec5f485ff07624adc690404d800242ca01ec307000d009e003805f2339003e031800f0122001c02f8c030129003e0318007004e02ec02f8001009606740d08115029e003c69e808121560132007c007033a06840a780bb022a018c01e8027094a017c00d80010096004c04087d50aee01bc69f85850202003c03d92c323da36141f7400f8b2e003a037c00700be009c0ce81a1029e02043e9880301760454031804d8b0a040449481e9123a165c0264063807a02ec003805f005a000402580131a723574031819d0342045406281011242073c1664063805a001c02f8cf714e61f443f481ef012101360b48a66807b025c003919700be00b447881a1029e0bac01e87d31abe200c05a403d800e017c0a782eb18061f4c04a88030b0a040493280c7011605a4637400f839e2a42003c01b005a004c6578007001e00f465b8cad0b2e149c031403d802632b40078013000e327c0258cb3000232a465382910036129401e814111e206840a1845f1f02045407e804d13fe280420980c313f90136545841d017d00f60078013000e327c0168caf003600f42cc81750b061354528403d801e004c0038c9f000232a40168caf0342117c01e815b194100f60d084a50026012c65980011952329c148801b1f0205a408a80fd13c62a2c4f4400f8026001c64f804b196600046548ca70522))) (q (q (ReplayFast.packedGroup 6 0xf600e805100be015c05d80a9002e00f403580f5101a00fa035c05100be062c0628005015207240358f89012200c47d8406b85a61854005801300a601ac8e6884f18663bb484a8dc080d73b8c84a8db2807b00147618bcd011a02bc74c80f500623a3a016c05100be015c05482d3000a185400b8093179a02bc0098e9901ea071c3018c0d1d1d009e0788a16802f08d401384a5097e08d401392170d7e1ac41ba837306d20ddc19e833b0b16165c1e081cb00fa014412c80a501c200dc29792d725be005c2a3806d01d5009e01e802d07aa0da402880a500be00cc01a8027063a26fc0358c1f0a02249a035c05100be00b411a81ed098100f624a8051006a0292016c02d011e0c7401e403b933a02f4493402d86ee0d0419d83d5005a0dcc028805f0076032c00d81c0807708d48fd402d806a039a009c02d0025009606e8110802701bc0128033248a05f4035809b0ab600ec83f80510152028404180bb002604040e090c701f603cc7728108804b01bc01280d700d6006c04240258ab600ec03780510152017c05d8025001203fc06e808900350096254806f01ee20b4843803b00a2017c07780a90ab612a401280e1097615a408e90e6804b014402f80a90952009409a811c810b12a4028803300be02ec922808701de25ca037c085006612a4037408589520212037c087131e01ba042c03b010a12ec0fb800080d701bc0354089848a022402e40c9821a03f402e409580ee044200fc4a911d207ac028803300be49144c7817d02ca006c5e880e1003e0322029c28900a601ae019881880a7014c06a809505520a74003806a812b014c06a8007012a0a3c7dc40f5806e043c000405381aa014c0038df680ab0144086800e80a7035402a8291000e014a02ac055052203540038dc481e7129429f80aa81df0dbc07a80ef0192017410e80f2823b02ac00b8653012d01a60c48631126900361b8882d00a200d4086805f00ba003403a839f00d204cc14f411b805220b41c24119a4a6019208bcae10036045601a8051014a25ac04e411382220d1c000d1230001044687f800080bb0174000406580ca0002087c1110001041e0838000821b043c00040fd84ca0002019c033000100d601a8000806f00dc00040f186e203f2075c423073901a61b580ea805f01a40c44025804a00ba024c04901e10136379804c82171e5c38a405b811e016a084c051091104162208103874a01f2080c0a90cae00fa001c003098101260248100815b159c2b780ad00c500460a68010816b484c97c8062813b02d40004017818603fa006c00d002d000e0c88002801300340018009013904060dd800281ff00340fc800281070024001800d010503f6082800281f30024306404980120122034c0690005016e006805a81e700240068b7881e300241c740e59546000a070c88b0005037e0068abe81bb003448840d9801a0b7206ac00d07bd03460048460819f003423a40cd90a2000a064c0092241031e00486e0818b48bc00140c383fa000a03dc00d00f502fe00680ce81774cdc00140b78372000a05ac661000502be1788002815b002432f40ab8012128a054d2150005029e00692c6814b00243d940a380121c5a050c8950005027e86e8002812f003434e4095801a3f6a048c00d1f9d02360068ea6811700347a0408980120342040c00d05ed01fe006847680fb003423c40778012089a03ac00d059901c600682c680df0034164406d801a0b42035c00d1f39019e00682748047002401140638146000a02fc09f00050166838800280af069c0014055801a36f2029c00d1ba501460298002809f000c00c80df015e027a026c3af0745003e0018009001d012e00480030d7608bc051404787060df40e04045801a0b2a021c003001229248169215112a15cc622404186de463201fd02d000500f65248002805f000c830859f218d00a6001804f035e027a013c08f002a060200dc00300360004019872e8037023c00a81810f12006c5b64025836a000a00dc00300f2023c26e8001118e492c0c5822b0302006c8d180291279006e00180012496023c2ab800500163d6a00bca990d061b3a00acc250005003600181b30001002e005800d0027000400480148023000c14c8040801b1294478905d1ebd002e0058f551ffa000c00092a1004a4172005c08f0016368c0008003011e2ff460080f08017000c047807900163d6400081b31e820aa4006822b030240dc26e8a3d1eae31a4165400d8006023c5fe8c010cc1002e00080030cf63794047920b00b6231a004c07500070044006800b0cf618240048183094e000c03b9149000243e4013919707f6011a008c00d0016182402b87a5002e08ca005c00b002200340048183094e000c09181fb01c20364636920d21f20eb402281630b16057c00d816a802323c40068de500224a2c00680090306045c0d881190ce2010a008c5e9001b003400980010022009e2528003005e06c2008cc6d24320042006c003000243e40008013007e009c001800d007a465c90c8047822e04e408c8649036d009e01f80010026009c995404388be1c7c0a34027807a009c015806b094a000c33580430b2e1a5404681390246043430084b10f9a208c852882f0e4e06dc28d82b88087000c01a83010d3a210c2ee85ed21fd00fe5708012807b060c01e80008027) (ReplayFast.packedGroup 6 0xa00dc02d01420164015801b00822f44635806700c9006e01b801d003500de05080150df21bd401680470b224b3c2bc402b92d6028402e80a8803f008c05480a1003e005e01b896b002d007e08a805100b202a4013804500a600b400f80ff01ba046200fc01501421a14260804900aa007c3da80ed06aa2a5a00ac02d002a00aa00cc04500a600ea00ac115005a006c00a80190b0a01ac01e405d806e005a02dc18b0141016602880ba802f005c0894001800240da00ac01501b5015e000806080ab00040e3404f80022d72026c0010c61012e00b80ae8093000426e4007800e079201fc00118f900f600389b28077001c4ba403380023ffa017c0011eb100ae00a80011eb900860008f82803f001c541401380023b02006c00703c5002e010804f22ae087a004c035020e0152003c11500160724028801b000e00240094007801a05e4029800109ba001c028805f0152003400b800b0392007c9298c87068e011407f897712be1a1405f830d12f9007e000801f09ba001c02289d8803f001c028805f0152003400b800b0392007c000835b09ba002c0e4844f00a601144b88977017e115c490805703ae03043d589351efe3aca00fd2530099001e000800b0392006c003801f006e02a4029802f00664cd40154033800220b4006868509ba014402f80bb002e002c0e48131006625dc4be80bf061a257c07e811b204a307c3798098806700dc0288094805700ac49a402f80a202ec07f80dd00660172015c00109ba24f405f801b00a2017c05d800d002e002c0e4844f0d0a151403b80fd0242046c60f893f0de6250a00fc001006e014402f81810f12038407780531269003600580df001a007c00080151bdd00360008015001a4034000801500f60aa476291e10faa00ac7d98c272012001c7c5400d802a00049459008800b0004002400b8002002c00a802f00023d64028805f0152005c0068025006e001c6038112804b0004795400d801a02a416980250073000479940258c063032006c001001a007c6d1400d801a0046000808a801b00042278025007200ec03c80510176005c51b800518023d6c03a8f3300221b7c08d8069000200a4028882d006a103400680c911e6083a01dc0010026368a01cc015005f129c94584bd0d223d9a004d28b001100960008f4c8037000400d402380e6004a00cc0010b3d005600a802700a50056000800b000201b43b9803b002a020c25480190092008c31480a30e8e1b641e840238002006400d87730952012401c80510152018c02f80850049006600084a901061dcc2cf804b004600fa00ac001007601b43b98019002a167c01180010ee6167c037803d00c60f4a011c0010c52482c3a44015800200540c2807d00a202a401a805f004602cc0178051017602a400b807500e2020406e84a701f20e0402e928f0171008e028805f004600be02d8074803300ec036802f0032005c02c86f5013901663b9806300a2017c05480b7002e01fc042805900b7016c1f84059806a016402280c9015d02161e982010ad212dc32980aa80ff00d40124063802e1bcc04e402580a202ec01280a880b3000435486b30e850066017806f00021dcc2cf81a9007e1b640e180e90726107c205836f01c6006407083e509b5008e02880350046091407f402f80b2018c017806f80de02a2031c06300b21dcc03e804b0822129c212804504520884112834b018e017203ec00100f9018e00080590ee6107c031807d813e1e2403e4063a5e22e84031407d8002137449d893d017e117c81b405980021dcc01e841f00b2006c2cf405980021dcc02c80bf206e117c0d4893b1366070c0ec892480b3000426e89c9135e1e144e0403d80021dcc01e859f007f00fc4de89bb0ef226ca01fc03f13be1e3c4e8403f8ef61e144e7403d800200bc04f8789128e24ec3bd8944807701b43b980a7019a01fc01f803d019e105c1d483a700b201f4021803a81070b14009403b800213743b9859f07ea20a42c4903700763a0a03ec00100361dcc01e803f074e010a02cc001007e0e9c06680cf014e01f400d80010032038c02c805f20f615bc13584c080fb000401f83a7075203642cf84f10f3101be00087730b3e02d432c84c080db01b44c1806f12ea1e0c3bd87850f0225f44c0897912fe1ea40ab806480df00b43b9806b807e00f4035406d8ee601b4024804a80db00b43b9806f00da25d2037c00100de25f425b8979094e1e4c3c7807c80df0004253806f12ea1e443c6807d92fe042c4c0406f805a1dcc036c105007e01ae1d38064809301240568767097e034432c857500c500be000808f005d0006478800100a202ec05484a5002e417407f80dd0702019404e9252800312949958001097500ce122840d24a500062cb858b00a202ec02f80a9094a00cc00080970ca6452202bc979124207744ba4043806a0172019c4ab0066010a000cc6b0082000403280371b6d00ce34684ab0979002602c805f0066491440c800901de030c09a80e0807f033403e403d819a040a016c8f10017002c013c4a72516010a005c013001637ac005802b18fa023c7ff801700a202a400280bb00be0314169900b03163c4c41680e50a42014c7d7888501a6009c760401d802e0272005c05100be062c06280050c2a072400e803d01260734016800b0a42004c0298885038d)) (q (ReplayFast.packedGroup 2 0x62001c00300a200d420682170006006c028802d00b2045c01a840d0162002400780432452002a003c05b004e007c08b802d23461f4c4018007001a00fc0178033003a2fbc0094007822e00b402d8021004a1614003400d803e016c01683870a0a14344b5800d003a000200dc0290007005400d869508c6) (ReplayFast.packedGroup 1 0xa90142005c0118027005a001c0a080050006015c4b580090022000401c8031005d002601680a90036007c0118027002a0134027804b08d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27982 : (runProg 6 (evenMask 217) (s27982,get4 s27982 0) p27982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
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
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h46 h72 h85 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u36 Z1818 36)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u104 (R u101 (R u99 Z1985 99) 101) 104)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s27982 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3471,(R Z7835 u46 46),(R u1 Z3 1)⟩,⟨(R Z828 u72 72),Z4957,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1529,(R Z6328 u46 46),Z1529,Z1529⟩,⟨(R u37 Z2703 37),Z7036,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z272 u38 38),Z3820,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1065,Z5452,Z1065,Z1065⟩,⟨(R u99 Z1811 99),(R Z6666 u46 46),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u104 Z2891 104),Z7190,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u44 Z578 44),Z4410,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1201,Z5869,Z1201,Z1201⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6779 u4 4),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨Z3096,Z7340,Z3096,Z3096⟩⟩,⟨⟨Z719,(R (R Z4811 u8 8) u72 72),Z719,Z719⟩,⟨(R u91 Z1391 91),Z6096,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2435,Z6900,Z2435,Z2435⟩,⟨Z3271,Z7521,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,(R Z7851 u52 52),(R u65 Z31 65)⟩,⟨Z914,Z5025,Z914,Z914⟩,⟨Z1547,Z6394,Z1547,Z1547⟩,⟨Z2781,Z7067,Z2781,Z2781⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3873,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1107,Z5498,Z1107,Z1107⟩,⟨(R u101 Z1903 101),(R Z6715 u4 4),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2925 57),(R Z7225 u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z622,(R (R Z4736 u8 8) u72 72),Z622,Z622⟩,⟨Z1236,(R Z5967 u4 4),Z1236,Z1236⟩,⟨(R u37 Z2291 37),(R Z6803 u4 4),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3144 121),Z7395,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z752,(R (R Z4835 u8 8) u72 72),Z752,Z752⟩,⟨(R u91 Z1423 91),(R Z6146 u46 46),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 Z2490 57),Z6935,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3296,(R Z7577 u85 85),Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨(R u91 Z970 91),Z5115,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1586 91),(R Z6445 u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2824,(R (R Z7103 u52 52) u85 85),Z2824,Z2824⟩⟩,⟨⟨Z475,(R (R Z3990 u8 8) u72 72),Z475,Z475⟩,⟨Z1139,Z5576,Z1139,Z1139⟩,⟨(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104),(R (R Z6735 u4 4) u85 85),(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2062 u72 72) u100 100) u103 103) 104)⟩,⟨(R u121 Z2942 121),(R Z7280 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z671,(R (R Z4764 u8 8) u72 72),Z671,Z671⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6005 u4 4) u46 46),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2367,(R Z6828 u4 4),Z2367,Z2367⟩,⟨Z3204,(R Z7428 u46 46),Z3204,Z3204⟩⟩,⟨⟨Z773,(R (R Z4869 u8 8) u72 72),Z773,Z773⟩,⟨(R Z1494 u85 85),Z6179,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2571,(R (R Z6965 u46 46) u85 85),Z2571,Z2571⟩,⟨Z3317,Z7638,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3750,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1027,Z5208,Z1027,Z1027⟩,⟨Z1628,(R Z6511 u46 46),Z1628,Z1628⟩,⟨Z2850,(R Z7162 u46 46),Z2850,Z2850⟩⟩,⟨⟨Z507,Z4094,Z507,Z507⟩,⟨Z1164,Z5750,Z1164,Z1164⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6759 u4 4),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2977 121),Z7308,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z703,(R (R Z4785 u8 8) u72 72),Z703,Z703⟩,⟨(R u27 Z1367 27),Z6030,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2406,(R (R Z6878 u4 4) u52 52),Z2406,Z2406⟩,⟨Z3245,Z7481,Z3245,Z3245⟩⟩,⟨⟨(R Z799 u8 8),Z4904,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1512,Z6249,Z1512,Z1512⟩,⟨(R u99 Z2630 99),Z6989,(R u99 Z2630 99),(R u99 Z2630 99)⟩,⟨Z3388,Z7685,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3508,(R (R Z7839 u46 46) u52 52),(R u1 Z10 1)⟩,⟨(R u1 Z849 1),Z4963,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1534,Z6341,Z1534,Z1534⟩,⟨(R u101 Z2729 101),Z7041,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z297 u72 72),Z3825,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1095,Z5458,Z1095,Z1095⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),Z6681,(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨(R u104 Z2895 104),Z7199,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z596,Z4526,Z596,Z596⟩,⟨Z1210,Z5894,Z1210,Z1210⟩,⟨(R u44 Z2236 44),(R (R Z6787 u4 4) u46 46),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z3102 u108 108),Z7348,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z723,(R (R Z4815 u8 8) u72 72),Z723,Z723⟩,⟨(R u27 Z1395 27),Z6106,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2454 44),Z6912,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3276,(R Z7555 u46 46),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,Z5039,Z926,Z926⟩,⟨Z1551,(R Z6406 u85 85),Z1551,Z1551⟩,⟨Z2794,Z7071,Z2794,Z2794⟩⟩,⟨⟨(R u1 Z411 1),Z3879,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1111,Z5507,Z1111,Z1111⟩,⟨(R u104 (R u101 Z1935 101) 104),(R Z6719 u4 4),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u121 Z2930 121),Z7233,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z640,(R (R Z4744 u8 8) u72 72),Z640,Z640⟩,⟨(R Z1250 u72 72),(R Z5971 u4 4),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z2304 101),(R (R (R Z6812 u4 4) u46 46) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3173,Z7399,Z3173,Z3173⟩⟩,⟨⟨Z758,(R (R Z4845 u8 8) u72 72),Z758,Z758⟩,⟨(R u91 Z1427 91),(R Z6154 u52 52),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2519 121),Z6944,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3301,(R Z7587 u85 85),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z979 91),Z5142,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1596 91),(R Z6469 u46 46),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2830,Z7113,Z2830,Z2830⟩⟩,⟨⟨Z482,(R (R Z4006 u8 8) u72 72),Z482,Z482⟩,⟨(R Z1143 u85 85),Z5599,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2102 121),(R Z6743 u4 4),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2946,Z7285,Z2946,Z2946⟩⟩,⟨⟨Z676,(R (R Z4769 u8 8) u72 72),Z676,Z676⟩,⟨Z1331,(R Z6009 u4 4),Z1331,Z1331⟩,⟨Z2374,(R Z6836 u4 4),Z2374,Z2374⟩,⟨Z3208,Z7432,Z3208,Z3208⟩⟩,⟨⟨Z777,(R (R Z4875 u8 8) u72 72),Z777,Z777⟩,⟨Z1500,(R Z6209 u46 46),Z1500,Z1500⟩,⟨Z2585,(R Z6969 u85 85),Z2585,Z2585⟩,⟨Z3339,Z7642,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z194,Z3757,Z194,Z194⟩,⟨Z1031,Z5218,Z1031,Z1031⟩,⟨Z1645,(R Z6517 u52 52),Z1645,Z1645⟩,⟨(R Z2857 u103 103),(R Z7167 u52 52),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z511,Z4178,Z511,Z511⟩,⟨Z1181,Z5803,Z1181,Z1181⟩,⟨(R u99 Z2207 99),(R Z6763 u4 4),(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u121 Z2981 121),(R Z7320 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z707,(R (R Z4795 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1378 91),Z6046,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2412,(R Z6882 u4 4),Z2412,Z2412⟩,⟨Z3258,Z7487,Z3258,Z3258⟩⟩,⟨⟨(R Z803 u8 8),Z4910,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1516,(R Z6277 u52 52),Z1516,Z1516⟩,⟨Z2674,(R (R Z7023 u46 46) u52 52),Z2674,Z2674⟩,⟨Z3415,(R Z7720 u46 46),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R Z7843 u52 52),(R u65 Z20 65)⟩,⟨Z883,Z4970,Z883,Z883⟩,⟨Z1538,Z6353,Z1538,Z1538⟩,⟨(R u101 Z2740 101),Z7050,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z320,Z3837,Z320,Z320⟩,⟨Z1099,Z5463,Z1099,Z1099⟩,⟨(R u37 Z1881 37),(R Z6693 u52 52),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u104 Z2899 104),(R Z7211 u52 52),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z608,Z4610,Z608,Z608⟩,⟨(R Z1224 u8 8),(R Z5954 u4 4),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 (R u36 Z2240 36) 44),(R Z6791 u4 4),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u57 Z3117 57),(R (R Z7384 u46 46) u52 52),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z728,(R (R Z4822 u8 8) u72 72),Z728,Z728⟩,⟨(R u27 Z1399 27),Z6114,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u104 Z2469 104),Z6917,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3282,(R Z7561 u52 52),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3577,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z932,Z5058,Z932,Z932⟩,⟨(R u27 Z1559 27),(R (R Z6428 u46 46) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2802,Z7079,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z437 65),Z3883,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1115,Z5536,Z1115,Z1115⟩,⟨(R u37 Z1972 37),(R (R Z6727 u4 4) u52 52),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2934 121),Z7237,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z645,(R (R Z4751 u8 8) u72 72),Z645,Z645⟩,⟨Z1254,(R Z5975 u4 4),Z1254,Z1254⟩,⟨(R u101 Z2316 101),(R (R Z6816 u4 4) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3193,(R Z7412 u85 85),Z3193,Z3193⟩⟩,⟨⟨Z763,(R (R Z4851 u8 8) u72 72),Z763,Z763⟩,⟨Z1447,Z6164,Z1447,Z1447⟩,⟨(R u121 Z2532 121),Z6948,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3306,(R (R Z7621 u46 46) u85 85),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1000,Z5158,Z1000,Z1000⟩,⟨Z1614,Z6482,Z1614,Z1614⟩,⟨Z2834,Z7117,Z2834,Z2834⟩⟩,⟨⟨Z486,(R (R Z4034 u8 8) u72 72),Z486,Z486⟩,⟨Z1147,Z5718,Z1147,Z1147⟩,⟨(R u44 (R u34 Z2119 34) 44),(R Z6747 u4 4),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u57 Z2951 57),Z7292,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z683,(R (R Z4773 u8 8) u72 72),Z683,Z683⟩,⟨Z1350,(R (R Z6016 u4 4) u52 52),Z1350,Z1350⟩,⟨Z2379,(R (R (R Z6870 u4 4) u46 46) u52 52),Z2379,Z2379⟩,⟨Z3214,(R Z7440 u52 52),Z3214,Z3214⟩⟩,⟨⟨Z783,(R (R Z4888 u8 8) u72 72),Z783,Z783⟩,⟨Z1504,(R Z6217 u52 52),Z1504,Z1504⟩,⟨(R Z2591 u98 98),Z6977,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3375,(R Z7677 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3787,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1035,Z5424,Z1035,Z1035⟩,⟨Z1652,Z6532,Z1652,Z1652⟩,⟨Z2868,Z7172,Z2868,Z2868⟩⟩,⟨⟨(R u91 Z546 91),Z4226,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1193,Z5812,Z1193,Z1193⟩,⟨(R u44 Z2224 44),(R Z6767 u4 4),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7328 u52 52) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z711,(R (R Z4800 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1382 91),Z6056,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2420,Z6887,Z2420,Z2420⟩,⟨Z3263,(R Z7500 u85 85),Z3263,Z3263⟩⟩,⟨⟨Z810,Z4918,Z810,Z810⟩,⟨Z1520,(R Z6297 u85 85),Z1520,Z1520⟩,⟨Z2691,(R Z7027 u52 52),Z2691,Z2691⟩,⟨Z3443,Z7725,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,Z7847,(R u65 Z25 65)⟩,⟨Z906,Z5003,Z906,Z906⟩,⟨Z1542,(R Z6379 u46 46),Z1542,Z1542⟩,⟨(R Z2776 u38 38),Z7056,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z324 u8 8),Z3861,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1103,Z5480,Z1103,Z1103⟩,⟨(R u101 Z1892 101),Z6702,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u104 Z2904 104),(R (R Z7221 u46 46) u85 85),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R Z616 u108 108),Z4670,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1229,(R Z5961 u4 4),Z1229,Z1229⟩,⟨(R u44 Z2246 44),(R Z6795 u4 4),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z3137 121),(R Z7388 u52 52),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z739,(R (R Z4826 u8 8) u72 72),Z739,Z739⟩,⟨(R u27 Z1403 27),Z6122,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u104 Z2476 104),(R Z6928 u52 52),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3292,(R (R Z7572 u46 46) u85 85),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z941 27),Z5090,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1572 27),(R Z6438 u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2806,(R Z7091 u52 52),Z2806,Z2806⟩⟩,⟨⟨Z455,(R (R Z3974 u8 8) u72 72),Z455,Z455⟩,⟨Z1135,Z5569,Z1135,Z1135⟩,⟨(R u104 (R (R Z2058 u100 100) u103 103) 104),(R Z6731 u4 4),(R u104 (R (R Z2058 u100 100) u103 103) 104),(R u104 (R (R Z2058 u100 100) u103 103) 104)⟩,⟨(R u121 Z2938 121),Z7246,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z666,(R (R Z4756 u8 8) u72 72),Z666,Z666⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5981 u4 4),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2325,(R Z6824 u4 4),Z2325,Z2325⟩,⟨Z3200,(R Z7420 u85 85),Z3200,Z3200⟩⟩,⟨⟨Z768,(R (R Z4856 u8 8) u72 72),Z768,Z768⟩,⟨Z1470,Z6168,Z1470,Z1470⟩,⟨(R u34 Z2558 34),Z6956,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3312,(R (R Z7627 u52 52) u85 85),Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z175,Z3668,Z175,Z175⟩,⟨Z1018,Z5189,Z1018,Z1018⟩,⟨Z1621,Z6488,Z1621,Z1621⟩,⟨Z2841,(R Z7158 u46 46),Z2841,Z2841⟩⟩,⟨⟨Z498,Z4054,Z498,Z498⟩,⟨Z1154,Z5724,Z1154,Z1154⟩,⟨Z2162,(R (R Z6751 u4 4) u85 85),Z2162,Z2162⟩,⟨(R u121 Z2973 121),(R Z7301 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z699,(R (R Z4781 u8 8) u72 72),Z699,Z699⟩,⟨Z1356,(R Z6024 u4 4),Z1356,Z1356⟩,⟨Z2398,(R (R Z6874 u4 4) u52 52),Z2398,Z2398⟩,⟨Z3233,(R Z7476 u46 46),Z3233,Z3233⟩⟩,⟨⟨Z790,(R (R Z4900 u8 8) u72 72),Z790,Z790⟩,⟨Z1508,Z6237,Z1508,Z1508⟩,⟨(R (R Z2618 u35 35) u52 52),Z6981,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,⟨Z3382,Z7681,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z247,Z3813,Z247,Z247⟩,⟨Z1044,Z5436,Z1044,Z1044⟩,⟨Z1657,(R (R Z6659 u46 46) u52 52),Z1657,Z1657⟩,⟨Z2887,(R Z7184 u52 52),Z2887,Z2887⟩⟩,⟨⟨(R u91 Z555 91),Z4286,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1197 u85 85),Z5820,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z6775 u4 4) u52 52),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7332,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z715,(R (R Z4806 u8 8) u72 72),Z715,Z715⟩,⟨(R u91 Z1387 91),(R Z6086 u52 52),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2429 u103 103),Z6896,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3267,Z7509,Z3267,Z3267⟩⟩,⟨⟨Z819,Z4928,Z819,Z819⟩,⟨Z1524,Z6305,Z1524,Z1524⟩,⟨(R Z2697 u100 100),(R Z7032 u52 52),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3449,Z7731,Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,(R Z7836 u46 46),(R u1 Z5 1)⟩,⟨(R Z829 u72 72),Z4958,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1530,(R Z6333 u52 52),Z1530,Z1530⟩,⟨(R u37 Z2710 37),Z7037,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R Z294 u72 72),Z3822,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1066,Z5455,Z1066,Z1066⟩,⟨(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103),(R Z6668 u46 46),(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103)⟩,⟨Z2892,(R Z7196 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u44 Z584 44),Z4442,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1203,Z5870,Z1203,Z1203⟩,⟨(R u44 Z2233 44),(R (R Z6780 u4 4) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z3099 u108 108),Z7341,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z720,(R (R Z4812 u8 8) u72 72),Z720,Z720⟩,⟨(R u91 Z1392 91),Z6098,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2441 44),Z6905,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3273,(R Z7552 u46 46),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3550,Z7852,(R (R u65 Z34 65) u97 97)⟩,⟨Z918,Z5026,Z918,Z918⟩,⟨Z1548,(R Z6401 u85 85),Z1548,Z1548⟩,⟨Z2783,Z7068,Z2783,Z2783⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3874,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1108,Z5504,Z1108,Z1108⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u103 103),(R Z6716 u4 4),(R (R u101 (R Z1904 u97 97) 101) u103 103),(R (R u101 (R Z1904 u97 97) 101) u103 103)⟩,⟨(R u57 Z2927 57),(R Z7226 u85 85),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z628,(R (R Z4737 u8 8) u72 72),Z628,Z628⟩,⟨Z1238,(R Z5968 u4 4),Z1238,Z1238⟩,⟨(R u37 Z2294 37),(R Z6805 u4 4),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3149 121),Z7396,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z753,(R (R Z4836 u8 8) u72 72),Z753,Z753⟩,⟨(R u91 Z1424 91),Z6149,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u57 Z2499 57),(R Z6940 u46 46),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3297,(R (R Z7582 u46 46) u85 85),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z971 91),Z5116,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1590 91),(R Z6446 u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2827,(R Z7104 u85 85),Z2827,Z2827⟩⟩,⟨⟨Z478,(R (R Z3994 u8 8) u72 72),Z478,Z478⟩,⟨Z1140,Z5583,Z1140,Z1140⟩,⟨(R u121 Z2093 121),(R Z6736 u4 4),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2943 121),(R Z7281 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z672,(R (R Z4765 u8 8) u72 72),Z672,Z672⟩,⟨Z1324,(R (R Z6006 u4 4) u46 46),Z1324,Z1324⟩,⟨Z2368,(R (R Z6833 u4 4) u46 46),Z2368,Z2368⟩,⟨Z3205,Z7429,Z3205,Z3205⟩⟩,⟨⟨Z774,(R (R Z4870 u8 8) u72 72),Z774,Z774⟩,⟨(R Z1495 u85 85),(R Z6181 u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2574,(R Z6966 u85 85),Z2574,Z2574⟩,⟨Z3321,(R Z7639 u52 52),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3752,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1028,Z5211,Z1028,Z1028⟩,⟨Z1635,Z6513,Z1635,Z1635⟩,⟨(R Z2853 u103 103),(R Z7163 u52 52),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z508,Z4106,Z508,Z508⟩,⟨Z1168,Z5789,Z1168,Z1168⟩,⟨(R Z2168 u98 98),(R (R Z6760 u4 4) u52 52),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2978 121),(R Z7314 u46 46),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z704,(R (R Z4787 u8 8) u72 72),Z704,Z704⟩,⟨(R u27 Z1368 27),Z6032,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2407,(R (R Z6879 u4 4) u52 52),Z2407,Z2407⟩,⟨Z3246,(R Z7483 u52 52),Z3246,Z3246⟩⟩,⟨⟨Z800,Z4906,Z800,Z800⟩,⟨Z1513,(R Z6269 u46 46),Z1513,Z1513⟩,⟨(R u99 Z2632 99),Z6990,(R u99 Z2632 99),(R u99 Z2632 99)⟩,⟨Z3390,Z7687,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3509,(R Z7840 u46 46),(R u1 Z15 1)⟩,⟨(R u65 Z859 65),Z4964,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1535,Z6345,Z1535,Z1535⟩,⟨(R u101 Z2732 101),(R Z7047 u46 46),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z298,Z3829,Z298,Z298⟩,⟨Z1096,Z5460,Z1096,Z1096⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6686,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨Z2896,Z7201,Z2896,Z2896⟩⟩,⟨⟨Z602,Z4542,Z602,Z602⟩,⟨Z1216,Z5898,Z1216,Z1216⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z6788 u4 4),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R Z3103 u108 108),(R Z7349 u52 52),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z724,(R (R Z4817 u8 8) u72 72),Z724,Z724⟩,⟨(R u27 Z1396 27),Z6109,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u104 Z2463 104),(R Z6913 u52 52),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3277,(R Z7556 u46 46),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3568,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z929,Z5043,Z929,Z929⟩,⟨Z1552,(R Z6408 u85 85),Z1552,Z1552⟩,⟨Z2797,(R Z7076 u46 46),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z415 1),Z3880,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1112,Z5508,Z1112,Z1112⟩,⟨(R u101 Z1939 101),(R Z6720 u4 4),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2931 121),(R Z7234 u52 52),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z642,(R (R Z4745 u8 8) u72 72),Z642,Z642⟩,⟨(R Z1251 u72 72),(R Z5972 u4 4),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2307 101),(R (R Z6813 u4 4) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3179 u46 46),(R Z7405 u46 46),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨Z759,(R (R Z4846 u8 8) u72 72),Z759,Z759⟩,⟨(R u91 Z1428 91),Z6158,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2523 121),Z6945,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3302,(R (R Z7618 u46 46) u85 85),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z980 91),Z5145,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1597 91),(R Z6472 u46 46),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2831,(R Z7114 u52 52),Z2831,Z2831⟩⟩,⟨⟨Z483,(R (R Z4014 u8 8) u72 72),Z483,Z483⟩,⟨(R Z1144 u85 85),Z5606,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2106 121),(R (R Z6744 u4 4) u52 52),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2947 57),Z7286,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z677,(R (R Z4770 u8 8) u72 72),Z677,Z677⟩,⟨Z1344,(R Z6011 u4 4),Z1344,Z1344⟩,⟨Z2376,(R Z6837 u4 4),Z2376,Z2376⟩,⟨Z3209,Z7433,Z3209,Z3209⟩⟩,⟨⟨Z778,(R (R Z4882 u8 8) u72 72),Z778,Z778⟩,⟨Z1501,(R Z6210 u46 46),Z1501,Z1501⟩,⟨(R Z2588 u98 98),(R Z6970 u85 85),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3341,(R (R Z7674 u46 46) u52 52),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3769,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1032,Z5221,Z1032,Z1032⟩,⟨Z1646,(R Z6520 u52 52),Z1646,Z1646⟩,⟨Z2859,(R Z7168 u52 52),Z2859,Z2859⟩⟩,⟨⟨(R u27 Z522 27),Z4198,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1182,Z5804,Z1182,Z1182⟩,⟨(R u99 Z2211 99),(R Z6764 u4 4),(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u121 Z2982 121),(R Z7321 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z708,(R (R Z4797 u8 8) u72 72),Z708,Z708⟩,⟨(R u91 Z1379 91),(R Z6050 u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2414,(R Z6883 u4 4),Z2414,Z2414⟩,⟨Z3259,(R Z7489 u85 85),Z3259,Z3259⟩⟩,⟨⟨Z804,Z4912,Z804,Z804⟩,⟨Z1517,Z6285,Z1517,Z1517⟩,⟨Z2678,(R Z7024 u46 46),Z2678,Z2678⟩,⟨Z3417,(R Z7721 u46 46),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R Z7844 u52 52),(R u65 Z21 65)⟩,⟨Z894,Z4972,Z894,Z894⟩,⟨Z1539,Z6354,Z1539,Z1539⟩,⟨(R Z2748 u85 85),Z7051,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z321 u8 8),Z3841,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1100,Z5473,Z1100,Z1100⟩,⟨(R u37 Z1885 37),(R Z6694 u52 52),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u104 Z2901 104),Z7212,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z612,Z4622,Z612,Z612⟩,⟨(R Z1225 u8 8),(R Z5956 u4 4),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6792 u4 4),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u57 Z3118 57),(R Z7385 u46 46),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z729,(R (R Z4823 u8 8) u72 72),Z729,Z729⟩,⟨(R u27 Z1400 27),(R Z6117 u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u104 Z2470 104),Z6920,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3283,(R Z7562 u52 52),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3579,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z933,Z5072,Z933,Z933⟩,⟨(R u27 Z1560 27),(R Z6429 u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2803,Z7080,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1132,Z5538,Z1132,Z1132⟩,⟨(R u37 Z1973 37),(R Z6728 u4 4),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2935 121),(R Z7242 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z647,(R (R Z4752 u8 8) u72 72),Z647,Z647⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5977 u4 4) u85 85),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2317 101),(R (R Z6817 u4 4) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3194,(R (R Z7417 u46 46) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z764,(R (R Z4852 u8 8) u72 72),Z764,Z764⟩,⟨Z1455,Z6165,Z1455,Z1455⟩,⟨(R Z2537 u97 97),(R Z6953 u46 46),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3308,(R (R Z7622 u46 46) u85 85),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3661,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R (R Z1013 u4 4) u52 52),Z5175,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1615,Z6484,Z1615,Z1615⟩,⟨Z2836,(R Z7122 u46 46),Z2836,Z2836⟩⟩,⟨⟨Z488,(R (R Z4038 u8 8) u72 72),Z488,Z488⟩,⟨Z1148,Z5721,Z1148,Z1148⟩,⟨(R u44 (R u34 Z2131 34) 44),(R Z6748 u4 4),(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨(R u57 Z2953 57),Z7293,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z685,(R (R Z4775 u8 8) u72 72),Z685,Z685⟩,⟨Z1351,(R Z6018 u4 4),Z1351,Z1351⟩,⟨Z2380,(R (R Z6871 u4 4) u46 46),Z2380,Z2380⟩,⟨Z3219,Z7441,Z3219,Z3219⟩⟩,⟨⟨Z784,(R (R Z4891 u8 8) u72 72),Z784,Z784⟩,⟨Z1505,Z6221,Z1505,Z1505⟩,⟨(R Z2592 u98 98),(R Z6978 u52 52),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3376,(R Z7678 u52 52),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3789,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1036,Z5425,Z1036,Z1036⟩,⟨Z1653,(R Z6654 u46 46),Z1653,Z1653⟩,⟨Z2874,(R Z7175 u85 85),Z2874,Z2874⟩⟩,⟨⟨(R u91 Z548 91),Z4242,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1194,Z5813,Z1194,Z1194⟩,⟨(R u44 (R u36 Z2225 36) 44),(R Z6768 u4 4),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7329 u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z712,(R (R Z4801 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1383 91),(R Z6078 u46 46),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2421,(R Z6888 u85 85),Z2421,Z2421⟩,⟨Z3264,(R Z7506 u46 46),Z3264,Z3264⟩⟩,⟨⟨Z813,Z4920,Z813,Z813⟩,⟨Z1521,(R Z6298 u85 85),Z1521,Z1521⟩,⟨(R Z2694 u100 100),Z7029,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3445,(R Z7727 u52 52),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3525,Z7848,(R u65 Z26 65)⟩,⟨Z908,Z5009,Z908,Z908⟩,⟨Z1543,Z6381,Z1543,Z1543⟩,⟨(R Z2777 u38 38),(R Z7062 u46 46),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z326,Z3862,Z326,Z326⟩,⟨Z1104,Z5485,Z1104,Z1104⟩,⟨(R u101 Z1893 101),Z6704,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u104 Z2905 104),(R Z7222 u85 85),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R Z617 u108 108),Z4726,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1231,(R Z5963 u4 4),Z1231,Z1231⟩,⟨Z2276,(R (R Z6800 u4 4) u46 46),Z2276,Z2276⟩,⟨(R u121 Z3138 121),Z7390,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z742,(R (R Z4827 u8 8) u72 72),Z742,Z742⟩,⟨(R u27 Z1404 27),Z6124,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2477,Z6930,Z2477,Z2477⟩,⟨Z3293,(R Z7573 u85 85),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3598,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z945 27),Z5091,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1580 91),(R Z6440 u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2811,Z7094,Z2811,Z2811⟩⟩,⟨⟨Z459,(R (R Z3978 u8 8) u72 72),Z459,Z459⟩,⟨Z1136,Z5570,Z1136,Z1136⟩,⟨(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104),(R Z6732 u4 4),(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u100 100) u103 103) 104)⟩,⟨(R u121 Z2939 121),Z7247,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z668,(R (R Z4757 u8 8) u72 72),Z668,Z668⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5982 u4 4),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2356,(R (R Z6825 u4 4) u52 52),Z2356,Z2356⟩,⟨Z3201,(R Z7421 u85 85),Z3201,Z3201⟩⟩,⟨⟨Z770,(R (R Z4857 u8 8) u72 72),Z770,Z770⟩,⟨Z1476,Z6173,Z1476,Z1476⟩,⟨(R u34 Z2560 34),Z6958,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3313,(R (R Z7628 u52 52) u85 85),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z181,Z3670,Z181,Z181⟩,⟨Z1021,Z5190,Z1021,Z1021⟩,⟨Z1622,Z6489,Z1622,Z1622⟩,⟨Z2843,(R (R Z7159 u46 46) u52 52),Z2843,Z2843⟩⟩,⟨⟨Z501,Z4066,Z501,Z501⟩,⟨Z1158,Z5735,Z1158,Z1158⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6752 u4 4),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2974 121),(R Z7303 u52 52),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z700,(R (R Z4782 u8 8) u72 72),Z700,Z700⟩,⟨Z1357,(R Z6025 u4 4),Z1357,Z1357⟩,⟨Z2401,(R Z6875 u4 4),Z2401,Z2401⟩,⟨Z3234,(R Z7477 u46 46),Z3234,Z3234⟩⟩,⟨⟨Z793,(R (R Z4901 u8 8) u72 72),Z793,Z793⟩,⟨Z1509,(R Z6241 u85 85),Z1509,Z1509⟩,⟨Z2621,(R Z6986 u46 46),Z2621,Z2621⟩,⟨Z3384,(R Z7682 u52 52),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3816,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1046,Z5441,Z1046,Z1046⟩,⟨Z1658,(R Z6662 u46 46),Z1658,Z1658⟩,⟨(R u104 Z2888 104),Z7186,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u91 Z557 91),Z4342,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1198 u85 85),Z5824,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2229 44),(R Z6776 u4 4),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3052,(R Z7337 u46 46),Z3052,Z3052⟩⟩,⟨⟨Z716,(R (R Z4807 u8 8) u72 72),Z716,Z716⟩,⟨(R u91 Z1388 91),Z6090,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2430 u103 103),(R Z6897 u52 52),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3268,Z7510,Z3268,Z3268⟩⟩,⟨⟨Z822,Z4952,Z822,Z822⟩,⟨Z1525,(R Z6325 u46 46),Z1525,Z1525⟩,⟨(R Z2698 u100 100),(R Z7033 u52 52),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3462,Z7732,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R (R Z7837 u46 46) u52 52),(R u1 Z6 1)⟩,⟨(R u1 Z836 1),Z4959,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1531,(R Z6334 u52 52),Z1531,Z1531⟩,⟨(R u37 Z2714 37),Z7038,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z295 u72 72),Z3823,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1067,Z5456,Z1067,Z1067⟩,⟨(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103),(R Z6670 u46 46),(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103)⟩,⟨(R u104 Z2893 104),Z7197,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z592,Z4486,Z592,Z592⟩,⟨Z1206,Z5871,Z1206,Z1206⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z6781 u4 4),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨Z3100,Z7342,Z3100,Z3100⟩⟩,⟨⟨Z721,(R (R Z4813 u8 8) u72 72),Z721,Z721⟩,⟨(R u91 Z1393 91),Z6101,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2442 44),Z6906,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3274,(R (R Z7553 u46 46) u52 52),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z35,Z3551,Z35,Z35⟩,⟨Z920,Z5029,Z920,Z920⟩,⟨Z1549,(R Z6402 u85 85),Z1549,Z1549⟩,⟨Z2788,(R Z7069 u85 85),Z2788,Z2788⟩⟩,⟨⟨(R Z352 u103 103),Z3875,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1109,Z5505,Z1109,Z1109⟩,⟨(R u104 (R u101 Z1933 101) 104),(R Z6717 u4 4),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u57 Z2928 57),Z7227,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z634,(R (R Z4740 u8 8) u72 72),Z634,Z634⟩,⟨Z1240,(R Z5969 u4 4),Z1240,Z1240⟩,⟨(R u37 Z2296 37),(R (R Z6806 u4 4) u85 85),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3150 121),Z7397,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z754,(R (R Z4838 u8 8) u72 72),Z754,Z754⟩,⟨(R u91 Z1425 91),Z6150,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2511 u33 33),(R Z6942 u52 52),(R Z2511 u33 33),(R Z2511 u33 33)⟩,⟨Z3299,(R (R Z7584 u52 52) u85 85),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z973 91),Z5127,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1591 91),Z6449,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2828,(R Z7106 u85 85),Z2828,Z2828⟩⟩,⟨⟨Z480,(R (R Z3998 u8 8) u72 72),Z480,Z480⟩,⟨Z1141,Z5587,Z1141,Z1141⟩,⟨(R u121 Z2096 121),(R Z6737 u4 4),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2944 121),(R Z7282 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z673,(R (R Z4766 u8 8) u72 72),Z673,Z673⟩,⟨Z1329,(R (R Z6007 u4 4) u46 46),Z1329,Z1329⟩,⟨Z2369,(R Z6834 u4 4),Z2369,Z2369⟩,⟨Z3206,(R Z7430 u52 52),Z3206,Z3206⟩⟩,⟨⟨Z775,(R (R Z4873 u8 8) u72 72),Z775,Z775⟩,⟨(R Z1498 u85 85),(R Z6182 u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2578,(R (R Z6967 u52 52) u85 85),Z2578,Z2578⟩,⟨Z3326,Z7640,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3754,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1029,Z5213,Z1029,Z1029⟩,⟨Z1641,Z6514,Z1641,Z1641⟩,⟨(R Z2855 u103 103),Z7165,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z509,Z4110,Z509,Z509⟩,⟨Z1173,Z5793,Z1173,Z1173⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6761 u4 4),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2979 121),(R Z7316 u52 52),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z705,(R (R Z4788 u8 8) u72 72),Z705,Z705⟩,⟨(R u27 Z1369 27),Z6038,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2409,(R (R Z6880 u4 4) u52 52),Z2409,Z2409⟩,⟨Z3247,(R Z7484 u52 52),Z3247,Z3247⟩⟩,⟨⟨(R Z801 u8 8),Z4907,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1514,Z6273,Z1514,Z1514⟩,⟨(R u99 Z2639 99),Z6991,(R u99 Z2639 99),(R u99 Z2639 99)⟩,⟨Z3412,(R Z7718 u46 46),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3510,(R Z7841 u46 46),(R (R u1 Z18 1) u33 33)⟩,⟨(R u65 Z866 65),Z4965,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1536,(R Z6349 u85 85),Z1536,Z1536⟩,⟨(R u101 Z2734 101),Z7048,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨Z1097,Z5461,Z1097,Z1097⟩,⟨(R u37 Z1879 37),Z6688,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u104 Z2897 104),Z7203,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z603,Z4550,Z603,Z603⟩,⟨Z1219,(R Z5902 u85 85),Z1219,Z1219⟩,⟨(R u44 (R u36 Z2238 36) 44),(R (R Z6789 u4 4) u52 52),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u57 Z3106 57),Z7351,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z725,(R (R Z4819 u8 8) u72 72),Z725,Z725⟩,⟨(R u27 Z1397 27),Z6110,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2464,Z6915,Z2464,Z2464⟩,⟨Z3279,(R Z7557 u52 52),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z930,Z5051,Z930,Z930⟩,⟨Z1553,(R (R Z6425 u46 46) u85 85),Z1553,Z1553⟩,⟨Z2800,Z7077,Z2800,Z2800⟩⟩,⟨⟨(R u1 Z424 1),Z3881,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1113,Z5521,Z1113,Z1113⟩,⟨(R u101 Z1940 101),(R (R Z6725 u4 4) u46 46),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2932 121),Z7235,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z643,(R (R Z4749 u8 8) u72 72),Z643,Z643⟩,⟨(R Z1252 u72 72),(R Z5973 u4 4),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2310 101),(R (R (R Z6814 u4 4) u52 52) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3181 u46 46),(R Z7407 u52 52),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z760,(R (R Z4847 u8 8) u72 72),Z760,Z760⟩,⟨(R u91 Z1429 91),Z6161,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2525 121),(R Z6946 u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3303,(R (R (R Z7619 u46 46) u52 52) u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3637,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z989,Z5146,Z989,Z989⟩,⟨(R u91 Z1598 91),(R Z6477 u52 52),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2832,Z7115,Z2832,Z2832⟩⟩,⟨⟨Z484,(R (R Z4018 u8 8) u72 72),Z484,Z484⟩,⟨(R Z1145 u85 85),Z5621,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2112 u97 97),(R Z6745 u4 4),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2949 57),(R Z7288 u52 52),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z679,(R (R Z4771 u8 8) u72 72),Z679,Z679⟩,⟨Z1345,(R (R Z6013 u4 4) u52 52),Z1345,Z1345⟩,⟨Z2377,(R Z6838 u4 4),Z2377,Z2377⟩,⟨Z3210,(R Z7438 u46 46),Z3210,Z3210⟩⟩,⟨⟨Z780,(R (R Z4886 u8 8) u72 72),Z780,Z780⟩,⟨Z1502,(R Z6212 u46 46),Z1502,Z1502⟩,⟨Z2589,Z6971,Z2589,Z2589⟩,⟨Z3372,(R Z7675 u46 46),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3775,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1033,Z5297,Z1033,Z1033⟩,⟨Z1649,Z6525,Z1649,Z1649⟩,⟨Z2861,(R Z7169 u52 52),Z2861,Z2861⟩⟩,⟨⟨(R u91 Z541 91),Z4210,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1183,Z5807,Z1183,Z1183⟩,⟨(R u99 Z2214 99),(R Z6765 u4 4),(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7326 u46 46) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z709,(R (R Z4798 u8 8) u72 72),Z709,Z709⟩,⟨(R u91 Z1380 91),(R Z6052 u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2415,Z6885,Z2415,Z2415⟩,⟨Z3260,(R (R Z7497 u52 52) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z807,Z4913,Z807,Z807⟩,⟨Z1518,Z6289,Z1518,Z1518⟩,⟨Z2680,(R Z7025 u46 46),Z2680,Z2680⟩,⟨Z3418,(R Z7722 u46 46),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R Z7845 u52 52),(R u65 Z22 65)⟩,⟨Z898,Z4975,Z898,Z898⟩,⟨Z1540,Z6357,Z1540,Z1540⟩,⟨Z2753,Z7052,Z2753,Z2753⟩⟩,⟨⟨(R Z322 u8 8),Z3854,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1101,Z5474,Z1101,Z1101⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z6698 u52 52),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u104 Z2902 104),(R Z7215 u85 85),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R Z613 u108 108),Z4638,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1227 u8 8),(R Z5957 u4 4),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2242 44),(R (R Z6793 u4 4) u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3132 121),(R Z7386 u46 46),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z732,(R (R Z4824 u8 8) u72 72),Z732,Z732⟩,⟨(R u27 Z1401 27),(R Z6118 u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2471,(R Z6926 u46 46),Z2471,Z2471⟩,⟨Z3288,(R Z7563 u52 52),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,Z5088,Z934,Z934⟩,⟨(R u27 Z1564 27),(R (R Z6433 u52 52) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2804,Z7081,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z443 65),Z3886,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1133,Z5540,Z1133,Z1133⟩,⟨(R u37 Z1974 37),(R Z6729 u4 4),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2936 121),Z7243,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z648,(R (R Z4753 u8 8) u72 72),Z648,Z648⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5978 u4 4) u85 85),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2320 101),(R Z6818 u4 4),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3196,(R Z7418 u85 85),Z3196,Z3196⟩⟩,⟨⟨Z765,(R (R Z4854 u8 8) u72 72),Z765,Z765⟩,⟨Z1467,Z6166,Z1467,Z1467⟩,⟨Z2541,Z6954,Z2541,Z2541⟩,⟨Z3309,(R (R Z7623 u52 52) u85 85),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3663,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R (R Z1014 u4 4) u52 52),Z5177,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1618,Z6485,Z1618,Z1618⟩,⟨Z2837,Z7123,Z2837,Z2837⟩⟩,⟨⟨Z496,(R (R Z4042 u8 8) u72 72),Z496,Z496⟩,⟨Z1151,Z5722,Z1151,Z1151⟩,⟨(R u44 (R u34 Z2132 34) 44),(R Z6749 u4 4),(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,⟨(R u57 Z2955 57),(R Z7294 u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z688,(R (R Z4777 u8 8) u72 72),Z688,Z688⟩,⟨Z1354,(R Z6021 u4 4),Z1354,Z1354⟩,⟨Z2381,(R (R Z6872 u4 4) u46 46),Z2381,Z2381⟩,⟨Z3221,(R Z7474 u46 46),Z3221,Z3221⟩⟩,⟨⟨Z787,(R (R Z4892 u8 8) u72 72),Z787,Z787⟩,⟨Z1506,Z6225,Z1506,Z1506⟩,⟨(R Z2593 u98 98),Z6979,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3378,Z7679,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3810,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1037,Z5431,Z1037,Z1037⟩,⟨Z1654,(R (R Z6657 u46 46) u52 52),Z1654,Z1654⟩,⟨(R (R Z2884 u40 40) u52 52),Z7176,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R u91 Z550 91),Z4246,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1195 u85 85),Z5815,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2226 44),(R (R Z6773 u4 4) u46 46),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7330 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z713,(R (R Z4802 u8 8) u72 72),Z713,Z713⟩,⟨(R u91 Z1384 91),(R Z6080 u46 46),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2424,Z6889,Z2424,Z2424⟩,⟨Z3265,Z7507,Z3265,Z3265⟩⟩,⟨⟨Z815,Z4922,Z815,Z815⟩,⟨Z1522,(R Z6300 u85 85),Z1522,Z1522⟩,⟨Z2695,Z7030,Z2695,Z2695⟩,⟨Z3446,(R Z7728 u52 52),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,(R Z7849 u52 52),(R u65 Z28 65)⟩,⟨Z910,Z5021,Z910,Z910⟩,⟨Z1544,Z6390,Z1544,Z1544⟩,⟨(R Z2778 u38 38),(R Z7064 u52 52),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z343,Z3866,Z343,Z343⟩,⟨Z1105,Z5494,Z1105,Z1105⟩,⟨(R u101 Z1901 101),(R Z6713 u4 4),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2907,(R (R Z7223 u52 52) u85 85),Z2907,Z2907⟩⟩,⟨⟨Z618,(R (R Z4733 u8 8) u72 72),Z618,Z618⟩,⟨Z1232,(R Z5965 u4 4),Z1232,Z1232⟩,⟨(R u37 Z2287 37),(R Z6801 u4 4),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3142 121),(R Z7392 u52 52),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z749,(R (R Z4829 u8 8) u72 72),Z749,Z749⟩,⟨(R u91 Z1421 91),Z6125,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u104 Z2481 104),(R Z6933 u85 85),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3294,(R (R Z7574 u52 52) u85 85),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3602,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z964 91),Z5093,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1584 91),(R Z6441 u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2815,(R Z7095 u85 85),Z2815,Z2815⟩⟩,⟨⟨Z471,(R (R Z3982 u8 8) u72 72),Z471,Z471⟩,⟨Z1137,Z5571,Z1137,Z1137⟩,⟨(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104),(R Z6733 u4 4),(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u100 100) u103 103) 104)⟩,⟨(R u121 Z2940 121),(R Z7278 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z669,(R (R Z4759 u8 8) u72 72),Z669,Z669⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5985 u4 4),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2358,(R Z6826 u4 4),Z2358,Z2358⟩,⟨Z3202,(R Z7422 u85 85),Z3202,Z3202⟩⟩,⟨⟨Z771,(R (R Z4858 u8 8) u72 72),Z771,Z771⟩,⟨Z1477,Z6175,Z1477,Z1477⟩,⟨(R Z2563 u52 52),(R Z6959 u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3314,(R Z7632 u85 85),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3729,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1022,Z5191,Z1022,Z1022⟩,⟨Z1623,Z6491,Z1623,Z1623⟩,⟨Z2845,(R Z7160 u46 46),Z2845,Z2845⟩⟩,⟨⟨Z504,Z4078,Z504,Z504⟩,⟨Z1160,Z5747,Z1160,Z1160⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6753 u4 4),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2975 121),Z7304,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z701,(R (R Z4783 u8 8) u72 72),Z701,Z701⟩,⟨Z1358,(R Z6026 u4 4),Z1358,Z1358⟩,⟨Z2403,(R Z6876 u4 4),Z2403,Z2403⟩,⟨Z3236,(R Z7478 u46 46),Z3236,Z3236⟩⟩,⟨⟨Z796,(R (R Z4902 u8 8) u72 72),Z796,Z796⟩,⟨Z1510,(R Z6242 u85 85),Z1510,Z1510⟩,⟨(R u99 Z2623 99),Z6987,(R u99 Z2623 99),(R u99 Z2623 99)⟩,⟨Z3385,(R Z7683 u52 52),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3817,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1057,Z5443,Z1057,Z1057⟩,⟨(R u36 (R u34 Z1726 34) 36),(R Z6664 u46 46),(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨Z2889,Z7188,Z2889,Z2889⟩⟩,⟨⟨Z560,Z4386,Z560,Z560⟩,⟨Z1199,Z5857,Z1199,Z1199⟩,⟨(R u44 Z2230 44),(R Z6777 u4 4),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z3074 u52 52),Z7338,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z717,(R (R Z4809 u8 8) u72 72),Z717,Z717⟩,⟨(R u91 Z1389 91),Z6093,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2432 u103 103),Z6898,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3269,(R Z7516 u46 46),Z3269,Z3269⟩⟩,⟨⟨(R Z824 u72 72),Z4953,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1527,(R Z6326 u46 46),Z1527,Z1527⟩,⟨(R Z2699 u100 100),Z7034,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3469,(R (R Z7833 u46 46) u52 52),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R (R Z7838 u46 46) u52 52),(R u1 Z9 1)⟩,⟨(R u1 Z842 1),Z4960,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1533,(R Z6336 u52 52),Z1533,Z1533⟩,⟨(R u37 Z2716 37),(R Z7040 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R Z296 u72 72),Z3824,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1068,Z5457,Z1068,Z1068⟩,⟨(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103),(R Z6672 u46 46),(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103)⟩,⟨Z2894,(R Z7198 u52 52),Z2894,Z2894⟩⟩,⟨⟨Z593,Z4522,Z593,Z593⟩,⟨Z1208,Z5882,Z1208,Z1208⟩,⟨(R u44 Z2235 44),(R Z6782 u4 4),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z3101 u108 108),(R Z7347 u46 46),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z722,(R (R Z4814 u8 8) u72 72),Z722,Z722⟩,⟨Z1394,Z6105,Z1394,Z1394⟩,⟨Z2445,(R Z6911 u46 46),Z2445,Z2445⟩,⟨Z3275,(R Z7554 u46 46),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z921,Z5033,Z921,Z921⟩,⟨Z1550,(R Z6405 u85 85),Z1550,Z1550⟩,⟨Z2793,Z7070,Z2793,Z2793⟩⟩,⟨⟨Z406,Z3876,Z406,Z406⟩,⟨Z1110,Z5506,Z1110,Z1110⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z6718 u4 4) u85 85),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u57 Z2929 57),(R Z7232 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z639,(R (R Z4742 u8 8) u72 72),Z639,Z639⟩,⟨Z1242,(R Z5970 u4 4),Z1242,Z1242⟩,⟨(R Z2299 u46 46),(R (R Z6807 u4 4) u85 85),(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨Z3158,(R Z7398 u85 85),Z3158,Z3158⟩⟩,⟨⟨Z755,(R (R Z4842 u8 8) u72 72),Z755,Z755⟩,⟨(R u91 Z1426 91),(R Z6153 u52 52),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2516 121),Z6943,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3300,(R Z7585 u85 85),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z977 91),Z5139,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1592 91),Z6450,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2829,(R Z7112 u46 46),Z2829,Z2829⟩⟩,⟨⟨Z481,(R (R Z4002 u8 8) u72 72),Z481,Z481⟩,⟨(R Z1142 u85 85),Z5596,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u121 Z2100 121),(R (R Z6742 u4 4) u46 46),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2945 121),(R Z7283 u52 52),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z674,(R (R Z4767 u8 8) u72 72),Z674,Z674⟩,⟨Z1330,(R (R Z6008 u4 4) u46 46),Z1330,Z1330⟩,⟨Z2371,(R (R Z6835 u4 4) u52 52),Z2371,Z2371⟩,⟨Z3207,Z7431,Z3207,Z3207⟩⟩,⟨⟨Z776,(R (R Z4874 u8 8) u72 72),Z776,Z776⟩,⟨(R Z1499 u85 85),Z6185,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2580,(R Z6968 u85 85),Z2580,Z2580⟩,⟨Z3327,Z7641,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3756,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1030,Z5216,Z1030,Z1030⟩,⟨Z1644,Z6516,Z1644,Z1644⟩,⟨(R Z2856 u103 103),Z7166,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z510,Z4162,Z510,Z510⟩,⟨Z1180,Z5799,Z1180,Z1180⟩,⟨Z2170,(R Z6762 u4 4),Z2170,Z2170⟩,⟨(R u121 Z2980 121),Z7317,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z706,(R (R Z4790 u8 8) u72 72),Z706,Z706⟩,⟨(R u27 Z1377 27),Z6042,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2411,(R Z6881 u4 4),Z2411,Z2411⟩,⟨Z3257,(R Z7485 u52 52),Z3257,Z3257⟩⟩,⟨⟨(R Z802 u8 8),Z4908,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1515,Z6274,Z1515,Z1515⟩,⟨Z2642,(R Z7022 u46 46),Z2642,Z2642⟩,⟨Z3413,(R (R Z7719 u46 46) u52 52),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3512,(R Z7842 u46 46),(R u65 Z19 65)⟩,⟨(R Z878 u85 85),Z4968,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1537,(R Z6350 u85 85),Z1537,Z1537⟩,⟨(R u101 Z2738 101),(R Z7049 u52 52),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z317,Z3833,Z317,Z317⟩,⟨Z1098,Z5462,Z1098,Z1098⟩,⟨(R u37 Z1880 37),(R Z6690 u52 52),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2898,(R Z7209 u46 46),Z2898,Z2898⟩⟩,⟨⟨Z605,Z4594,Z605,Z605⟩,⟨(R Z1222 u8 8),Z5946,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2239 44),(R Z6790 u4 4),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z3112 57),(R Z7383 u46 46),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z726,(R (R Z4821 u8 8) u72 72),Z726,Z726⟩,⟨(R u27 Z1398 27),Z6113,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2465,Z6916,Z2465,Z2465⟩,⟨Z3280,Z7560,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3575,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z931,Z5053,Z931,Z931⟩,⟨(R u27 Z1554 27),(R (R Z6426 u46 46) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2801,(R Z7078 u52 52),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1114,Z5535,Z1114,Z1114⟩,⟨(R u101 Z1941 101),(R Z6726 u4 4),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2933 121),Z7236,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z644,(R (R Z4750 u8 8) u72 72),Z644,Z644⟩,⟨(R Z1253 u72 72),(R Z5974 u4 4),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2311 101),(R (R Z6815 u4 4) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3186,(R Z7411 u85 85),Z3186,Z3186⟩⟩,⟨⟨Z761,(R (R Z4850 u8 8) u72 72),Z761,Z761⟩,⟨(R u91 Z1430 91),Z6162,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2529 121),Z6947,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3305,(R (R Z7620 u46 46) u85 85),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z990,Z5147,Z990,Z990⟩,⟨Z1606,(R Z6478 u52 52),Z1606,Z1606⟩,⟨Z2833,Z7116,Z2833,Z2833⟩⟩,⟨⟨Z485,(R (R Z4022 u8 8) u72 72),Z485,Z485⟩,⟨(R Z1146 u85 85),Z5661,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2117,(R Z6746 u4 4),Z2117,Z2117⟩,⟨(R u57 Z2950 57),Z7290,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z682,(R (R Z4772 u8 8) u72 72),Z682,Z682⟩,⟨Z1347,(R (R Z6014 u4 4) u52 52),Z1347,Z1347⟩,⟨Z2378,(R (R Z6869 u4 4) u46 46),Z2378,Z2378⟩,⟨Z3211,Z7439,Z3211,Z3211⟩⟩,⟨⟨Z781,(R (R Z4887 u8 8) u72 72),Z781,Z781⟩,⟨Z1503,Z6213,Z1503,Z1503⟩,⟨(R Z2590 u98 98),(R Z6976 u46 46),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3373,(R Z7676 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3786,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1034,Z5420,Z1034,Z1034⟩,⟨Z1650,Z6530,Z1650,Z1650⟩,⟨Z2863,Z7171,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z544 91),Z4222,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1184,Z5811,Z1184,Z1184⟩,⟨(R Z2219 u108 108),(R (R Z6766 u4 4) u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7327 u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z710,(R (R Z4799 u8 8) u72 72),Z710,Z710⟩,⟨(R u91 Z1381 91),Z6054,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2418,Z6886,Z2418,Z2418⟩,⟨Z3262,(R Z7498 u85 85),Z3262,Z3262⟩⟩,⟨⟨Z809,Z4914,Z809,Z809⟩,⟨Z1519,Z6293,Z1519,Z1519⟩,⟨Z2686,(R Z7026 u46 46),Z2686,Z2686⟩,⟨Z3441,(R Z7723 u52 52),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3522,Z7846,(R u65 Z24 65)⟩,⟨Z904,Z4980,Z904,Z904⟩,⟨Z1541,(R Z6377 u46 46),Z1541,Z1541⟩,⟨(R Z2774 u38 38),Z7053,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z323 u8 8),Z3858,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1102,Z5478,Z1102,Z1102⟩,⟨(R u101 Z1891 101),Z6701,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2903,(R Z7216 u85 85),Z2903,Z2903⟩⟩,⟨⟨(R Z614 u108 108),Z4662,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1228,(R Z5958 u4 4),Z1228,Z1228⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z6794 u4 4),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z3136 121),(R Z7387 u46 46),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z733,(R (R Z4825 u8 8) u72 72),Z733,Z733⟩,⟨(R u27 Z1402 27),Z6121,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u104 Z2475 104),Z6927,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3291,(R Z7567 u85 85),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3593,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,Z5089,Z935,Z935⟩,⟨(R u27 Z1566 27),(R (R Z6434 u52 52) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2805,(R Z7089 u46 46),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z450 65),Z3891,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1134,Z5566,Z1134,Z1134⟩,⟨(R u104 Z2051 104),(R Z6730 u4 4),(R u104 Z2051 104),(R u104 Z2051 104)⟩,⟨(R u121 Z2937 121),Z7245,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z665,(R (R Z4754 u8 8) u72 72),Z665,Z665⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5979 u4 4) u85 85),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2322 101),(R (R Z6823 u4 4) u46 46),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3198,(R (R Z7419 u52 52) u85 85),Z3198,Z3198⟩⟩,⟨⟨Z766,(R (R Z4855 u8 8) u72 72),Z766,Z766⟩,⟨Z1469,Z6167,Z1469,Z1469⟩,⟨(R u34 Z2547 34),(R Z6955 u52 52),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3310,(R Z7625 u85 85),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3666,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R (R Z1015 u4 4) u52 52),Z5188,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨Z1620,Z6486,Z1620,Z1620⟩,⟨Z2839,Z7127,Z2839,Z2839⟩⟩,⟨⟨Z497,(R (R Z4046 u8 8) u72 72),Z497,Z497⟩,⟨Z1152,Z5723,Z1152,Z1152⟩,⟨Z2150,(R Z6750 u4 4),Z2150,Z2150⟩,⟨(R u57 Z2956 57),Z7295,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z698,(R (R Z4780 u8 8) u72 72),Z698,Z698⟩,⟨Z1355,(R Z6022 u4 4),Z1355,Z1355⟩,⟨Z2382,(R (R Z6873 u4 4) u46 46),Z2382,Z2382⟩,⟨Z3232,(R (R Z7475 u46 46) u52 52),Z3232,Z3232⟩⟩,⟨⟨Z789,(R (R Z4898 u8 8) u72 72),Z789,Z789⟩,⟨Z1507,Z6233,Z1507,Z1507⟩,⟨Z2594,Z6980,Z2594,Z2594⟩,⟨Z3380,Z7680,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3811,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1040,Z5432,Z1040,Z1040⟩,⟨Z1656,(R (R Z6658 u46 46) u52 52),Z1656,Z1656⟩,⟨Z2886,(R Z7182 u46 46),Z2886,Z2886⟩⟩,⟨⟨(R u91 Z554 91),Z4250,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1196 u85 85),Z5816,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2227 44),(R Z6774 u4 4),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7331 u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z714,(R (R Z4804 u8 8) u72 72),Z714,Z714⟩,⟨(R u91 Z1385 91),Z6082,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2427,(R Z6895 u46 46),Z2427,Z2427⟩,⟨Z3266,(R Z7508 u52 52),Z3266,Z3266⟩⟩,⟨⟨Z816,Z4923,Z816,Z816⟩,⟨Z1523,Z6301,Z1523,Z1523⟩,⟨(R Z2696 u100 100),(R Z7031 u52 52),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3447,(R Z7729 u52 52),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3545,(R Z7850 u52 52),(R u65 Z29 65)⟩,⟨Z911,Z5022,Z911,Z911⟩,⟨Z1546,Z6393,Z1546,Z1546⟩,⟨(R Z2779 u38 38),Z7066,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3868,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1106,Z5496,Z1106,Z1106⟩,⟨(R u101 Z1902 101),(R Z6714 u4 4),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2918 57),(R Z7224 u85 85),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z621,(R (R Z4734 u8 8) u72 72),Z621,Z621⟩,⟨Z1234,(R Z5966 u4 4),Z1234,Z1234⟩,⟨(R u37 Z2290 37),(R (R Z6802 u4 4) u52 52),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3143 121),(R Z7393 u52 52),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z751,(R (R Z4834 u8 8) u72 72),Z751,Z751⟩,⟨(R u91 Z1422 91),(R Z6145 u46 46),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2484 u108 108),Z6934,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3295,(R Z7575 u85 85),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3603,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u91 Z967 91),Z5100,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1585 91),(R Z6442 u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2823,(R (R Z7101 u46 46) u85 85),Z2823,Z2823⟩⟩,⟨⟨Z472,(R (R Z3986 u8 8) u72 72),Z472,Z472⟩,⟨Z1138,Z5574,Z1138,Z1138⟩,⟨(R u104 (R (R Z2061 u72 72) u103 103) 104),(R Z6734 u4 4),(R u104 (R (R Z2061 u72 72) u103 103) 104),(R u104 (R (R Z2061 u72 72) u103 103) 104)⟩,⟨(R u121 Z2941 121),(R (R Z7279 u46 46) u52 52),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z670,(R (R Z4760 u8 8) u72 72),Z670,Z670⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5986 u4 4),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2359,(R Z6827 u4 4),Z2359,Z2359⟩,⟨Z3203,Z7423,Z3203,Z3203⟩⟩,⟨⟨Z772,(R (R Z4868 u8 8) u72 72),Z772,Z772⟩,⟨Z1483,Z6177,Z1483,Z1483⟩,⟨Z2568,(R Z6960 u85 85),Z2568,Z2568⟩,⟨Z3315,(R Z7637 u46 46),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3733,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1025,Z5192,Z1025,Z1025⟩,⟨Z1626,(R Z6509 u46 46),Z1626,Z1626⟩,⟨Z2847,(R Z7161 u46 46),Z2847,Z2847⟩⟩,⟨⟨Z506,Z4090,Z506,Z506⟩,⟨Z1162,Z5748,Z1162,Z1162⟩,⟨(R Z2166 u108 108),(R (R Z6758 u4 4) u46 46),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2976 121),Z7305,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z702,(R (R Z4784 u8 8) u72 72),Z702,Z702⟩,⟨(R u27 Z1362 27),(R Z6027 u4 4),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2404,(R Z6877 u4 4),Z2404,Z2404⟩,⟨Z3237,(R Z7479 u52 52),Z3237,Z3237⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4903 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1511,Z6245,Z1511,Z1511⟩,⟨(R u99 Z2626 99),(R Z6988 u52 52),(R u99 Z2626 99),(R u99 Z2626 99)⟩,⟨Z3386,(R Z7684 u52 52),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3818,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1063,Z5447,Z1063,Z1063⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z6665 u46 46),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2890,(R Z7189 u85 85),Z2890,Z2890⟩⟩,⟨⟨Z565,Z4394,Z565,Z565⟩,⟨(R Z1200 u85 85),Z5861,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z6778 u4 4),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨Z3089,(R Z7339 u52 52),Z3089,Z3089⟩⟩,⟨⟨Z718,(R (R Z4810 u8 8) u72 72),Z718,Z718⟩,⟨(R u91 Z1390 91),Z6094,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2434 u103 103),Z6899,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3270,Z7519,Z3270,Z3270⟩⟩,⟨⟨(R Z827 u72 72),Z4955,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1528,(R Z6327 u46 46),Z1528,Z1528⟩,⟨Z2700,Z7035,Z2700,Z2700⟩,⟨Z3470,(R Z7834 u46 46),Z3470,Z3470⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27982 ok27982)
