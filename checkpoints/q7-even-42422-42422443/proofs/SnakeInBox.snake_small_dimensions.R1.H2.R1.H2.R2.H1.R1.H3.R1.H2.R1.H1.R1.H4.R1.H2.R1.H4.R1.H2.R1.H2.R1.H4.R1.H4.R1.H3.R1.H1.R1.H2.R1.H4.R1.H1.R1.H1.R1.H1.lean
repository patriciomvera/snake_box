import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s31146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9408965512754617893054) (lf 57349) (lf 57349)) (node (lf 123708011454617) (lf 1116985075893731368) (lf 123708011454617) (lf 123708011454617)) (node (lf 7010609527555859234970) (lf 1144001175227007006) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101321377) (lf 8559928836122088685576) (lf 15101321377) (lf 15101321377))) (node (node (lf 96216999387271) (lf 3375385) (lf 96216999387271) (lf 96216999387271)) (node (lf 128104984289447) (lf 139647305891952) (lf 128104984289447) (lf 128104984289447)) (node (lf 12953575583) (lf 9150539918246993887276) (lf 12953575583) (lf 12953575583)) (node (lf 62129454243881) (lf 114359544709146) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10268893319) (lf 3227975) (lf 10268893319) (lf 10268893319)) (node (lf 91277957943850287122169894) (lf 8486258962213521129496) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1925327) (lf 9298113881832055013440) (lf 1925327) (lf 1925327)) (node (lf 70926084202605) (lf 13959397456) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 103364831715476) (lf 3309953) (lf 103364831715476) (lf 103364831715476)) (node (lf 103916265447589) (lf 783712104586002460) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868569) (lf 16577101844) (lf 16711868569) (lf 16711868569)) (node (lf 2039929) (lf 9445777888822361391136) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335443) (lf 70926889525313) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 954862086377865268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738221977645) (lf 810740299420041256) (lf 35738221977645) (lf 35738221977645)) (node (lf 15772442787) (lf 8707628889501600137224) (lf 15772442787) (lf 15772442787))) (node (node (lf 114910844559497) (lf 3522847) (lf 114910844559497) (lf 114910844559497)) (node (lf 1400875) (lf 810740301567524904) (lf 1400875) (lf 1400875)) (node (lf 96718788228421268288241696) (lf 864786793483468846) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807751488355205353373736) (lf 129753110380576) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10330428900450345598984) (lf 3277151) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7010555477762724118670) (lf 9371810764144247308312) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040845519) (lf 9372081002112122585152) (lf 16040845519) (lf 16040845519)) (node (lf 111225898279994892218925104) (lf 130857453863016) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 88521357582479) (lf 126453502009446) (lf 88521357582479) (lf 88521357582479)) (node (lf 1515671) (lf 9297996768450533867548) (lf 1515671) (lf 1515671)) (node (lf 1126021967331868826) (lf 1466460) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17114833147) (lf 8560226095687728234544) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 10134560903) (lf 1157564759124410592) (lf 10134560903) (lf 10134560903)) (node (lf 125906229502117) (lf 1008911878976176192) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916399665309) (lf 1008898683024703528) (lf 103916399665309) (lf 103916399665309)) (node (lf 15638241445) (lf 87970459942926) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944596496403) (lf 3244331) (lf 15944596496403) (lf 15944596496403)) (node (lf 26941055131685) (lf 1135012668878323776) (lf 26941055131685) (lf 26941055131685)) (node (lf 141300197695665) (lf 9150449850652492824628) (lf 141300197695665) (lf 141300197695665)) (node (lf 16846282987) (lf 108863060230186) (lf 16846282987) (lf 16846282987))) (node (node (lf 32437673615379) (lf 3162479) (lf 32437673615379) (lf 32437673615379)) (node (lf 11215908654132681343016) (lf 7895918118056491204636) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698586323) (lf 1135043453861691464) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 6936669407425293664276) (lf 1859795) (lf 1859795))) (node (node (lf 8191210140077751713934) (lf 711654512359882780) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8120639541) (lf 8265105201110486532124) (lf 8120639541) (lf 8120639541)) (node (lf 1576329145255452758) (lf 1071955127135223822) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 114852675792889672658419772) (lf 8560289163674697580624) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 92918464454789) (lf 3383707) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745419399) (lf 117657073221718) (lf 11745419399) (lf 11745419399)) (node (lf 9298023808194401697964) (lf 6862999537914772619308) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108608413863) (lf 93468420816916) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117110136316053) (lf 3424567) (lf 117110136316053) (lf 117110136316053)) (node (lf 130304007577765) (lf 6420169582758764707864) (lf 130304007577765) (lf 130304007577765)) (node (lf 1468220762355195910) (lf 9150449853951027707962) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 69826572574823) (lf 140749300564016) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 33537319477275) (lf 3473785) (lf 33537319477275) (lf 33537319477275)) (node (lf 797232803100295312) (lf 756690506821730332) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443416725) (lf 1035953266137808996) (lf 16443416725) (lf 16443416725)) (node (lf 16712114389) (lf 8560181047596826542106) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521357631641) (lf 774706006654812190) (lf 88521357631641) (lf 88521357631641)) (node (lf 16711622809) (lf 9372080982320913285148) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918370892693662) (lf 87970057289736) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023824991)))) (node (node (node (node (lf 286727) (lf 70927023841377) (lf 286727) (lf 286727)) (node (lf 8265006124671624773784) (lf 1008900883859898412) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9224227823600260169882) (lf 1144001175227334686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248821457) (lf 6051198663690790535176) (lf 17248821457) (lf 17248821457))) (node (node (lf 7600770206283894702214) (lf 3490073) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 128104984289445) (lf 702645114417414168) (lf 128104984289445) (lf 128104984289445)) (node (lf 17114325179) (lf 1008900882047959084) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642341) (lf 129752707727386) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10671546503) (lf 3178833) (lf 10671546503) (lf 10671546503)) (node (lf 97318524510351) (lf 8412490000317058220056) (lf 97318524510351) (lf 97318524510351)) (node (lf 1925259) (lf 9150593972437638709312) (lf 1925259) (lf 1925259)) (node (lf 62129856913457) (lf 130855843250256) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 52229017165839) (lf 86871083409438) (lf 52229017165839) (lf 52229017165839)) (node (lf 6936804533563976614036) (lf 7822230220953321111580) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711950489) (lf 16577200160) (lf 16711950489) (lf 16711950489)) (node (lf 13872496543863466164280) (lf 936838888621211684) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 2483200005) (lf 70926620958785) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 1135006071473012788) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723839311917) (lf 864783494948585512) (lf 68723839311917) (lf 68723839311917)) (node (lf 13134604255219359170596) (lf 8560136001704948105224) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 936845489248256136) (lf 3277089) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1342104577746755618) (lf 92368641327144) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 106115691421873) (lf 1008901981559586862) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835899561) (lf 96768029491236) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10805780631) (lf 3375457) (lf 10805780631) (lf 10805780631)) (node (lf 8781505959783715618958) (lf 9298167903037351002136) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 1117015860944044104) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 140753461313646) (lf 811091) (lf 811091))) (node (node (lf 122608365609119) (lf 139647641542782) (lf 122608365609119) (lf 122608365609119)) (node (lf 1466519) (lf 8412580074508629049372) (lf 1466519) (lf 1466519)) (node (lf 8389402717) (lf 15570722920) (lf 8389402717) (lf 8389402717)) (node (lf 17114816747) (lf 1071960072789917756) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11208351879) (lf 1157564758855778496) (lf 11208351879) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 1116998270033264704) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100906021021) (lf 8486529186987256873000) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443547813) (lf 103363622961166) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190542357) (lf 3359023) (lf 46731190542357) (lf 46731190542357)) (node (lf 59926403964965) (lf 123154966904928) (lf 59926403964965) (lf 59926403964965)) (node (lf 9445602264933595545776) (lf 98963563282484) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1941613) (lf 127554758180906) (lf 1941613) (lf 1941613))) (node (node (lf 87421711769747) (lf 3285391) (lf 87421711769747) (lf 87421711769747)) (node (lf 11216124835161333678120) (lf 9297870667660967264284) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14698569875) (lf 1144030862041284692) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 6936714443421567451156) (lf 2007157) (lf 2007157))) (node (node (lf 53328528793629) (lf 810733704162213916) (lf 53328528793629) (lf 53328528793629)) (node (lf 3825541145) (lf 9150593952646429409308) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862875) (lf 936847140192911402) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224768237) (lf 8781695128555888640080) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 756683911430455428) (lf 3260681) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1384489) (lf 1026943869671735392) (lf 1384489) (lf 1384489)) (node (lf 9298023808193998979228) (lf 9297969755648862617644) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 131407143297191) (lf 114359142055956) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6641530511650192507012) (lf 3195197) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1062946280693907620) (lf 8264843990133075312664) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 117661570228358) (lf 1008908578629353530) (lf 117661570228358) (lf 117661570228358)) (node (lf 1648379043718676526) (lf 122058407919676) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 33537319477269) (lf 3219847) (lf 33537319477269) (lf 33537319477269)) (node (lf 434227) (lf 6641602571436743295004) (lf 434227) (lf 434227)) (node (lf 14967038163) (lf 1144040757645934694) (lf 14967038163) (lf 14967038163)) (node (lf 16980549813) (lf 7674638256163890004000) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357598865) (lf 963857191004717086) (lf 88521357598865) (lf 88521357598865)) (node (lf 94905178124558541550665770) (lf 7895981169550786134046) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010329693) (lf 103363220307976) (lf 70925010329693) (lf 70925010329693)) (lf 141304358985967)))) (node (node (node (node (lf 1138821) (lf 70927023808577) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 1144008872681259052) (lf 1335331) (lf 1335331)) (node (lf 35738222026781) (lf 774711499716657192) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564843680) (lf 6493992579054663139336) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 88520417992841) (lf 3277083) (lf 88520417992841) (lf 88520417992841)) (node (lf 128105521225897) (lf 810733704497758236) (lf 128105521225897) (lf 128105521225897)) (node (lf 1581121) (lf 9371972904725949218860) (lf 1581121) (lf 1581121)) (node (lf 66527500738601) (lf 93469226123296) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1253401) (lf 3391829) (lf 1253401) (lf 1253401)) (node (lf 105015240155279) (lf 8264925054926368129048) (lf 105015240155279) (lf 105015240155279)) (node (lf 893021) (lf 9150611986836148224064) (lf 893021) (lf 893021)) (node (lf 70926084186217) (lf 15838576732) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 86441664234464075638292494) (lf 98965711314996) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 9002857884217955877012) (lf 8486313007608072929308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136353804877976) (lf 12013928496) (lf 136353804877976) (lf 136353804877976)) (node (lf 141303956185273) (lf 7674638261661448142890) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 11074183301) (lf 141304359002361) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414891845003001860) (lf 1008908580441292858) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 68723570810909) (lf 1008898681950765096) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906676963) (lf 8781587002582412951560) (lf 15906676963) (lf 15906676963))) (node (node (lf 1812111379) (lf 3309861) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 810743600102408238) (lf 102816082649251) (lf 102816082649251)) (node (lf 141300197744801) (lf 1135002771931398190) (lf 141300197744801) (lf 141300197744801)) (node (lf 1117020816129425576) (lf 11006607396) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12416393365) (lf 3539297) (lf 12416393365) (lf 12416393365)) (node (lf 62125695688749) (lf 1143997876692451352) (lf 62125695688749) (lf 62125695688749)) (node (lf 15034097870) (lf 1117018059967332424) (lf 15034097870) (lf 15034097870)) (node (lf 2007267) (lf 7674611224670521081870) (lf 2007267) (lf 2007267))) (node (node (lf 122608365592731) (lf 810731505138958360) (lf 122608365592731) (lf 122608365592731)) (node (lf 1368215) (lf 9298023790048298139676) (lf 1368215) (lf 1368215)) (node (lf 68725718556701) (lf 15973376110) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 9445669823322025230406) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 6912548903) (lf 9329049672) (lf 6912548903) (lf 6912548903)) (node (lf 106115557073053) (lf 9150620980841263448104) (lf 106115557073053) (lf 106115557073053)) (node (lf 61029942616135) (lf 122055320911886) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 83418980840616371656237074) (lf 3244337) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 59927477755949) (lf 126453501788262) (lf 59927477755949) (lf 59927477755949)) (node (lf 9445602263833815416992) (lf 9371954894725486215220) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 68726792429613) (lf 103365904662576) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 120409073868947) (lf 3441009) (lf 120409073868947) (lf 120409073868947)) (node (lf 106114751783081) (lf 6641584557038233780252) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544308438262509879316) (lf 9371972933313251541088) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131061) (lf 936830092528189460) (lf 8121131061) (lf 8121131061))) (node (node (lf 35736342732825) (lf 954848892238331932) (lf 35736342732825) (lf 35736342732825)) (node (lf 12416622761) (lf 9371972895929856196636) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612375) (lf 1062963873282097232) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104664527037) (lf 1153043558988234844) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1171595) (lf 3211535) (lf 1171595) (lf 1171595)) (node (lf 57727649128457) (lf 1135030260728823904) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362592287) (lf 9297996777246626889772) (lf 4362592287) (lf 4362592287)) (node (lf 9076870068535266164902) (lf 129752305074196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230220957683957892) (lf 3350935) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1433647) (lf 6641539518842936737816) (lf 1433647) (lf 1433647)) (node (lf 57729796874311) (lf 1135009369001164858) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203773452463) (lf 140750105870396) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85837127663781805736280084) (lf 3416479) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1466531) (lf 8264916049926136627228) (lf 1466531) (lf 1466531)) (node (lf 14967038103) (lf 9372081032898448162936) (lf 14967038103) (lf 14967038103)) (node (lf 991351) (lf 8191291205416773091360) (lf 991351) (lf 991351))) (node (node (lf 123708011454623) (lf 1134993976845107230) (lf 123708011454623) (lf 123708011454623)) (node (lf 138001528627387) (lf 8486285987109820284958) (lf 138001528627387) (lf 138001528627387)) (node (lf 70925010329633) (lf 122054918258696) (lf 70925010329633) (lf 70925010329633)) (lf 141304358756543)))) (node (node (node (node (lf 1204359) (lf 70926889590897) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 1116988374428614702) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860085) (lf 9371720700947792756776) (lf 68723570860085) (lf 68723570860085)) (node (lf 15504023779) (lf 9445471630853560107016) (lf 15504023779) (lf 15504023779))) (node (node (lf 114909770817679) (lf 3490077) (lf 114909770817679) (lf 114909770817679)) (node (lf 8560081976655523119240) (lf 1134992877669023772) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 70922862534705) (lf 9298276000423524368428) (lf 70922862534705) (lf 70922862534705)) (node (lf 62129453998121) (lf 114359947362336) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 31338296188937) (lf 3178845) (lf 31338296188937) (lf 31338296188937)) (node (lf 105015105904783) (lf 8265006119719660945432) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448463) (lf 1135012667536048192) (lf 14027448463) (lf 14027448463)) (node (lf 70926084153393) (lf 129757271130206) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 88521357615255) (lf 116557897359444) (lf 88521357615255) (lf 88521357615255)) (node (lf 93696104730989123072213014) (lf 9371756723147742019612) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 13959299123) (lf 16846151899) (lf 16846151899)) (node (lf 8523849851) (lf 936842187156095018) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1006706695) (lf 141304224751841) (lf 1006706695) (lf 1006706695)) (node (lf 99517413531813) (lf 1144016569262653498) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557187757) (lf 1116985074618269736) (lf 106115557187757) (lf 106115557187757)) (node (lf 15906709733) (lf 9445777875628221857800) (lf 15906709733) (lf 15906709733))) (node (node (lf 14161207443) (lf 3457321) (lf 14161207443) (lf 14161207443)) (node (lf 8633913991695816810634) (lf 1008908580776837178) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 106115557105825) (lf 837768494254080052) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906726115) (lf 130852890460196) (lf 15906726115) (lf 15906726115))) (node (node (lf 12416393353) (lf 3178857) (lf 12416393353) (lf 12416393353)) (node (lf 35737416605737) (lf 6198817663272125448220) (lf 35737416605737) (lf 35737416605737)) (node (lf 15034097808) (lf 1144040757645852744) (lf 15034097808) (lf 15034097808)) (node (lf 2023603) (lf 8560181040999756775438) (lf 2023603) (lf 2023603))) (node (node (lf 8191075032088930599054) (lf 83572212760600) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1515577) (lf 85769423749148) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 806232303759261710) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889492573) (lf 1044949469739319376) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 9740205152082650513412) (lf 3449251) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745435815) (lf 116557561593940) (lf 11745435815) (lf 11745435815)) (node (lf 139100905971885) (lf 9298275998224501112872) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108608643271) (lf 140747018862606) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 117108525670547) (lf 3391797) (lf 117108525670547) (lf 117108525670547)) (node (lf 130304007577771) (lf 1135043455203901560) (lf 130304007577771) (lf 130304007577771)) (node (lf 15302557828) (lf 1144013269855240244) (lf 15302557828) (lf 15302557828)) (node (lf 138554371817644) (lf 122057602613296) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 8043618171440365453450) (lf 3375481) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97318390276241) (lf 7822176177757792567324) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295916693) (lf 1144037459111051360) (lf 14295916693) (lf 14295916693)) (node (lf 7852564533) (lf 8707601877799440515098) (lf 7852564533) (lf 7852564533))) (node (node (lf 10625756950164884652056) (lf 85771236016156) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953526425) (lf 1134992876326748188) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194702) (lf 1112519965414375528) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 1153060609606910140))) (node (node (node (lf 148436083138566) (lf 3326223) (lf 148436083138566) (lf 148436083138566)) (node (lf 89464347826477860678582280) (lf 126453166243942) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 4228243487) (lf 9150449846254446313516) (lf 4228243487) (lf 4228243487)) (node (lf 66527500755045) (lf 90170288537626) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5838675991) (lf 3522881) (lf 5838675991) (lf 5838675991)) (node (lf 61027123601455) (lf 9150296712871999160344) (lf 61027123601455) (lf 61027123601455)) (node (lf 1477237857751474246) (lf 1116998268757803072) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 1144045712696787118) (lf 127556637229126) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 103914386186389) (lf 3408255) (lf 103914386186389) (lf 103914386186389)) (node (lf 93089501971846011145191444) (lf 9297933718055750565916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16711868629) (lf 1112503466297262088) (lf 16711868629) (lf 16711868629)) (node (lf 2040055) (lf 999887084515459104) (lf 2040055) (lf 2040055))) (node (node (lf 123705863938193) (lf 864783496760524840) (lf 123705863938193) (lf 123705863938193)) (node (lf 105015911211163) (lf 9150449838557864919070) (lf 105015911211163) (lf 105015911211163)) (node (lf 70925010214945) (lf 140746616209416) (lf 70925010214945) (lf 70925010214945)) (lf 9445881521099734106334))))) (node (node (node (node (node (lf 155653) (lf 2105473) (lf 155653) (lf 155653)) (node (lf 123708011454609) (lf 1134999474403246120) (lf 123708011454609) (lf 123708011454609)) (node (lf 9224227824150620029098) (lf 1008893185466564638) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345490641) (lf 8781289765007005958152) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 96217938927759) (lf 3408153) (lf 96217938927759) (lf 96217938927759)) (node (lf 128104447402121) (lf 1135043454868357240) (lf 128104447402121) (lf 128104447402121)) (node (lf 17114341567) (lf 9371900847131911159852) (lf 17114341567) (lf 17114341567)) (node (lf 66527500755017) (lf 10335518746) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14429659287) (lf 3293511) (lf 14429659287) (lf 14429659287)) (node (lf 91277957943850287122137102) (lf 756688307798474776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695883) (lf 9371900858127027437632) (lf 1695883) (lf 1695883)) (node (lf 62129856946225) (lf 122059750096976) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1302559) (lf 3342721) (lf 1302559) (lf 1302559)) (node (lf 101716973625493) (lf 6862999529118679597084) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950549) (lf 12013748250) (lf 16711950549) (lf 16711950549)) (node (lf 13872528070710259515496) (lf 6494019616045590200356) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 729663413244969092) (lf 70926889394241) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1351717) (lf 1008905281906409524) (lf 1351717) (lf 1351717)) (node (lf 35738221977629) (lf 837761897184313384) (lf 35738221977629) (lf 35738221977629)) (node (lf 1053968771944571042) (lf 9445498652451324379144) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 114910844690577) (lf 3178785) (lf 114910844690577) (lf 114910844690577)) (node (lf 32438747504683) (lf 92368640999464) (lf 32438747504683) (lf 32438747504683)) (node (lf 96718788228421268288176160) (lf 9150449847353957941294) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 136904835916005) (lf 130852622024736) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10330428900450345582600) (lf 3293535) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8781505959783715651750) (lf 1143997876692123672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972559) (lf 1144030862041055304) (lf 14966972559) (lf 14966972559)) (node (lf 1007733) (lf 140753058660456) (lf 1007733) (lf 1007733))) (node (node (lf 122606352326807) (lf 9664815216) (lf 122606352326807) (lf 122606352326807)) (node (lf 2023609) (lf 864776895194464284) (lf 2023609) (lf 2023609)) (node (lf 6510321749) (lf 2023516) (lf 6510321749) (lf 6510321749)) (node (lf 16980599019) (lf 8781587024572645507120) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208302727) (lf 1157564759124410560) (lf 11208302727) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 1026926277485690944) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100906021045) (lf 9150593959243499175976) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443613413) (lf 90169483231246) (lf 16443613413) (lf 16443613413))) (node (node (lf 29138736029715) (lf 3260715) (lf 29138736029715) (lf 29138736029715)) (node (lf 33538393350187) (lf 1144019868133081152) (lf 33538393350187) (lf 33538393350187)) (node (lf 141300197695649) (lf 9298023803242437673012) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040943787) (lf 114360618450986) (lf 16040943787) (lf 16040943787))) (node (node (lf 1270031589472165906) (lf 3211631) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 91882494649641645491191848) (lf 8264852999531353325596) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14295916691) (lf 1144050653250650184) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 8781343814799604269076) (lf 1859763) (lf 1859763))) (node (node (lf 1318945) (lf 756690508633669660) (lf 1318945) (lf 1318945)) (node (lf 4362543145) (lf 9371909845535072895004) (lf 4362543145) (lf 4362543145)) (node (lf 1576312652513853470) (lf 1153019920428040206) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 114852675792889672658288700) (lf 8781650092559614853200) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 92919001391241) (lf 3178761) (lf 92919001391241) (lf 92919001391241)) (node (lf 15503581351) (lf 1117010364661170262) (lf 15503581351) (lf 15503581351)) (node (lf 9298023808194401697948) (lf 7084360466799689891884) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407143526599) (lf 96766955749396) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117108525670533) (lf 3359035) (lf 117108525670533) (lf 117108525670533)) (node (lf 130304812916909) (lf 6641530511643681980440) (lf 130304812916909) (lf 130304812916909)) (node (lf 1468229558448218118) (lf 9298023806540972556346) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 62129856897071) (lf 108864268189756) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 51129505521691) (lf 3506553) (lf 51129505521691) (lf 51129505521691)) (node (lf 864788446912544912) (lf 9150341751067296202780) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761367) (lf 9150621013826612281444) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 6272631663363885400096) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357631633) (lf 810734803673841694) (lf 88521357631633) (lf 88521357631633)) (node (lf 9150449853405299277976) (lf 8264898036627138740254) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371950412022486253726) (lf 90169080578056) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023726687)))) (node (node (node (node (lf 286739) (lf 70927023841345) (lf 286739) (lf 286739)) (node (lf 8265006124671624773776) (lf 94567329038380) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1548349) (lf 6641602578033813061672) (lf 1548349) (lf 1548349)) (node (lf 15101206689) (lf 8191020976244990836744) (lf 15101206689) (lf 15101206689))) (node (node (lf 7600842263877932630150) (lf 3162395) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716168319113) (lf 711654512695427100) (lf 101716168319113) (lf 101716168319113)) (node (lf 12819226783) (lf 9150593961442522431532) (lf 12819226783) (lf 12819226783)) (node (lf 62129454227529) (lf 130852219371546) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14429708439) (lf 3244369) (lf 14429708439) (lf 14429708439)) (node (lf 131403519221931) (lf 774702706307989528) (lf 131403519221931) (lf 131403519221931)) (node (lf 128657491869834) (lf 9298167925027583557696) (lf 128657491869834) (lf 128657491869834)) (node (lf 70926084202577) (lf 140751448047696) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 52228882915343) (lf 92368641548328) (lf 52228882915343) (lf 52228882915343)) (node (lf 9002857885867424759972) (lf 7896017197248293535772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136354475983060) (lf 12013830180) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872528070710259417144) (lf 8191291207615796346916) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 10000343173) (lf 70926084087873) (lf 10000343173) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 1144013270727770164) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723839311901) (lf 9150449844055423057960) (lf 68723839311901) (lf 68723839311901)) (node (lf 130307766132963) (lf 7674737322161552801800) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 936845490254913678) (lf 3178789) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1342104577880973346) (lf 1116985076229275688) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 106115691421857) (lf 9150593962542034059310) (lf 106115691421857) (lf 106115691421857)) (node (lf 136355080093924) (lf 103365099356196) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10268893321) (lf 3440993) (lf 10268893321) (lf 10268893321)) (node (lf 1450033) (lf 9371954879332323426328) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 1135030259721961544) (lf 62128917192777) (lf 62128917192777)) (node (lf 111830139851395718072385586) (lf 5903624714399380570126) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 87421577519247) (lf 702645114081869848) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564839) (lf 8486367050803601473564) (lf 1564839) (lf 1564839)) (node (lf 6510321693) (lf 16577790056) (lf 6510321693) (lf 6510321693)) (node (lf 17114816731) (lf 936857580318883910) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 13355835527) (lf 1157563659344150720) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 1135012668542779456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557138605) (lf 1026913081534218280) (lf 106115557138605) (lf 106115557138605)) (node (lf 9003074085041039229092) (lf 108861181181966) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 46732801155093) (lf 3440943) (lf 46732801155093) (lf 46732801155093)) (node (lf 59927477723179) (lf 1117015862554853472) (lf 59927477723179) (lf 59927477723179)) (node (lf 9445602264933595545760) (lf 1144013269854912564) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68727060930661) (lf 129753781469226) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 102815008792731) (lf 3309935) (lf 102815008792731) (lf 102815008792731)) (node (lf 11216124835161333661736) (lf 9371657643955939688476) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 981902380739747986) (lf 9372081013107238862932) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8389599349) (lf 7305757411287486660628) (lf 8389599349) (lf 8389599349))) (node (node (lf 35736342749209) (lf 837755301926486044) (lf 35736342749209) (lf 35736342749209)) (node (lf 8120639529) (lf 9298167905236374257692) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862871) (lf 1112516663121346608) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180221) (lf 9445777915210640457808) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 756688309476966532) (lf 3293449) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26940786647049) (lf 1035951068926492768) (lf 26940786647049) (lf 26940786647049)) (node (lf 1564735) (lf 9371756731943835041836) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394310) (lf 9932865556) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7822122132367603810436) (lf 3244349) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1062952877965025450) (lf 702645112269930520) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 126457663250566) (lf 9150593969139103825978) (lf 126457663250566) (lf 126457663250566)) (node (lf 1648386740367253550) (lf 127555966140476) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 51129505521685) (lf 3277179) (lf 51129505521685) (lf 51129505521685)) (node (lf 483379) (lf 6862963500321660567580) (lf 483379) (lf 483379)) (node (lf 14430134471) (lf 1135043453861691504) (lf 14430134471) (lf 14430134471)) (node (lf 16443547861) (lf 7674737335355692335136) (lf 16443547861) (lf 16443547861))) (node (node (lf 106113677910169) (lf 1008893187278503966) (lf 106113677910169) (lf 106113677910169)) (node (lf 94905178124558541550665754) (lf 8264916051025648255006) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690051105) (lf 108860778528776) (lf 53332690051105) (lf 53332690051105)) (lf 141304358985951)))) (node (node (node (node (lf 1204357) (lf 70927023743073) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 864786795295408174) (lf 2617548835) (lf 2617548835)) (node (lf 68723839311931) (lf 774711502401011752) (lf 68723839311931) (lf 68723839311931)) (node (lf 1859683) (lf 6936714436824497684488) (lf 1859683) (lf 1859683))) (node (node (lf 97316511015049) (lf 3293467) (lf 97316511015049) (lf 97316511015049)) (node (lf 128104984289417) (lf 864776900026302492) (lf 128104984289417) (lf 128104984289417)) (node (lf 35738221944865) (lf 1116987273641852972) (lf 35738221944865) (lf 35738221944865)) (node (lf 57731139051561) (lf 96767761055776) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 13745439023113) (lf 3490133) (lf 13745439023113) (lf 13745439023113)) (node (lf 131404458762415) (lf 9150368770466037219352) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027448519) (lf 9371972915721065496640) (lf 14027448519) (lf 14027448519)) (node (lf 62129722695729) (lf 15972810844) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 86441664369572614550798358) (lf 102264246198330) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516153) (lf 810733702350274588) (lf 516153) (lf 516153)) (node (lf 136354475983000) (lf 16577331248) (lf 136354475983000) (lf 136354475983000)) (node (lf 17249018041) (lf 8191147095726255112234) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1220741) (lf 141304359002337) (lf 1220741) (lf 1220741)) (node (lf 88255274414894044026257412) (lf 102263910432826) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723570745373) (lf 1026913080728682536) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307497681061) (lf 999873890375925768) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10134659219) (lf 3326247) (lf 10134659219) (lf 10134659219)) (node (lf 129205167055019) (lf 95667176210478) (lf 129205167055019) (lf 129205167055019)) (node (lf 106115557171377) (lf 1144009971320356910) (lf 106115557171377) (lf 106115557171377)) (node (lf 136355080093864) (lf 122056797306916) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 101715631349897) (lf 3195235) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737416622121) (lf 9298275989428408090648) (lf 35737416622121) (lf 35737416622121)) (node (lf 123159329751184) (lf 1144039658134208584) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007251) (lf 8560054940210190172174) (lf 2007251) (lf 2007251))) (node (node (lf 122606218043535) (lf 864774700667502616) (lf 122606218043535) (lf 122606218043535)) (node (lf 2023591) (lf 9371810766343270563868) (lf 2023591) (lf 2023591)) (node (lf 8389369885) (lf 16577839214) (lf 8389369885) (lf 8389369885)) (node (lf 9372081034554964132026) (lf 999907975236386886) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 40134926082057) (lf 3227907) (lf 40134926082057) (lf 40134926082057)) (node (lf 6912598055) (lf 136348770959432) (lf 6912598055) (lf 6912598055)) (node (lf 139101174472877) (lf 1116985074618597416) (lf 139101174472877) (lf 139101174472877)) (node (lf 108203214782563847118798886) (lf 127552879132686) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 83418980840616371454885892) (lf 3309873) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 59927477723173) (lf 136349106503792) (lf 59927477723173) (lf 59927477723173)) (node (lf 1867988) (lf 1035926877858742324) (lf 1867988) (lf 1867988)) (node (lf 139104127590573) (lf 108863462883376) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6862900449933387776138) (lf 3482023) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 97318524493969) (lf 6862945485923151052828) (lf 97318524493969) (lf 97318524493969)) (node (lf 1531287650685304852) (lf 1035951067114553440) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8389566565) (lf 8191291198819703324692) (lf 8389566565) (lf 8389566565))) (node (node (lf 53330676293661) (lf 963856091493089308) (lf 53330676293661) (lf 53330676293661)) (node (lf 12416622745) (lf 1035913683719208988) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612319) (lf 1112519963803762768) (lf 140202699612319) (lf 140202699612319)) (node (lf 1153060609606975724) (lf 1071984262045827164) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1269899) (lf 3244303) (lf 1269899) (lf 1269899)) (node (lf 89464347826477860678582308) (lf 1144037459983581280) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 4228341807) (lf 7822284272944942678060) (lf 4228341807) (lf 4228341807)) (node (lf 9076870067985174806694) (lf 130851816718356) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7822230220957885309060) (lf 3408193) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 26941189349391) (lf 7084261376612771282968) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535120453641) (lf 1144016568390123578) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144045712696983758) (lf 114362497499206) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10478164998020239958036) (lf 3539325) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1466515) (lf 8412490002516081475612) (lf 1466515) (lf 1466515)) (node (lf 14430036119) (lf 12013600776) (lf 14430036119) (lf 14430036119)) (node (lf 1040503) (lf 8560226086891635212320) (lf 1040503) (lf 1040503))) (node (node (lf 88521223381137) (lf 1144001176099864606) (lf 88521223381137) (lf 88521223381137)) (node (lf 103916399583387) (lf 8264979101420431556638) (lf 103916399583387) (lf 103916399583387)) (node (lf 70925010313297) (lf 127552476479496) (lf 70925010313297) (lf 70925010313297)) (lf 140204578824415)))) (node (node (node (node (lf 1335431) (lf 70926889590881) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 1135002772938129454) (lf 15235063971) (lf 15235063971)) (node (lf 33539064438813) (lf 8264925063722461151272) (lf 33539064438813) (lf 33539064438813)) (node (lf 15772459235) (lf 6494019600652427411464) (lf 15772459235) (lf 15772459235))) (node (node (lf 114910844559503) (lf 3359007) (lf 114910844559503) (lf 114910844559503)) (node (lf 8560118005452542083208) (lf 1144000076923781148) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 70922862469153) (lf 9372062976718496792620) (lf 70922862469153) (lf 70922862469153)) (node (lf 66527500509225) (lf 10738171936) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10330320810210796666888) (lf 3195229) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 131403384971407) (lf 864774698855563288) (lf 131403384971407) (lf 131403384971407)) (node (lf 14966972615) (lf 1144019866925006912) (lf 14966972615) (lf 14966972615)) (node (lf 62129454063665) (lf 130856782774366) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88521357615247) (lf 117657408987222) (lf 88521357615247) (lf 88521357615247)) (node (lf 1515699) (lf 7084387479601361141788) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 13960110160) (lf 14967070875) (lf 14967070875)) (node (lf 8389615675) (lf 8191291210914331230250) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4764803079) (lf 141304224751809) (lf 4764803079) (lf 4764803079)) (node (lf 125905692598437) (lf 105562444988480) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557187741) (lf 1144006672785145896) (lf 106115557187741) (lf 106115557187741)) (node (lf 130307766132901) (lf 9445804897225986129928) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14161240211) (lf 3522857) (lf 14161240211) (lf 14161240211)) (node (lf 8633913990596238000266) (lf 1008911879311720512) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 141300197728433) (lf 9297996781644673400884) (lf 141300197728433) (lf 141300197728433)) (node (lf 16846266603) (lf 140748495257636) (lf 16846266603) (lf 16846266603))) (node (node (lf 6789122479188201341064) (lf 3211625) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62125695672361) (lf 6346391615862070296604) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 136347495825480) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 8781695092272004923406) (lf 2056419) (lf 2056419))) (node (node (lf 8191210140627843104918) (lf 1116976279800709144) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362543157) (lf 1116978477548503068) (lf 4362543157) (lf 4362543157)) (node (lf 53332690001951) (lf 936847138313863182) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492541) (lf 1062963868517236816) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 79791760605869319544422404) (lf 3482023) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11342766215) (lf 1117009265149542484) (lf 11342766215) (lf 11342766215)) (node (lf 139100905971869) (lf 9372062974519473537064) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108608643239) (lf 84672327663636) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 117110136283283) (lf 3506485) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915460059301) (lf 1144050654458658936) (lf 103915460059301) (lf 103915460059301)) (node (lf 15302557828) (lf 9372062981116543303732) (lf 15302557828) (lf 15302557828)) (node (lf 1135037413930598572) (lf 127555160834096) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 8043618172539877081226) (lf 3408249) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106114751766673) (lf 7895963154052764991516) (lf 106114751766673) (lf 106114751766673)) (node (lf 2007253) (lf 9298276029010826690656) (lf 2007253) (lf 2007253)) (node (lf 7852433461) (lf 6494019610548032061466) (lf 7852433461) (lf 7852433461))) (node (node (lf 10625756967207516225564) (lf 1116978478823964700) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16711688377) (lf 1144000075715706908) (lf 16711688377) (lf 16711688377)) (node (lf 8265145767599913156766) (lf 78074452492296) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 1139548161054703804))) (node (node (node (lf 148437156880390) (lf 3178773) (lf 148437156880390) (lf 148437156880390)) (node (lf 97318121824421) (lf 1117019160754192486) (lf 97318121824421) (lf 97318121824421)) (node (lf 8523341855) (lf 9298023798844391161900) (lf 8523341855) (lf 8523341855)) (node (lf 57731273498665) (lf 96767358402586) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5838725143) (lf 3547567) (lf 5838725143) (lf 5838725143)) (node (lf 61026184060943) (lf 9297870665461944008728) (lf 61026184060943) (lf 61026184060943)) (node (lf 1477224663142154248) (lf 1135012667535720512) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1144045712428351662) (lf 129755660517446) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 87971467575444) (lf 3178881) (lf 87971467575444) (lf 87971467575444)) (node (lf 93091568025198314593337380) (lf 9371720694350722990108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150809) (lf 12013649934) (lf 14430150809) (lf 14430150809)) (node (lf 2089207) (lf 1071944679627128864) (lf 2089207) (lf 2089207))) (node (node (lf 123708011454621) (lf 954855489308098600) (lf 123708011454621) (lf 123708011454621)) (node (lf 138001528610987) (lf 9371810767442782191646) (lf 138001528610987) (lf 138001528610987)) (node (lf 12987084341976450596896) (lf 5460875831733246869512) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 9445881521099734106302))))) (node (node (node (node (node (lf 286725) (lf 70927023841401) (lf 286725) (lf 286725)) (node (lf 7084274890716363292816) (lf 1144006673658003496) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9224227824150620029082) (lf 9150593953745941037086) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025113761) (lf 9445372551661757775880) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 113811198713999) (lf 3424537) (lf 113811198713999) (lf 113811198713999)) (node (lf 101716705222821) (lf 1144050654123114616) (lf 101716705222821) (lf 101716705222821)) (node (lf 12819325103) (lf 8265105209906579554348) (lf 12819325103) (lf 12819325103)) (node (lf 66527500754985) (lf 122056126218266) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10671546515) (lf 3342663) (lf 10671546515) (lf 10671546515)) (node (lf 97318524510375) (lf 9371702677753190219800) (lf 97318524510375) (lf 97318524510375)) (node (lf 1925339) (lf 963875880890449984) (lf 1925339) (lf 1925339)) (node (lf 70926084202601) (lf 127557308317776) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 18144022454287) (lf 83572548526104) (lf 18144022454287) (lf 18144022454287)) (node (lf 134702859460773) (lf 7084360458003596869660) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101239449) (lf 16577151002) (lf 15101239449) (lf 15101239449)) (node (lf 113643749955258445950943288) (lf 8781415881189735350308) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1409359877) (lf 70926621089889) (lf 1409359877) (lf 1409359877)) (node (lf 29140078370853) (lf 98965375549492) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311925) (lf 864783492264230952) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876069) (lf 7674638242969750470664) (lf 1876069) (lf 1876069))) (node (node (lf 792721505079378056) (lf 3211553) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1342097980676988962) (lf 1026913083681701928) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 96718788228421268019740704) (lf 1144009971320029230) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 128108608659625) (lf 140748226822176) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10268893333) (lf 3318163) (lf 10268893333) (lf 10268893333)) (node (lf 8781442908838841073806) (lf 1008889886931681304) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040714383) (lf 1144031961552699464) (lf 16040714383) (lf 16040714383)) (node (lf 958547) (lf 130857722298476) (lf 958547) (lf 958547))) (node (node (lf 105014166282383) (lf 136349106659448) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564851) (lf 7896071240443822080028) (lf 1564851) (lf 1564851)) (node (lf 68725987057749) (lf 14899634270) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 8707908134668730171440) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13355786375) (lf 9482770506747171569856) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113757855906) (lf 1035933476740448320) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 103916399599773) (lf 9298167911833444024360) (lf 103916399599773) (lf 103916399599773)) (node (lf 134706081079461) (lf 93468018163726) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 29139004465171) (lf 3309867) (lf 29139004465171) (lf 29139004465171)) (node (lf 59926672416811) (lf 9664593992) (lf 59926672416811) (lf 59926672416811)) (node (lf 141300197630113) (lf 9371810779537410097204) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772442795) (lf 11409260586) (lf 15772442795) (lf 15772442795))) (node (node (lf 1270046982769180699) (lf 3244399) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 11216124826914795126824) (lf 8486213928416270598172) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14698602707) (lf 1144052852273938504) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 6493974571253223391252) (lf 1728691) (lf 1728691))) (node (node (lf 18144022470681) (lf 774704907143184412) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362543129) (lf 8486511165991677591580) (lf 4362543129) (lf 4362543129)) (node (lf 1576329145255452702) (lf 1112492472791433248) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 114852675792889672121417788) (lf 9445732879214366670928) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 6198790635083801870468) (lf 3211529) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15503515783) (lf 1135024763170685014) (lf 15503515783) (lf 15503515783)) (node (lf 9298023808194401632412) (lf 8264952087519248678956) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407143526567) (lf 103364025614356) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117110136348821) (lf 3391803) (lf 117110136348821) (lf 117110136348821)) (node (lf 130304812884133) (lf 7084252369413516525592) (lf 130304812884133) (lf 130304812884133)) (node (lf 1468229559387742214) (lf 9371810782835944980538) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 69826572574767) (lf 114361826410556) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 51129237069845) (lf 3539321) (lf 51129237069845) (lf 51129237069845)) (node (lf 864788446912512144) (lf 9297915703657241051164) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12618104422856248672278) (lf 1117018059967430756) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549861) (lf 8707601881097975398432) (lf 16980549861) (lf 16980549861))) (node (node (lf 106113677910173) (lf 864777999202385950) (lf 106113677910173) (lf 106113677910173)) (node (lf 1531963) (lf 756691606333358110) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 93467615510536) (lf 1843297) (lf 1843297)) (lf 69826438225983)))) (node (node (node (node (lf 1161947396767268868) (lf 70927023808625) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 8265006124671624741008) (lf 1116987274916986924) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738222026805) (lf 6862963506918730334248) (lf 35738222026805) (lf 35738222026805)) (node (lf 17248821409) (lf 6272586614173472079880) (lf 17248821409) (lf 17248821409))) (node (node (lf 7600842271574581174410) (lf 3195163) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 128104447385737) (lf 756690508969213980) (lf 128104447385737) (lf 128104447385737)) (node (lf 17114325167) (lf 9298167914032467279916) (lf 17114325167) (lf 17114325167)) (node (lf 62129454227497) (lf 140747824168986) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14429642887) (lf 3260753) (lf 14429642887) (lf 14429642887)) (node (lf 97318524477583) (lf 9297933715856727310360) (lf 97318524477583) (lf 97318524477583)) (node (lf 761937) (lf 9371954901322555981888) (lf 761937) (lf 761937)) (node (lf 70926084202545) (lf 14898937948) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 52228882882575) (lf 94567664803884) (lf 52228882882575) (lf 52228882882575)) (node (lf 9002857885867424759956) (lf 8264952078723155656732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159665344664) (lf 16577232932) (lf 123159665344664) (lf 123159665344664)) (node (lf 16712114409) (lf 8707800041680603316260) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 11074084997) (lf 116061638510497148659695712) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414894044227608610) (lf 864793392365174842) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 33538661785629) (lf 9298023796645367906344) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638241507) (lf 8560181037701221892104) (lf 15638241507) (lf 15638241507))) (node (node (lf 936845490254913672) (lf 3195173) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 102816082665643) (lf 810742500590780460) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115691323553) (lf 9371954891426951331886) (lf 106115691323553) (lf 106115691323553)) (node (lf 1117020816129425576) (lf 108862657576996) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10805780629) (lf 3490145) (lf 10805780629) (lf 10805780629)) (node (lf 26941189365801) (lf 1116976278525575192) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513271053890756680) (lf 1144037459110920264) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2023669) (lf 6493947546356924235790) (lf 2023669) (lf 2023669))) (node (node (lf 105014032031887) (lf 756688309610414104) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564823) (lf 864776897878818844) (lf 1564823) (lf 1564823)) (node (lf 68725987057693) (lf 15839158380) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816699) (lf 8191291226307494019142) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13355901063) (lf 3162371) (lf 13355901063) (lf 13355901063)) (node (lf 8412526040113757855876) (lf 1144019867797536832) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557138589) (lf 9150611973642008690728) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892455) (lf 114358739402766) (lf 1892455) (lf 1892455))) (node (node (lf 46732801187861) (lf 3178801) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538393350181) (lf 1135030261064368224) (lf 33538393350181) (lf 33538393350181)) (node (lf 9445602264933595480224) (lf 1008905280094470196) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129722662957) (lf 130853293113386) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 120409073885339) (lf 3342703) (lf 120409073885339) (lf 120409073885339)) (node (lf 106114751783085) (lf 6346436651858344083484) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 1008923971792142422) (lf 1744981) (lf 1744981)) (node (lf 8121131109) (lf 7674692292762348781588) (lf 8121131109) (lf 8121131109))) (node (node (lf 53328528793625) (lf 864776899690758172) (lf 53328528793625) (lf 53328528793625)) (node (lf 8120639513) (lf 9371954881531346681884) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862863) (lf 1112503470458011718) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224719085) (lf 8781713142954398154832) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 756688309946753158) (lf 3326217) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 57727649128485) (lf 123154631360608) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362592315) (lf 7084387488397454164012) (lf 4362592315) (lf 4362592315)) (node (lf 9076870068535266394278) (lf 122055723565076) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7822230220957885309074) (lf 3277117) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1062952877763674276) (lf 9297861658262689251352) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 126458200121478) (lf 9371954898024021098554) (lf 126458200121478) (lf 126458200121478)) (node (lf 13503584177088541540398) (lf 129754989428796) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 51131384602653) (lf 3375485) (lf 51131384602653) (lf 51131384602653)) (node (lf 1482931) (lf 7084324429206577840156) (lf 1482931) (lf 1482931)) (node (lf 14430134423) (lf 1144050653250650224) (lf 14430134423) (lf 14430134423)) (node (lf 16443547829) (lf 8560181050895361425440) (lf 16443547829) (lf 16443547829))) (node (node (lf 106113677910161) (lf 86870747643934) (lf 106113677910161) (lf 106113677910161)) (node (lf 105016045559979) (lf 774706004842872862) (lf 105016045559979) (lf 105016045559979)) (node (lf 70925010329681) (lf 114358336749576) (lf 70925010329681) (lf 70925010329681)) (lf 141304358887647)))) (node (node (node (node (lf 1335429) (lf 70927023743041) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 1008901983371526190) (lf 2885984291) (lf 2885984291)) (node (lf 33539064504365) (lf 9150359772062875484200) (lf 33539064504365) (lf 33539064504365)) (node (lf 6913040483) (lf 7674584199774221926408) (lf 6913040483) (lf 6913040483))) (node (node (lf 114908697059465) (lf 3326235) (lf 114908697059465) (lf 114908697059465)) (node (lf 6789194545579406164104) (lf 1008892088102420508) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 70922862567473) (lf 1135001672419770412) (lf 70922862567473) (lf 70922862567473)) (node (lf 66528037642313) (lf 103364830920736) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 18143619768329) (lf 3359063) (lf 18143619768329) (lf 18143619768329)) (node (lf 131403519221903) (lf 8264952076524132401176) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966989007) (lf 1035933474928508992) (lf 14966989007) (lf 14966989007)) (node (lf 70926084186161) (lf 17180917852) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 86441664369572614550798350) (lf 105562781081664) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 466967) (lf 9150395794262824747036) (lf 466967) (lf 466967)) (node (lf 136354475966616) (lf 13289021510) (lf 136354475966616) (lf 136354475966616)) (node (lf 16712016057) (lf 8707655929791062081578) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1351813) (lf 141304359002305) (lf 1351813) (lf 1351813)) (node (lf 88255274414894044227608580) (lf 1116994971498381370) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 95509714816837451367415836) (lf 1035920280117641256) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15369789605) (lf 8781650052977196253192) (lf 15369789605) (lf 15369789605))) (node (node (lf 10403094675) (lf 3375401) (lf 10403094675) (lf 10403094675)) (node (lf 6862972516324592599178) (lf 98965710766132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 106115557171361) (lf 9372062977818008420398) (lf 106115557171361) (lf 106115557171361)) (node (lf 136355080077480) (lf 127554355527716) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 10805780617) (lf 3457381) (lf 10805780617) (lf 10805780617)) (node (lf 62125695688745) (lf 9372062965723380514840) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027440272) (lf 126451354222664) (lf 14027440272) (lf 14027440272)) (node (lf 2007219) (lf 7674638246268285353998) (lf 2007219) (lf 2007219))) (node (node (lf 122608365592719) (lf 954846693215076376) (lf 122608365592719) (lf 122608365592719)) (node (lf 2023575) (lf 1008892084880998428) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441811996) (lf 17181335680) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2072701) (lf 1153030364848685126) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88859811084653856798556166) (lf 138547794247752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139101174472861) (lf 1134999473396514856) (lf 139101174472861) (lf 139101174472861)) (node (lf 108203214782563847118569510) (lf 129751902421006) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 83418980840616371656237060) (lf 3326257) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318390292645) (lf 138548129792112) (lf 97318390292645) (lf 97318390292645)) (node (lf 1736836) (lf 1116991671688364084) (lf 1736836) (lf 1736836)) (node (lf 138554371817700) (lf 114361021104176) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 8043492070650799079562) (lf 3391859) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106114751783057) (lf 7084306414808068325404) (lf 106114751783057) (lf 106114751783057)) (node (lf 1745107) (lf 1117015860944175200) (lf 1745107) (lf 1745107)) (node (lf 8389566549) (lf 8781587009179482718228) (lf 8389566549) (lf 8389566549))) (node (node (lf 53330676293657) (lf 1008892087766876188) (lf 53330676293657) (lf 53330676293657)) (node (lf 16711622837) (lf 9150620974244193681436) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579551) (lf 127555362160732) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513900345131196))) (node (node (node (lf 1400971) (lf 3260687) (lf 1400971) (lf 1400971)) (node (lf 89464347790445215167578120) (lf 125353654616164) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 4228341791) (lf 8265006130714777223212) (lf 4228341791) (lf 4228341791)) (node (lf 1908841) (lf 140747421515796) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 3440961) (lf 1237015) (lf 1237015)) (node (lf 61026184060971) (lf 8264852997332330070040) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729259986953) (lf 1008911876090298432) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144045712696983726) (lf 13288308806) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 88521223397525) (lf 3359103) (lf 88521223397525) (lf 88521223397525)) (node (lf 1482805) (lf 774704905331245084) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 16577003528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974951) (lf 8781587015776552484896) (lf 974951) (lf 974951))) (node (node (lf 123705863938201) (lf 783718703467708456) (lf 123705863938201) (lf 123705863938201)) (node (lf 138001394393259) (lf 9150422816960100646942) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555735073) (lf 129751499767816) (lf 53332555735073) (lf 53332555735073)) (lf 140204578824383)))) (node (node (node (node (lf 1204363) (lf 70926889590849) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 1144009972192886830) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860077) (lf 9297942731852075089960) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772475619) (lf 7674611221371986198536) (lf 15772475619) (lf 15772475619))) (node (node (lf 97317584773257) (lf 3440927) (lf 97317584773257) (lf 97317584773257)) (node (lf 8560118009301034123400) (lf 774711504548495400) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 96716463925156082222497824) (lf 9372080991117006307372) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 108807456308923179341512744) (lf 122056528871456) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10330428900450345598996) (lf 3162463) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 131403384938639) (lf 9150449835259330035736) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714439) (lf 9298276011418640646208) (lf 16040714439) (lf 16040714439)) (node (lf 70926083956785) (lf 140752387571806) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 105014166282395) (lf 123154967126112) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564857) (lf 8264979100320919928860) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 13959618640) (lf 14698569883) (lf 14698569883)) (node (lf 8523833403) (lf 8781695107665167712298) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4764852231) (lf 141304224555201) (lf 4764852231) (lf 4764852231)) (node (lf 125906229469349) (lf 954868683447631936) (lf 125906229469349) (lf 125906229469349)) (node (lf 139101174472891) (lf 8265096200508301541416) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443580645) (lf 81373390077966) (lf 16443580645) (lf 16443580645))) (node (node (lf 7748434236364146507923) (lf 3162411) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8633913991695749628042) (lf 105562780860480) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 141300197728417) (lf 864790089333997620) (lf 141300197728417) (lf 141300197728417)) (node (lf 15906726059) (lf 96768432144426) (lf 15906726059) (lf 15906726059))) (node (node (lf 1269787) (lf 3309929) (lf 1269787) (lf 1269787)) (node (lf 62126769446957) (lf 6420178592157042720796) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 138546787516488) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 5903651739295679725588) (lf 2056403) (lf 2056403))) (node (node (lf 8191210140627843104910) (lf 1134990678310223896) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 3825639465) (lf 1134992876326420508) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701855) (lf 98415820898318) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889361469) (lf 1071971067906195536) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 9740205152083657170950) (lf 3514795) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15503532199) (lf 1144030862913814612) (lf 15503532199) (lf 15503532199)) (node (lf 139100905906333) (lf 9372080988917983051816) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407277777095) (lf 87970862596116) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 99516339658901) (lf 3522869) (lf 99516339658901) (lf 99516339658901)) (node (lf 130303739125925) (lf 6198808653873847435288) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630279) (lf 8265006138411358617658) (lf 1630279) (lf 1630279)) (node (lf 138554371768492) (lf 129754184122416) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1286173) (lf 3424633) (lf 1286173) (lf 1286173)) (node (lf 106114751733905) (lf 8264898035527627112476) (lf 106114751733905) (lf 106114751733905)) (node (lf 1745045) (lf 9372063005305799114848) (lf 1745045) (lf 1745045)) (node (lf 16980582645) (lf 6936741468317866606618) (lf 16980582645) (lf 16980582645))) (node (node (lf 10625756967207516225560) (lf 1134992877333479452) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12416524441) (lf 9298275991627431346204) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161194654) (lf 81372987424776) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 1153060609204256956))) (node (node (node (lf 148437157003279) (lf 3195157) (lf 148437157003279) (lf 148437157003279)) (node (lf 92919941079177) (lf 136348770959472) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575611) (lf 9371810775139363586092) (lf 12953575611) (lf 12953575611)) (node (lf 66528037642343) (lf 103364428267546) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10268893331) (lf 3162439) (lf 10268893331) (lf 10268893331)) (node (lf 61026049810447) (lf 756688305114120216) (lf 61026049810447) (lf 61026049810447)) (node (lf 1477237857751474184) (lf 1144019866924679232) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 9372022478413690945710) (lf 130855172161606) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 103364831715482) (lf 3211649) (lf 103364831715482) (lf 103364831715482)) (node (lf 93091568025198314593337364) (lf 6641611578635998052380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711950551) (lf 16577052686) (lf 16711950551) (lf 16711950551)) (node (lf 2023655) (lf 1153009474127757344) (lf 2023655) (lf 2023655))) (node (node (lf 106113677861009) (lf 1008898684836642856) (lf 106113677861009) (lf 106113677861009)) (node (lf 138001528610971) (lf 1008893184392626206) (lf 138001528610971) (lf 138001528610971)) (node (lf 15101321425) (lf 7674485120582419595272) (lf 15101321425) (lf 15101321425)) (lf 9445881521099733975230))))) (node (node (node (node (node (lf 155655) (lf 70927023841393) (lf 155655) (lf 155655)) (node (lf 8264866511433774596240) (lf 864785695783780396) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9224218816401005428890) (lf 1035914783230836766) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345490593) (lf 5682263782215928414216) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 6420178585566483398790) (lf 3473689) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318121808009) (lf 1144052853146370172) (lf 97318121808009) (lf 97318121808009)) (node (lf 12819325087) (lf 9371909854331165917228) (lf 12819325087) (lf 12819325087)) (node (lf 57731273269289) (lf 127553684439066) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 14429642899) (lf 3457353) (lf 14429642899) (lf 14429642899)) (node (lf 105015240155307) (lf 8264916047727113371672) (lf 105015240155307) (lf 105015240155307)) (node (lf 1794187) (lf 1008911877164236864) (lf 1794187) (lf 1794187)) (node (lf 62129856913489) (lf 129756331606096) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 52229017165851) (lf 85771571781660) (lf 52229017165851) (lf 52229017165851)) (node (lf 134702859460757) (lf 810733699665920028) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711852185) (lf 12013797408) (lf 16711852185) (lf 16711852185)) (node (lf 13872528070710259515448) (lf 7674638258362913259556) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 2483101701) (lf 70926621089857) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 1116991672963498036) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221912093) (lf 8265006128515753967656) (lf 35738221912093) (lf 35738221912093)) (node (lf 64328477483045) (lf 7674692286165279014920) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 936836693155233928) (lf 3244321) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1342104577880981547) (lf 1035920282936459304) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 96718788228420168508112928) (lf 8486511175887282241582) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 136904835915945) (lf 93469494558756) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 88520954929289) (lf 3342687) (lf 88520954929289) (lf 88520954929289)) (node (lf 8781505959783715651726) (lf 9150593950447406153752) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125265038) (lf 123152819290184) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1007699) (lf 140753327095916) (lf 1007699) (lf 1007699))) (node (node (lf 122606352326799) (lf 138548129915004) (lf 122606352326799) (lf 122606352326799)) (node (lf 1466535) (lf 8265006121918684200988) (lf 1466535) (lf 1466535)) (node (lf 53332555767837) (lf 16577708126) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 8781695110963702595632) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10134610055) (lf 1157564759124213952) (lf 10134610055) (lf 10134610055)) (node (lf 8412490009117514285188) (lf 105562445316160) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100906021037) (lf 9371954888128416448552) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906676901) (lf 96766553096206) (lf 15906676901) (lf 15906676901))) (node (node (lf 29139004497941) (lf 3326251) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538124898341) (lf 139647641436232) (lf 33538124898341) (lf 33538124898341)) (node (lf 7121298999747529801888) (lf 1008905279020531764) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16846250155) (lf 122057199960106) (lf 16846250155) (lf 16846250155))) (node (node (lf 1270046982634954770) (lf 3260783) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 11216124835161333678124) (lf 711654510547943452) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430134419) (lf 1135023662652325972) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 8191075026037589147668) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 35736342749213) (lf 783712106397941788) (lf 35736342749213) (lf 35736342749213)) (node (lf 8120705081) (lf 1008892085954936860) (lf 8120705081) (lf 8120705081)) (node (lf 12913288357932668993566) (lf 1112516662047604768) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 114852675792886373586534460) (lf 8707908152260916215888) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 684626317392527492) (lf 3227913) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486285992611741450374) (lf 1144031962425442390) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9298010295745849426076) (lf 9150395803058917769260) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 127008828350631) (lf 108861583835156) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 117110136283269) (lf 3506491) (lf 117110136283269) (lf 117110136283269)) (node (lf 846773498580123812) (lf 7822122132363240767512) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 126458200178887) (lf 1144016568389795898) (lf 126458200178887) (lf 126458200178887)) (node (lf 1648386740367253606) (lf 12617220156) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 51131384569883) (lf 3187075) (lf 51131384569883) (lf 51131384569883)) (node (lf 864788446778294416) (lf 9371702679952213475356) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12618104419007622332438) (lf 1117019159479058534) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549845) (lf 765699903757565984) (lf 16980549845) (lf 16980549845))) (node (node (lf 123705863954589) (lf 86870747316254) (lf 123705863954589) (lf 123705863954589)) (node (lf 33539064422427) (lf 6420241643651337650206) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690051153) (lf 96766150443016) (lf 53332690051153) (lf 53332690051153)) (lf 115457138711704186634616894)))) (node (node (node (node (lf 1106053) (lf 70927023808609) (lf 1106053) (lf 1106053)) (node (lf 8265006124671490523280) (lf 1135001673426501676) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738222026797) (lf 7084324435803647606824) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345375905) (lf 7674539163777948139528) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 7600842271574514024582) (lf 3244315) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 101716705222793) (lf 774704907478728732) (lf 101716705222793) (lf 101716705222793)) (node (lf 17114325151) (lf 9371954890327439704108) (lf 17114325151) (lf 17114325151)) (node (lf 66527500738633) (lf 90170691190816) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7895918115861830975622) (lf 3342673) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131403519221927) (lf 9371720692151699734552) (lf 131403519221927) (lf 131403519221927)) (node (lf 893009) (lf 1026926275673751616) (lf 893009) (lf 893009)) (node (lf 62129856716849) (lf 15570108508) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86440483642843358226989070) (lf 95667176431662) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9002839869819446395028) (lf 8412526031313100505116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867253227672) (lf 12013879338) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17249018089) (lf 1071946878650384420) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1122437) (lf 116061638510497148122693696) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 963872584167505978) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570810925) (lf 9371810772940340330536) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108474425509) (lf 8560226073697495678984) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1204243) (lf 3227941) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 1008900884195442732) (lf 129205167038635) (lf 129205167038635)) (node (lf 141300197744817) (lf 1035923579323858990) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108541542568) (lf 114360215797796) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10268876937) (lf 3514795) (lf 10268876937) (lf 10268876937)) (node (lf 35737416622125) (lf 1134990677303492632) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085573265) (lf 125351842578504) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056437) (lf 720654011879129102) (lf 2056437) (lf 2056437))) (node (node (lf 122606218076303) (lf 774702708119928856) (lf 122606218076303) (lf 122606218076303)) (node (lf 2023615) (lf 9150449837458353291292) (lf 2023615) (lf 2023615)) (node (lf 8389369941) (lf 16577822828) (lf 8389369941) (lf 8389369941)) (node (lf 16846250171) (lf 8707800060372300988486) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13356032135) (lf 3195139) (lf 13356032135) (lf 13356032135)) (node (lf 3154452519) (lf 123154631229512) (lf 3154452519) (lf 3154452519)) (node (lf 139101174472885) (lf 1035920280788975656) (lf 139101174472885) (lf 139101174472885)) (node (lf 61029942616163) (lf 9530212366) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 83418980732527781374738436) (lf 3211569) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 59926672416805) (lf 1144037460319125600) (lf 59926672416805) (lf 59926672416805)) (node (lf 9445602264933327044768) (lf 9150593965840568942644) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 68727060930605) (lf 140748897910826) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 120409073901723) (lf 3375473) (lf 120409073901723) (lf 120409073901723)) (node (lf 97318524526737) (lf 6420223628153316507676) (lf 97318524526737) (lf 97318524526737)) (node (lf 1531287651155091538) (lf 1144031961552912470) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8121131093) (lf 8560136008302017871892) (lf 8121131093) (lf 8121131093))) (node (node (lf 53330676293663) (lf 85771235688476) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953526453) (lf 1026906484464451612) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862815) (lf 114361222529104) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224653501) (lf 9445804936808404729936) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 756688309946753156) (lf 3162383) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 57727112224777) (lf 1117015862219309152) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362592303) (lf 8264979109117012951084) (lf 4362592303) (lf 4362592303)) (node (lf 9076843046387410583718) (lf 127553281785876) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7822230218758660702340) (lf 3326269) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1062952877965025444) (lf 6198817661073102192664) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1035945575865442438) (lf 1116994970223247418) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407411994799) (lf 130854501072956) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 51131384569877) (lf 3391869) (lf 51131384569877) (lf 51131384569877)) (node (lf 1532083) (lf 774704902646890524) (lf 1532083) (lf 1532083)) (node (lf 14967038151) (lf 1144052852273938544) (lf 14967038151) (lf 14967038151)) (node (lf 16443416757) (lf 936836689597956128) (lf 16443416757) (lf 16443416757))) (node (node (lf 123705863954577) (lf 1116979578335592478) (lf 123705863954577) (lf 123705863954577)) (node (lf 105016045559963) (lf 9371720695450234617886) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332689952801) (lf 9127559176) (lf 53332689952801) (lf 53332689952801)) (lf 141304358887615)))) (node (node (node (node (lf 1138823) (lf 70927023611969) (lf 1138823) (lf 1138823)) (node (lf 6644080675) (lf 95666840666158) (lf 6644080675) (lf 6644080675)) (node (lf 33539064504349) (lf 9297933724652820332584) (lf 33539064504349) (lf 33539064504349)) (node (lf 1594330349893869602) (lf 8560027915313891016712) (lf 1594330349893869602) (lf 1594330349893869602))) (node (node (lf 97317584773263) (lf 3391773) (lf 97317584773263) (lf 97317584773263)) (node (lf 8560118009301034123428) (lf 1116978479159509020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 70922862567457) (lf 1144008871808729132) (lf 70922862567457) (lf 70922862567457)) (node (lf 66528037642281) (lf 108862389141536) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 18143619751945) (lf 3408215) (lf 18143619751945) (lf 18143619751945)) (node (lf 96218744414351) (lf 8264979098121896673304) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040730831) (lf 1116998268758130752) (lf 16040730831) (lf 16040730831)) (node (lf 70926084153425) (lf 127558247841886) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 86441664369572614550765582) (lf 9664815176) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516119) (lf 9297969746852769595420) (lf 516119) (lf 516119)) (node (lf 14967070931) (lf 16577511494) (lf 14967070931) (lf 14967070931)) (node (lf 9445854497302812360888) (lf 8781442906086034505770) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1105927) (lf 141304358772929) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 1135009370007896122) (lf 99517413499043) (lf 99517413499043)) (node (lf 95509714830349899516968988) (lf 92366493515816) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 134706081112293) (lf 8781695088973470040072) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 10403111059) (lf 3424553) (lf 10403111059) (lf 10403111059)) (node (lf 8633859947400709554314) (lf 1008905282241953844) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 141300197728441) (lf 7084387492795500675124) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040960235) (lf 129753378816036) (lf 16040960235) (lf 16040960235))) (node (node (lf 12416458905) (lf 3359079) (lf 12416458905) (lf 12416458905)) (node (lf 62126769446959) (lf 9372080980121890029592) (lf 62126769446959) (lf 62126769446959)) (node (lf 123159329751184) (lf 1117019159478976584) (lf 123159329751184) (lf 123159329751184)) (node (lf 2056439) (lf 8191147080333092323342) (lf 2056439) (lf 2056439))) (node (node (lf 7010483411371519295630) (lf 1008889888743620632) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9076653869361316282518) (lf 1035913683047874588) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 17181892736) (lf 1826911) (lf 1826911)) (node (lf 70926889558109) (lf 999913472794525776) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 9740205143286557491204) (lf 3416479) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11342766243) (lf 139647305891912) (lf 11342766243) (lf 11342766243)) (node (lf 103915996946589) (lf 1144006672785473576) (lf 103915996946589) (lf 103915996946589)) (node (lf 131407277777123) (lf 130851414065166) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 99516339626131) (lf 3375413) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915728511147) (lf 139647641436272) (lf 103915728511147) (lf 103915728511147)) (node (lf 1867908) (lf 1135006070466281524) (lf 1867908) (lf 1867908)) (node (lf 130307833233580) (lf 11811913776) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 8043618172539944263818) (lf 3252619) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106114751766697) (lf 756690504137375772) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916693) (lf 1135030259722092640) (lf 14295916693) (lf 14295916693)) (node (lf 8389566517) (lf 8560009910810986151962) (lf 8389566517) (lf 8389566517))) (node (node (lf 10625612834976808796184) (lf 1035913685531148316) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953526441) (lf 1116978477548830748) (lf 12953526441) (lf 12953526441)) (node (lf 140202699514015) (lf 135805658841180) (lf 140202699514015) (lf 140202699514015)) (lf 1153060609606975676))) (node (node (node (lf 1171471) (lf 3293455) (lf 1171471) (lf 1171471)) (node (lf 89464347826474012186542088) (lf 1117018061242564708) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 8523341883) (lf 864785693971841068) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243941) (lf 87971265249306) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2080579607) (lf 3506497) (lf 2080579607) (lf 2080579607)) (node (lf 61026184060967) (lf 8412426949922274918424) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874249) (lf 105560633049152) (lf 57729796874249) (lf 57729796874249)) (node (lf 1076488969238724782) (lf 122059079008326) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 103914654638235) (lf 3383707) (lf 103914654638235) (lf 103914654638235)) (node (lf 33538661720085) (lf 9150359765465805717532) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101255893) (lf 936847137911209992) (lf 15101255893) (lf 15101255893)) (node (lf 974935) (lf 9445669802431304302624) (lf 974935) (lf 974935))) (node (node (lf 106113677893777) (lf 810740301231980584) (lf 106113677893777) (lf 106113677893777)) (node (lf 138001394393243) (lf 8265006123018195828766) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010313249) (lf 130851011411976) (lf 70925010313249) (lf 70925010313249)) (lf 140203773386943)))) (node (node (node (node (lf 1335435) (lf 70926889525345) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 864790093830291508) (lf 15235113123) (lf 15235113123)) (node (lf 68723570860061) (lf 8264952085320225423400) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504007331) (lf 8191120055436793167880) (lf 15504007331) (lf 15504007331))) (node (node (lf 114909770817673) (lf 3490079) (lf 114909770817673) (lf 114909770817673)) (node (lf 8560118009301034107016) (lf 783718703803252776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 96718788228421268288241712) (lf 8265006131814288850990) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 108807751488355205487591464) (lf 127554087092256) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10330428896601853558792) (lf 3211615) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 131404458745999) (lf 9298023787849274884120) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893165199) (lf 9372062987713613070400) (lf 13893165199) (lf 13893165199)) (node (lf 111225344864161882050265136) (lf 129757942218856) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 122606352326811) (lf 125353990381668) (lf 122606352326811) (lf 122606352326811)) (node (lf 1515687) (lf 837755300114546716) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 16577593424) (lf 16846119067) (lf 16846119067)) (node (lf 1702429936701104186) (lf 936845485690978352) (lf 1702429936701104186) (lf 1702429936701104186)))) (node (node (node (lf 9597689991) (lf 141303956119745) (lf 9597689991) (lf 9597689991)) (node (lf 99517413499013) (lf 963875882702389312) (lf 99517413499013) (lf 99517413499013)) (node (lf 103916399665325) (lf 9298113868637915480104) (lf 103916399665325) (lf 103916399665325)) (node (lf 134705812644005) (lf 84671925010446) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1220629) (lf 3195179) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 1116998270368809024) (lf 1417261) (lf 1417261)) (node (lf 106115288670369) (lf 864790092018352180) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040943843) (lf 103365502009386) (lf 16040943843) (lf 16040943843))) (node (node (lf 32437673631771) (lf 3342697) (lf 32437673631771) (lf 32437673631771)) (node (lf 62126769446953) (lf 6862900449926877265948) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430150867) (lf 139646433361992) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 6051225691885624573972) (lf 2056371) (lf 2056371))) (node (node (lf 8191210140627843072142) (lf 1143997877564981272) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 3825639449) (lf 1144000075715379228) (lf 3825639449) (lf 3825639449)) (node (lf 69825364418591) (lf 999897533097164814) (lf 69825364418591) (lf 69825364418591)) (node (lf 68726792364093) (lf 1153035862406824016) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9740205152083657170948) (lf 3547567) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15503515811) (lf 1008923973604081750) (lf 15503515811) (lf 15503515811)) (node (lf 7084401006900703232156) (lf 7084333445201925619756) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407277777063) (lf 90169885884436) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 117108525703317) (lf 3359031) (lf 117108525703317) (lf 117108525703317)) (node (lf 130304812884139) (lf 6346382606463792283672) (lf 130304812884139) (lf 130304812884139)) (node (lf 56630687899719) (lf 864793390553235514) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 130853695766576) (lf 1957999) (lf 1957999))) (node (node (lf 18143888236565) (lf 3449251) (lf 18143888236565) (lf 18143888236565)) (node (lf 864788446912544936) (lf 8486258964412544385052) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16443416725) (lf 9372081019704308629600) (lf 16443416725) (lf 16443416725)) (node (lf 16712114405) (lf 8191147086930162090010) (lf 16712114405) (lf 16712114405))) (node (node (lf 10625756967207516209176) (lf 1144000076588236828) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16711622825) (lf 9372062967922403770396) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161129118) (lf 84671522357256) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 2089087))) (node (node (node (lf 1215997190170861574) (lf 3227925) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 97318121824393) (lf 138547794247792) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953575599) (lf 1144008871808401452) (lf 12953575599) (lf 12953575599)) (node (lf 62129454243913) (lf 108861986488346) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10671562903) (lf 3211591) (lf 10671562903) (lf 10671562903)) (node (lf 91276186993368266130636814) (lf 8264898033328603856920) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1794255) (lf 954868681635692608) (lf 1794255) (lf 1794255)) (node (lf 62129856946281) (lf 140750776959046) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 103364630364308) (lf 3277185) (lf 103364630364308) (lf 103364630364308)) (node (lf 93091568007182266614972436) (lf 7084333436405832597532) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101255833) (lf 12013699092) (lf 15101255833) (lf 15101255833)) (node (lf 2023639) (lf 9445732852826087604256) (lf 2023639) (lf 2023639))) (node (node (lf 123705863905425) (lf 92368305782824) (lf 123705863905425) (lf 123705863905425)) (node (lf 138001260044443) (lf 86868935376926) (lf 138001260044443) (lf 138001260044443)) (node (lf 17248821471) (lf 8190993954647226564616) (lf 17248821471) (lf 17248821471)) (lf 9445881518900173848766))))))
set_option maxRecDepth 524288 in
private def p31146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41f47a49083a0ea0d7a83fc6a3064d3d2683b87a10ef612343fd87fd0de20c3c83f87950a0e140c008834f2106421c4158f490bb615e426a4f49936e282400f801d0022068c0f183b713aa0db41b784270486288c074845f044a031c7a450878f2a29044d98a450a06005c2758a3b0a56014c6bb8e2b076e137c2b88a3ea107141c28181e90b02176a83ec071015241fa83dc77b0e3e0f0c83d848d2106388483b87a10ffa41f4842c5070a0601cc0388017002201ac0958581036e176a83ec071014e41f403880a71329420e83d871f078601c400b8011210642143c6858900d6029c1b389951042421a838c48d0ef61ff439f9070a10f01c40539075134d4216246877b078629244108a830f421fec37886b2a10701c40559082a0f71c7c1e1907b20fe420e83989a4a103160c26a507f932a41f6415899ca0f70f0c03880170022029c055806b06be253c710878d20ea41de83b882b103e292a83bca41104229c283ac7a10fa60b8c3eb4e21949220ac537494f802241e238fc3c30cea140c29485350a62182c2fe90750d661ad43be90771c42292419f882115061e843b287f90fa61ff436f86f10d921b4c235848914321c7c5068a35049e253c151886111920c02710c6b30efa294c284807500e2005c008848320821ffc3d687a10de228d45418a1920f601ac4dd80a500a60d6c50686d90d9e0a8c710507b9506142403a83d9099e0d6c50686d90d9e0a8c7655077878641d428185310c1614d40088a85102a292483b90798b0a135283bca8514a614242818071002e004403589bb014a014c1aa8a190df21b946fb50758a0614c4839c5831c6141c60398071003a005c24687ff037a0c3c08783b6a0df03246ee505980e6007400880ef01d605f422b844d06bd37f6064885b9cb6195672e81631cd50f0e33a850300e60f0c32a832b1bfa14d42988a5113fe29f450b80a30b12160c2be824f1372296453083c900a603e413c88b910b6221c08f80bf019205ec4ec4dfd878614242818011142e37f453e90590ded3dee42e88889bfb37f453e4f679506101c51a4f2f8baa07026fecdfd0ca938ce1b6838a9bfb27fc6fe8e310b0e294402989b89c63004426a438f86da0e3a6fec9ff049e0cac33a8017002237f42c48583137201ac52c83c904f222e442d888720de268a6fec32b00e6005c0088a6d1c6216042c38a591bfa01a404e906b02f627642d38e330bf23c02719c07500e23cbc7b382fd1ef537f653685070a0601c46fe85f30bda268c05381e90bb638ca718c9ff049e005c00889b900d60f2413c88b910b6221c6fe85f91346048483780f914b215e45304dfd80ea01c47188dfd05fa3872837c071014e070c090812301ee03244f681e313b141b64cb8053130941ae00b8011025e01aa834c07520cf3aa475e906585923b72831c79b07d30dac1f4506185463af282fc82315050f0e1e18654a0bb014c4cb505580e202a409a80aa8cab140c0388017002229f432a806b00d2162409a853101551956281807113460294054860b0a610f0e82a85070a0601c418989ff14fa1de41e1805114a2014c4dc89a30b0216241aa853114da291c0538817104607a45408a7f0bb61e843fe43c394a21de44ff831306561b7c33a85090a060c9c35186f314f21dd412889a306aa291c1e18279116a22e4430885b126e221c32a84df14c215f42c08a6d1372208c0ea8a7f02421e8407b87fd0baa27b282dc817148d41560088a5120aa29f482cc6a309ad415603a8071064a0cac33a89ff14fa29e412887790eea268c1aa8a470786415453685890b0615f44dc8a5914c2014c07c84df0a7a09e42b388b520af25dc48a50559046205c53f8a81091a414e3d087fa864f004426b4325864a0eac19350518d7a1f7603a8219056d0e261b683888fb31f7439787d8880f0dbc3d38406a09f1cec325504d86de1002825c7670fb513463be825f0c3e19b2266c4d1073a1332824cd0d1ab2209c6ae5047873a0eac14d50459a2e35ac4058d6ca08731d44088c8ea08320dc24187fc8983130425783b6927b15bc274485590aa24f281fc3d7053a40f61d584c886070c0c1cc88cb12be238281dca8514de205c524429f84ba19c214cc299073e0a7a81cc0ff01fa176c2838022a06f01c4045503584c61864336503380e20224045806900ce042c245903187ba3f92817c4f5201922fe4b388bc90a3214445f82a4a05b0614815c03d00f140a63b28746a04f009c1378058918b21544625025803e145c35b850a9163249445850238b2e1d1a810c6b70dad407e03d901d9fde0a9280dc969117d406601c807aa02f00f480ac2fb00f5404e03d8fef9fde22fa808c5190a69403e2cd850aa01b00ec02c500b85ea0a92804c29300d1401e1ee8296a00b0f642675003915623f64b388fca00319742754fff822e07627fec01509ad3fee01e807a9ff3145c29a4fe7891e1e847f34ff792ce21ba7fac127076d3fce4b3888a9fe322347f7c96910e122be4ab88ae9fdb14640454feb872a0e5c250492d925e24b27f4c53d0ac93f9e3bd85cf10661ff27f2c77d04ba0eda7f1c4890f5a10127f0c525011d3f7e23881cf09493f763bd86f11fb7098c3394fd99fb2359c3468c509fb319dc33d8c529faf0974336428185220a041db4fd58776103424f46158c2a194a3c1c7710f05) (ReplayFast.packedGroup 6 0x38460298df30d3229f2706c76f089e1f5a6fec71f1bfa29f2705c07300e2042c7974dfd94de1dbc40f88131c422a0c542844f0f421f5a3eac0bf02391c7e0e487790faa29ac71887610b061e5c51183db0e3e287a6fdc7a10fa529ae3bc876307aa1e5a3eac779039200443ea87970ebe1d8426d4a679342047252fc971110526de82b88809343295444147d587c20f6c1cf83750faa158c3bc82750392140c00f8017002201ac2748e310b0626dc52f805314ce29ac5228a79049226845214a6b80a6140c00b84e9073e29aa53cc6190cdd29ae0088a79105629ac337861909ad29e61ba801f002229e43378619049229d44d0c2271341299e34384df1c59297e51d8a4f105629424dbc9b3136e20ac4dc48f391e629564b888d894730e841ce807300e206dc30081c094031eb43fe49f590c2237c1cc47d583921de44fa87d50f2d22de4af88b693f725dc49b49f58ebe0c9a4d0c6931c2d1f561ed8e310af2160c51f8a5f1056298238fc82b144909d60e48a0104ea27fa32ac88512be23d213ac779002e004413a89fd0b12262c03583c30caa27e41ed87970e5e1d748208a03100e281232ac779104220545018a050eba1e843cb839d0ff90f0e03885fd0c02029a13ac7791056207c4fc8a0307b6099e3ae879683930f0c0e48a0104ea1954133898a8cab1de42c4858113fa20ac40f89f91406120c3d081eb0ff9099e13a86550f1a1e5428480711ec6029c054871f13fa20ac40f89f91406120c1aa835b09721e8413387d50d461b5a38fc01d002e15f4101860103de27e408788212116420c50146558f2a140c03980710a62182c2fe85890b0615f44d68f6313f60294838905902f637f44e142758a12140c0398071140a204c40a89fd13f216242c189ad1ec627ec4c58203014a0d5437c89f520b205ec37289c3019219547a141c987861c7c13a81c9150a204c40a8a6f1492269403880110406029c83c8f62839301c400e8011039228644d08a39102a29042c4858313663d8c51e8a3b014e014c30081ef03f2279452a89cc947301c400e801114e616242c18f63137e297452b80a700a618040f781f913e603ac6fd89de943320ac4098a4c9343265440a89a8839326842c48581039228564d488131339072628385030bb201cc038905503fa3f741aa906b025606e40bd8a151026277c4f98a5714ce072429585bb1ee1285628485030df2141c2ec89eb142a29cc52f86e50b7e3c6a4d0c07500e601c47b18a191c16029c0fb81ed06aa0d6c25682030972413450e881313aa27ac50a8a09134228c250ec07500e6277c4f98a1d1422268451c4e0b80e626144d48813100e26744d38583132e014c6bb81fb1c0f11540be4d779332261400e8011130e03ac8374a1980e2007400880a9135226144098807133a269c2c18999132e014c50c84cd0c0207c40fd8989130e29560758dfa9433007c008844f08a6090c4c8898d044a0cec70849a1827e106c1518f5c84cf1dec2848503003e005c37b82670ffe1fec836873f076d266e1e48279024222e44a9888684eb28647b182751c0e120c38f83c320f6266c52789b700a629544d0807500e612e48268a31133a07dc0f6835506b627544f58a15141204fc1518e0c94ab01c4054899c934301c4053899c93371e547b1848300ea01cc038881f13361eb43d089bd14aa382c51b805320fa383c70e83e71c4e12e405389a69337207c3ca8f6309061dec284850300e21ff43fd907f0dee266c295899706aa02a24cdc5090a061bdc00b893d1aee41f41aa830f076e15c4836905d132e014c71589a109be266a83ec071003e004426480a9130a269c4cb844f08a6014c4c88243131a089470a506d803a005c2b8907c9aef01d403883a71aee0c841aa906ca0fb068c087507b9ec61dec53785931376165435986b514a6207c3b5853f0c3214ac0298a831aee41ce3d087469ec7005c008806a943309d47038483078601cc038801700220f6483d812b026a01a40db84cf09960d6c1aa8f63210a29bc40f8a189ec71dec28485030ffa1ffc39f90730ded286603a801f002227bc5068a191506113c22a843d144e090c4ed8a35044a07241518f62a0f71c7c7038fdd04ea120c3bd83c3134a16040f587fd0f42267440f89a69fbb01c40fe80a69c17207c2958a5483d7141c281807300e2007c00b80110bb640e40f581b684eb381c241871f0a0601c400b8e0b04020f642c485850afe1acc35a84e9099e298c52d861906563f7450c824f04ea029c4d242758eee1dec33a807300e20144835812b036e27bc07d8275116a218448a8fe90b6e1ff43ff873f20e7197c1db427584f209d41de8223144e3d263b6838e9c17005c008806b1c0e1c7c0388e0b014e26947058483003a00443ca85830996386c0758f4920bb01c405389849e9301c4053905d00e2029c4cc906f130d386e039801d00221134077817a9c17080c30081f103f6269400e80110b0603ac4c28997133226244c380531bf703246fd4e07878641ec83e8f49211218048398e1a9bf701cc0388dfb1c16062c703508b8ef612343fe87ff0e7e0c3c1db4e1b8ef601d452489bb0d6a294c19f882100a62a0c3d087650ffa1f4c24684890da6286451a835f141a0a8c70d508983fe421e2c489a4a0fb005c0089077826a01aa7a4c3c320ee38843c6907b0e3e)) (q (ReplayFast.packedGroup 6 0xe643b38e0d0fae278c205845508a603a446548e18f42120c03988e120ae132c0be87d7079e26ac3b389b1077a03344da48e1803e0074008840b08aa113c22980e9135626c44d7824320b9237e34b87a100e2007400b801101ee0e643b38e0d0fae01ac205845508a6029c074899111973d8c6fe89c487331e843bd84830ff61b7c70583cb003a004446f8455089e03ac45c88cb06d21d447b186f10732275a46fc4830f421dc40399057099605f43eb83cf0e921e244ac8861122a22e47b189d11fd2274a465c07302f6113c4e388b99442266c4e443e980e2005c00883e8916b01c400b8011104e0fa64d1806b014d0c0e3d0877b20821ff43fc846b0912123c24686df0ca60fa418189b3104e26e21f4c9f9104e27fa181c0f7079a1dc403a807307d21d943e986d306be22d44138a33142e282c1b5824f06660a8c1818f5b03163e4a45aca2d142641845034859939a116c50f43e98ee221644138697145a284c521836b049e0fa242cc7711466285c53a836b049e1a441f4c74d07d1194e4f2882713d911ce03980711e563d1c0c58f3c87331dc434282510f12256443088df122a24dc1cc86530e521594517847513d10fa61cc878911be0f0e4bb895886030c040e4834d869a207440c8a46869b29fc4138a4a8663254c45c430183920d341808a0f1032282a180c48313aa07241808f43040641f403a807106aa0cb6267839f06410c062418e0b039226f41e6877b13aa1dc41f4832d10320cc47ee8a0314ca0dac1518473049e1a5c1cc88df11c2218442c88b5119609e418080510dbe0f0c3ff432d93aa07244de83e9040641bc4ff89ed01ee0cb24cdc0c907790cb6196824f13aa080c83784831c1607241e6877b0ee201d400b801100d60f0c3ff8fdd13da294436f836b054611cc34d80531c3e0c0c0c4899a87d3120c70583cd0ee2262c4d389930e9610743cd82a308e60fa4471886112b21e2434d8996a0df01cc03885cf0371382e03a807314530dbc3d68408937b26f40e4434d839226f4008801d069a112c22880e90872102c4ea81c9079a3f741b58a290ea241fc0638f6306fa080c46c885712b6268c8378e0aa0ff277440c89d8945328a440c8a249397071409f8e76938f0f343b883690ea23d8c4e389cb1382093c23980f70732237c430895920da1e227b1c0c70779382e008801d01d227dc4e180c7077a080c4c5434d839226f41a68a03103227fa4dec9bd103226e21a6c1c909060d344ea8e0b079e3d8c265507b81f203dc4f44e0ba0fa093c83d80f901ee299440c8a611c1627b21a6c07500e20d34190839f099141f650b8819143541ee1e58e170ee201cc7ee836b08e60e6446f886111ae25647b1817d20de29fc51289d90e961064063837ca0df0f2c3b888190d2e28a43a887889ec7080c7a1c9a71032268a4eac1c913aa41bc5388a0920b21e8483884530fb21f5c3b48f631e8541be0e48825101e27fc54081c920de29c2532c0f901ee299470589f0a0df41bc0e4882513aa01cc00f80110f42282c2298e170fb2415c3eb817f14661b4c3b489d9049229d45128417044e3aaa83cc825148d27560e489d520de41c6520882714d9257e47a895d92be2572837ce2d039127560e489d514e1418603a832d20c129c65388a6d103629fa538c819104a29c27eeca37103228ca4eac1c913aa102c15f801f0022115422782431fba004400e80e920d637f482e906d8d2e2762835ca23104a289282ec2251bfa1a5c72f80c713713f760e489fd104a27fa4eac2bf13aa209440d880f1fb9415e00e80110f421f5c3b3876901dd3f762848a8114fe1f643d086d70eca1f5a4ead0571fba275282cca6d101a29ca4eace17146227544fe50579c2e28c44fe807302fa27564ea841b14da203440c869714e629c46fe87a11e5e288a81dc825101e2a027eec1f713393d9e7bd896287230db41c84e1780ea01cc1b78e169ec70d6c4ce4f4380ea007c00882e70da60922716c8251c4f20a45234dfd87961dc41b48751044a216e3c4837b0e3f29544ad437986f229c440e8a4086f3206c4148a4a837b12040db41b983720eb40de41c98e3e37f45138073039238c41bc817b13b60ef406389bb0b0a29bc42d88859d36220e0b28e7690b701cc2fb8e26877b01cc42d43798aba38c213ac57b09a907261bc871f039209d46fe8e2d1ec607f44d243798e3e072413a8dfd1c5a164c38f82751bfa0724716837913b626ec53781c3144e01cc00e8011110627bc07b8fdd1e862924411847115061e841de817f0fae157c07743bd877a102c22e8a0d0672127447a8859110a3d9c0904fdd9e8640ea441c1e51fb90de64dd81c3144e0ef40ae80c71eba0de446c88571106047407c80f7134a298c4f781ed1fbb40ec705c48f1c150de620583bd06d20de41be82250eae283454184531ec7388453e4e2d8386289c1de83691c5a276c7b189bb018e3d742058fdd1106215c46c837906fa088c11282270e921d5c5068a7715061b4c82787d29fbb048c7b3c05314a53d764ed8a2700ea01cc7ae8431082e3d9a7b1c1ff13493d764ed8a27003a00444dd80e9018e39927a1c1f713493cbe3b487d69c5b07e44d24e2b90be23e2713c15f1d0537f66fe8e309c3b120c2674e1192be22126fec71f04ea072400b80111bfa16144dd8a5300d6384270bc47d0801) (ReplayFast.packedGroup 6 0x444d7c76709a911ce48a8a5310ba28d43d0877b0a06007400b801120de27bc4d7893d09d21ff42b285770afe15ac1d2866314b626ec3a381cb0ed2289c07780cb08e526be039866f14f21cc453b868b1356276c0e3813f1ead26ae284807302fa1f4c22e86d6922b22e430085cb0b9e2452133c3df04cd245600b850309d601cc0388a5314f6298c4f7867f09be3db47b081851e710c9e3d0877b0a0e140c039801d002e0c9c3b286a90d4a294c53d84eb117218042e587d314c618ac26f8d950e8e152c2ab83bd122922e63d0877b0a12140c45c491582f6276a470c0c7110b299c32948818f421dec3fe8565074a216632b874686032054413806500222a141ef875d0a56135a0e4c065039222141ef875d0a560c9a0e4c06507ae07243b2852b110229f442c8300910301941eb81c90eca14ac42c830113552166284850300ea01c400b877b0f42120c3fe90530d9a1bdc12e86a5127a29e2366c25906a20c82295c7790d521e5a0e4c881089e1154229843d00ca007c008824b133e07245128a3314ea282c11489a313b228940398071003a00441ae9055015603a44dc81ed018e27b409f8f3e8393019444081c9133e19d428484530dae0044227801f0496115421e840b00e614ac42c88e114de28d44ed8a2714ee08a43668f591f1a04fc2fc89ef122a3d92470c8251462288c534836b0ea223824cfc5030a6121665068825141114ae03288810392142422986d70022113c00f824b08aa140c03a80710ef21a9c2988859135e12ac29580a905060c8437b9053132e41a450488131421265e38e87150e1a3f32295c011003e092c4c8899f131a265c11486cd133a14ac7c649b1826a019a4d7c011003e092c03283d700e2005c26780ab0756120c14a8067025e26741de881313bd216628181c90d4e1de428484a906a20d7437b9053142907262298011089e007c12583d710b20a5c1ae89a3039226b63bc8266839307244d248598a12140c1d583b304b2097437b90530602099c42c49ab950a204c537499b8476135a4a7c7670fa524de24084ce922b07b44d248e18452216e3b883c110b5237639e87d69103004444084d491731ff42b288b5891a1bda442c88514da389c53e48859c4222144128a40910b209c4148a6c91031d9c3eb87d90e6e1e84440830110b1220603285090a0601d41ef87970d5214c436b888505ce0d5c45a8a41110229ca45aca1920b62a02442c071051a0a24054899d1352204c4d14881902a29b242fc63909ad21665378a85102629f2180d03b20b10726412899c80cb07240328e2d1109019642c81c9110a203c412888110be0c0403283d913fe2a0424184cb0816114c2278a0b1bfa41aa1e1c7710e9e3fa43c483c3122921660e48885104a21644ff48859102217c1808065039227f4442905907b2120c2658a4f0816114c227869b141237f4511488583920c04838488186020724440888520e122263b4838e910b07244149079110301940fe83010392267441289a290bf0c0453881c884eb004413a43bd838a0ef242ec4891c150df61b487510f121c7c1be472590be2372329c36906f915963bd87a10ff10fa60e38994873325c44884301929e01920e2c073110a01cc42e406583920c0403281c5150e206454041c583920194406880514fd019618081c900ca26fc40689b881eb07ec392406580ca0c040e488e100a622d2032c1c9079a0e644ea801d002201942b2872501ea02fc07480eb023e113c1e785770996120483d40f593aa0e640e483cd00ca1594392807300e221840e2811f01ea03dc1de81bd138107164ea839903920f3403285650e4a0c040398071038a28e424081b7099603d4205845307d20484329885d82be05ac7414653939227148368dfc838b0f340e289df101a27620e2c0c713c603dc0e281208acb070c0fd81f10246048405f80f710c2270406389e280cb07241e68399060227543b880170022222442e89630aca15343a787891102194c0fd820300ca35da329c54d003a004439280eb10c2194a440c80d0d2e2812329c54d11723d8c4ec45658732194c2b28725003a004407589d110c23d8c510486186da113c1e787690719159632988e1111221744b181c9079a0e6418089d50f021dc400b80110ece01ac2b2880d0d2e1e246f987510d6a28ac1b6844f079e0e2c31d87d88acb2a042bb85648e4b01cc7034565911221744b1888110c224541e6877100e601c442c8a610f1203e439285650b6e16fc0dc89ec91c30c040e48a05101a27fa329c39913aa080c4c589d50732080c0f883010392194c52e880d14b1194e444885d12c622044308915079a1dc42bb907b10b21e2439288cb1502298432989ec919720344d448b594ae203452848598d2e1a6c52846538b7e15921ccc30103920e64413881115010e6618081c9149a2034523430380e60324181817f13990c0e06480cb10b10c060e489d5060201cc18185fd0c0222d41cc89ad13f2120c1f49057099605f41e789c31ec627da1f4c9ad003a004422a844f138627dc0748f62873307244ea8301060617f430085cf0b6e172c45a83e90d2e0e6432989b311be232c82b48df80e605ec4e681c5110a0ef2465c9b300e6232c50f845b088627344e58a2c9197102c00e801106ea37f4074845d140d0e6634b87a1003a0044470907b11be))) (q (q (ReplayFast.packedGroup 6 0x70c03883bb051a02ac4d189a710660c04770428d83860eec8378065051a20cc30185cb91f227c2146c1c3077641bc03283e9051a27c21f4c0e91dc10eee0e18071133e02ac1dd41eb81d2292a032c1eb00ca267a1ddc5cb132906f628380730a0601c42ef85d90ae206f20f5c0650f6a070c284807300ea01c4055899d07760fa40f58985039a237c4d78481098e06dc228843b076226344c98321131e0a8c4d186d90d9e3e520f5c8370776019413a85070a0607ac24185d8906f070c0398071037223e446f43e980e2070c05588e3130d0eee0328071038602ac4ce87b50a0e01cc28189951046172c1f481d51dc221140dc89850b021762032c1c300e20eec03289b3106e0a362fe88f880cb20dc47c828d136a070c283850300ca133c24185e3107e238c2fe84cd00e202ac4c385771c3520fe4da8507106e23e4281828d0386019426784830afe178a032c28d1dc20f5c032401f87ae0f3c1ec81c3003e004403a88e3107e262c4c78991130e114421d898d0486264c11282a31f0520fe008801700e201ac0524837851a3b844da83bb038627944f68807103227cc4f7848307b6133a196c07500e211fc196428d936a0eec0e18071051a11364ca89e50156180c47c428d936a070c0398071107e20dc30188f9131227b44f780a513ce1a5447189c102fa27b43da8509003e0044228844d13c21b6436790691f4a0a3412148e380e6245473d4837907e20dc40189b5038601cc03880ab11be26a44d189a511c61dcc23d87990e961f9c4ba897912ee25c44b688e5137605f470b89871326107c1f5c36b027e0faa4ddc40b0f861f04367898d08a210e44c3899302c626e61b583ea936b070c0398071037217fc0e1807300e206e41dd88850bfa26ce0558994935f01cc03889ab87420e740db488580e601c444243bb838626ac770882110160eec8378a80877726ac7708821077627b24d5c6090776070c039807111be17fc0dc491582c63b5a3adc97712e90eee24881c300e601c40c1847111f22454401860301560f0c0e4817d02f6102c05f80dd01be26444cc83bb0eb6194c479849e922b23e4770881d0bfa060c0e180710156421c1e148df838601c446f48f980e601c44718f5f030a3cda471c07300e2061c0c48f2c91bf02ac4c448d986f22922465c77907be1e5a45cc18b028522260fb84cc910b120426783a1036d220601e84e300f22176480895710e5215e03c86cd800e050a2eac8f911f625ca2e5c1c300e6007c00880170a0601c41f481b90baa123c0db9039133a07544c243e99312073c4ce43c39312072c4c2438b825e019a1bec0cb0ca50c9e4bb88e283e30964190839d052d07264c383e9131103a60e480650a1201cc19380e9148e38c42c187670b0a15dc53e89b914c20f3440880f915021e847f387d70fa627b420581cb03e2116c22e8a250dae1d441be860102f602fc442437d8f421dec3fe88b9074a0eac35289ba83e316144dc8fe713da217451987670f421f5c3e9877b0a12276409f855d077a18043fe81f1073a031c512888908b208f436b41f180e6396a074c07500e6007400880f513b203a452c837d080e28cc1c5820103e226e407589ed0192218409f8a25082e3d021c5c7d907ae142400e801109960ef41d280f10ed20e2a1bec0f513b20074008844f01e20f0a074c0f513b20074008858506fa113c07483c3877a080c4d1437d94a215dc281801709d216144dc876701ea2764284807500e6007400884070fae1f64519873f071603a451283bd018e105c30584d70c723d2c7a684f11e9d0c9e0e480650a12140c03a8071003a005c008830101ea38c42c187670b0a15dc27483c306fa1f5c3ec873f071603a4193847f0d990e2e1eb8303071608e436b432780e601d420380f5064e004443083bd1eba07c426b880d0da628721bec0f5064e0074008844f06fa03a41de43c38ef61e8424187d70fa61b3482984530dae1bdc352825d14f10df610188cb13490c9e4ed880d13bd0c0e3b283d706da113c11e838a86030c040e48011060627947f38a4d101a0c9a181c301039200441818327a1022922181c3270cea0c040e480650a121dc44068a4d0ef61e8418187670b0a1f5c3e989b308160f341be860111721a9452186d70e9a116422e8789143e27344ad80c710ae2364329437d8aee28fc281801709d228ec2c289b30ece1f4c3eb8509003a004446f855706fa26ac36b845901d10df6352862b148a1d1c26f8d9486071e843bd86750a12141c00e8a3d060628fc2a580fb06fa16dc1e183c1143e1da43eb87d308b21b5c1b6853b8c561d1a1beca3d060628fc29e801d0a0e152c3a787810ee219d403988b911021da42c88a1f07821e244ad88571222154c05f80cd139a07d40bd43038e9e1e843bd87710cea15fc2e589b30ffa159445c83cd075a19743c4857512b614ec42b89110aa602fc181432786020724032801104ce29244068a4d135e3f9c4f2885d145a1e843bd82671492004451d8695064e1ff445c83a5075626ec26b43278ee201cc30087d708160c9c4e6817b08b602fc50f83c106f911ce38f8652864f01cc09f8e8684cf1de413343018392019441383010ef60c9c13387a10a12245412e84730c021ff41ce83a5136a1f5c3e989bb0dae0b9483a82969377140c00b861914f21d1c2b584e8936b) (ReplayFast.packedGroup 6 0x51a506c65109c5282e2718a098dd2252c4814a078fbe1b9a502c0b502a9277625689dc938f025c18a9036935f00e403c49918a3a13a24c0c62f0cae188a4bfc097062a149404649778a3e012c0474971816a03aa4b7c18b1172001c03c496b809623c24b4c00900fd259e13f828f076d255e28f804b0111227e292889e92a700fc819485b8ea2216a49ec6090a61227e03a889e8fcf01d4283478b858241923bac51b127918563ba86148f0f1dc43c347898ee21e2a3c2c7710f091dde3b887888acf1ddc2b347738ee61f9a1bdc36906f50dfe1b4837e929311b47ea48ed86de23b24a0c525138d24be29189ae91f701d44c848f18a3a400245dc8fb1175228647d88a084ab23c412a48ef91e223ba463c8f1118d2256478889490f323c443c461792d2185a006c969001922b64b488ac922724bc4894899925e226249ac9531269241e4a989068e5725c4395493392e225ba44bc971112d23264bb88c8913725dc44d4925924a26023cfc9490f3d24764a4897e90a7255c429490192ae2402426c967109922ce4b38940909f259c48e479f92d61e7a30bc9330c2d09564598254801b213c006485390a60032426c84d0019280e3bd90528a570f7c2954a018efa29e24ffc77d20690a7e3be829e82af01cc0ab415380e6054a0acc07302b1056e039815a857701d415d42b580ea0ad2043c071010d27f60388fe0811f01c404747f98ef61fe2204c36f081120063bd88008ff71dec3fd440386de100a15cc07505710af603a82bc856f01d415b415580e605523cbc7790f2d1ffe3bd87fe817b0dcc05e438d86da0e32337c77d0cdd27e63be8fda8ce71df4339466b8efa19aa4fbc77d1fad19b63be866c8ce31df4338422186e20882046c07101190226038808893e701c47f645758efe15d2045c525011523e603a88f8906f1ce441b49898a3226224f8c2dd20a127be2e289eb928e24864a4892093d30a2412349e78a3a142a4f2c30d076d252e492894a93c718b431e874693c31f8c37549df8a4a0c5437b49dd897e275e0208043076d219e03a886690db23c443649d5826a01be149806d80da003c037424d806a1352122c24d002a0912045c07100920c7404549d38eca1f6a4e8c5410b4127360d583b69397228c0ed49c98f1e1652446c9691119271e18d891a91f31b1447c49c58b2a1ad481886aa93871ad435986190ce526be038859b035e26ba4dfce951cfa058c77349bd84760a624ddc49b0f7234624dac03509ad20fe039883e93670dbc7f148d380ea234a4d7c155003202224d4c7ab06f1269e62c8c45101e31724d2c319076d2676240899d037d10161b784870809268e4d1816102da3a0a4d1ce9b02ce39da4cfc36f080926761d084c693331b1c3a348d591e223524cac53f0e8d2556138902e8e572554395491b8d861be244fc31b0d86246a43ec92f113d017e4b4887c80bb017c000805c90ff255c43f4993843209224c8c6c50a15263636386c50e8d2626038803f012a02224c3c21f0045222e44589671145261628589798d821afc3a349758926076a48dc2bd0036023a3c8c5dd076e1e44425491194be244248ac0730a1523e610f82bc91e71fb437c48ed8f4e100a474c8cf11cb25a447443d987b2131a077c54d01dd238e4a488ec91bf0b4477d48a9929222a245ec8bd12ce233246cc9691235234e361850a91231e3c424488586361b0c3ee486f80e200fc048808890cf1b0c15e483f816a166c0aa483d8efe1dec2f148398efe1dec2ec4837874e1d0c33647fd92922242367c02f00d5178602284ea8bbb12c426183b68b970dcc1b880228aff249446945078d7a142a26cc1a1034a0eda226c02f09ad100601a84d887d3178427f85dc8787140428285da87771dec2448a0086f31dec3fe434d805e1362196c36d01ba0f4c1c640df86de037a180c34d14922a0c4108a7c851b15643a342759dae143476a41eb80f2015c0e4c86f12ce218a0dec8d906f2417c53740f587420e740e040df890e1002032c95710cd007e032801f134e072406f81c308aa133407a801f01be070c2818835037a14dc41b40f5803e01944d380f5003e037c0e1883d110a262207ac0f50393238c0e440f591f2007c06f806501ea070c0de89a708aa20d426640f5803e037c03280f5134d07264c3801f81be007c0f5883d07d1007e03881c30156267c13a81c900e2070c05580df0a12140c30184cd065a007c70e86f884eb072403881c30156037c0328075064a286c0f5860314fe1334471801f13ba133c228843b0906283c51b8a8705461b947cb41eb80e2070c0f541c980ca070c03980710372172a06fc0df0602265206fc30100e6070c03880df0372141c1468503039217641dd827513090eee0ea899c8603070c03881c903d7267c05540e9900603a20e4c1c301be01cc03881b9078601cc0e1807101be06e403289a70bfe0fa206fc28d00ca037c77081c903d63b8403285070a060c0447c85e3038601c41dd83c38bfa02aa1ddc57f07850c0607489f08393037c770828d0a0e140c2ef88f913d6279440b89f281bf0a34283850301be177c4cf883681bf070c038844d038601c406f83c30c1202aa06fc80300ca070c03980710c1202ac46f81c9134e11c40bd817d089220e405f80df01ba102c4c989a5133226441e3874f1faa23cc329428d80ca)) (q (ReplayFast.packedGroup 6 0x3ada889c75b12512dce01e807e8d272e345ce841917951a36349868c961b2dd45b986cb16f12c2e16782d11d552c265868b0b0d962c22843c5050da934de3a8908692db0c9c4b64c518d2e1a0469b467f8cfe1a5434c8c50a2231e3c2c9510f8a0a13fc886c77d0ef61bca885c03900b1442600a82ba9a6301342754b9f97b22e4c20c8b9e9a5f3d94619cff111711a4e61986930d321a2c62646939866314c3498d6498671a5434d868f18951a36619868d1a5e1a4469d468d8d1a1a5c6984c33986e30e43448c32a20f004c007810ea20b145c298510380961dd24b4c4c5026a25a2880c03d09c525a604e820e854b0b141798347119e233480d8ff712d20a9287fc505029e0af287ec7a7080943ee033806904b2401a87cc06700d2096482f50bd82b242f40aa50f78a3214ca87ac7e30b8943ce25c836289c300f427050f18b36067c2ed4953805e254a516c02f145943be35e82baa1db0564875c021057543a601d84e0a1cf019c03480ff12cd43962929036a1c702d41f9815884a3094433d8276a1c31d343c150df84c619b2354c6a9052d43762cd8156a1b71e8c3d2850aa1b30c7c0d2808ca1af011447850d58ea21dda869c79d1371267e23e899ea1a3012c28f90369ecf1d3c08e8f670f0d101e3b487a7133e101c1ce848513e238ca867c4710941433622d832ca19703dc065811c880b052c20250c98d6e1b62863c7a106f14316290850a93d300d410c864113d1290e01e8a42828f02c40a350c38ca2430634e8855120542fe3d382baa17b121c47650bb812e069c1064f95804a3e52146c561051942e609b8129076d29165228862a16f1de43564f5d8dba1b5c3d18f5ca16b18e481050b38a46069c044400d842a0032858c4c506cd243e43c890e90db21b448750398c8e40e2857c64705c2136c53986d6a15b219443188ad11fa08bc33b84e2a157085411750a99dca143477350a78c02176a538c1a714e142967fb88cca147062403e50a18b3606fa84fc6b70df120fe0d7883ea1231db48484f4b8d863d2a84ec7a7133d06ce0d98088800f001c02a509b8c321d1a84cc5990d8e142a84bc5990b2e41c284ac5990a15424e2b984e8a1230904719508f8b86158c27449858a3a2612846c2fb00f90a9616282a4946b1b0c51a49538a3e0114275895309d142260228774a10f0f043c2508580fe0bc415c508385fa3fea83fc0cf000e015a820c0b120811eb63d684890ff5404e17e9013143141f642785c2945b00fc28f8a2ca0f724cc3e04a3f85fa28fa7f4c1890bd63fa283cc50b20eb167c2ce90718c62190c3a3501d85fa0854164901d1ff541be01d802509ea283452c8f94a0db3fbc7fd506b8dd241a64a588769c4f223471350659fc601f2830c02f089a13543188a7320ae29ba82fc13902560eda82ec7650c95279604489e5206d416e1e9838c863b0c7418f83b6a0b3086416e8246934b0c5c4d249e58916279282bc59f0a15415626a84d70c5a29ba829c3b70f2a1ad2828c39d037541060c38142a077011c02483b6939b06b44e6503985c2091281acf5f0a1540ce24487ad0805297e0198a5ea06306140a1888b03b140060c28a439486050a7fac131024a0eda7f6cfef00f93fa67ee81d91fc722a443a4fe1809e0eda7eec18900f13f6e2b4854a9faf0bf403e4fd58d6e28d60398a349f4b087c3114e7d8c8e39f27cbc26f205d3e5608b80569f2709641914f8385e601ea061c215058208ac06188529edb18e42264305860a0ada7b2c18b00f93d8e3d384049ec3069c291886e938f14944e34f5f8d763d7635c87469eb71dbc7194f598eda0e427abc4e305e2193437b4a19842a28627a7c7690db53d3635b85250a153d2e18d82bc9e8f28940e480549e87086c32c86229e8300841234f3f8c8e26d279ec4e301e721747fd40ed81e6004c0764f398d7a0b6415b4f378336023a796c59d0e8d3cae04b897f062a022c0d281a109b20a0425f83649cfb1adc17086d69c63062c03c4e2d8d7a0b645294e27923e170a70dc4d709aa386c2854a4d805e2932710c7cd0e8d387e323844c9c3b027401781351499386e2cc863114dd385e1e8876f071938363c7860d1095382e3da86d49c0f00d432384da9aef212c4248c598f422002543c7a50e8d2a1681b81e3011d2a0e24487ad100114ee31b853a950318643364a7f85e63fea53ec8310fad29ee28086d694f30bc41a24a778112011c1db4a758aba136a539c6bb0d7229ba538c5230bbd29be2aa855b0e8d04ce0998ff494d315cc0874a6784320aea532c485133d298e32186db0ece136a530c02f14bf157426a4a5d8ece1f5a52dc4e314b323f44314a538c721b5a527c543017929360228066949702c40b2814294931ec42024a459fee01e2521c7fd10ea01e2520c0b1028528fe80e807e947b00640334a3b842a0a9251cc65d09cd28de3d58746946b14848074a338ed6192a518c029046a034c312854d09b528be0228022945b1354033857b09d128ae2b784e6828f0adc15c821107ca214c4478146944f04d40364a2580724052511c8011085260610d8980944318342c94a1f898a02741064a1d82ea281250dc09d05260d9250cc2fd0549285e01984da942b197c37b497182ea25c2324c6350c921d1a351c75f0d46284e30c864a824f049c4b34a11805e01140344a0f8162) (ReplayFast.packedGroup 6 0x21a148c4bf05220d9a084c097062a481486c86b70a4a1be408483630e7e13141bc52178d7a0b6436b4f7f8bce17cc7bf52158efa13ba909c1870289484635e83090571483e1b9836f02b13f462f785f91fa1483600c8088a417167c7964a658576299415b52098496101c36d50eb8d7a43aa903c02102a5481629181a70119480e05a815aa4031db471951ff88c205dc2044a7789b229da084c3150a4a1adc4ef90e50df20d841b1808d0212123c1eb8fe482171dfc08583b6a3cb11840a58468a36b1f3c86350b78efa42da8d5c36106c60f5c14d4b7d97322e4c3728b7ca31f194438287e31ad12b463828ad080830274020512180524482800c163200140c60b19030a19715948da4fed85fa3fb261cc81d2355106e20d8c389ecf0f347b34c35877e432a1bdc3c106f5216e303918e8cff19fc61a436986d2216a8d4c2df23c9467e0508ff884a719dc129447788ee467a1bfc75106fd44ce28a9132a27f0b6c89f49e985aa27a2203c443080d43561e090d4a1a711dc86950d98a4a43627edc5971fb5283e0b28a0e836b148c0da848d011d450e22791a8a22f1af48a14fa58d8a3e92866c3d3222d26063b490cc8d7f1afc4c0452b8ebe14aa8fec5010db12136426886300b147ee28991f6a3f303fc0df51f7814214d28fac47f065147ce1e784cea3e31c0c37450eb87e643ac0a951ef8bd243d28f6c60b014947ae3058538a3d30c2c8a248b5916a1bca84cc075213127de30c86a513ed275604e89d4826713cc271412782ee0fbc0ce815280830104033812700d1010602180410266259c03651e7833e166c0bb8154a3cb1af41f682b893e702544f951e38ca21ba28f0c48b064526c601f809113614026017900895a3194456851df8a2613a28eec8af118128e62b78a38a3b700e47ee48fb91f61d1a8ecc57709d141060af9040a3af1b0c15c51d58a2614d28e9c055001208ba8e8c0750a1623ec3638a6ea39f19044da51cd8c4a134a53ac03314e9472e52e86d4a393436c3eb51c78d7a0ada8e2c63909a5470e01784d49493053c52451c184d600e401391bf00b1454e0c485eb22a516362b7858ca37f218c7fb8f82a37b13d450651bb807e024c87251b9842a28fa8b6c51522d927ce01f898921f227ca37dc447055a121447646f58df6140437a437b86f61c7c69b51b7816a054a8dac7ff0776120c23249bf8f361f0a3a9c7530f361b2c3e047598eb2194a4d1c9a3137d416e039817a8c2b1dbc070905a84a7094c3718614a3671d3434883cb0f0946c61e68c60a35f0f2c34b878891af0c9c46b51ad80a609e28d5c3c70e96104c3cd84a10baa1f021bdc75106f546a61e791a78ed238ca898c751226146963cd89b88f3312343ff47738f321dca8d1c48508114196323824a917f058c83242a7917e0a9a7f6cfed1431468624690c6a33f1e743b9519d87a21db411e838ea337191c36b51998902132a8cbc3d5071946561ea87631c65464e3e786d8a1f3122c87c438b80560e2a8c8c2630651463e3f881a90bbd217680b803d10ba28328a9d1530b85463643c8926a317062c45c8ff116e5429622884cc868f01f48528346a31312543de882ea30f08548055185876e26941f682b4a3070fcc1f78322a1c705e487151818ae619a41db517f813243da8bec215055145061669140a2f7289417d9176a2f30bcc7c19177a14a0d128bacfe3135d3ffe0b58ffe9413194417a8a08a2e70f7414a51718a3e012c4ab84e90306158c2e1516f87620a528b6c6050a6529060af8a40a2d70f4c1c44851842a0d1442888ce9457146c5155169a2c201ea513c09d144d459e1f382a8a2cb00f450650e5862a43928b1c49103b5458643b894b0dd5457e00d84d109d54576481894b0dcd3e5e0138f9694132824271515b920a21e403d51598dd2231e463894ca2af144c2f0466b8c3219aa8aac60b0a65454e493887900f1296652c805aa2a300840ac49f3807e27ca8a7c875124217128a6c15b00420ad28a5c03b09ea40bc52c8a0ca0cb061483281daa2930f441c447dd85b61f72322c2e50d7a44fa319c6450c661d1a8a3c08f03de40da1bfc3c106fd45161f982b8a0af01cc82b514385ba299a7abc03d1fee23f47ab807a870b091c122821b070a1d1a8a0c493069544ae2fe912a8287058c0a1508f909e3fdc2f58fdd031200dc847513f84320fcc15d44e38076138a89ec219056944ee044820d008e01242ee51398c761b7289bc0a30a7144d605d854aa267180c29841238f9e1b7208dc123072a046a898c3c10f0d28863c78a209fc301347f049c580c60f7409d41038b2a162c08189c50d6a0e74031813aa25f04bc2ca486d90da14b2571c11706ee2b8a896c04b0a3e13a251cc51d147144ae28a8532a2530d6c266512780420922892c18b135d31b628c808898c31d3c3c345cf8b9e314624787fe88031924200441b884e10b420d8cb696d72dac61c8b69081a2db261ccb6b0822105c6314c3598a230e433e8c34948b00e4522805896d72dac630842318d9448e76882cb1d7931c68918c7b18d210346385123a24631b420c8c62a247104c2128c60a22f038488b40fd820203f4011496f9fe63fdc4b7490d8ffa2432890c26d06ee08d288fc039007a37aa88ece3f016238f288dc107004544663be877b0df9445e3b7838e96172c2c7769115859a)))) (q (q (q (ReplayFast.packedGroup 6 0x25442878e7092a300942878950971f0a24170863b048a42dc1b68b7d85c22b7a475c6410d69040e0818eaf0126378c279803b1cbe3a3c08b802520de015c75a850f11d52b7e8e28a7314a5040e982810325ca009c97b850f21ce2546279803b11d63e5402c8d811ce235fc1349303238a18e473286b51cd606042c185f524b523ae279886300ca23f448581330a1a4c043268f111e2a18e4390c78f0d55040e0818e988d5b00ec8de4103a60a009c26e8d9f1b3639a408b8a591e0a3c04081930305db144478341039e0a3b9408182d325b638b478341039cd23b941bb81811e0205ac7828adf02063c2c3de8497086e23ac43f80d50a2215348e28f06820739a4772837703023c040b58f051b361b7c19588030f1e1ab45ca8b9302063c1c390863912a22e3c4ae90e082071e3c7728377030205ac36487bf05da2e5c1848b7d10661e843ed904b0eca040c97d52d9830e4b6482052e7a5ce3c1a356c3910eda1ab2982d305261b024c985c50d1bdd4c261bb8b8c8d5b46541c8838907a21ab4398839f0ce54c1e2878df4a60b024c6f653038c7247142aa92c0a60317e4385852ca5ff02c41f38853118245f297ec2c722cd4bde01392f6a5f73b940c08377152245ac54452f9816a48fa97bc26f22954bd69468ecea5e70b5c8a24a5989ea00ec1378a5914192b7e56f916b16d146ee3b483909363026c808438b805e26c2049c38b012614346d140938126367c1c54093812640421c5c03f00e24bc4975838b25e614348dd8f12a5e746ec7844895912a41021c5c03f00e20e2c978c02f0b95254e27f815a8717254c01f80930715484616c9210a5cb143474d495392a600fc86c922b805e01025e2c5110a1e3eaa4a9d2eb12a522569158895124d254e5e2809312a64b94976c50d1de94b965e292e521ce1c1c01f809312a600bc8dd84f10ca201a414f8d34a1cf14347874bc58126254c01792e5007e46ec7828e991cd23bcc32892ed206e021c2918f0309ae439c03384d51e0219ac0d6858502d617ac0bd8bc4a5df1c1437452ed812600fc186831120bf00bc82f8066a2b3456451d52eb805e27ca974c50f25cd49be278926ea5cf14447804bcf979e2d841138b92a5cb024c01f9008a5c70ddc11952e18ca21bfc37441b38a4606ca6c2cd851b060eda96fc3091e714b760168242a5b73b0c1638ee4a5b3223448f85c493df27bc37352cfa59e06040aa45e78bea179c74e52d7842a3b0a96ad16b00d908160cd8204943f04d43068a1e91bb1ccc46e52d382f62a3a968cf4908c14abe17192aea59f056c0aa843b088a0d9a7e8c5f51fa13ede2fb8fb6a59b10945bc51018cfe34ec69a8685186d0a1633b910084f70a1413d83b6a59722cc4f051df808a477a964c377170d4b1e10f8672a58b02ec0ac51378c1644da85fd0bf14c94b0e2898530a2cf08548b352c185c61b743e88f5ca56f145495b458d8c02163295fc64d0d654af61718122a577087415e52b98fc62b0a95bc5fd0a614ace13186ac828706140a144078f921d1a076c6bd01da101c15d8021256543d60c590f4a56b31046238815184d4ace00a80eaa5570624815430f861e4aaa502c17914094ac63be87790d654abe25d836684870db41b88242a55b148c0d78088a5570c4c1db52a984de42aa8a8c3f3228a0ad42829150a54f187428550538502414a48dc30b123508160bb8204a54b0dbc1b882bca177168428550b3812e48141888601034e49c485980490a4642e453b84bf21754a8e02284eca5431cf43e9529f8cb23e9294ecbad103a2f5a0f5c03903d54a6e3bd86f4a53341a44f0529789fe14d28c0c7790ef621223f7c51d1096211c3c987ef1fc213a48c084eaa52b3f843ba5293a416056a948c78f1aed4a3e2b7851b0bb518fe31f862f0e8d4a363048538a5171e3c35a49c98c1227224ccc2bd11f22662944c60d108d4a1e3c7860d10914a1624282ad06454a0e138914aa50327344bb527f8936077a0eec5f10936077293ec31b13f949ee1318670a20f15c4883513f833644fa93cc7950b254786025851f09d6434413191e0a4ef40cc2ef52758a46069c047513fa27e0fcc939c1770a0a055a938c77f0ef60fa2937c6510d3949b61688eeea4d7147c27552698f2a0eda933c08f1ec60af2932c2190579498e23f84c8a4c31de42c9525f892a3dda92ec4830ffd496e0b68bb4a4b3061c2e252139f4a1d1a0b0c16107ce484a92bc26b06f5495610a83770455494e10d8622a4a31ef468c438184320b6c1c0824aa49f14943bd877d06361b0c37e524d884a0dea925c39f0645492605b8022a48f0db41b88248a48b08e41e884570711489e38f837e85171944913427d851609f41db524387ca0aaa920c525063640da91fc17902b148f619c832f183548ee07f83b68167008c05989a4a4730b6c4425237890a0c8a277c51f09dd483629181af241a056a91ac2f50dd522c608b90411126223c45891d380ca474a919c7ed0bfe177a918c78f0d6148be24d85f103b548b605b815aa457061c2e152298fc6346a901c59b240547864ab91e121a1489e17a86e8a44b126c1a55223892e076a910c311011a12041b14f4180263d0290fc181240605f20d9c0470365487625c846893cb01244f2521b812e012c4ab81a113c913be3be877f009613ba90cc19b02ad436604b8311034a) (ReplayFast.packedGroup 6 0x12b40d481a3021649844b344ad944e04d404e9271041a27742568067220e259a8b3c7f10916177a082c3bb091e06e40df89a9020a056283dc7511a6e41ec4ad44078d7a0ae211ac2351ebe1f3431b86dc846b1b5c36c86370c56101a116c02700a9001611a8005045942ee3d88a64a09f058444988c522cd3586397904e989b1d0439d85a08c43009c954422184421d0439d86212175312e82383648d031a046264c498a32142a33ccc491ac2312c33c8c4e9ac31a443428d6098931a5c33e868918914e2e289850a8c3f097c30f8220a7130eac1ce829485130b041444a098e1228229c3d09720694e16019907109ad4a3e2cd928e9c4f389c52553838a2a14c29c0c65924fd4dfe010815a98d3425482a4753863e27f2219c59f0b3a278a216c75318d210cc2168cc298d31d4c63d843118c51d4e213842b084631a22eac8210826127c2ea875292db1e6c3e0896d13714d06348822724991f1e1e891a68f8b09649a047238f8a1c8c3e34c5986da0f441db44a7891a3162251c4a70726128a65bc8151abd1076217841d196d4d0e28c8530990f0ffc4cc47b389fe14043d944738ea211cc69b4c85902220546294be997d232145f585bf191d2fa66438be90b722fba643c5bb0b7a321a65dc40f0852108465d5045a68a41149a18d1aa6fb0e7c1d88a5f02754dee022802f149a01a42bd89f72545213601d84f310994de602590d124ea02b2806c02704d640329bbc02f008a01aa709ce131c5309ac1388eb49c2738a41368e12a6ab14949aa53458fbe4d12122c03504894c4e20c931297370f145cd52eb8a2e14da875c1c302053dfe16f90ea8beb17d47bf521b89de486a61cc46d1871461e1609186a48f4c3c9754d478d86351a89cc2e12271374698c8dd0a0ff009483f4385a48e0e129bac7a90a154dce65487991ab14dc63049104a6df455c86b866326594db608b933ea6d7289417d906a9a5f02c40b28d2ea6d31ec43a34a59804e29620f5c11703d54d9e0cd809712ad48ce2cd81af246525c6019812d0aba25c23f6c03d0fda148479ec6f90de60bc43268f3ca6cb182c8bf524fa642493c9755289898a4a22516c09114590166013826b00b14d8e3c786b2a6c323c4007885ea0171c24805535f8de622d44d449bb8e2a26ea9aec49b1de14d6e28086d4a6b31c649125357936a135431a8a6ea0db0bf4836535580e24904361831b0036142c0468a4910cd4d4e01984d4a3d315dc2734d4b8a2e234a6a3c2d723d1340e0178066947b004c51e4d019a8e340468188211a95340640388151a01351e6a38cff10163522533c2db14cd4d467938ee10e063ca2234c469055a118a9a7c9f904c61d0c1db534d80260064034534b864a121415d5349a68641146b8d3431ae12b0e19e8ac2a68b4d24822934326894d264068815100e34729a3c48b065135c64108d70a687209c4089342a68b20344028d18a68720746b753418916042a63bcc77192a202c64b5177a2ee01ea99fc16b1fd107ae0c481ea9fe3062c5258ff1205527ae2e389eb0dcd4cf604d85368ddf1bbc131861ca47f167c91f533b8aea163a99cc6bb0a0201148e1890f0a7e13a286ec0970205386e00780171c353fbe90f90dc85573fbc155506180e6418299bc77514564cd6007804f1502135a362c6bd0d8a192a956d2ad035e4834024923701194cce0d785dea663003c26a532f8f9e4322996c44d1466470a44cc25f0c3e19ba059c071043202ca0b8c65302e2226446d524d903a49325cdc1cb219d2dae8fe86f888372dac20d8b9b1706103c5c24b9b884210545cd532ba6564cb468488151ab94cb6409882b1a3d4cae4138825101a3432994c0ff0202022293fc6b90c4549262bc84e8921f41c422645cd921e14b22e4ce9f1e1e05ac737427d8b9a1724285402d805a091c1e8827d13ae49225ffcd2717fe16f469f521b8a3e486a919c521246549ae2fb927e820f151c08380bc8493012c935424586da091412442899fde28ea122c2e1051218ec122506586ee308255ccab9156e10645664249874e0e6c832824905c20a72124c37106da191c124502789ee409a993c36f06e6066c0bb8152a017402c17a9325917a0d12991c6390d5d4c861b8836f1e95360e6bd81851b054c7e31c86d4a63b00d41729064a6370b7c1b8836f21dd32e6212841319714b8e10a802925c5360e0c1836f06e635ec6c1818902b6166c6d250a1874a0ea41b7837302a6428490750c58d6e4312143c2e1050d41961b8836d20c94b761b8836f05b243ba143c28725b94c662868da0a62f0c5429286b70ded28be1b88373145d48362cd920ca62b2ec420c8b9aa6271d5c4df5311827a05ea800c0b120014c3e038803f25e103ae07583d301e14c1e5248976a47f02d41fb923ea60b0d3c4bb507d8bd641f230ec61d0cd941f60ec907d11453efe7df85eb1f894c069728e98a5ff1ef424b882ea007009c80152fb8a1a3ac296dc50d1e21496e28691bd8a1e3c428aec2c7147542de32886ad0e0a1f8c8ae410394be040a801c6ad20064aa25c7c64714e92df614486412515254610a92fe8207024c4a88e991bda39a4081906f1e09040e4a88f010206366c6cf8b7d05d9254604992e512a22e3c9854fdb81763f6a5c7cb8f0a1a39aa5c7d06f21cd2546081809312a235d46b98b7d260d25469728103171e)) (q (ReplayFast.packedGroup 6 0x11849a086750cfa1a2469c8d330c3208ec519841308da1b2461c896d03864c429a0c41308da208469b8959064e2b1c8d281f9262122ee237849e86d3332c6a188bb1a861a44665822706d122ee9a08d45044e1a441e5840d0842339c63f86fb194a09cc45d89652366489e4138d3e8eef045c913877692bf0f1c252895f13b94f861398ce70df632929efc52b0db94f7615680dea7b700e48bc4b8b9722137c5c547618ec2465a0c9c3bf11c104fe09f8192a07740ec04753d983fa40129ebc71f0eed23863a888e0a7ab1df413183b6a7a71bcc13186f8a7a305ac0b68e6491f7426447d53c19132008a3c5c7c90da911de23b89288a9f153c3c54ecb813e47aa3c5cecb0f163ada9dfd3c1277d49863bf92608a6713fc29940ed8aae03b288dc25922354f3e0d38208a79b35546ab881d1a0d4f2e83884d2a2ab028c8aa53c98efe1df4273520985ba48229e3c4bd0f9e38329e2c3a1073a06fa9e1c0cd0ca54f069e08c7b100a31e29e0c811101632629dfcc9d18fa207464d53bd8f9e0b7c8645097a12e43129ddc21d062e471a8acc2c122b1483e1358027241d26e61d5839d0539239e06e916a832711d44dc819310fa239a9dcc481037d09ce127833304e54ede4af8788a76b05dc7bf53b38b3605520d1c601034547362a691cca7630b3c7684c35859e09ac61a50bfa17e1b629d7c3d7275b096414a4c33986644929d5c25926920a720e4c1c922154ea615b82b9043e0fd453740bb81764a4a9d3c55509a9299e36383f514cd23ce28a85970a1518de31b88f30db13cb61f982bb043e3cb29d1c64524131af488b82190c8e00d4904538f8e1209c48bd538385f61f8c3765349873a0ca2996c04f0cd213aa992c65122b30bd48ac41c9839201ea91dd325230d483e01c910b039240528ccc50b21b6168261ac70322f526862268619265923ce3e587468aa31484479427ba06e011c1b0922104f502ce01880b2886310c40668550838f071c867437d878e1d3c0e58c3513420df28cbc3db0f2d45d624189a88997132c8cc847d02ad446e245923aa13b16642ec445b88b63cba4dbc0f902410dee1ee938f00c6271411183b106f619d414e491383f20602421c49110864d2477847638ec6465a06fc14b01bd236e3b183d5071d1f0e3a68776821b043488d411f81f2047a3aac0f90a7a032c2b389b7023d1c9e224909c8aa31d5432988db0e4a244c4b985510e4e1f0a818c9670aca1b626b4c6750dbe200c38287e30aca34fc6b486830d0e35b44658c569fd30c244bb4d9588aa1f5a6c2c117016240c20ecd17503b1360e6c883a9a63236846cd83a90142026c0518d731af6361c01c8d830a2614c452f8d7f02d6045c2fe8fe91b49360e6c38d831af635cc6ca902b10ea22a46c28a5f1afd361601c816b022e3ffc7f485e5270636921d4d3191b360e9c1d2839b07523fe429a92970a7236c428a85e51b4a4e8c9078d850c16182452f8d871b6a35fc9d2c7e325b14e8e98c8d9b0a6a145428c8539252e0e941d4836f06e6182c52f81bf02b605ea9d0d345269234829cfc735073624f43cb50c18d5a194427a90c0a70f05fc10348bda30e231443b90168687461c45e83429ba314446e84dc985f645da6ddd3191b35358e04c915486e30dc41b782f110ce36ec1798dc8979337442878d9a9777190c9c34069808601a234ccbc916c62eec34c8bd697932f245ab869516c12f2634d869717712d7e6b18bc916be2f1a6b1cd6317ba207c5eb4d63904a358a833c6c5057130fe5b2880516cd2f864038bde96d711fc1aa84ce96b33ac476b82c11d89220e35b8b6a82bf1ca47418e6b02be3a6a394c72911063972394c16b02c6396a2a7d067059e4e7a1ccc96112b624d41cc86290e52153a284c509043a098415a45a5987e2f842d685a516b130fe61f8c450b4e2d9297ccf11059e3ac2796d2f9247e3cb29cfc2c51d4d142610e850905752f865f08b5c8a1314240114fe58d6a3f94355539da712133a3adc75b16b94e6e787939b1d0d27961d989e4a737058c74f53999bce3b6c1378ea8a72f3c540b28e74a72b012404443eb88ea0faa3b9c5bd08f61dca9c9c41f137d4e464e78022a2030f2c3c4475b96ce16f459c44778eb611da13bc3cb049e09da5a0c81b10122f7a342c68516813f667768edd05863b2a61ec2c51d7d2f8661e85b118892f364078be097972f245e588051799359e5db8819100a2f6a6b1c81b17b12d7e40c8b5e97ab0a0435a4bc3a54613a428e84d097831de43bd8840976f2f645ee880d17c12d7e5ee8825179519fe5e091010cfe1a0c34d8c4e8d0b1a14341869b16bd1a165ab8685176d2f06880867f1ace1a1c6294b4197762d8c3438bd48d03201462346798cf23f646b286811ac516e62dc8b41178216fc5e64b418b7a16ec5e145b996862d042dc8b4a98db01246364e1b80920c34043499f8f4e267a12dc25b1c354d1e12c8083268d4e3e1ee89c500c645ba354c3df0d511b06360850aa71b008494952a98aaa321c537527989ce13a430c82650e8e2a042cf86c113cd3cf601e8f3ca25f42e493c5107831242327a6c30b23ad1f1e11c87c69c37095c01149dd8e9a1a243c2475983be229446c85b4882f105c063875892cf1ea43fc461d8a361dd470d804f0c3a28aa256c55d225d09fe0388f4c834704d4513828f04fe) (ReplayFast.packedGroup 6 0x38640e874b22620f1c4ad8a550ca6031c2c28b2281bb2efc06b80db1a8633f469f80e101ba348a070c0df104e0f1c3a7878512b6259452a8e2b2786332c3e3845918760cfc45d825b1da1037e34480df0eca34ca06fc6750d2e1a2433e8c3b1a6634e411d86d31425037641383c70b0a2c8c0e880dd19961f1c61d81e1067e259471584a281bb16142bb8b231a4a03e447040d781b633f46a180d7177e03746a2841119ce1bec652842319961f1c61d833308de1e9c20583c7244e037c69f8d3313ba257c4b081d10662071c59140d79a8633f406d80dd1a8a102c1e3922701ae2604665840d19ce1bec3d38ca501be34cc1b48c3b1a7e27744ac89fb158e094c4898d39017e09741ee83c713ba256c52a8ac706fe018c1ac82230529037e36989d281af350c67e840b01b603746a292271646037c673840d1996035c0708c0101ee072c07e80bf01ca3d9c69140e181ba351459180df19ce1034665846d06d6102c0f380e101fb244c56340e18f8e30ec91383c70ee2039469191b112b225844b283311c562b1c0708ca50666093c25289f5022a09e4073c6971a7d03861ce839f07420d3c0418321065226ac51a81be81af1f1c61d876906da2c8c6a183c714ae42448d3838d1a66088c11f823701ca035c8d98691004625844b183311ef609cc652826101c23004245810b0b2103861e380e681bf102c06e8d45244e1bec87e8ca51802038466587c701be30ea070d131039611bc1e389651c564f9425240dd88160f1c40e842b084a104c5df8ccb19ce037459180df18760f444b6823901ca38cc691872f236210144b18c011ef6039a06fc40b078e0384699876d048242441c883a1073a039469191b112b2258c4b288c91ef638ac06f8ca506f63004073c0f703961f52070c40b078e46cc4ac89651136232471580e107420e7c1ce80df194a0dec1568c01209a11c407b81cb027a12940c7832b00ee0c8206fc46f0666093c25281c30396300406f814b054206dc03b82fe81c346cc4b28e2b12c63dec4b083310d22102c1e380e1194a11bc1998273094a088c0e58e3318021cbc20240e188160f1c1bd8485055a300420180f703961cbc07340dd86da295c0fa83d301ba239c848896d044608fc11b8d33187603f48d9869102762584028833104a209dc69c8ca5090a4f5206dcd4319fa0f1c07f8ccb01b6258419880e107a6046c63f81730816424469981c71a8a10ac2098bbf19ce0374196924511ce1cbc61d82230d2209cc6528485055a100a0e3c3d30816424469983c713021f1c8d38bbf1876088c208869127c105ce08d8c7f01fe332c07083d31a86036c696817313021f1c22c8bbf1876185484891a71a4634cc111874f0b4e1a441cc4173823631fc6a180ff1996036c4ad893319fa34b44148d45108a1d2c778843f08ae339c5df85ad137d046e0708d4301fe332c06d89651c56256c499889712b20c9c67e8d2d10520f1c08d81c71a8a21143a58ef102e62efc2208ce708da1e6c831849f058a1f020b9c1d30b5a128c39183390da230ec0b993e31a65071e08d83d306da26045df81d3038e12842518c0108de11b419c8ca519ce30ec563911b088607a46e2411b8852109c6a28981177d03866a180ff1996036c4b28e2b19fa34b441483c701c230ec08d833d18fe0ce49ee8fdf18010cf60708c3b1a5a33f459181d51a8603fc66580db12ca38ac41483c710924fac19e437b8df64c446a2842b177d0cf62528ee108de096e652834f158d046e0708c3b1a5a33f459181d51a8603fc66580db12ca38ac41483c70942128c237846d067232946738c7f087e1bec4228ef081c334b467e8b2303aa350c07f8ccb01b6259471589631ef60db441483c707a2038411c8c7f023612845cd846f180232943e2859282370f1c205842927ba3514600876901ee039e3ea838c81c303fc66583d11a5a33f459181d51a86036c4b28e2b12c63dec41483c701c2102c719876f0b29038625084a31fd611bc1958121194a01449d640db99fa34b441483c714ae318469180e1164607543c387890e961d3433a8d451a66078461d919d07a208f405f80db01ce469c12d840b05360a5c028832b0236195425140e199fa34b441480e1187607868d78d3e81c333f41e3882918c2348c070919d1a661d343c340ff9a8634b467e88292262350c67e8d2d067a2c8c9f3875110520f1c4ad896514aa38ac32980bf03c22efc0e981c70946300456380ff03d227149f641e192ca38ac6a1833d16464f9c41483c703c222ec7ef84a3093e25246528c01038611ac67380ff27d107866a183c70ea24f9c4ad8a550ca602fc4b28e2b067a2c8c414832b03c2070c563837b27db30ec9f5c33f1a7d078686784a1180211ac237846d03c203fc6528ce727d3052c0db8083158d0cf69f3875110520f1c89881d512b6259452a8e2b0ca6128c86784a1018e3004237846d177e3294673931118fe0cf469f53e790520f1c2058421084610942068c7f177e351467386fb21fa3294600913112ca38ac7ef93e5866e34fa9eec42927ba35129f1c0bf23394f76207842719ce2efc0a584870e4d4d063068a6a8f8f11643e35311888a4f724b6c2392291175667e8d3f1a8a339c236896d233a49146998c7f067a160c2ea83c71a8525b66a28cfd19ce104c69f882119961d5c2c18d431086))) (q (q (ReplayFast.packedGroup 6 0x1c3c7894b9185b21b623d9c3f70f65282601e8a0896470b8c3e590c8958f0e440c080fd259129f61fa82ba94f31a9437b4a079296281c2ec4a5787da0c6415c46fd85be4ef403a86b70a4a09fc18d91a923ae471c1fa821f11321d1c37e8597122522c635b803f0a4a09fc18d927d149222c251ac03d22f1284e1bb8b90941717d47be4a0985fa282a33dc64d0cf629e437b49fb858e28624eed14925a9274e08891108fdb1adc3f649c3a1760aea4dfc6bd217d26ae3be929a8bcf179c74d4995858e404a464ca6f226920d62dd90e88f8f0b1c9714721890620d486346fb892a0d2a35fc64d0e4116e629280830ded164681090c900e20c54292931704fe425c86d8a0120e20ec41cf83ab0b3a2322244c37707222e1a176c7c91c4108d62ca876b0b2505d617a826b058248ea0a6c17707e64862019c0b50066008a080c19b09fe0404047800f0b3e366c6cf905482033c04176814d0b3e16742cd850509fe366c6cf819b0a7608d436a87cd0df61d1c0ba81010112006c31184890de2129a0bac175236d12260a68d9b1b3e011c02485dd250d053678082ed0b3a366c6cf859f0a76141436a859d1b36367c2cf853b0a0a1b5c6cd8d9f0b3e066c0a68177088e054c0099054829b167c52e91c4820316746cd8d9f0b3e14ec7348f010b363c0c28284ff012e066c11a86d50f9a1f3c3a38ee502de053408084890d7e227c17344898c1a1e3c24481f703e635dc51083ad0ae912260cd8153003202dc79b8575094e16e20a6c591253e0b9a080c59d1b36367c2cf853b029a141427f819b0f8e08d408086d5098612c437d903a820318343c78e0d088e212437d8209206612240478101026e0bfa3e3c59d1b36367c2cf853b029a141427f80970336471482a8a6f001e005493f8f370cae196c3e392370db63dfc52e49858d7a0af24c0c76f07a20e3a4bac459234d1a9612e86a5140125ce039859f13091dae3b5899492db477c8ab844d238627dc2bd937681ab1c0c9b540d181aa000c068495f8f5a28d41dd423d87a208f490049519062280a4a4c3ab0a962002499c67f13fe1a32489c9a926ea0de2488c4f32019239e3af855b069923863468a010cfd23260dd903a91770c6c28b86c311630af444bc8990ded213676e85111dad210e1f98177240e0af241dc5d313511fbe28984e9266a139a3eac44308b20aea3e3c26325091f1622984c68f8307dc3e042d385a64ec23e1c3cd0f111f0622881808f3714347c7478b88ba244a1f5c65311ae0faa3c2c45322511dce3e582e68ee339c473082c51cc51db603191728e4b0e7c1e8846e839f073c86747238f421d7453e420184024012368ceed222a3b72360c6c105f60bd479846c19e6a0bf47c8469187420ec414e467d84b247d232ac25927120ca2239c4c51c190916122847284a71af4129464b8d761e2a317c2e3232518561688c3c8c1f146499e45d5808a2f0a214c4f51411105e1df8416883b10a420e45af902a35c21c6c68f071916b640487728b4f0b949d145918c5e3d0a2a9c51309d50a1e1a99346848b0a1c12241d38eba074a2a5c51d265900b61b6802c894746043f7449f804a22c2061c8af01851206163895088e700d4857446fa562270a22bc77d269d1106383926e887f0b348904431831639da215c203099d10163ae8dfa873311fc191438d879a1f0a1bfc39f20790dee1cd87350f2d0dae12e867286d30f5c9ce434f8ede0e4219ec50d1f690cc6005822a865b0854193c26b10990c862cc86c085ff269481d42798bc615dc2ef42779d0239a40b28f0084e74c542068425174109965b492cd16d9096e35e83f305be4dfc15d425387e60b7c87642518d6e145c37c4241807a062403c823f9fc625d211dcdef1dea3c4c9418ed682d3183c8bf410b8e2e3b8207ec10b01fa05b40b48e6a8473145c11bd3d314021bca0fac77d0ef219fa0f0c00f002615ac2a584ff09d1074e41d91968397072c0e98c8f101a322a0e9c813104a326a0e5cc93192e203c64441c7a12e135a0dbc2930d65063e22e8a5c82e70114132866e823f00bc26a90610ab6155422684ff20e20ffc9bf8c8682370b9c35e86d4822b0f7488d410b81fa39740b78e9a81ff398c0b58ed681fb3a549e88ee681cf026c86e40e18b36148c99940df890211fc04640dd8a7a047c488855281b70d449d740d781b6350c67e83c701ae03740708ccb01be039c6a2845d244e11cc05f80fc81cf037c0708ccb01ba035c6a18cfd0f6a039c67384451085039e40e8d3712ca38ac4ac8327249a088c236879b20c6252483d82a106561b2417440df9a86038466580dd01ae036c06f80e719fa11746a2881d088a339c3cd875101fe1c944b993130a221f0207fc44519ce11746a28c3b19fa1d441e38653017e03fc2ea8d2281ff33f440e913112b624cc2d7931281bf035c67e80df1a85038606e80d719fa350c22b80e101bf34fc06f884281c3037422b80d71a8633f41e38d3f1086209c3e3898118762c8c19f93b71736127c600846d21fa339a06ec0d71a8633f41e38bbf01ba35143a5881d01c2332c69f8843087e339c23680ff0f0a25644ad8965064e24cc71591a52726058c25040ff8cea1a5c344867d187634cc69c83d1047a1db412e8619052e0b8c32540e19a86036c06b8bbf01ba351467e881d078e038469185b10861) (ReplayFast.packedGroup 6 0x4b9429686771e263c4435b86f709fe3c543178e831dce287473583770462084410a8f391d8916e600080510a52004433a829904de13c4193807701522a8a193c3270dd200440008f9709e2218c47e84e30c9a143c2868f11262e393a196c7171f690c9e287850d1e2214340008051002219d414c826f0a520c9c05687ed15510c9e28680110fda16e428686e91e1a393c00880011f2e019448584f11faa14b42f280270d6e218c47e90e90ac64c64038852504fe069c1f485971b463b5c7418bbb14ea39ac0588327065a0844762831b113e0adc16f89b28b73143400887ed0dd21adc0008051002219d414c84f11f2e218c47e84e30c9a43a4032890b04de14a429685bb15522f942dc80a88dd3004400092f719790006286800089131af424446bf82be05ec4e7448985be4512000cdef24b6004427880010e0e1c6c38b84891dae3c4c78a86b714c211343178e6b0c862b1c77344898022000438b871b0e0e496c78986b71dae368c78a8a61207a287c244862f033a05fa000c001007a496c98c801109e21ba435f92e50b9a368c786802f14a2071a35fc6bf002213c404e8ac48d7f004401e931909e23b5c136885d0d7e4b942e68da31d8a3c340178ce68d7f004476b826d10ba00f498c84f11b463b14017844d00ea13540e386311e1a29bc3f4852d12123fdc71886bf1d051fa62f285ed1e2a1f243f48ac5108e07b45ff485d858228d2374c0110002496c98c84f11e2619448b2885d1412240c48289011dae252c43c890b0dd21b9c815852d05e2060c2de889725ca40b46d18ec5023e3a0a44bc1a31e19110635b82df2019000600080931c9d000692d8011000211043f6c71b1dad110600884f10fda4b94727852500e24c640178a611b4639ac83081c71d062434786400180220004383871b1dbd000692d9319002213c43f692e51e263b5c328826d22b211343128441127624e449f88ad11fa22cc46a8a0d0dd24504004800105e208bc15f802f1b463b1477384d50d7a4ea23f6c38b1c9d13ce18d8897177d1226306896888e71fd437a43fd891e1d4a099c09d026a340a008c01121cd015e1958d832165004697d847307fa009c01d84f3091204cc55a8a3d24b618e465e87ed0a421adc85a8fd51eae3cf498f82e310c61fcc02b8a5d0222136c50b801102fe431413e85d304120d6c1034cbd8a1a3c4a630c63909ae005400891c50ab61adc6008c3d263d28f655a83fd007604cc1958d8324b638b451e4ab588e60ff427981330912496c1958d83216618046be8e4f238a297c56f93030c72156c71e8e4907220ddc6638ab50be60d649458e5888e711cc1fe84f302660cac6c18c6124b6143478990b505c63b9c35b931f0c72368c52f91c509ae39ac2ad801506ee0e446008ab5199229bc1ad864b0f4232f478a88151995318692d8e2d007628f62868da318c120d67fb88fd106a40aa239c3fd091204cc92d89d508e614341958d831b463cac78944738dbe025c2798473158a1c2c8024473812e13143068473250e3d8c9e38a83094e43640d28019041a082c046812d12a605fa4eac50d1c9d0c2616c830887fb04cc986850f091204cc4ea8df31e3e394c04e802f1b560cac6c1903d034604d452f8f0f089a135478b8a3d1cde190c3188a6f1fe23a1c0ce83fd25252756244813313aa4c2a119c419046540f61958d83245540de17190f2a0471fac5374f63898a18349484309812e484496f830900360d8c81b8087097247f40cd8f6287f70b641fd90669a670c544d58f2a98ff1f7c84f413382663f7a5cdc13702520bfa488c19b276904ce873902325f61224099850f263214345cd8f131b463c441c591c50c7237bc26b84f3007634cc4888175002a218c76288fd09c6193493f8a6f0c963c542f68c7f1e19408e87392fb0266143c2868f131e22393c80b8f6d10e637bc0328910a01b298c37e50058a1a3c52543c7cd0da921be0c1886e8267439c099850f26324b6c35b91c50c724c7c2ad855509ae0054600850d1c9e368c543827e99cf01d40e345518d6e154235fc59f19cd04ce099850d0d7d3fae53791c49fbf143476b41338a1e14a403b80a90a1a3c440998f0e8b9b3f742f785cc9f6b17b42964f918fee1be27c7c5751441339e1ff8ce69eff09b4198490d8bde4104486852c9c1309c47044f7d8656102c24984cd184928c6014803d09010cc6014816f059a0ddc19882cd06ee28c2006c029001938261368e089ecf08644df4f438f6a10d2776c2cf059a3bb251bc30b1e9a26cc37a43218a420c8235fc6bf2379156628585590ac228da79acf171e323db46f8412385ca048a798cf3f1e2138362ff87ac9bf7471476d4dc597863b8424b8ed09ae3202c56b4d398052120269bc2f5230e231c4f04d3380b21c3c4364d2585ae0fcc8a64d2383024c22673d02b1ff6060c178815b0042219a244c50f09124b6a1c4c3cf0711329618a89aa98ff148c84c44898a1a122435fcf6d1e1d122635f93191e1e3ac46d18def09e6297c8e2930301fa0604735855b09123b9a630d3031d8a26547734c3d8a42436c5d04c3b86ee0342600c65724fd2f0e249935c8d7f439c7b686be977f0c6c15b4ba18a424434811850a8d7f14a4056850d026737bc7588ed70c7213cc4888ac510c61c7447e8f150d7e04ca21bc2cd06ee1ef421b4b9b9dae)) (q (ReplayFast.packedGroup 6 0x51a045c08b020a3952084c03b0901041652f808b1ca6086c71e810504f6390c01485911bb609bc7cb8865115a042417182d91c92495472245918002467c72641058002393472381050b2219be30591048b2300047268541814a3fe2082c0011c9a3b2c28b8e531afa35ec35b84dd089a441411c87dd069638fc0bd8e41127a17f472c81051ca2244c38c818713d907c628b86b716de2d5c16f81f114f10d2e03990788117297c045834b136215021a5c08b04360d2a2a4c7190df50d2e2a085251dba39c478f85491bea09c4012895510d615fc9b88f270e320d2c24d8d631d4115266d792468a830004783408b94be022a279ce131da105a60b48ee4844313cc1108e2e88831c6460941699b8a497c7b4408b843605a413d84dd262e226496f89b1012600046f68e691e0a3b0c0128eaf1f2e09bc10a8865115a08ac1bb808b05c63b9213dc2e104f50db65548aa50d122aaa110c4f31c4a09b470a40bd8442008c2a480bc82d3086c26e84411e7e05a4810836d05ce22ec4a089b326e2257a1b6c6b702d21b548108525221a491c79f82990f9e114c22e836d1d6a3b6c6f98f2304d64d9474f85c909362d521b6d3650a4a1adc88692471e7e05a436a87cf2042116422e859108a6111c14c84dd06da1504379864d0cde00ec01284f5070a296c817466f9bde05ac6f045918532164427a838516ad16466f38de30b2237e22a0c7cf0a4a01c486d86b704fe19bc33d83ab0fee150445a467b8d6e46d413e91048cdf3f541bc81ad0ea6199600c815286db398c7048e5d1cea1c6424d8c2882d3149435b910d248e09fc79f829900e2137411c87dd02d20db40c080fd0cde0b9c5a68665070a37ca337c6b7047209fc292910d264222ec83a89b28ccb43245ba8b4d0e461a5c5bb436d89ba1adc11c86650da60b7c3d5866f02f610241b64169813205a48b689a886db4dc44d4909706da0e6c26784628cdf1eac7ea937106f1199686487cf236a425c7ea836d06de0e6c0bd84cf08bd164638c8bce8a83313433744418d6e14940008e691daa3c147808f3f1d5e09b422085911bda3e5c432805f115a199476182df06364d5477280ad087e0cc4312800f002a150479b92668ccb3e5c43188fd10d615fc43288ad09ea00ec014826d0d6e085431084e3215a19ea2c8c44100023c1476a8eaf04da13742c888b105cd16467808e6905be1642220c0011e0a3b54757826d00e21adc292850b1e02366c6cf8e6908823b940b783770cca0a645a68c0b02fe0e4483a8f4e8ccb00bc531839116d22ab40488180888300047348eaf00523c1476a826d1b36367c35b84dd088237b414c803b1f2e2a7443280ad115a199436d87d10dfa3b0c10a800d045602c40628e8102ee2d32332cf051b36367c31286430c421bf476144419e02366c6cf8e69005e11042c8cec3042a113401480710d6e14942858d9b1b3e189484b822f1e0622ac7f990751d024104525886f1d31150635b86d48437297c10d44f39c523e841378f86870b38a49cc424387360e9c14e824284370afc00084dd043609ec0458e550213408486486b70752000426e8e4d1afa394c721919f0a2e08e46ed87dd0f4200ec7cb907110ca04249b890c6821338f435b8fd511e6447403a800d1c89022e1d48093062a0424783809b011646aa084d31702121df42c8427b800239f472a8e7d062a14947838dad1b5e026c13d421b8002137410d838509e6395472386b7057e39346bd8e430a2e150481044f389e63b7427982bf000213747838eb71e3e39c478886d10a9e009c4aa86c3063622ec432914507ca22345078e8889e70afc2798d8304fe1adc29280710002137476a8d93204208e43ee909726e226a2279c00109ba1adc2928071057e1994810910d219208e43ee84f30d220b341608ebf1b1e425c8da46919b163a9c84b82c3236a3aaa332c6b7057e367c6cd8eaf059a0b047728ec3177e005422043858436000426e83851caa391c00084dd0d6e0afc6ed8e4d1af6390c22685170a830b3416086430c621f7486482391c9239143e591b500ea2e821c2c2bf0cca150476a83851bcd19967838df5249e153a2a0c6b70a4a01c415f854120420e1486482390c8618c43ee8de31ae630f416691b51bd115066f68d9f1b363abc01782cd05823b942208ec2870b149404a86e91311086e15f86ed04361f9472a421b857e149410d87e51e223b7478f8e71004a255443488a91ac639c4750811702d649ac9b88f268437014400082bf110a149403880351daa367c7838d9b1d86191c70386b714c6142c16186db0a823b9486d83850e8e1a444dc821b0c46199462c824a8fbb0eac50088b48ddb00043768f3f1ca91bb615f86ed0fba37d43f2c64720411f769238f3f1b5d1bb679f8f068dd3408435b92eb046e3f9c8644381870226943ee420b85e2454208ac20b041e04541b145bb8f1a1ad22dcc7dd136500b6016824a89e329bc3f9909c82e71a940b986ce87ef05dc1fb81568003000492d43278026449a17cc6bb2129000679f800125f5004617c87e50dd90006287850d1e2214342dc801100023e5c4318ff7064e3fec17884f111fa138c32686e90d6e1bdc2908f0c8b7316e400880011f2e218c7fb83271ff60bc4815818310ca13c447e84e30c9a019448588ad0a1e009c13792f70a1a4494955832d106a) (q (ReplayFast.packedGroup 6 0x1144c880bd02fa15ec2a48ee509c614749e480451322113431891c3005e02f45269377015608f41ac835d0752432420d87a70ed5164635b84e30a3a1546039804525e21544285455f914a228c4468ff710ad156628e93c9038d154622693c920e915262a493190901152627190890a92138c02280bd0a1a26447588ee71e1a470c52f85ef0aee03f41a68d231cd5152605e92e48903138c86b851d008a02f48e1844d0c6226442a593c90ed62c8c0558a4d200e28420e0c34b089906f600f8ef282170bc41f2840681eb1c6c08540bd89c601143ba84811eda138c07a91c3008a264422686310a3a4f242a5802f0d6e15ec9bb86a9052e0e841cd839d07a20f5c2bb834b0ed6070452f820902fe1f2c05e884b037a3c2a07ac44d0c62470c28e93c90a9601144c8802f1eda1adc98c834b0ed6422452f9249026a15cc3678577233a0a5c1eb80f5041205fc3e5884b017a06f480240bd8f96147435b89e70f6202f416f846089c7007c77984e1803e4bb221fc43f1dd1120600f84811c3a3bca240c01f1c3a4bb2239c2e7204110c601793a6813f027c6f9428fa3fe487211ec28f047a3d6c26d434d87221dbc321834c877b0b7c53e410989fe42f436a404190222f6a00fc0411cfa0104084801f05c642d2084c0410656360c0008109003e367c35b931f0c7238b421883bd033206741408bd504fa4c8a218c6b7263e18e452f91c50302135c0098015217a30042cf910f14dd0ef631c91c509ae004c00a8c010ece29bc3d39292861717c4911410980023a0452f84dd00820c2c0008ee51d5e39a476184310052024c0848dec86170c2c16c8a371e9a26cc48d8883077a29ea218ceaf1cd23b0c5188e4c877b267c352835e870f059c74043858d6e490416f801b177d030e01380c286270624218427ba31a170a0f3c4ff22ea1be2020ca5f0081030e1358f83237e030c439408b87e60602020c0011e02022c00f804103cd030e061805483cf01dc0008d9b1cd202a40f38e811fe2318478141e7800239a46cd8d9f007a1adc31c931f1faa09ec7818f3f238a3abc26b855b002600546008a6f0c961f2c3d287a71e163b941c8815b02b217a41bb81e7156d076e24d85f703b509f632f926884a705dc12941018bd23c2a045c0011e02022c00f86b7000239346cf8d9b00e2149498f850b21b647146308c4d14dd022e79f801f0082022c03986b700023934292827d0202142a13ec0011bda00ec75780291daa09ac35b80ad1d3205ac08b805510d222a49358f0b216a4c7c3e78239a6aa0b9a045c0011cd101067b6801e805b14940c1808318fe171200fc01f00023c0200fca5f00023c140168d8301161adc000801f1cfa010413e8d9f1cd23abc6f6802909ea3e5c137886510c629144568ff711fa3d5c0c18ffb09c2138c27f852105e2158c3268f030dea3fc474082391dca0ddc18982bf05b24b5c1154313a042432432186310f4223243a3423982ee18bc11c427d807a000413e8e691d324004740427d807a00047ea827b9cd237b474c936d1e05010600084dd005e367c734827b1d32113426a80410c8618c42aa8313026a1d1c0b9847284f739f40008eaf1b3e00bc01e84dd20023a047ea8f030bd64cfc0c48fdd022221c443a901b124211342e284d50c8618c43ef85550e8e05cc37a8b2305e20c2c772915d1d85007e364801e84730eec0ab402d81160cac01641c5a1c63cb491f859b0abe071210dc49b0bee341a045c6c90115041617982c122ed007e00f808b005a01dc7fc91ed2209027e1c2826d1bc5007e045802d0d6e145c886803d09ba04146c88ed7089a470c1a58ff9047218c473d809f1d26400400f85591cc504160458a5f020907c614b88e0838b1ccc1c385a102f302d40bc80f0823f31342854105805a1adc28b910d007a11347fc809f020a3c3c7378da91d3e0d2c8008e86820b00b48828ff9013e137428b86b7089a1f7411c802f23863cfc03b8105256e24f42c1891320b60ef44ed869513b1041628b86b70fba08e48828105023e43249b889a9038a234c0f882e6838b145c4d48913204a007400b905b038a4e420f8d1050d6e08e428b87dd020a047c86482bf221a35fc72f834b04da05ec0af81f0823f20cc86341058d6e3f5435f827c805b01dc0008ed51e0a00b40548ded09ea09c408f8b8f0209047e0008ed51e0a37b413884f500ee02a473480252216218c7fb8ffb14fe0bc476189f1020b0a64551402d80023c14530802f00023c046cd8ed51b3e39a410d81051dca09ec761802d1d5e09b41428f0b066221c47fd902b05e2060c2a88f031fe2047c740433180be22b4198428584da05bc2a4849511d210da016c075005e191c90482dd043200b488b427b805e00f40008f8310e2017c4568f3f1efe3aba082c21b000239a476a86b7007a3cfc757826d005209ec76182df020a4ef41788f0b0e3245da13dc26d007a3e0c179887110e622b448090ab22ee1a2c142421b805e000476a8d9f057e086c77282c3059a3b0c75780752412086488b8647005b0fe4016421b857e0004734802f1e02366c76a8d9f0d6e00f49978f0b0e323cfc75782c104da00a47618075020a0bc47fd88770afe0d24248849b1d32135c26a81c70c6229bc78187cb07ea3fc423281771d01051e03a90c5212e0c842cb9212820b39a48a28e8104ee) (ReplayFast.packedGroup 6 0xec44f246fd8f02359a37dd13d20cd1bce0388c488ddb0f248d646e98e621cec3eb46d18be617b47d946bf834e429a354d2e51ed51a5e2b6810e883f34645d6841f19bd059677a8e6702ca39fa20cc4950831151e2a3810c867b0cf47d846958fba244c11b410d821a15d22fcc4e1020117d60229076851b0a342fa85f91f6e3dc21f8c7cb07e21182239c4730c41170e6aa85c31aad16be2d786951042209c56c4695957e20645604591903e1642348c9a71012206c62d428d851a3efc7bb45f98be217a47b745f58bf217d42f68f788d173a047808e691a5e393233bc27709c24e5c74640338cee00ca344cad315ae201456a46819ab2355c4058d068cf72aec5648815159d19de3348ad710122b52334c82510262b6a147c4b9051d18867f09093076d00ce0198acc8837106c772461f957a35c456a45d3969a2dd419f8b6c8b8720146ac4387870e3b922d7cad515a6207455e432186423bc220cccdf197e106468c45a59dd639bc0b78f0e820f041c0114591904a20ac68e4335866a2eb45b0833317010cd62c88337066a2d522c8cb4f067e2dfa00fcf3f003d15869e685611ab6209c68545619042207c40c8d088ab320ac4098d208827201c40f8d0c84e709cc5c18b9708262e122a8c9a70d02310a247c48f122515266468c65083231ba271cbcb16822f345ee44e18bda17cc78644a3835a1d4a239c77f2429110665c8cd7081a33c220ec21905ba092a1c2c3851dc910563b3907287a309cc5ca8b85172e30e45c143879e0205bc7344385870e3c02080cf0102023c0a196d32b209235544088d06864339d40b78f1485430a84638841d1986105467142a7a68a4e8482285af1032347a150c491197631c2146cfd11415072601c81c884731ec420141bd822e00e499f416783521fdc1f44161851a309a05ec86d204d00b624790c6803f00b4757802d003e3bcc9b080bc828f2d944118b5c817b00b405e816104420a646cd8ded1e02367c78281471c9a02a40de8e8109c6071c7814147817a058414c802d04423c140a382391daa0e1476182c112ae060c0b38e811e0237b435b8aa90e323c2c3e786d50c4a18844558ff309c108e60258ed51e0214740568239057e0b049978ec31e160c6c93e9379228e07b478185e9247a309a146cc451016311a11cc0ad02ce3b547808ded051a3b0c11c8a5f04ed0a3618d93bd26f2154211cc04b1e0a147435b823903f207dc54282f1051a1f3c22e84411e150a366cd86b70daa189431088af11a20d1438c84a31e1508e60e18f050d922d8438c8f0b0f9e12f45b286d516aa189419b862111560a9c1f28c3908c62d8c9a092490b49059e6cd832c828f00b476a8ee5059a02f46f68d9f1e02366c11c8e4d0152262c54e82e7037a3a0427181671e062a34190909702fe285c2b0828d0cc6051a0dec6b70a3a262c2858d9f1b360d2c0de4239805a3b5477282cd1e02012c2398e8102ce0a841e8823915390f460168ed5017a02b40f183d085433a04772875324fa0a8476143d196c22d34173831b24fa2d3c0f683d088e700b46cf8d9b0a3a02f435b854906960c6c239436d9f4a482a0decaa50d6e2aa41b686d50cee1d740de8aa68aa301c428e8977213e069448945498096434479b80ac87a30cdc5aa42a185420f9c173904d1819058628e86b7221a0cac6c181c7005a02f46f68f0504de3c0478181611c9a0f4474084e3a24a062c438888d09c3292c52f8e6887a30cac6c1832c82c300b4780851d0d6e44341958d83017a01c40259317062a09fc4e389fd0cd2198c84f8e99091e244c3178ee507a229240b68ec302c23a040dd817d07ce0e8414d8b52865b147435b910d00e60d2c28586d509ae134c007876709d606f6331920a82c30d2c543920a805b00b497d403395922064565402d89c202f42868def005a393c0b080331e1a00e40138da30a3a4c6435b84f704de409c522886300ca062c7fb890b1d0601ec196807305e23c54285834b210e167c2ce81bc82c34d8478740339b464c640e3402d8a1a13842ac855109c2012c05e850d1bde19d427b826f005a17bc74d89c705323b5c38d8c36805b02f42868def04de13dc33a8551004e138401682990a92138a016c5b7009601c428e93190d6e0c5498b89c712ee427c74d848f122618bc0168ee707a2247c762861f111a22b410a82c702c208ac7418377006639aa2a8c50d09c215442acc96b1e1d15462868f0d017a37bc270826f0aa23b5c9bc871b05e20c6c5ac88511d891546786851d062a25dc84f85d304fd00b6025831521ca00b44bb4549986230dc30680f489c702b45514481802a13521e8c6b7221a246c16c8f4d242e0d2c4d941c78eea003c00b81c6837b1f343a386630ded05a61e88296817b138c0e180bd037a13bc86b8481007e024c29280710d6e366c78091c3089a0704285912d0a9215ec92485550aee41c42a586cf1d023c0c52f90db0f621eac14b898107ae058c2f5817b08c621140b48ba689c702f424081bd145a3a620dec1bd0903138498c80bd00e2152427184e1090202f42868f0d1d0617bc896856314be22547354549805e1562271c4e1017a14345168e9a890302f429286b70aa213821b8c2c7209d08f6520888b03b502f62c8854909c6435c02280bd005e08f42408d8307520dc497880ab21f6263a11ec4e32386)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102c6aa889908aa113c21e81ed03fa2f1c6668ce918062c9406383bf0ea20faa151c2a3263e007c4018413021203a498c88f51eda17b456486810b8602b40f685bf0af24712151c01f0bda042446487e3088603a4000832d05450d6e6148c53103a3152151c8030c22200c00f8f3f023614ac09087ff150649743cc85cf073a0a8c441897701ba07e420f8ee2865b007c2f6810911921f8c22188030c22000400f85ed021223243f1844310063cfc29581210ffe2a0c4b3925d073a1b5415181f908c6297c7a4411b82361b72151c8030b5e1a5c30f4121854e080c344410981d2007c38e870b1dbd03a62f68803003e0484208832d0c72104c30881091ab21f8c07488e10db904264018411065a184400f81210bda4c64151870b01d338b431c85ed1006471453a80e90302297426b80fd0d761e9c86d801302122e747778ecd07ce3a2a151c01f1006104c31c931f0dba23d4151432d882217b4401801f08460cb43f1861108850cb621184110242200c00f832d0aca18442f68ac92632200c374889906b60d74644889f1882450c24e46e98dd223743bc8a6b0eba074c3a38ccd1a0e1e9c674840d0a1a3ea2196c01f0822108c2f688030c220cb2271cc95100a324a196c8030886234c3ef85c307b623541964423803e1c5c385850d1fa510462f693191006007c46487e30e16108c2098d5909c6007c40184130656104233bc0c915ad138e47a931e884723243f181210bda108a06ec6472401032e1df80cb01b9110e4018d5924ba159446344238e160cac401801f0cee138c2b2841195ae3cfc064c2031a3607e45ed88030192108c2088cd919e61da422144e38e16007c33b84e30002200c79f852b0eaa1ffc541896724ba1fe41d5839d208e1b542d7872f150238cc0fc841f0cfe3baa3aacad704060a9a295c69714d616242c188e90afa33645988d491a7e14ac6a78c5700a61d5233bc8030ec219dc46a436b8c72200c00f86e9238a15dc2c186ab0d6a44b41b548f58c7247142c18a730efa1aaa474c58309a5239e401801f06020a9c3ff8799115e0eac1ce83650536024c47348d39006234a473ce1d0a4d2386564835b0d0123564018ac906b6234e34088c78d2e15823cdc6e90ce5104e4b38565263d0a8e133835b159e201c5664267882632dc68541218bda200c00f82e3118e048413387e30c221d82133c121118e200c00f82e320624c6430882670a1a375c56f42678bda2b241718c891006099c259835506ba32a4620832d0b86113c21e8ccd207233a4203822505463e12196d197135a190c36e42678bda200c340832d1e7e099c5358c41093b3334112879a8243231c00f88c91e7e0cac205880305c640c425c87e30bda1d8456b80c99a36070c0fc81ff03de2f6c5988c09078a11c407b849d11ea3844090811d017e031c0648cd91a92236c4c0885d00a608d2464c01f1979231e00f87170e164c646d993031e4122ee9828956861706248ed8fe306151d8640187611ab212442b287990ac24f7c1af48b5a062323a458cb6b08fe492a457c9670ff21eac28546c185ea1b02148c09724360b8c1484897a062325a360c6c1230d215e166826b22f51e5e17d803922d11d866ac925d1a0d1b4601c89948d83231c37544e3813a138c56b46bf95061e6420346778aca3562271c09d100649743fc85650f32286c39785af11960d92270d125095b463487a42359852321462b4033803e1afc92e828f01ea3cfc27086c10da21a24019820303da07f427185c3095a113433b863124c241d41fb82348da3239c8cb46c181520a641108aa889c3007c92e80f50d821a2410184e10b851b068cb87610c86134a35fc01f051e03d479f88830d2e1afc30f8001015200bc368801f0d2e1de407a88570862239c7af87970db20e7c1ce82df06521b044574883803e16bc153830101521ffc4b387f9005e0eac1ce87ab052e220c28546bf803e03d434b861f015200bc35f86d1a1021a0235fc6d1026a239c465937681eb03d435f88971f410a3e17184b90dba40c436c8643054e1af435d879714d60e7414748af996232cc4058ca0913f381c8cd87a314b916fe6ac8c030b7e353244cd32b065a226441488171ad92266196932b1a36203c68b48978e1a3f22441c5f50a4d21be0bb92c490db05dc0ab44438f4e110c3eb48639a4e33d440a8d2c8d171a2c781485d99ee34ec4088d3e90af3ef42f48fc280832f5c0208bac883f110420f48518ca232ba41acd3b1a7e201469e46bf8e0a1c647d140f58e3a03d43858fa6847308e448a904c8d2f1ffc3fc839d0e5e1e5a019c1f703f600ca18fc525063e3e422b4c5690d7d02e605c90b90d2d1b463688fab0bd23eb2334c8350cd22b4c4078ad6906b2b3c565880d159120ce2779280905713fc9af41e78a0a079a145c7090515209616e8f66903f17dc97f48138cea23823fbc67512651c961ea872482331d4408c47a585821e923b7c73d0edd1afe29186be8a8f004c2a34559903e1562209c821082510563bd84148fdb0134534476b8efe1daa3f4c50513851c8e1d38722877b1b1c1de467d8d862efa1a8c3510cf91f9630492c28fbb01cc93c46378c5618da3c8cbc10f211dde95293a88c3b16dc6b441c7838e187208cc1190eed1e9638493248edf1cdc6434755877e1d523a9c70d27051cc64d091568e47) (ReplayFast.packedGroup 6 0x7841de87468b7f18bc95e86431ebd165635e8b908a074f2420142918f5e140a08fc09721a24d9c28f80710522047a278d1c513fe134a08fd0df0dde047a201c64309e108e620187af0471163600b93368a97087c15b420585b21af48cd41a983c24e9a00bc51b0eea15bc30093c9009e005c0d4912f0c41049e25c80970336081470d90b921b2006409345218f260a6a28eca3b22fa0bc41f28087810e023400c895289e33d7c1a541c78a364f240e340178a3618043ba856f001e005c1e18c6882cf14849e4854b0a3a18042b78a2b02ce198c85c84f10b19150e28d8542886b238c21a45478f5a056a2a1c7750ade166c94780190bc638340ad440785b2101a295c5ff251d140e3d8850a89f74c6c16f86bd09120fcc15d8021043a087c19491f5075e0e7424592930fa24b4436d41738c2205ca279c78f251611bc369839f0756131c425423f82da17ac11f44ed8b363fba11fc189047e441a256cf1b1d66461c76344638cd619c49e084db0762293a227c01f24b5106e79982f51e750e2e26f85c0826b0bcc17d8ecc81d3237c7714033895a3d92000c03307de00042268643003e04d44018f6d01ea470c01786c900a242242fa80c9119627dc95185771e6a3c342f98d271aaa1a0c6a9403380020fbc09a8f6d211200ca000c0e91da6000476a80e9888603a41c58e4c81d30fbc79f83ef003e04d44018f6d01ea3db401980e905f63bcc6cd8d9f1d5e3c1401e826d0f4a45dc76183bf089e0afc35e83518f961b62019c0331e0504d62318351026a422420d449d9c421b5209ac35108c6127498c802f09ae18c426a8607026a498453787eb0f92210442387930af212c44eb83e903da340a24ec46306a2127400090891df513a625a84ab076d12762878462820f13a48af810688c73b541a88f0b0c0e4b9c6cf8d9b093a1f3c25e8462893b007c7848f6d1e0a1c24227cf6d1e0a3b9400f8f0921123cfc2268a611de63abc1a6866b089e39a2231c8470fd60efa227c3770ca2334a221c00125d90d461f7835108834014785435194c20e2c09a801f0c1a49841a8852708824c6400090611dea3b4c7258e671dee3bf473f82fb1a5d1106530801f1c9a366c76a8f0905f641843454351826a1834930802f09aa1134321863108623cfc1c59377008a27dc27685e10ae615e4280850325e21d1c3e486d91096210425e83510bba2a0c95d82e68837000477f441991163ffa209c045132110463be84ec821b16542c9853f02190fbe92d92e687d711540a943d180023bd21b5c5ef0bcd027e714809e86b701142a1853f0baa008a197cf8906ee3d420cec19d07de21b2157cc8917da16f464b42a3822e2c0a034ca010d4a01a214bc45f08350a3e1d081371f1d05ce1468ac880d743344c0806a82cb00842a3415182a2008a0abc2af055a4c1c28541099e32143c78140dd84e24f6a019c1010192200c00f86111e7e070c08487e30066159406e80f507d60144017844d026a18c432184d51a7e2cc42c185771ada353c1e689b7110e241c27e84fb0c3a13740b940dd8656200c0808033003e159408487e31e7e18440648f050e0a19da019c0c91006007c0ab80f500663b940b287ff1506259c92e839d0daa037420c844124a23e7a019c01f1006055c07a81011e7e184406481650ffe497434b83a507560e740198297071608841ad4165803e200c0ab80f502121f8c0808f3f0c2203241f5802f09aa160c090415782120404401861103863cfc064801f0d920a3c77281650ffe2a0c4b3925d0ff2173c34b87ab073a1b5447380dd03f20f440ab838482cb200c30881651f721c14197812082cb1f8c3de81651add0406064836b0202007c40182a30826032408487e31ab21c3476a43578d721aec7f541019006032408080c9054603a43f1801f1006104c31c84111aa2110c17182e11dca113c1ab9143188e33441138eae889f200c44c8d0d0eba46543eb8cd10f4e1034676444381920a8c31c801f1006104c20880e90fc6294c45a86bb1e7e18e46a8880308463cbc66882291d5d108e1958d830c724c0c20fc77d0ef21aaa208d1390dba0b8c77280e90fc635646a88d5f04ce20643de83571aba3e246239195044e33421f5c2990442315a1f3c80f1852074c629436b90060402196c8030bf10a8e08487e30192200c00f82a30202110a151c109019205963828f0482130324074c01f1e11032640182a3065a03243088f6d003e159408480e92632000446487e315ae07e40f780a917b618e41b591c514ea23d42bb84d70dae44b4009844702a60592196c1090bda03247b680e9159202b4084801f10060a8c2b280c901d2007c2f68d590fc62b2400087e114da3db440180a9065a471477e8a5d0a3e436a196c32d238a3bf42bc912c865f1f8c401852b11d21374335918e82d311349bd91c281930f9c401861107ce000400f88030546159408480e9038605a446487e315ae080c0fc81ff03de346c5ed8b31181203dc79f80c9065e29842958495069a35b40c98cd8865f007c40185650406346c79f80c9053214ac24a84f3046905a60e183e70002007c40182a30aca0424074840b1e7e23243f18ad70a5603246b6820303f207fc0f780411a362cc460480f70326336422c8897065e0ce4659823504b205a21f3c01f0bda042422187e319790efe218890e865b)) (q (ReplayFast.packedGroup 6 0x1414415476f8e7e1dba182c21d060925ce315938090df167443745698b2e15a2391c39f0e4505962ce9134803b00740b2425184a2007a4b4c9b1003d257e882801e92af3fe400f47dda7921f7231bc6370dad0a161668284886f05bc21b495583863df24a9c73712e524fe97a88568497436c3e94247848e385c12543f78b3e0fda139c0fd04e524ee97985051a49138e35e921705b2138a49cc5111d4124ce6a9927b1951246e29d86d6922b2124253884a921f1b549608a5c921b1444793490b8a223c62484c5111e3d042e7fb8ff300fe042c0a248fda5d21eba47ac387187642a2473c5111115238e28b801e8683124c166834091c3009c01c826b1e8d13ae28984eb23d24cc246fd299220d23761d8866d1a61235615382a11de1234e17d901720d24b82465c189030a3a12036c2c72371010e14980a1201201b429c80430b1211ba14bc2fb05fa3af202ec05d052d0cbe02e832e870b01741c2438780ba0e1a110c05d044109de02e8276919301747e648c780ba35e245ac05d1b31227e02e8f08912f01746ce488b80ba3c1a443c05d1ee9220e02e8dec90db0174740485780ba3b0a420c05d1ba517ee02e85fa8fc301747e347d180ba3e323e3c05d1f5d13e602e84f889fb017427e47b380ba3c023d7c05d1f751e7602e8dce8ee70174781476180ba3f123aac05d1ee11d4602e8f528e3b01747aa471b80ba39a238bc05d1f851c3e02e8fbc8e1701747e7470780ba383a377c05d1f411ba602e8fc08da301747b946b980ba3f2a345c05d1f311a2602e8f9a8cef01747d6464580ba3bca30fc05d1b9917b602e8f8a8bcf01747c345e380ba3e222efc05d1d5d14b602e8f048a5301746cf450f80ba3932286c98d2715113e2278ec6824718ec091450789de365a09fc79d027d122e2459292822b131485891810229113e3f18ece81d303a4769405d8a52113c02e44f79de23b3c1fd8e74864f192419343fb87f627ea221c2f9077d0fee8ee87c680bb0174221420594be08121f8c2d9005e1af45318f6d089a0efc81e830707f5081617184b9089a0efc513903d233a0fc2083c3bf20c21f2c3d9405d80ba00bc98c925b1eda041c02e816909ee081429480aa89f70ef41fa8777043a47d4230436b84da0daa102c50d09f6017404984f70a1e4c6402284111e1a3a6c7278f131e2206247b693391c3e0d6c1028eb11d8a3fb417e82c71fae3b9c43b862f1296278478a435b889a190c31881692386011420893391eda00bc03a82d906b6138c3a392a30af61b3c1a984070f4e165227dd08900b913de02e80450a5204ce099800089c713441828a80883b177c2cb85990be90176287805c8837107470b905880bb110c02e930a86d70854160900a82a3054428342f39bc60b346f4405da4b60dac02e832b09c614a400f832501523cfc27d8e2905322a7c55184f708360bec1798f9c89f70174195836b263247142ad863910be00549c0800f082215543a38f3f0bda1dcc7ae44e3a4b614a400f931909c600d48e7810689c714a400f836b00ba1434789870f09c5041e896856b14be012c28f8071020e135a271cec502ea3ac20abc51f00ea055a1b5d25b09c601741958529003e0dac03b80a90bce0a64714852d15450dae294801f09c6017419584fb0152179c7298e2905320daa27dc05d00961af403a851f0a160544714852d09f5173677382cd1d6114b627b90e689f70174195804b0d7a01d428f850b02a20a64294801f186e1c3c38d8f2082a301d488b8219006a054490444e380ba138c96d931910be18e48e2800f002a4a7c20884fb1e7e14a400f8cbd0e1e143477388571d6113ee1de8a6e89c7496c27189d510be003c2088639253e471435e807526324c7c3b3851f225a142c86d853f24161682271d31924b6146c9e480750a0e18e48e28599253e29ba0e2c6bd05be19140e284fa890b096481d438385ba445c4f89059083a4eec2428c58838b07141f99108816700c44f8841d070602ca25fc56f0bc50f4635e82d915060ae2083c503020d0dae27b8aa280bb3f7c286805d1bdd047e2718807101a326202ec05d0a52113a05ec5772259017628683d1017a143402e40c99506118202ecd830a1e3c4402e8f3f1d61017688180c91e1e13dc102826f023e0dac74d852d1216019402e8117041f297c735411fa206025c90d9367097e297c896820f0492047c0bf40c99e1a14a4064861f1e2902f628683d10a1a02f46c1850f0eea3c44007885f038d02f6286850f017a19dc2e644118efe104233bd25b084608120d4ca6f035241c22e6c0bd0b9a496a30fc639238a1e3c32586ab0efa196453745cd8b9a187c8e782048b9b38b4102cf130e0e3c3a05ec0bd040a496c21185cc8c432a0c86587cf08c917367278f131e1a3b14787803905fa13dc8b485cd25ca1f7c3f18f150bf31f3c9444205a4b602f410245ed8c724c7c9ad93c906ad081679f861e817b17e478886bd0c5e38b410280bd1e1a17b478a45f99e2208147168ee714be17e21b5c36b1e19187e7738e4f1e263ac43688ec48bf33c3c7358eb109ee0ddc1378cc9229230da05ecf0f1c9e3ac427b8039017917d601a864909ad17ce4f184d28bdf1aec53993ca8bcf00d44f8864705ba08649d582468b1b0bf44f0420fa1a204dc124820f0aee13c20b3c1670b1917563218631002a) (ReplayFast.packedGroup 6 0x9e2320c5551fb517d61ff93a70e8d0ffe397873b07fe4e34397876e8bcf00d49ab44fb87e649cc42143bd8ab6134a1c7d31b05be1af42aa8481071e29bc8388fa5043e267a1c7c2df0d7a156c3e583bd09f608749a4838e8bab13542ea84d289030b7c35e91c70eee1202069d1cd01a516ee53385f48b3b232408187c68a83147c9088fe9029e1f9a219c89f0827040c32243f5910e040c35443a98eaa1c5c8758676858f0b1c2ef43838d1605d42f14359888a48340bd434d8e3642a42ef82c9869a284a123c641132502ce032887f20fd00c67038647006a169c16e8219048e00c4059804707050aa60c48a0d23b50a06361828080fb0c3c337807c854b3ff410f8a3285030adc43382ef07ea0fcc4e8427d8d8644649b4926481bb3c3c76b8ec5058a03720d1c0010752068a11ec3770bbd08de1958d8313c608dc13e8bd4846f0cac6c1828113c61aba0f8c68f105901f603e92b7061d07761958d8303820b8c81041c18d6e44341a5407d83ba08dc03e8077038207c211bc07d061e4dc452f80771d3a39747528237037239dc18980b111721ff443a91251bc2113474d817b0a2217a471389c11d42158c2098632846f01f40ee807703833a6c0e080a512ae24e20e0ce9b1b0e070449c41dd80fa0c3c9b88a5f233e378472e81dd1cee02c450541dd9b120ea428b807313aa3a8435b850b069616742cf890f09a501f60ee807d03e3297c0af407d861e297c9b881dd03e201f403b81b9119605ec15282371d0a3b64736823d1e390a9603b89c6846f17ac5a189c126e2145c22691c30aee104c3198a0e80fb01dc0dc8517233e14c4465817b0bca2d1c03e8e851cda36146f8407d8a22284403e823723b606f443a8e5b1cea248440a9258846f37e46ee8ddf102a4b620f8c1dd061e4dc40f88f0d1dae3a0c78a885d12de228a0f8d37114be467c39e8f0c83bb297c1ac81dd1e1a05ac73641dd86b20c3c52f81dd00ee057485081f102d608dc052895710a2284211bc1c113cd07c60b58517233e4f446c0851114221adc171834b204107761ac830f046e062403b815d214201cc9b88a5f0a2e39ac6d18f151dae03f40ee849b1bde470c0f885550ab63c444bc87150a16415c152920b0bea3b1497c83f3068e0bc447c4237831201dc1ac815d21420c3c9b88a5f0a2e467c2988e6b1b4637bc07e8025022e26bc01c8d4710e221cc762901b00ca01542a0823709aa0aa478886b7069508de03985550ab615dc4bc850b20ae10cc3ee82368553368c0ae8013006a3ac4164821504de0aa42e483e5086605622a0c26914be26d42698eb10b0609bc35a85c886b30c3c485835900ee15021acc30f14be4dc42f3890b1372145c1d48ff90a62369c50a8f190d6e16ec1a58f17204223a41ac868c942b14442f349b98a2e01dc4dc80a512ae283a4dcc0730a2e0ea42888a110d6e142c886859d0b3e100c4dc91cb09a528466fa81bd1ce1242e2f3830f26e21134508890b061e4dc42268a11233e179c28b8a0f8a22283a508c02f00e618cc51781c0941f06247938edd03b6228c7fb908f20563bea2f3c30f0bce3c349b88a5f0e7b06247358f151bde17c408b81d88bcf3c3418791c30ab615549b881f1233e368c6d085e70e7a17d49b745e783123c5476b8ef50bce48ba48dc71b26021dcc0de87b2905705ac0c481db0bcf3f8c815430f803e0fba098cecb0001049609281311fea0c3c50a447788ee17ea169c575051e45ba04fc09f27310b4685482d305a2179a2ddc01f12ae145c49e86b7221a01cc285859d0b3e20ac48d853b0cae0d642dd49cb92123c3a03ec95f0bca062403e89ca941b17ac8a74a0b9cee3a740af8c3294133c347ee8e9a81bb1c4c06e45bb8b761d1a3dcc5f70f71077608b818923b63f8c0ee49ed830203f42668bac93cf144473849e59d963a4a42ec189245d1a5642f800f238a144c8ec92c28c67007c28b86b70c721a52121c2430c65035e06b885d102a203467c49dba4160dbc0a949d98a223c52399c7332541275e2888dee93ab144474d49cf92723a6a4e3c0a51515270e35b902108ba1b5211bc23706f220ac1d58a0083e300bc7b681f080fb3fdc427807d0b8a0bc43ef825083e3007c03985171e7e47dc0e0839b074e4e7c51781f11ba926e635b801f0a2e443431782e3258220ac86487652135070635b801f0a2e44340e049b79e26144479249b39e26058c745433f867e2b924d3c16b1e250cfe57589a7067e0a1c56e49a795c20cdc57549a18a2223224c8c5451191237e0be89a315251efe16288568d731efc54c40f19e4e1c4c35c40eb81e203ac8d348518a2239aa3dcc49b0f721d6231bc027004a397a2a2c5110e1d1346384885085170a2c74f44118e1a237a022c2df26361af48ab804523be10444c885450c6e13448e3899fa69646424cac2f109120a5a13dc18904f6441a4c8c0750d7a4e2a4c7c16310d9262e28a900e8eff1dfc2f1450d80ea144c9e4920b0a192626905938a86a30b8c1a8435b8656360c1ad42a18b3649dc90140e581ca0a82366c87900f9042e7f986cd0215254e854818106ee2b9c8b58b8891e714544798bba91632e2c5c3477f8a221f42216c77f0be902e61da80b884cb10b41324127a64e049a1aac355116110de24a84368e7b1cf44a9415180ea05422a1ca390a8504062db81009057))) (q (q (ReplayFast.packedGroup 6 0x8400d8015043e0d2c9498d350a5e13d487c8df081931e9c1f987d6815701dc0dc88cb180d027695b800c80f344dc006c3ef00f21dcc006818b027a36ec068807d00ee02ac42b8a5f0e3609dc52587fd111a21d448f91ef088204cc16c8d2f224a220c08a9301013a032208ac13d038617ac0dc817b25b21b945a340c9898a1834858811502fe4af42fc87cf233a0322099c1a304e902ae17080d105fa01e43b98d2f001b01e42948dbb01a201f403b886d001a04cc288888b14be1c6c48d88831e7e113483084310bbe18942938169015616fc1ad90a907f6215a099c3ef00f200343b98611018b0404220400d801a030601b85de815318343c784c5122900de79f83ee801b21b4068803705e20bec13a83ef001a215c11180790ee614a46dd80d100fa1af424482d90182101c79c90a90d7e110400a821f0fc625c4531871b070e17d41c8837702962e6201bc86d001a215c11180790a5236ec068807d00ee00dc1f786bd018209d409880a9038a220c85482cd271e14b452f931f0e3646ec1bb865481831af430685291b7601f416c84c5060a030429680c5060e245485c8793076e066405b8a1f0fda1f7444140c581821af416c8305098a1834203836306be0fe404e85211aed0306262860d0f1e017448a83d080bb1314943403787de1104006885701a200dc386870504ea38b4296403780f21dcc22085e901a21f8c006885700fa1bac4a18945128e2404490891d23de060c9da90a90f7a4624416882f04ea0b6435f8c9705b21ef403c877301a224848f7818d0fc617a42e088d9044614a46dd88b5112e103c213879f0b6a153429e874f15be0fc429688830d5a159c48b84d30e56189432782170c2d00360d890a902ee085406882fd00f20fbc4b8871b006e003480f8375006e00a410a82fd00fa0afc16081d704ea031425c885300ba2304921400d806e25c438d802907de06c48548177042a01e43b985291b76034403e81330b5616cc0ec82bf058209d425c8423040a188429688830bf209bc22087e30e0a16344a18945128e22b40068065123a08c406081f100b5076601b9012826700dc0bb807d03ae404a01bc037007204cc44141d78ee60afc16082750972108c310852d0bf211043f1870517b506c606882fd13f6231443b89710e360fec312844d2032220a0d1c2fb144a42347b2870700020c4a0cfc8792145034603e889e815f26342a58746814f0bf4835908280f301e48448645007a005c98082e102d602fc800886d015e239c2cd90890c8a00f4294807d113e36ec79f83bf1eda1134296866b0ca2029c083825b0fbe1fac42b844105fa1c148b440af85c201f444f8017260201e48448645007a4004436816b017e14a46dd851111163cfc7b6844d20c214b433585d70ca2041c053c181069901e600b930105c201f444f888300f21914837852d014e15348e283ee814f01f444f8077002e220c170930100f21914837852d00724004436859b022e0094053816b033e060c0d8902b03b221c443988750bee017c03288a90882033c068805503ae02bc005837504d212440d18225147e215c12385df11c209d416b8366848f00d41234225844a0ce42ef8b7d04e9068e06880bf260242a40c088f508421094249815915322a3c2ef827505aa23b20cfc07d113e01dc00b888305c24c0403c864520de14b401c900110da045c01280a702d602fc2948dbb033e033c43d8ff7034601ec84182f110ae0ffc71689e90cde222c2ef90a90302254c82586b8833f166c057800b02b64ecc1f2818107e6215c17e82ab210501e6170807d113e005c980888300724004436859b022e05ac6dd851b0ade1dd451580190c9a067c29681c711161bfc03c81830a56151c25f4079807201e40ec88770bca281a0cfca2b0ade146c17080172602220c01c900110da166c08b816b0a5236ec2a18659030606c40ec819f0bca17dc3ca85d90b16408c22042e194be1c6a0d1c07d113e09d4512901711064224322414187ca0504842419f8a364f2494a4017a56e005a0b3ce791496397a00bc7cb0a2201f444f8167034601dc445852d1b7614a400b8645033e02a456f84231c5a42a442b906d05c1067e31c84d700263cfc2ef91c50ab636ec00b864514be1c6c29483570346180403e88430b36067c8f3815b21520e1c1c883e506ee195456f82bf05c21b5446187b5086919562ef807704ea0bec1358aa10caa2ac2421cf3f0bbe297c38d91c50a5200e403e807710da09dc05887e904ea23840618a430222215c0c1838f270d1fa679f85df14be1c6c2118e2d215234e442b4167911636ec0b387dd8c8a1ab44828879007201ec84192f705e2215c4f885de85c30b8416c85df13f6215a3e5c1a311051dde8b0807e897f146c25f42a18b362814150476f9fba46348f747558e4a469c900811a8e5f1c341a3435d94be3d12130cd7706ba11ba011c02304c20ca2363c38f23891abe21b8ee880e701cc4c445e78be24e9222bc85f238a003c8ec43618a26457c9e487ef006a179c2b584d50e5e1cec53391d10a1a1fa20dbc6750a26457c29a84e31e7214c427383530afa1fda09cc29300de0d841b3812b0272162423f8457036d1a2e050928c8c3b1d9430e46778e022782337c3f305ae0cac6c1893b25e60ad40c186c7002a26bc463905484f3140482a84d50f52) (ReplayFast.packedGroup 6 0x1e402c85e91d4a01ec7478e931d2a0b343f285e50d7a16dc00b801d0db20ab4011832900420e7c05a84c724020604139402388fe1234423402186520ec41cf81bf098e056c423859f100100767498d891b0e1af42db80770f9a1b4c253801d004600549a5832907620e7c0df84c7055e2124384878f1d3d00762db8021003a02dc9a581bf17d1008e01182bb0a12087c2458328804701d41fc82b1004501ee35e82dd2335016600b8079001a01642f585e91d223a4c75287e51d2e22f479f8e8e80b3005c03b8079064a3cfc14b85b7001a01646c88ebd1b263a4c7548a5f0312398c0de8de7089a25b47b686250cd63b4c76d83fb0ca23b446538bf10c1206e42e7810680b3005c79f800d00b23a447479187118a406c43b8943144a37844b68f6d05163a5a02cc5b7001a441c11f818910e221d4446901b115224842e287df14be01648c3844f1d7e398430487cf02d6458c423405994be06246c68eab1cbe362c0b381bd020e378a00bcf3f001a01ec00b8ea300f23b7c02c813521463ae41448ecc80b3016403f8f1b018611346fb40c3802e3a8c0de8a5f1ce501fe35e8075002e3a8c006898b13663a2c00b8ea3030a003428a80791dbe24f4794855f03b501663128eb900f2005c7518edf001a297c31c8e731e4200a413680591d9a04d416090ab11563fdc851807ba56e3c6a02cc0171d46003452f8e73134e36cc6d880791dbe01dc03a86bd11e63c6c2f581bd1bee25b48e18efd071e090477740179b6636c403c8edf001a01dc09880171bee00e452f8f3f1ce63ae4135805900f63ca403f86391e420a1427a87191dde3bf40828ecd01570e3c2ea407f801a135c00984d30ab615546d88db314e63ff400b8f1b00f2016403d8f290bd23b7c0988df71e7e3ae41358a5f1ce600e430591eb258614c436a8efd09fe3fc40618e8b1d9a094c0648eef072226640ad8377050e307a03dcf3f026237dc6d98db10fca3bf427a8f21238a18e43c7864b0aaa29bc355928b051e196c14a405980f23b7c0988df71e7e3ae41358a5f0c6e39cc00b8f1b0072470402c8a4503923b34432818b05e21af445688e51d161224777833102de0ddc1668015000a0af431283e51e86046a03cc07900fa36cc6d8800d14be4adc89b8f3f1ce63c6c7518eb9134e06f46fb80a123f6010c1df844d238614e477e86bb06a219ac2bb8eef13ba06041bb88b080f3003495b807f00f20bf4006807b1dee02ac78b80ed0ca21a2c78e8705014d02ae03f807b1dee369c6d28079210621c480d8f3f15be3acc15f8a1880f701fc03c82fd001a4b0c8fd8df1007201ec43b894b0fca3c74289845709d63c5c32692ee80ff03ac03f80ab037a476c43888732036240407986ad14be399a079c07914be3cfc7378e5f084627ec73240ab81d6003405591371d2d02ae03c800d226e3cfc747908325ee21c474f901b084627ec74a407f81d61b7c006807f031202ac765868b01423a5c7528043005e113474f806915a102ae00691371bc101fe075807905fa0034055868b223e35d403f8871203609146f1893d13f614043178de88157003403c82fd01e602ac6db8db51bf247dc280824514be0efc2268ebb06a2189427b40f3a3de1b3449340eb80f20bf400687e5258647ec89b80eb1bc237e40c4811481d700343f28513007201ec43b8875129624840758ea513c2115c3828e9e81d706240de91ef015f297c73a40798156003403c8e91015e1f948fd92b7089e37941548ec6815f01e40558e91001a03ac0508de5015e4adc76340af837a02ba075c0ab1d8200f403c8e91001a44ac763818901d63794345876f1d9d03ae15487e3127d02be52f8e6081571b7c006921725ba1af416c85950eca0c1403c80ab0f9e1f240578825137e05f44d18021002a087c34587e5223e19cc07992b702fa369c74e8e850e8e4004736855701d503ce36f80770b6e0c4c0dc8b47168a1b8c3708b3d094e2d2a068c4f5110102be05786bd00ea00344c580ab0d1638b40688f171be606f452f8e6e81a3003405586df00f201dc06840eda23e37c477b915b0d59034630486bd00ea262c2ca87c90f9e0b6418292dd242e297c3188181251a24f427f80d1060e0d4c3fb81f50f2641c453783b70ada0592068d2dd080e3ce41fc8021002a055426a91f924c229ba057c00d0b2a02ac3e48079242e1d9416c92dd1b121a2c3f28de11d2e38b474f80d105e23ce40578015274d034607986ac815701e400685950f6a0b6435e92170eca4b7405580d1080e0aec1788021002a087c076810b1b123a9403992930fc617a474b81830b8a46345b9410b802a00842f581890216045608a91ee821700346db807324163bfc0ac8b7302ba21c446c813281db0c4c07685eb022a47bc746816302162464099c5b50a9a135208ac19f124d03b67528e770bd200ca068c0ab0dbe0b6490b92dd0b2a01e404e86bf0d7a0c143b280770f4e03243eb831303720fb422481151b123a943f180ed169614ec0688728822b00342ca92170eca1e9c3eb8449019201dc03c82d9013a06e405583130dbe1afc31c84e301da3c8c74681b702c63bfc3288b4481db1f8c6048b4b0e0a4e6a068cff501d902ae90b8639001a485c96e82d90b2a01e404e8f1d1d3a17dc6d387650d7a1b7c2718f17036e1c1477b86511aa602ac06486fb0576)) (q (ReplayFast.packedGroup 6 0x1e3c315846f13f2097c15b409d80fa000c789407f80ee0c94173813517ce267462f407b80fa000c78980031d36000c76b807500060bec03d87e500fe17f478a84111e1901fe03a92c300f70bec03a805900063bd480b88712036461c762801d1e2a1c3494c8079a56e3c3203ac0030f65016602c80031e61018643b894b0e1a0bec4f0405980063ac2026c117019d01162cc9374801b0afc1b040058e1a05d2001c511000600340028023a56e3c62002c00300fa3c9400680051d963a840118189008a3b743458f270e0a1f8c8f78923129601344b68efa809b01f479286510dcd0116001800d000a3b2c75085eb00fa3c94011870905f6441c13d88770ac6252c8ef91e31df5008e006800500a2000c01180450c12297c3f285111e3e3bec7389133007a3cd48a9933f0ac6274a022c045013a008c006800500a2000c03e8a5f12da010c2888f351dba3bec793882b1ce1011600189088047000c00680051d9624e2010c3a1075a01342394017a4d63c9a002c00d256e000c2888df5001a297c78c8a111d42182c961800300fa3c940068f19002e028c76e8a2510ea2484439890110ee252c52f8e71004a00e477d92831e3e473c75b88e1241e0444002800b1e4d005e8f5800c800b1f8c2f4838b0ea5000e03e8079001a01dc00b8003013a36946d38ed905f6008c74e8005014a14e494685e51e3a1c3424d8abd156622fc2668325038a3a12002cf6d00060274006801700f23c5c0108df1000a25b477b40059db21c246d38077000a405c7638871115a297c79f844d238639b47598625071e10fa011c09d000601e40988df100423c5c76c8017144a21c4472901b1b4e003403b8a5f1e7e00cc8e28e6d1d6612b478e838f0d5d008603c8003013a3b6400b8a2510e6240443888e52036369c6d2800d00ee1ab477b8a5f1e7e1f947368eb3095a3c7421b80ab1dd1001632880a680073cfc001800d0c1601e40988005002e01dc01182fb008a4f1c3e7801d0532027c1928020808b008c001800d0c1601e409880050b6e005c02c80610fc617a4022406180ee36dc6da8df91d763c8c1b592f714be3b3c0558efe80b3005c01182fb0006003430580790262001403b92c3223e4054438901b00b236dc75d91871d9e297c36340598b6e1f8c2f4870d26e5008e001800d0c1601e409880050b6e005c03b8de700463b843f185e90a6213fc2708e7b04a626540ce83250ffe32b2022c299013e311c34b856524ba310c622881d184d008e0018079026200343058005002e01dc9e387cf003a0a6404f8325052e008660d85a91839001600181c30b6e005c03c800d004200144f28ee1008a379c79f8ea900664bdc76d400b8f1e04c451089c90ac614fc27282d3257d001600180790262008400b800b1de237e45128a5f1e7e21c473a83210c6e3aec02f88ad06ee09ac16680048017000c00b85b700f204c400687e5223e297c79f901510e221cc02f88ad120200cc04f800b0e12008c1798dc880173ad46f98027001500ce79f87e5026200ae31c878f25164714355855504ba0a3c14a400b813e3ad47758e6f0b4a0b341bb80058456001400580d280474e3c3568ee3059a3ab2010c01700421c3417d85e90fc6000c03c8131004646244bd88b30dd5008e3cb8de8804317a400b87e31006000c0e185b700f200344f28ed10f7a182c7688d931b22297c79f8e631d520ddc0108299013e307c8dd8c4480433cfc30586950c720d5c3aa86d50aca3342001c01700f2000c0198189005600843f191ef123e248c49388d9124a21e48838ed102da1ef440f85b50e0a15346fd402180f2005c0158033001a0084022823f00461f9477840459dc21f94769402180f200ac01980210006016400684dd00463b84768860900f605b452f8ea91da2398c0c08f592611008e00b802b00660084001800d047e3bc43048022805700cc02c801700f201dc98d801d008a3b846db9107038a21c4746888d0055011602c931b05be00cc0c486bd002e01e400680770fc647bc154891f124e223443c91071b26379c0e280451cf63b4c0b18143028a00f40a040338006016400b807900ee361c6c48e9305f601840e28e77003a00cc752406180f23a4c0108003002e00340308ea50c121f94011c6390045018674a8e9305f61c343f19189259625ea015d041015d0086010800300b21af42db801700f201dc36b86d5057e0b7416f87b50aca13340308e931da23b840c48dc502da1f8c8f7830b17662fec48f8de702fa06049e2814911b200ac097897501de16d2030c4cd00c23a54752849500c71c34914406185f608fc0c48dc50e5e3bc2010c059001a007400185b7002e01e403b86090fca00840118e931da63b6c0c4865101a211346f3402385f601840118e97047e3b8a030ce9f047e3baa011c7090ca224ca001c0590b6e005c03c800d00ee17942f585e91d263a943f2807b1d1e007474a82cd0006008474f938f089a3782010c075251a1e3c94580a50d56018c1418061258e0432001c5eb001a01642f48ea5003a1f9400b80791d260bec00186391d2e3a7c33584d0803b1af416f9192800718942f58077001a01e402c85e91d4a01ec74787e51d2e005c74982fb0b6e3a54166801d03720c4c73b89a302fa2dcc8c58b3b10e2002c00186d3055a22b45a48233167d00762f58077001a) (ReplayFast.packedGroup 6 0x2194434851726e2257c44688a90216179482081df026a125c0ee813280d3010c03b9137256e03b40a5810d14be000c06a91c5084604cc0c0834f00720ddc57185eb02cd010e03b8a5f000601cc09780c901ea00e476591c3089a00bc0a5855502d605b409580f3020a0284345804300d2042c08a87050a22194407783bf0bde0d440c08bd281e700e4067832b02da04ac03b8a5f000600e4765814b02d611348e18073025e035407a8f6d022a19ac32887a501e60e3c0998181059105b603b8a5f000600e4765814b02d6113403980c901ea145c9b8851101de418409a817b256e03b431981b9030e2702083c60b258501ce01c807300ee1a540674073807201cc067c51101dd01ce03b80cf021a144c06481c70fca03b408585e900e604ac3f787e30ac615ac2e0891f111a14c403b8a5f0006032407a860b0aee052c2699041080604d2039c0ed00ee297c0018513019203d44af86b709d6182c331814b02aa04d41a583bd00e5033e03b91df019e470c398896d0aee257a067c0770a26178432e896c81632bac5dc805316c101ae0588037061e220c03b809300d642a444f852904ea36ec2ef83ef020e3db406787df0a5a215c38486c0819f00fc083906109020b7c9dd848d010a417a058c00b110614a46dd80b10ee601dc291807108860fba058c86d006e177c4418077012609d4294830f113e263c8e1854d00e200fc03590a90386061c2f583ef005e15747b6871b02f614b40589041112a00a4449888f0ac6231443f912d230e033c322846310ae04443288b450902020c681416989de187a060c2750586215a035c0c10016220c8e1855d1106102c0e1818100ee024c0ac816d04461c6c1bb8077012609d401f91c3005e01ac5b482ef003e3db444f852d0e122e4a0b3c58517190566166827482ab17ac82081870831000e0018e3c8297000c7204149800636fa0a2c0031c05050e00181948283000c0c841398006065a09ac0031c7d04ce0018e48825f000c725412b8006395a08ac0031ca504360018dda8217000c72c41058006391a07ac0031af903ce0018e4481df000c72a40ed80063942075c0031bfd03760018e0081ab000c72140d380063812068c0031b7903260018d7a8187000c6e140b580063702057c0031b7102ae3868d36814f09d43df888a81474c042f58772813b05ac38d407f8f62468a03ec2cd0bbd01ee3288d1480f303d400f80790fc21c5437740798e321c4476e40778006143a03ac06f0c8a15040e1806f25be087400d92110656360c322851f1fd21dd42438021037501be00f81c300c3040c44f4059913e452c296404f826e083410384b502fd0136012804c807b026c29a40398006393a005c0031bde393c6d192470f65000e00187b300f2297c00187b30072002a006c6152245002e005807d00063b5c7898da11b461c0c01e8ef50a260164098860b1bde035461a87970c9a3ac43ef87e30aa634c478a804f0bba224406e8f0f001a4e3a02cc003007a3bd403e8f131dae3a6c030809c807b002c03e80031e263b5c38182fb007a016474d818900c2441c3bb88d31e2a21dc3ef8f0f0c1222442bf894b092247c41a4864d04d24d8a02cc00b00fa000c7898ed7026237bc61a88d31d62473c7874039a26e000c03b8ef500b201bc6f780250072368c6d0800b00fa3c4c2db8e9b022e476c837887110ee21cc787888d129601948e7904100aa3ac47418269203a3b1403a873d1e2a057407e867705ae082a03ac609251a1e3c945936300f601d4237863d0c5a27e44e4825f255101de037800b00fa000c78980590a2601dc380893d1e2901de0018def0a2601fc053864d09ce158c05180770c9a000c6f780250072062408b81eb23b621cc43a8065124201542e382690d0e17c478793631e29028e001807d01463c4a053c07d00063c4c37380a38fc602763f28f1480ff000c4a6887923b601de8aa8e9a80df002c03e80031e263b2c3458e9b1e2a06242f887010fc601bc77a915723be19342b189ea80df000c005807d1e2601643458f151d963a6c2f38e830fc61c042f881890b6e01dc01e877705e201bc787865113dd01be0508ecb052601bc94b934d06ca4b3c09593b880f70eb41d8826080eb04ec4e2839f08dd01b64118d2c80b3000c735400b80063c4403a800b226e01f40018f1300ea002c02c8e9b00f644ac8ea8f0d1dea062401e807f1bde1a2c8fb85391e2a01b409c8a7b23fa3c3c335861c80db000c16c82e31d8a01b4773407f80063a6c03a800b00f644ac786818923aa3bd46d1807d1e26368402c92f700fe027203dca5f00b2002c03e80031e263a6c03d8f0d031201fc03a80a11bde00e4504887300ca009c6d18da11cd6045c02a826f013b2b7c787407f80060afc16c8fed1d8901ee95b80748017002c03f807500f63b2c03e80590446000c03b8da11e26368c6f78027144a21c480d91871d8a1af416f8a531e1e08ec52f80aa801701fc03a807b1d96182c03e80590446000c78985cd1bde4e3c01c826b11c22894787917b022221cc95b92c30e1a240477a800b1e2901ee03a92b700063a6c03d807f80063b5a03dc07b000601fc773406180c2441a03fc0031e1a124c02c82cd013a0bec03d807d00ea088c0018189220e01fc1a388770d7a1c34384857f068209a478a8f0f0c121f9494584f326c6)))) (q (q (q (ReplayFast.packedGroup 6 0xccc376412b92ba0a541dc87891a12129419b8d548253310c3e18afe80e711e409c40599ec2041409180f50ade069c303804f00ae0884441855b24e2148c2b4811500e201640398bbb0bde1d1c26b800f002a49d493d862280d301a419141238ad2069c30392710a4601c409185f30b3201145384123820a013c02b8f61024603d42b781150532134c335867f0a59048e02b80f50ade15a4082804f034e181c93881151ec21e3c110852300e2134c5dd8059110503d688180f481f7188c53740f5834e181c938852301f60fa43f885db0b2e04540828f611106015c1e1804f00e22884110859312a201645dd86d480b303d42ef802700b103ee08a8105034e181c1f487f10a46176c2cb859900ae43c4027927110063d840e185b7025242e4096813717364e5481d93d508123e4c0f981fd04ee03ec11089e3246103ee5aa8b5d16a62d6c59c85fb08da03ec494889b02710416303852301324814082853322cd041604c8607034e49c46368523217244ea027c1a70c0e49c4291804f0132010c89d853310b602640d38c6d2171013e082804f1e7e14fc0d3860724e2148c5e4841d0fd610b2082c1a70c0e49c42918e070ad22f2420e87eb0801013e0d3860724e2148c2ed85990b2e013c20080e5a2fe36ea027c05700e2013c07280350b95039608a81a70c0e015c02792750a46176c2cb8599078649c48e7864914de440c93d9252809f181c0d385230bb60fa43f880470092003c2cb8599078643c493881151ec2013c902809901ca0414172812304861b5a082cbc9076e42e43c9859281cb069c30383e90fe2148c87883c30036045493885db0b32165c02781051452481404c8047009242a46dd85dd217204ac9e782eb209603940bf412b834e181c29185db07d21fc402380490b2e166487892710bba42e49e7938502fd04162dc82bc809f011c024801b001e0204191804f057629941b786490701013e16e917f0aba013c5e483b681e3088414c8105182603c47704115a6ca0c3a089c75d0fa5042e03c929d17b104164018079182503d65e287c681e7258448384f8805300a4411881718b903be28c8071238a18e42ad91c9023503b6896934301da15dc8e240ed8a320044277912d00e203b428593430d76092441b8577019e134a076c011225a092428c80c90a0a039c26985772685039e27786310c7227fc46e866d106e25dc1d5834b0375004606489690022039c02588f11e7e44b44af829914be15f40af817b0d3237ca073c01101ab1adc28c807126e218cc36a84d30aaa4662008c6b70a323fe4008800f00960124040885f0dee280426b40119ff2146406880110381034626b86b70daa4084251827f12d2004c00a803501a20b9c18d90ff24f9034681089c3088e46d40a9808304a103269b2810c81874d0c0528538816b06bc4c586bd054102be28c8071115d010e95b801180064d940018739248e00440218d8326e236a46b98271074e0e6c195829d0e7e0e941bc837b099e36d438c82348087000c0089371015e02643a2801100e2145c6c187430e7e1cd41d2873906e60de488280431b5a094413f80830b42276c35b8a5f216a1e2c98f40438e6a1b24125839b06560e942678d8700863682057cff90021010e4dd8db48023360c02180112685010e02180c3014224f2021c3a5016a0524008873f10021f8c3868d590bd20342008c3a50e7e20041cd860b0c1200440a480b5015e030c6c1832b0936133c03140118c12182c1d2873f10020e6c4d884cf1b4a360c6da8d870936018c6d840018142239c02182750086035400180110a3e01dc06480011106238c220864510ae227c214852d1e7e00aa06ac0770145004603b80a30086000c06a80e7002209d2073c5291b7600c2008c0030a3e19142ef80430002220c01d88e3113e01dc3b98897116a032413580e70a5a13d435686510e122964481890512962154008869d0d3e189431383cd0f0e29d44ac871b022627d417b821304a9039e00180430002147c03b802a81ab032422040438006147c471807700860c241d485eb07e9010e00188e301921794220804302d221048c084c50205010e02188830006147c47185010c5e091485480d50c4a18e4322889f10ae177c29682c72005035653a8a7b057e140431790a90086220c001851f11c6179438d8645113e215c2ef81030076039c69c84c510da066c106851d0222230443f85a311e9033e31881a8819301dc05085e90ee5028628c800280ef148c00140738a460be2034cf932565016e5828b010dc22c0a026c0710005010e0498076805330bc4048c2c800f00a41358117000e013201cc5eb15fd00ce9be876c800700e40678f3f007201dc001814b0c160354021810d00e604bc019811525ee04ac4af80ce806701dc02d80690006052c8998033019d01a603b8069256e03b2034c043021a01dc001814b0c16441409580d500b60414085870d04d616dc2f487e30a2203bc2988639188235649ad9389218d000e06a8043021a016c082826b00e604bc01d807714be000c0e18117014a08b443488a900d200e4935928d021501a652f80a10005016e52f800300b601a40a580a182d600e2034d13700ed016e02d80ef0a2200e202dc073025e010c086803b01aa01dc52f8003005244dc0a592b7022e03b4034811509ea09bc52c805b0256) (ReplayFast.packedGroup 6 0xa6406485b701da37ac3288c131852313c335867102360e7c1d587c48017379c061801100e6018c0278de100fe002c052407380e638e43848e3a80ff126c5e18e3901ba38ea005c07f00150296031804f0a2a032c29b80a500e2378400880c31bce002c0698e391c7603ac06e8bad13da02d40be40d3843617dc8528bc6819717f4031407f8006013c6f0816b00fe3772039c70d0e3238da031c0110186379c03180d31bf201cc24d80db028a38d471b80710a3217c438c88af1a0e346415385830afa1624535800b19fe341458d8cbf0f6e032a06dc49b0e1a346452381c3157a029428c88af054e346c5358809197e341c3ab85830afa162467f8d0501962c6a069c0110186036c0698e391c7603ac9b28de081d7379c0e184cd01bb0b7c1728e2306d6386206dc0111bce032426682df05ca37dc6f88de50156378a031c0110186379c2b286d301b6051406e80d301d603c40318453207e074c266837f0cf2041c33840f1893601ca06dc0111bce4d0c2b2860b1bc237dc6fc8df10936018c22984cc8023441406d85fd0021039686d902881b73fe406480a481b3192c24e40c381b2182406480c281b3036495b80431bce01340018df11bf214649b285351bc2126c31c835700221b5436b8df7115e1e1403140d9876a0e8c1d783b30e721de49588fe50c760a5203fc15d02c620fc6ef40738192378202dcfd5255901664a0831b277a0b7c8d4883b0cfa006c93e405782ba263c41f809c809f000c027860522fd013e02c852300e2011408a910300b2015c2b486011ec2013c3d6877b00e6069c29180710ff60eac0da848d001e006c02d82bd20aa19c403f86491776153c17480f080ff03ec26d405b8786135c30d876b09a9016602c805704e9016608a889f1ec2220c02d805904d6177a02dc1a70c020fa453885990ad201cc21640598c02038406c80590756016c096827680b705740d3860107d215c4070927100e64f3c274838480b3036407281a70c020fa42b8815d00b20384538927100e6013c29181c30b6e40ec17f93d500fe0e1413b840b025a016c06d8be518ae308c07b813e81cb057430080e1026e4f3c25a838480b3069c300927100ae01cc7b085232712016409b83d7279d03660d3860107d215c4538859901c249c402b8f6100e6013c29181c30b6e036c06c938900b20f7c1eb80e39132110206dc70d088103665f28c4116c2315c05f8c5508b6308406c85fb08ee24ac611895d0e4e1124898839d0fae314c3c689ac81b3203c40b8c5318521d746ca40bf901216b488985fa80e71804072404f809e181c8bf404f9b76013a02cc485076d013e07a81230af6069c03986070b6e200c0e180590cea148c7b0811524e2013c2b880570af202fc06c878912c624b42fd8af517fa25947158961120e038c27e805317c64e2408284c301b640ea082c6071006069c0e193cf17ee4a1c42587eb2096102c22484a108da2fca071c0730b6e200c0e180590cea148c0d38f61022a181c938804f020a03d42b88057024615ec2bc80bf01b21e244b1892d0bf62bd45fe8569278e42a4441811d00a62fac5f182e727120bfc1cf84c30f224a1c3b385d111f503662db8523034e3d8408a860724e2013c07a857100ae048c2bd857900b201cc05f8569100601c40e18c050bf624c471581290bba4f3c5fc928710961fac2e8876701b240d43ed40d988161124250846d17e902fe33a880303860ee405f85fb1256257406c8af902520f241e285dd052a30aa06cc3cb226243843c183cd078e2bdc3a58aef15e22bcc1818afa817f2bd41e68c0480e701640d3860724e2148c07a81230af615e42b88057100604540e185b700e60e4c1ca8139114224c42fd80bf0252177205fc0bf1a120f3458c40bf878a0f1c593407380e6016433a81a70c0e49c429180f50ade048c2bd857100ae04140278803022a070c2db80bf0f1225644b1896511363dec4968e2b0bf603640718b111632433c205811d160e0b9c15689a5162e1c942068b14823b05642ef40e38a4601c42db80f702720504235847b08ea11c409e8c9f1a1a33742e880e31451036689d81c30962130c25e81f705fe42a47ad80c105ce31945838b71018e03dc08e40bf80e601640d3860724e2148c07a81230af615e42b88057020a013c08a81c30b6e036465580bf1a1212c426184bd05fe42a406082e7191502fe59380f7100611c409c889d10fa384447b811d0252433c05f840b069e333c206842119d64a1464540d980b2069c30392710a4603d409185790ae2015c08a81290bba0362094c39f07560bfc81d93d51f261aca06cc0f5024616dc40181c30bf624a444d80730a4615e402b811500e2036409c846b08f611d42388ca31a3e338419185d101c70acc28540d981ea15bc091857b0c0e4f3c2db8803038617ec4988e2b1252226c0398059034e49c4291913b0af2015c2b4811500e20e5c07b8143163a2c4c09e81cf0102102c943884b08de05fc3f884151f260364071898680e7016433a81a70c0e49c407a81230af615e42b88057009e200c7b081c30b6e0bc423c927500921774039839501ee04a43c48b27163a17ec4988e2b094a0cdc596412988f2200c4b18965125a38ac2fd8b19094a0cdc592407388f201cc44e88a110fa257445b893111ee17ec09581292202093c5938d091a52)) (q (ReplayFast.packedGroup 6 0x1ecc00888e680430e84828401180060cac6c1801f0042013c04b80750882131430680110c8a486c8688793122900460018093001600ec00f8021065601d4220860d098a0c2442b8097009e00444368529113e360c12287e90bbe041c2968d7714b21ab43c9811111fe083480d84d925fa0c3481b90a880eb000c010801f009e1dcc04b801110da227c049800b02020184322803b216e1fa4296406180064344124808709e1008600f8129017a000c980802100ea215a010c00306560084220801f025214a46c18061215244b42b585be80c31dcc980801110da14a41b882450bbd008600f9301002221b444f80210ee6179c17040218006007c8818128802304b405d80eb00420184008832b1b0611041f780bd0ee603dc08040bda206000a05dc02101d604a2010c0030042004407580930016013c0cd93670ee61104296864512fe42dc44f4087817a000a010c00301d600840438529024d021e07583ef0006008402780eb0ee614a400884410656360c699819b012e386c9b381010c7247141ab931f0b061e6c355406f906a01bc6a2880d1a8101be40388191a8501762b0859100ba208c40d8d1680bb164468c88291ad50086010805d000606bc18a89fd001e0cac6c1859b0a4620f4043864104f21be418f87f3046d01760018021220603ac2194021802203ac30880210246031402e4061822a000a010c003004203ac008828d0c220cac6c18525003e0c544d5808703ce018437a89410cbe02ec1ce84b3079e01bc3ec90a9047244a455c40bb800600441958d83139a0edc254847d243e132a037c01101d60e7425983cf0fb242a411c854910ae0b2c44540618006013429280110906244a010c0eb00421dca02ec00301d60cac6c183a90212092489685730cc218e402e81048043000c075811d002218441958d83004225ac124912d0ae6198402e87ff076e1e54071405d80060cac6c1839d062220ca010c0eb00221104075811d00ba004414686110656360c0808061113215842b28733218e1e8401083ad0ece4cea030c003002203ac3088101023a0cac6c1878d00c20eec03787f906f200840d68741017501be00883bb0f2a03ac08e859f00de422c09280eb0219049600187a90656360c29289df0fea197c0954061802203ac308828d00c2218a081c2670d010186001801101d61844146805d00c20404049800b00a64ad433d86a706a61bd40864061964a2c6440a8b2a80bb000c00880eb0c22017418a879900c2040c385870f02022682081c003002203ac308805d062a1e640308103024a000c00880eb0c22017418a879906220cac6c1830d225a15cc2c08105113218e49748f2680c3000c00880eb0ec20ea444c858122590176001801101d61844049812f0266160402e912d00c20ea2099c003051a18442b08899005a431c2b287a113fa0eb41ce801f0fa6003c09d87d90ece1da40bc412f81d60044220412581d6004419e80618202043202ec0030b0e024c2c0816507c203ac08e832b1b061494043813b0f1a25e401086f90fea0492010c0030e8e25e432b89de8023000c19580eb1b0600443c7805d023a048c030851f049219840108659225a13042b582ed08ae212a030c0eb0246004402e80610c8902a61ab931e80c3000c00f8060810f000c1d083ad035640ea02ec0030656360c02780970336017469980a91506021a037c003035648b2008c06f002204b6075830e8257000c4e6903a80df000c1958d83012e066c262860d1c36460410690b90622041c1b18365006a266a008c0eb07de0044075832b1b06047407b800307ea01bc32240f78006147c896856b0aee100c2694011809a000c075811d00220cac6c181290a3e44b412485730ad617bc20186d70a16134c45d859f14de06b433380f68253227c20980028023000c1958d83009e148c2cd86410bfe20e409187e70b7e0042091c0eb07dd0476001816902063294420411582d2040c420410d821a15140018103178904362ce8002820f000c0498311095e312a082c41f20a503ee0ea8a9281ef0edc26087931aed03d6808800281e32d9c5e88227173103b621e83ea81d726c400140dd8c8e18e414c40db96562ca44058b1881a73a4c1388e9e81973a8c7498e911d4a0014747408b8006148c027920d125e022c956400d801a3f6200bcf11002e3b72064ceff1e463aec52c8f28818719a42b2925d0b5d02d615383011225029617286471c0e29cc36d400b8016275c6fa409b9a960c6c361851926e2135437c800f07fa26a203fc67d088e3d2a039d18302a501c61d183b3052a4ac2031c715244900f618d80430a2e15542ad8d4b007a26d431a827c807b352c18d86c300e2145c140801b24fa123c37c401d952a2aec22a8acc802306bc070903309d9002e79f8de31106002c06189b10219002e441803d0016088c0018df31bd2146400887cf003a01cc031809b05c618bc25d92af0e46488435d829b07be288a031c003002237dc0318de480e7220c01e800b1bd200746f28003002237dc6f986030c1e018e1b58de6807b220c95b8883000626c46fc8df11106000c0088df70fc6146402688af1be61c141118299013e315a005c0031106002c008c9690021002e28c803d0192378420582231bce0a6404f82cd0926018c6f89133099a002c60740639be637dc6f38709013e) (ReplayFast.packedGroup 6 0x50618e8002827f00448f0800282730044931413789de000a09ac249000504ce53b8002825f25dc001412da432000a095c1b5000504a600889bc824f43440014125a30a000a091c8850005047e8b88002823b2694001411b9282000a08cc011111102b600880ac811f023c00140818102000a024c0490005011e0238002822b1494001411180223b72086c0111cf5041e18b8002820b0c6c00140fb8022133207cc011099d03de00884c881e7004417340f180220ba2077c319000503ae0088294812b0254001403f807e000a072c01105310246048800281330264001408d811a000a044c089000503760cd800281b7068400140d7834a000a06ac0111db1034e0088ede81a3004473140cb80223b4a062c01104e902d60088eda815f147c0014085810a000a025c04b0005027e01388cf11a222b48e940838022003c31c884c80e71444038c0111dad00f60019365007901be86186ac807b004402680670016361c6c4800f00e64dc4038803d13aa3a8406e909700de18ca038c071001d01ce4e7800300220134033800b14be39740128ea31b0e362400785191e7e24f406e86390c86032c3628e9f007a23cc8a5806f1d2d01c631c89ce80df0134001800f0c8618c431c8519127a297c9b2804309de0924896856b019e140c7af80e502f6057c37980e716ca1eac4af8b6716c215f440386991f0101a62be8698807b0044069403381b600cc59b8823164100ce4048817163d00be00884cd1786237a009c011073e0eac267400fa56e000c00884d30ab6004c9b8802f0aaa135c00789b514be4d94226803d0a9e0ba4001804d0022146412580430a62160c01984a3122601a414c80b50d1a047c78f8c9719221b2c64e40698022000c03886ab0cae25e490586f2806705ec0af8b0d16ea2ddc5bc88191e4d00be001801309a6135c007895712be4adc04380d101a9008608b8e748027000c02680110a32008449e80f509a615542ad84d7002626d452f9365008611340058531256e160c2c280af00660a644c083690cea01c435580ef14e63d7412e840b263e466422e8447052a04f40a98073077200bc7708ea51cea045c04f833e805f000c26985190a6215dc2c2858326ca035c0178069010601bc6a78b311ada336407c81d1032501be4088cd5165a35940378cee81072c6c6878cbf1a2e337c1c6871f082d01a6034880d102a344458e8cc119c201be20b88d721a501a60348ce51a3e344c5908cc5082e1d349eb40698022209c59a8cb519b6074419b80c706b900be00184d30a3214c42c1802f008220544138bde8067000c0268519004224f495b8531015e134c2c180f50aaa156c4da8a5f26ca010c35a868d016a172475a803321b629740348dab1eba063c22c8bcf005e2054078406980221e1422a88611eba2f3c6e5870d1bb100ce00886dd023601d422882a68043000c026801109a6156c7fe89b514be4d94226800b0a3214c495b85830c121614057824b0066008435a868d016a172403a82a700de0604852843b056a153c78f811f1612014c60c4021809a000c00884d7001e1464019808f09a6156c298860904964adc057858301ea15540098ffd136a297c9b28043089a0a644c0836900e21aac034825d052a0084062808305de2352019c003009a004426985190ab614c4304824b256e02bc2c180f5136a4d9422680330a9e0ba41aa93bf016a4e247c940b58d6a1a347914033809a000c00884d30a32156c298860904964adc05780870b0603d452f936500860c6418b80eb10261ad42e4927b1e4602d403a842b02f60e8c01940eb8006013400884d30a32156c29886090496160c4da8a5f26ca113414c898106d21aac15380691dc211a477882ef1616099205fcb6716ba2b745b28b39039a02fa071c84507c61f548dd40c580060044039808f035a020c062899905d10316008846523e6119a041c04d0522053c953874680e7000c008808304c601ca04fc16b1e2901a626985830d6a0134008800326ca134c52f817b030214642ad893d04961df432685fd0b06155426b800f1ffa26d4021844d04d20da49c48981016a3b8403482bf088a0ba44cc8f4b05e2027c1a280bb80224d4204fc0111dc223344598f2723e23ca2034c04d000600443be846123ca0fcc148808f10b201a2019c55b06da4742017c00309a600bc5d78583268500be5d18ba909a626d452f844d00161a3c04f80bb00662e1401780f321a9027e0088299013e2d52019c00300221d345d1868f14be4d9400580bb170a43544b08935120e13e426e80c515ca4df42bd8585174a43dc88284df00662eac5aa8673044e184c31440c58022000c5d1868f21aa256c52a83c10a3224f43a681170232194c114840b16da03bc17740bb974603144c080ba805f000c9b284dd005e113426980eb01c62b92075c0030a32161429840e3800601340088ba3239e002c28c805316aa4e245d6893d256e244c5d9880d1d49031686683d326a63d24269402f80060314017930f01c61b446e389f281c7000c062803f1746038c134869b0d9e2ebc2c391c281c703145d18b5500ce1aa48e1844d0d4a2eac26f8683174a15e45d74067800600bc01f8095238643dc2c28066818b2e8c0058e9f09ea3a5a05dcae500a62d5204bc06b2601024e54a80fb151101d637e8bb717c22f5a008c0031362))) (q (q (ReplayFast.packedGroup 6 0x2e203ed31d014901e639b83fe80e7297c19740718072452a007c00f004101be418840480d301f4010406781ba13ea032ca5f070d018e52f827680bf10a4010405b815e457a02cc9970041011e023810e80af03741fb4055900601e2026c1072575011607791a88087297c738403d94be1d4201dca5f0e3900e6138802080530f5c07c40278d7a0b7c36b402398a21e640464021800e031200bc0df02c9003e0d08eed0fa1003603b804c801300a40b0400780120034003802700e60442003c03d00ce002c0048a5f01a200340658007016a41bc069400d817a003c004807101aa00346c1803d00ce002c050801702220704086815514be034200bc00900e500360a18563001e04d40048007007a019c00589ff025e060c05e80d514be034408b807101fe41f2004c03d0386003c05080430012005c0068137026a02f406786bb00b5003652f80a1127a003c004800700ce002c0068e2901ca00f433580210936008c01c8ef8804700f4033800b000e003452f80090046045c050893d004218dc71481c30076015443488a9008a3c3c2e4926a808b00f4033800b000e003452f8009014224f4010849b001e19ac71480e50071005e050893d000e003c00480170cd6297c033800b001a38a4072803d0042126c4e580398cfe1c643af91971851008e7378e5f1cce4bdc73940218042032200bc00d000e003c6b0800914be019c0058e2901ca00f40e18135017a1864351866d13fe41741cf937d129204bc3f2819d054e39d405d82a28013003401c800901163ada004c03900464dc452f800700ce002c0068e29007a003c31280171dfe399c0048efa802f0034003800f007235849b880670016010c71480e5009604d40a180bd0cc61a8c3b5905d002e064404d837901e205bc60c8c17182a20144ec8f26802f003c0068007007204d4351801714be019c072803d038605ec0af86988073005c52f8043000e019c00680e5007a070c00780a112be009c0e0814302f6057c0344017804606649b88a5f0086001c033800b001a38a401e800f0c4a028475a8e6f1e463be408b8143017a005c2b58f17013e127c0318e8708063c7a011d37114be001c033800b001a38a401e800f0c4a137401380231e3e3ad47378f2300130b3c004402389ba009c9b8800d00ce002c52f863701ea001c71480e5007a13d4817895510ca21ac456857f10aa008c75d8e5f1d56126c9ac8117184a0afc0b78afd02d21b0c0c34027a6e2003c95b819e804700340038023057e05bc0c48015054a1352011c00700ce0034072803d26e2002c714895514be18dc007862521564d641178c111e4e3b3c77882110e26064c34e86a107e6111432687811d1a4e5c3424017826a001c6d58da9001a3ad401e81c3001e028416682cf05823bac78f8ec90d7a1f9c0cd805900b50036006800f0c8e005c28880271df5005e006803509aa008c77a400d801a017c01a84d50a9a297c033800b008a09c40078647007a189427a806f002e4dc44db4017801613d401d8271002e00e47ca8850807321ac2bf935913b1005e7888e711e4e05ac08b80b3114e49aa006c00d00be00d426a854d14be019c005804504e2003c323803d0c4a0afc02b8185022e00e4788816b004e3bec27a806f01663c944539371002d00e601e80670016297c0078647008a09c402f800d057e015c0c28117004a00d426a854d058a3b140b587b91d9e18249b88ecd22963b0409a8143017a27dc2bd80391d8d015e01a84d50aaa010c00380670016003c312818b0b760d846cb90c11b65003602f804300ce002c0228271001e191c003862500ae0afc006812306c203a427a806f24da3c9202fc045001e191c05087130e3214c43048f2680af003c52f803d038603f40c0800700ce2dd40948b60808b003c32380071395009e01a84d50047021c0b14009822e0022003c007014224f478a80070106019c005805704d6003c31c91cf007a189401181171e224be40044023800e083a004c09f00c5001e033800b14be003c31c803d000e00242888e7102aa3a22004c00f0c7214440114007807a002401385f7000d009e050893d0086003c78e8db70bfa1904070804513c50026050893d001e18e401e85eb121a001e04180670016015c135802714be010c00786390c7a18b48e7803d0c4a126c2888e71022e05ac0ef88a5114e017c4568065045a001c004803b0a9a08bc77d84d502de0784286405780ae473c045c5111d61015e0078639239e3ada008c01101150036008800c802f004400b400380ae000a073c0110215030600880c08137026c001405980b2000a03fc07f0005016e073800280570044015404d8022016c0014045809a0112053c011014d04c6008813083470d6400141a180220b42018c0310005067e0268632833b004449b419b809a23ca074c01101d10666283800282af055c001419780220e620cac9110005064e7a580028323128c0014079802201e20c7c3fd000506365cd8002831748e400141898cfa000a0c3ca57000505360a68002830b00443b8417d802208020bcc01108550386070800282eb0bfc00140ff802203fa0b7c0110a9d05b681d800281bf037c001416980224f620b3d3950005059600883d882c74d0c0014159a466000a0a7d3290005052e9938002829306cc0014145a27e000a0a1d12d0005) (ReplayFast.packedGroup 6 0x3401d80911e7e027a007c00d0132013c196400981ba013c0bb805700310006033800d0046008404c804f0002200c004804700ba01b40fc820311d601d419a85d30d66003c37890ca8013019c00680230122008404c804f0002200c0ae806500c6037402b8019054e080c0fe803703960cec00485c280cf0034011809900ce0fba00cc3bb0ff20de40a98019031d01b600680230132200c000805d03f2080c073405d80460004006805d03ee2d7a033c02300ce011e00680230122008404c806d008e00e41358073239e177a039c00d00460264027800100aa1ba4090810080db00340118099003e013c00088030f32497462887ff0ff204bc1d5873b0ce601b407381f900b901b631c86b080cf003404c804f10060354032405380ca0654031404780460034000803703f230fc5b1404583e607e42c740098012014c0228b3710362cd2022c809101e2cca019c00d012a00ea004c0091012206c6a140099a82203c6a24001801a200c000800903da0232004c00d0002001c011809103d207bc0f180dd00c600240198053028e2d52019caed15ca208c5744009977a2e8c4118bb48003001c52f8803000200cc011803d003e1ffc3fc879924ba0e94004804700f201140bf4009803e002201ec00707dd00060008033809e008e003803a8013200c79f80aa8003001c00080090046032404b8779001a02940fb87730202029c02c80c3055e0194031844b087203c40a5805710de0c9c0a94023800e021c2c185891a0200ec04388030066008c0538e07015500ce00681f9012e093407880f301a2033c01e85b101610026003830e8003046c003800d012e000401d804703e607e4004806d0065011e00380670042297c02390a90ec612545c28bb1085e1eec3de8b6d00e60b743d74047800e019c01080bf066a297c3bc800d100602140778081020e11a40c688db07aa29ac1048a6701160b6c2be8083008e18fc7a0406794be05740328063028a019c46d84688077027404b4001800e0324006803b09fe140404280bd0002026c061845108760ae2064c00d1006080c308409b8a020322000c00709fe02f41ed802114be003440190a901f603dc08c8763040607f423e809b01861a4c88b826b0002178a05ec065013a0534031403b87b61de40068803017a00ec07b81f701a6018c0a583f302ea02dc0a940d387b6200c01d80f7001a07dc0bc80c30d7a032616f86d8818701645e38bd910122f6a05fc79d2636374205eca5f0ef200341d683a5075603bc23e808f0032006c15e8985056a141402c87c102b60274274806321521d8c5cf409d814a0032046c3db033901b6029806c8117086416d8124810f030c2ac810280db01b467d80bf19f901b60368d2b102e3512036c80b00d900f65978d3d00a6315201dc3db01f1008e0118c7718fa208464e40378d221542017c14f07ba0142014c72d0e6e1f4a011c7df18ee201c40a8c7a801b001c006401d80761f8c01e400d87de0074011800d1e7e008400f889f0e1a013c044880301561afc64b4023803a013c1f7801f1006008c04380370155008e00e804f07de007c011802901122a6a014c01d009e0fbc00f800d10064974865802f2151008e00e804f07de007c0118029011a07ec1ed808a811b0fbc00f8803003a013c1ce87ff013900a6027808c8047007402783ef003e00a4044801d009e0fbc00f800d10060274011856523f902760108ac315ad023600f80898ee61f8c44f402f803a013c1f7801f001a0084401849501821dcc44f86bf257100a652f800d100600a4854817f01ee04e403480c107f244f2014c01d07de007c0f2800d08aa10ec0148167011a02240cb801b21dd00a61f7800d23f900763d983ef003e297c010880301924c042fb806b093602740148611152a2aec0c0925d003a2b3c4038172805301dc008817b005e2a4c20580bd00520f3c1ed8a8d15222a5c01c8dfc81930fbc00f800d1006297c064801100c64b4a064c611051a2aba043c15d00ca018c1f980dd0cca0322006c3ef1006007c043806500c60b9416f800d0155021e0698087012e008440182e101b601dc02793010bee126c08b8a9515262a2406f817c81b7008400f889f0e1a200c3b985e90fc6035485480cb23120b744bd8857116648d206ac01f05ca0b7c05540d3810e025c010880311fa007c387870d019e42a403284951526034c02780fa81a71c3c4018f0d0fc6497454d40cf803e1c3c01082e505be0e0a043c7b314be021c010880307de007c0678773113e215c05585e90e1a1f8c17292352152251c48e918881a3471402a40cf87de007c52f808705be0b7485480cb8f7a008424a82e10ee6227c2ef85e90e1a1f8c21b882f11de260a04bc00b012d032609680dd09fe0222043c04f010d030e06181031046205c6b740c598ae310440b83e68187040c68d88091a3102fe4048cf480e3227c29680710c8902ae01084410ee6227c42b80ab0bbd02f606f80f88053037c01440bb8d7a471c15e82df02ad02e606f84c30265029e00380a6816b0bd413583428167029404b40ad800e029200bc04f00ee2a2400b8a9280a3014409d40a580a202b2050c05101d5027e02880e4801704c40054095812a002a048c091001500fe01f800a81371d6c05f402f838600ba015c1310055022e40180c2810f068c0c0408381b6)) (q (ReplayFast.packedGroup 5 0x842498a5f038612440a485ff0022018c0bd809300a200bc1e98793151a2a4454b803924ad00460ac80108017001c00580048013002409f400f94be0b84012801f00e214b444f852900320082005ca5f0922004c1f782e1003e002c0128071001e1834296889f0a520084027801980123cfc42b836b0bbd004e187800f0c1a1e3c027849107de35dc48a80d7025e0032007c0010881003679f802a80131af402580af0286054402d81350ae6027c05d883709e2437c08e80ef0af215ec39d880101c5001600393008003001c0008803000a1f643da800d0042007c85487b3113e0194059870d009e003c04480cb231225f446c85b50a9a381a002c00d00323cfc0038005002604542058001100600dc00f80290076006c07880a7003a04f40bb80570296002406e87d302261d243b387690046009c25a80ed095605b405b8140804f029c00681c3004e2fbc63e8c9b190631ac414837d208607fc5874027814e00840168499102232040138c66805b029c6318c7918e60f04013c0cd02e214440214023801a2dec0118b77040620445b6401d800a007c00980370036029c006803b01e20004401873300c6007401387a10e420eec03791a1218e1f4c09783ad0ece1da42ba804508bd009e0068005002600dc01d8063003e006c05380f1004e080c0fc8b6d16f620545ba4027800a004c01b803b00c6007c00d80a701e200040118455001e323c63a88151911008e00e8b7b16762dc42de8108803b0004006880303da07bc0f1802d16da2dc440b8b7a80370454000880300fe041400d808f005a046a009c0130019001600680050027025404b4005802600cc0118007000a042402c8021003a315c135877e803b1f8c4c84005800e008c019801300760014010800d10060154714803f18ae080c0ff81f9003a08d45818b6114d6031c6104005800e471431c80210046004c01386b50b06040438b85ed000a1a2201fc0c5000100de027809c8067200c00085650047003402780ac8027000440180130aca280c09583ab073a028401f40138046013c00680910132004c04f88030c72009c0554013801a008c04c8091013e013c009800110060164019811307be1e8c3d380a1009a02aa019c803001a026400080290e6622640fc804100c6015c0a5894f0be5004e40183d7006e004c0508032806f000421e845307ae0034401804f01220264050825704b20ad405540018002003400cc02301320fba000cf3f000200641eb800d00460244050825903da01240478501263e027a00cc0070076013c00c8007007a007c4018037238a259c1538583010d00de00c931f00790066003803d0002) (q (ReplayFast.packedGroup 4 0x440bd800b152600240a4804f14be005c54484b700a10026170800b07de00248e2854d0c72025c3d9800d0386045c0b58dbb0a52028c1ab8e0b0eb1003600083ef001218e426b8015238a15546dd852908824c041ab80d912e60032004c09707de002479f80010016007c010852d0882227c2ef801b10ae1c2405a400987de297c00485a70c8e00d420d8e068013004c00580211c52027c1f78009014a014c5aa81f900020fbc00784408027000400480a5003a004c22084bd00c9004e00483ef014a07dc009401d800201a485484bd0881004e0108e29013e297c5a682df21520e245a8823d05c10026000800b07de007c52f80210a5a14a4220889f002600e4384801d1852002414f807b0c890076000802114be14b400f889f0e1200e4220852905c236ec25e90a9003a191402f88570062027c2ef838920c9007605781270172098c09a401b8a52008442b80c1058242a42ef87cf00f9004e00583ef003e1ecc980852d05c21dcc051889f022e05ac83781df0c8a228c427811e8017002c0e1800700d6029400d801d00ee004a00ec01b000e00f400f8a5f001601ac24882e10a52009400e800900e10076003803d0a5236ec0058021092642a400d87cf015100260308008803700040038440803301ac08b82e080270004005800700d6) (ReplayFast.packedGroup 1 0x1c0008a5f0012013c002806b001a1ecc22080b30006002a006c019000b002402780048017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31146 : (runProg 6 (evenMask 217) (s31146,get4 s31146 0) p31146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  intro h6 h8 h38 h70 h98 h100 h108 h110 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s31146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3263,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z822,Z4302,Z822,Z822⟩,⟨Z1494,(R Z5276 u100 100),Z1494,Z1494⟩,⟨(R u108 Z2468 108),Z6744,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z332,Z3432,Z332,Z332⟩,⟨Z1022,(R Z4718 u120 120),Z1022,Z1022⟩,⟨(R u91 Z1585 91),Z5478,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2654,(R (R Z6924 u6 6) u70 70),Z2654,Z2654⟩⟩,⟨⟨(R u91 Z546 91),Z3645,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1170,Z4947,Z1170,Z1170⟩,⟨(R u101 Z1896 101),Z5723,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2861,(R (R (R Z7010 u6 6) u70 70) u110 110),Z2861,Z2861⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z3891,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1344,(R Z5111 u120 120),Z1344,Z1344⟩,⟨(R u108 Z2259 108),(R (R Z6036 u6 6) u70 70),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3052,Z7485,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3279,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,Z4434,Z878,Z878⟩,⟨Z1511,(R Z5348 u120 120),Z1511,Z1511⟩,⟨(R u121 Z2532 121),Z6815,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z398,Z3467,Z398,Z398⟩,⟨Z1042,(R Z4786 u8 8),Z1042,Z1042⟩,⟨Z1629,(R Z5538 u120 120),Z1629,Z1629⟩,⟨Z2673,(R (R Z6943 u6 6) u70 70),Z2673,Z2673⟩⟩,⟨⟨(R Z590 u44 44),Z3754,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1195,Z5011,Z1195,Z1195⟩,⟨(R u101 Z1998 101),Z5752,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2885,(R (R Z7032 u6 6) u70 70),Z2885,Z2885⟩⟩,⟨⟨Z755,(R Z4030 u8 8),Z755,Z755⟩,⟨(R u91 Z1381 91),Z5136,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2325 u110 110),(R (R (R Z6078 u6 6) u70 70) u110 110),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u121 Z3132 121),Z7663,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3311 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z927,Z4526,Z927,Z927⟩,⟨Z1532,(R Z5399 u120 120),Z1532,Z1532⟩,⟨(R u98 Z2583 98),(R (R Z6886 u6 6) u70 70),(R u98 Z2583 98),(R u98 Z2583 98)⟩⟩,⟨⟨Z460,Z3521,Z460,Z460⟩,⟨Z1096,(R Z4857 u8 8),Z1096,Z1096⟩,⟨Z1650,Z5605,Z1650,Z1650⟩,⟨(R u101 Z2740 101),(R (R Z6962 u6 6) u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z630,Z3818,Z630,Z630⟩,⟨(R Z1222 u8 8),Z5065,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2096 121),(R Z5786 u100 100),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2942 121),Z7177,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z776,Z4122,Z776,Z776⟩,⟨(R u27 Z1398 27),Z5165,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2403 u39 39) u45 45),Z6162,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3180,Z7808,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z179,Z3341,Z179,Z179⟩,⟨(R u91 Z979 91),(R Z4634 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1548,Z5431,Z1548,Z1548⟩,⟨Z2630,(R (R Z6904 u6 6) u70 70),Z2630,Z2630⟩⟩,⟨⟨Z501,Z3575,Z501,Z501⟩,⟨Z1134,Z4907,Z1134,Z1134⟩,⟨(R (R Z1787 u33 33) u39 39),Z5660,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2811,(R (R Z6981 u6 6) u70 70),Z2811,Z2811⟩⟩,⟨⟨Z674,Z3862,Z674,Z674⟩,⟨(R Z1250 u120 120),(R Z5084 u120 120),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u98 Z2163 98),(R Z5853 u120 120),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2975 121),Z7366,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z804,Z4194,Z804,Z804⟩,⟨(R u91 Z1430 91),Z5192,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2433,(R (R Z6716 u6 6) u70 70),Z2433,Z2433⟩,Z3214⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3267,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z826,Z4342,Z826,Z826⟩,⟨Z1499,(R Z5309 u120 120),Z1499,Z1499⟩,⟨(R u108 Z2478 108),Z6750,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z348,Z3437,Z348,Z348⟩,⟨Z1028,(R Z4733 u8 8),Z1028,Z1028⟩,⟨(R u91 Z1592 91),(R Z5490 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2658,(R (R Z6929 u6 6) u70 70),Z2658,Z2658⟩⟩,⟨⟨(R u91 Z555 91),Z3689,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1177,Z4960,Z1177,Z1177⟩,⟨(R u101 Z1903 101),Z5735,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2866,(R (R Z7014 u6 6) u70 70),Z2866,Z2866⟩⟩,⟨⟨Z733,(R Z3982 u8 8),Z733,Z733⟩,⟨Z1354,Z5118,Z1354,Z1354⟩,⟨(R u108 Z2268 108),(R (R Z6044 u6 6) u70 70),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z3076 u44 44),(R Z7540 u110 110),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3283,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z901,Z4462,Z901,Z901⟩,⟨Z1515,(R Z5369 u120 120),Z1515,Z1515⟩,⟨(R Z2565 u34 34),Z6835,(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨(R Z402 u70 70),Z3472,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R Z4795 u8 8) u120 120),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1634,(R Z5568 u120 120),Z1634,Z1634⟩,⟨Z2688,(R (R Z6947 u6 6) u70 70),Z2688,Z2688⟩⟩,⟨⟨(R u108 Z598 108),Z3758,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1199,Z5040,Z1199,Z1199⟩,⟨Z2011,(R Z5771 u100 100),Z2011,Z2011⟩,⟨(R u57 Z2926 57),(R (R Z7036 u6 6) u70 70),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z760,(R Z4046 u8 8),Z760,Z760⟩,⟨(R u91 Z1385 91),Z5142,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u38 Z2343 38),(R (R Z6086 u6 6) u70 70),(R u38 Z2343 38),(R u38 Z2343 38)⟩,⟨(R u121 Z3142 121),(R Z7721 u110 110),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3315 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z933,Z4542,Z933,Z933⟩,⟨Z1536,Z5403,Z1536,Z1536⟩,⟨(R u98 Z2587 98),(R (R Z6890 u6 6) u70 70),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z472,Z3536,Z472,Z472⟩,⟨Z1102,(R (R Z4885 u8 8) u120 120),Z1102,Z1102⟩,⟨Z1654,(R (R Z5613 u100 100) u120 120),Z1654,Z1654⟩,⟨Z2753,(R (R Z6967 u6 6) u70 70),Z2753,Z2753⟩⟩,⟨⟨Z645,Z3823,Z645,Z645⟩,⟨(R Z1226 u8 8),Z5071,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u121 Z2109 121),(R Z5813 u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2946,Z7204,Z2946,Z2946⟩⟩,⟨⟨Z781,Z4138,Z781,Z781⟩,⟨(R u27 Z1402 27),Z5175,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2411,Z6418,Z2411,Z2411⟩,⟨Z3186,Z7813,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3355,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z989,Z4650,Z989,Z989⟩,⟨Z1552,Z5441,Z1552,Z1552⟩,⟨Z2639,(R (R Z6909 u6 6) u70 70),Z2639,Z2639⟩⟩,⟨⟨Z506,Z3599,Z506,Z506⟩,⟨(R Z1144 u70 70),Z4914,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z5689 u120 120),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R (R Z2829 u39 39) u53 53),(R (R Z6987 u6 6) u70 70),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z683,Z3868,Z683,Z683⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5089,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2197 108),(R Z5865 u120 120),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2979 121),Z7426,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z808,Z4222,Z808,Z808⟩,⟨Z1469,Z5214,Z1469,Z1469⟩,⟨Z2438,(R (R Z6720 u6 6) u70 70),Z2438,Z2438⟩,Z3239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3271,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z830,Z4366,Z830,Z830⟩,⟨Z1503,(R Z5317 u100 100),Z1503,Z1503⟩,⟨(R Z2485 u110 110),Z6794,(R Z2485 u110 110),(R Z2485 u110 110)⟩⟩,⟨⟨Z384,Z3446,Z384,Z384⟩,⟨Z1033,(R Z4755 u8 8),Z1033,Z1033⟩,⟨Z1606,Z5498,Z1606,Z1606⟩,⟨Z2662,(R (R Z6933 u6 6) u70 70),Z2662,Z2662⟩⟩,⟨⟨Z565,Z3708,Z565,Z565⟩,⟨Z1182,Z4972,Z1182,Z1182⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5740,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2870,(R (R (R Z7024 u6 6) u70 70) u110 110),Z2870,Z2870⟩⟩,⟨⟨Z746,(R Z3998 u8 8),Z746,Z746⟩,⟨Z1358,Z5122,Z1358,Z1358⟩,⟨(R u108 (R Z2273 u100 100) 108),(R (R Z6054 u6 6) u70 70),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3096,Z7570,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3291,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z907,Z4486,Z907,Z907⟩,⟨Z1519,(R Z5375 u100 100),Z1519,Z1519⟩,⟨(R u98 Z2573 98),Z6861,(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R u1 Z411 1),Z3495,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1079,(R Z4813 u8 8),Z1079,Z1079⟩,⟨Z1642,(R Z5582 u120 120),Z1642,Z1642⟩,⟨(R Z2697 u100 100),(R (R (R Z6953 u6 6) u70 70) u110 110),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u108 Z607 108),Z3764,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1205,(R Z5053 u120 120),Z1205,Z1205⟩,⟨(R (R (R Z2058 u100 100) u102 102) u120 120),(R Z5776 u100 100),(R (R (R Z2058 u100 100) u102 102) u120 120),(R (R (R Z2058 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z2932 121),Z7099,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z766,Z4070,Z766,Z766⟩,⟨(R u91 Z1390 91),Z5146,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2348,(R (R Z6094 u6 6) u70 70),Z2348,Z2348⟩,⟨(R u121 Z3150 121),Z7775,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z141,Z3320,Z141,Z141⟩,⟨(R u27 Z945 27),(R (R Z4574 u100 100) u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1540,Z5409,Z1540,Z1540⟩,⟨Z2600,(R (R Z6896 u6 6) u70 70),Z2600,Z2600⟩⟩,⟨⟨Z482,Z3547,Z482,Z482⟩,⟨Z1110,(R (R Z4894 u8 8) u120 120),Z1110,Z1110⟩,⟨Z1658,Z5637,Z1658,Z1658⟩,⟨Z2771,(R (R Z6971 u6 6) u70 70),Z2771,Z2771⟩⟩,⟨⟨Z663,Z3828,Z663,Z663⟩,⟨Z1232,Z5075,Z1232,Z1232⟩,⟨(R Z2140 u44 44),Z5842,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2950 57),(R Z7266 u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z789,Z4154,Z789,Z789⟩,⟨(R u91 Z1422 91),Z5182,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2420,Z6618,Z2420,Z2420⟩,⟨Z3202,(R Z7836 u110 110),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3384,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1008,Z4666,Z1008,Z1008⟩,⟨(R u27 Z1559 27),Z5452,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2645,(R (R Z6914 u6 6) u70 70),Z2645,Z2645⟩⟩,⟨⟨Z510,Z3613,Z510,Z510⟩,⟨Z1148,Z4924,Z1148,Z1148⟩,⟨Z1824,(R Z5703 u120 120),Z1824,Z1824⟩,⟨Z2850,(R (R Z6991 u6 6) u70 70),Z2850,Z2850⟩⟩,⟨⟨Z694,Z3875,Z694,Z694⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5095,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2203 108),Z5872,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7463,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z813,Z4246,Z813,Z813⟩,⟨Z1477,Z5230,Z1477,Z1477⟩,⟨Z2445,(R (R Z6726 u6 6) u70 70),Z2445,Z2445⟩,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3275,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z862 65),Z4410,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1507,Z5326,Z1507,Z1507⟩,⟨(R u121 Z2516 121),Z6805,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z388,Z3456,Z388,Z388⟩,⟨Z1038,(R Z4766 u8 8),Z1038,Z1038⟩,⟨Z1624,Z5506,Z1624,Z1624⟩,⟨Z2666,(R (R Z6938 u6 6) u70 70),Z2666,Z2666⟩⟩,⟨⟨Z582,Z3742,Z582,Z582⟩,⟨Z1188,Z5005,Z1188,Z1188⟩,⟨(R u101 Z1988 101),(R Z5748 u120 120),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2877,(R (R Z7028 u6 6) u70 70),Z2877,Z2877⟩⟩,⟨⟨Z751,(R Z4014 u8 8),Z751,Z751⟩,⟨(R u27 Z1377 27),Z5126,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),(R (R Z6069 u6 6) u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3106 57),(R Z7606 u110 110),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3302,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z920,Z4510,Z920,Z920⟩,⟨Z1528,(R Z5379 u100 100),Z1528,Z1528⟩,⟨(R u98 Z2579 98),Z6880,(R u98 Z2579 98),(R u98 Z2579 98)⟩⟩,⟨⟨(R u65 Z447 65),Z3512,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1092,(R Z4842 u8 8),Z1092,Z1092⟩,⟨Z1646,(R Z5594 u120 120),Z1646,Z1646⟩,⟨(R u101 Z2732 101),(R (R Z6957 u6 6) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u108 Z611 108),Z3793,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1212,Z5057,Z1212,Z1212⟩,⟨(R (R (R Z2063 u100 100) u102 102) u120 120),(R Z5782 u100 100),(R (R (R Z2063 u100 100) u102 102) u120 120),(R (R (R Z2063 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z2938 121),Z7141,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z772,(R Z4106 u120 120),Z772,Z772⟩,⟨Z1394,(R (R Z5153 u100 100) u120 120),Z1394,Z1394⟩,⟨Z2388,Z6110,Z2388,Z2388⟩,⟨Z3172,(R Z7804 u110 110),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3333,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z967 91),(R Z4606 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1544,Z5415,Z1544,Z1544⟩,⟨Z2623,(R (R Z6900 u6 6) u70 70),Z2623,Z2623⟩⟩,⟨⟨Z492,Z3564,Z492,Z492⟩,⟨Z1125,(R Z4901 u8 8),Z1125,Z1125⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z5649 u120 120),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z6977 u6 6) u70 70),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z669,Z3858,Z669,Z669⟩,⟨Z1239,Z5079,Z1239,Z1239⟩,⟨(R u98 Z2152 98),(R Z5849 u120 120),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u57 Z2955 57),Z7317,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4174 u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1426 91),(R Z5188 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2429,Z6696,Z2429,Z2429⟩,(R Z3208 u110 110)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3390,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1014,(R Z4694 u120 120),Z1014,Z1014⟩,⟨(R u27 Z1570 27),Z5461,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2649,(R (R Z6918 u6 6) u70 70),Z2649,Z2649⟩⟩,⟨⟨(R u27 Z522 27),Z3619,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1157,Z4934,Z1157,Z1157⟩,⟨(R (R Z1839 u34 34) u44 44),(R Z5714 u100 100),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R Z2856 u120 120),(R (R Z7005 u6 6) u70 70),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z703,Z3882,Z703,Z703⟩,⟨Z1328,Z5100,Z1328,Z1328⟩,⟨(R u108 Z2252 108),Z6000,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7474 u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z818,Z4270,Z818,Z818⟩,⟨Z1487,Z5265,Z1487,Z1487⟩,⟨Z2455,(R (R Z6730 u6 6) u70 70),Z2455,Z2455⟩,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3264,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z823,Z4306,Z823,Z823⟩,⟨Z1495,(R Z5294 u120 120),Z1495,Z1495⟩,⟨Z2469,Z6746,Z2469,Z2469⟩⟩,⟨⟨Z334,Z3433,Z334,Z334⟩,⟨Z1025,Z4722,Z1025,Z1025⟩,⟨(R u91 Z1586 91),Z5480,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2655,(R (R (R Z6926 u6 6) u70 70) u110 110),Z2655,Z2655⟩⟩,⟨⟨(R u91 Z548 91),Z3649,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1173,(R Z4948 u120 120),Z1173,Z1173⟩,⟨(R u101 Z1897 101),Z5724,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2863,(R (R Z7011 u6 6) u70 70),Z2863,Z2863⟩⟩,⟨⟨Z724,Z3892,Z724,Z724⟩,⟨Z1347,Z5115,Z1347,Z1347⟩,⟨(R u108 Z2261 108),(R (R Z6038 u6 6) u70 70),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3073 u44 44),Z7489,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3280,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z883,Z4442,Z883,Z883⟩,⟨Z1512,(R Z5359 u120 120),Z1512,Z1512⟩,⟨(R Z2537 u97 97),Z6817,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z399,Z3469,Z399,Z399⟩,⟨Z1044,(R (R Z4789 u8 8) u100 100),Z1044,Z1044⟩,⟨Z1630,Z5539,Z1630,Z1630⟩,⟨Z2675,(R (R Z6944 u6 6) u70 70),Z2675,Z2675⟩⟩,⟨⟨(R Z591 u44 44),Z3755,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1196,(R Z5020 u100 100),Z1196,Z1196⟩,⟨(R u101 Z1999 101),(R Z5760 u100 100),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2915 57),(R (R Z7033 u6 6) u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z757,(R (R Z4034 u8 8) u120 120),Z757,Z757⟩,⟨(R u91 Z1382 91),(R Z5138 u100 100),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u38 Z2340 38),(R (R (R Z6080 u6 6) u70 70) u110 110),(R u38 Z2340 38),(R u38 Z2340 38)⟩,⟨(R u121 Z3136 121),Z7665,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3312 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z930,Z4530,Z930,Z930⟩,⟨Z1533,Z5400,Z1533,Z1533⟩,⟨(R u98 Z2584 98),(R (R Z6887 u6 6) u70 70),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z462,Z3522,Z462,Z462⟩,⟨Z1097,(R Z4858 u8 8),Z1097,Z1097⟩,⟨Z1651,Z5606,Z1651,Z1651⟩,⟨(R u101 Z2742 101),(R (R Z6963 u6 6) u70 70),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3820,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1223,Z5066,Z1223,Z1223⟩,⟨(R u121 Z2100 121),(R Z5787 u100 100),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2943 121),Z7186,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z777,Z4126,Z777,Z777⟩,⟨(R u27 Z1399 27),Z5171,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2404 u39 39) u45 45),Z6166,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3181,Z7810,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z184,Z3351,Z184,Z184⟩,⟨(R u91 Z980 91),Z4638,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1549,Z5432,Z1549,Z1549⟩,⟨Z2632,(R (R Z6905 u6 6) u70 70),Z2632,Z2632⟩⟩,⟨⟨Z503,Z3589,Z503,Z503⟩,⟨Z1136,Z4908,Z1136,Z1136⟩,⟨(R (R Z1788 u33 33) u39 39),Z5661,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2813,(R (R Z6983 u6 6) u70 70),Z2813,Z2813⟩⟩,⟨⟨Z675,Z3863,Z675,Z675⟩,⟨(R Z1251 u120 120),Z5085,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2170,Z5854,Z2170,Z2170⟩,⟨(R u121 Z2976 121),Z7398,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z805,Z4202,Z805,Z805⟩,⟨Z1446,Z5201,Z1446,Z1446⟩,⟨Z2434,(R (R Z6717 u6 6) u70 70),Z2434,Z2434⟩,Z3219⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3268,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z827,(R Z4354 u120 120),Z827,Z827⟩,⟨Z1500,Z5314,Z1500,Z1500⟩,⟨(R u108 Z2479 108),Z6759,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨Z349,Z3441,Z349,Z349⟩,⟨Z1029,(R Z4751 u8 8),Z1029,Z1029⟩,⟨(R u91 Z1596 91),Z5491,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2659,(R (R Z6930 u6 6) u70 70),Z2659,Z2659⟩⟩,⟨⟨(R u91 Z557 91),Z3691,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1178,(R Z4962 u120 120),Z1178,Z1178⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5736,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2867,(R (R Z7015 u6 6) u70 70),Z2867,Z2867⟩⟩,⟨⟨Z739,(R Z3986 u8 8),Z739,Z739⟩,⟨Z1355,Z5119,Z1355,Z1355⟩,⟨(R u108 (R Z2270 u100 100) 108),(R (R Z6046 u6 6) u70 70),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R Z3077 u44 44),Z7541,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3284,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z904,Z4466,Z904,Z904⟩,⟨Z1516,Z5370,Z1516,Z1516⟩,⟨Z2568,Z6848,Z2568,Z2568⟩⟩,⟨⟨(R Z403 u70 70),Z3488,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R (R Z1068 u5 5) u53 53),(R Z4796 u8 8),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1635,Z5569,Z1635,Z1635⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z6948 u6 6) u70 70),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u108 Z600 108),Z3760,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1201,Z5041,Z1201,Z1201⟩,⟨Z2028,(R Z5772 u100 100),Z2028,Z2028⟩,⟨(R u57 Z2929 57),Z7038,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z761,Z4050,Z761,Z761⟩,⟨(R u91 Z1387 91),Z5143,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u38 Z2344 38),(R (R Z6088 u6 6) u70 70),(R u38 Z2344 38),(R u38 Z2344 38)⟩,⟨(R u121 Z3143 121),(R Z7770 u110 110),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3316 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z934,Z4546,Z934,Z934⟩,⟨Z1537,(R Z5404 u120 120),Z1537,Z1537⟩,⟨Z2589,(R (R Z6892 u6 6) u70 70),Z2589,Z2589⟩⟩,⟨⟨Z475,Z3539,Z475,Z475⟩,⟨Z1104,(R Z4886 u8 8),Z1104,Z1104⟩,⟨Z1655,(R Z5616 u100 100),Z1655,Z1655⟩,⟨Z2764,(R (R Z6968 u6 6) u70 70),Z2764,Z2764⟩⟩,⟨⟨Z647,Z3824,Z647,Z647⟩,⟨(R Z1227 u8 8),Z5072,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2112 u97 97),Z5816,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2947 57),Z7239,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z783,Z4142,Z783,Z783⟩,⟨(R u27 Z1403 27),Z5176,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2414,Z6480,Z2414,Z2414⟩,⟨Z3193,Z7814,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3357,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1001,Z4654,Z1001,Z1001⟩,⟨Z1553,Z5442,Z1553,Z1553⟩,⟨Z2641,(R (R (R Z6911 u6 6) u70 70) u110 110),Z2641,Z2641⟩⟩,⟨⟨Z507,Z3601,Z507,Z507⟩,⟨(R Z1145 u70 70),(R Z4917 u120 120),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R (R Z1814 u97 97) u100 100),Z5690,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R Z6988 u6 6) u70 70),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z684,Z3870,Z684,Z684⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5090,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2198 108),(R Z5869 u120 120),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2980 121),Z7453,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z809,Z4226,Z809,Z809⟩,⟨Z1470,Z5215,Z1470,Z1470⟩,⟨Z2439,(R (R Z6722 u6 6) u70 70),Z2439,Z2439⟩,Z3240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3272,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z833 1),Z4378,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1504,(R Z5323 u120 120),Z1504,Z1504⟩,⟨Z2488,Z6795,Z2488,Z2488⟩⟩,⟨⟨Z385,Z3447,Z385,Z385⟩,⟨Z1034,(R Z4757 u8 8),Z1034,Z1034⟩,⟨Z1620,(R Z5503 u120 120),Z1620,Z1620⟩,⟨Z2663,(R (R Z6934 u6 6) u70 70),Z2663,Z2663⟩⟩,⟨⟨Z567,Z3713,Z567,Z567⟩,⟨Z1183,Z4976,Z1183,Z1183⟩,⟨(R u101 Z1985 101),Z5742,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2872,(R (R (R Z7025 u6 6) u70 70) u110 110),Z2872,Z2872⟩⟩,⟨⟨Z747,(R Z4002 u8 8),Z747,Z747⟩,⟨(R u27 Z1363 27),(R Z5123 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R (R Z6056 u6 6) u70 70),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u108 Z3097 108),Z7573,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3293,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z908,(R Z4498 u120 120),Z908,Z908⟩,⟨Z1520,(R Z5376 u100 100),Z1520,Z1520⟩,⟨Z2574,(R Z6869 u110 110),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z434 65),Z3506,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1083,(R (R Z4822 u8 8) u120 120),Z1083,Z1083⟩,⟨Z1643,(R Z5583 u120 120),Z1643,Z1643⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z6954 u6 6) u70 70),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z608,Z3767,Z608,Z608⟩,⟨Z1206,Z5054,Z1206,Z1206⟩,⟨(R (R Z2059 u100 100) u102 102),(R Z5778 u100 100),(R (R Z2059 u100 100) u102 102),(R (R Z2059 u100 100) u102 102)⟩,⟨(R u121 Z2933 121),Z7103,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z768,Z4078,Z768,Z768⟩,⟨(R u91 Z1391 91),Z5147,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u38 Z2349 38),(R (R Z6096 u6 6) u70 70),(R u38 Z2349 38),(R u38 Z2349 38)⟩,⟨Z3155,(R Z7782 u110 110),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z161,Z3321,Z161,Z161⟩,⟨(R u27 Z954 27),(R Z4578 u100 100),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1541,(R Z5412 u120 120),Z1541,Z1541⟩,⟨Z2616,(R (R Z6897 u6 6) u70 70),Z2616,Z2616⟩⟩,⟨⟨Z484,Z3550,Z484,Z484⟩,⟨Z1113,(R (R Z4898 u8 8) u120 120),Z1113,Z1113⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R Z5643 u120 120),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨Z2797,(R (R Z6973 u6 6) u70 70),Z2797,Z2797⟩⟩,⟨⟨Z665,Z3830,Z665,Z665⟩,⟨Z1233,Z5076,Z1233,Z1233⟩,⟨(R (R Z2141 u34 34) u44 44),(R Z5843 u120 120),(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,⟨(R u57 Z2951 57),Z7267,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z793,Z4158,Z793,Z793⟩,⟨(R u91 Z1423 91),(R Z5183 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2424,Z6624,Z2424,Z2424⟩,⟨(R Z3205 u110 110),(R Z7838 u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3385,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1011,Z4670,Z1011,Z1011⟩,⟨(R u27 Z1564 27),Z5455,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2646,(R (R Z6915 u6 6) u70 70),Z2646,Z2646⟩⟩,⟨⟨Z511,Z3615,Z511,Z511⟩,⟨Z1151,Z4926,Z1151,Z1151⟩,⟨Z1825,(R Z5704 u120 120),Z1825,Z1825⟩,⟨(R Z2853 u120 120),(R (R Z7001 u6 6) u70 70),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z697 u6 6),Z3879,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5096,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2205 108),(R (R Z5954 u6 6) u70 70),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7464,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z814,Z4250,Z814,Z814⟩,⟨Z1481,Z5251,Z1481,Z1481⟩,⟨Z2449,(R (R Z6727 u6 6) u70 70),Z2449,Z2449⟩,Z3251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3276,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z866 65),Z4414,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1508,Z5333,Z1508,Z1508⟩,⟨(R u121 Z2519 121),Z6806,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z389,Z3460,Z389,Z389⟩,⟨Z1039,(R Z4767 u8 8),Z1039,Z1039⟩,⟨Z1626,Z5507,Z1626,Z1626⟩,⟨Z2667,(R (R (R Z6940 u6 6) u70 70) u110 110),Z2667,Z2667⟩⟩,⟨⟨(R Z587 u44 44),Z3743,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1190,(R Z5008 u120 120),Z1190,Z1190⟩,⟨(R u101 Z1995 101),(R Z5749 u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2878,(R (R Z7029 u6 6) u70 70),Z2878,Z2878⟩⟩,⟨⟨Z752,(R Z4018 u8 8),Z752,Z752⟩,⟨(R u91 Z1378 91),Z5127,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),(R (R Z6070 u6 6) u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3112 57),Z7607,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3303,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z922,(R Z4514 u100 100),Z922,Z922⟩,⟨Z1529,(R Z5381 u100 100),Z1529,Z1529⟩,⟨Z2580,Z6883,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z450 65),Z3515,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1093,(R Z4852 u8 8),Z1093,Z1093⟩,⟨Z1647,Z5596,Z1647,Z1647⟩,⟨(R u101 Z2734 101),(R (R Z6958 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z612,Z3794,Z612,Z612⟩,⟨Z1214,Z5058,Z1214,Z1214⟩,⟨Z2064,(R (R Z5783 u100 100) u120 120),Z2064,Z2064⟩,⟨(R u121 Z2939 121),Z7168,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z773,Z4110,Z773,Z773⟩,⟨(R u27 Z1395 27),(R Z5154 u100 100),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2389,Z6138,Z2389,Z2389⟩,⟨Z3173,(R Z7805 u110 110),Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z165,Z3335,Z165,Z165⟩,⟨(R u91 Z970 91),Z4610,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1545,Z5416,Z1545,Z1545⟩,⟨Z2624,(R (R Z6901 u6 6) u70 70),Z2624,Z2624⟩⟩,⟨⟨Z495,Z3569,Z495,Z495⟩,⟨Z1126,(R Z4902 u8 8),Z1126,Z1126⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5651,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R Z2804 u102 102),(R (R Z6978 u6 6) u70 70),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z670,Z3859,Z670,Z670⟩,⟨Z1241,Z5080,Z1241,Z1241⟩,⟨(R u108 (R u98 Z2157 98) 108),Z5850,(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,⟨(R u57 Z2956 57),Z7320,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4178,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1427 91),(R Z5189 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2430,(R (R Z6713 u6 6) u70 70),Z2430,Z2430⟩,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3412,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1016,Z4698,Z1016,Z1016⟩,⟨(R u27 Z1572 27),Z5462,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2651,(R (R Z6920 u6 6) u70 70),Z2651,Z2651⟩⟩,⟨⟨(R u27 Z531 27),Z3620,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1158,Z4935,Z1158,Z1158⟩,⟨(R (R Z1840 u34 34) u44 44),(R Z5715 u100 100),(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨(R Z2857 u120 120),(R (R Z7006 u6 6) u70 70),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z3887,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1329,Z5101,Z1329,Z1329⟩,⟨(R u108 Z2253 108),(R (R Z6030 u6 6) u70 70),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7477 u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z819,Z4278,Z819,Z819⟩,⟨Z1488,Z5267,Z1488,Z1488⟩,⟨(R Z2460 u44 44),Z6731,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3265,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z824,Z4310,Z824,Z824⟩,⟨Z1496,Z5295,Z1496,Z1496⟩,⟨Z2470,Z6747,Z2470,Z2470⟩⟩,⟨⟨Z336,Z3434,Z336,Z336⟩,⟨Z1026,Z4726,Z1026,Z1026⟩,⟨(R u91 Z1590 91),Z5481,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2656,(R (R Z6927 u6 6) u70 70),Z2656,Z2656⟩⟩,⟨⟨(R u91 Z550 91),Z3651,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1175,Z4951,Z1175,Z1175⟩,⟨(R u101 Z1901 101),(R Z5728 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2864,(R (R Z7012 u6 6) u70 70),Z2864,Z2864⟩⟩,⟨⟨Z726,(R Z3974 u8 8),Z726,Z726⟩,⟨Z1351,Z5116,Z1351,Z1351⟩,⟨(R u108 Z2262 108),(R (R Z6040 u6 6) u70 70),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3074,Z7499,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3281,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z894,(R Z4454 u120 120),Z894,Z894⟩,⟨Z1513,(R Z5363 u100 100),Z1513,Z1513⟩,⟨Z2541,Z6821,Z2541,Z2541⟩⟩,⟨⟨(R Z400 u70 70),Z3470,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z4793 u8 8),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1631,(R Z5550 u100 100),Z1631,Z1631⟩,⟨Z2677,(R (R Z6945 u6 6) u70 70),Z2677,Z2677⟩⟩,⟨⟨(R u108 Z595 108),Z3756,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1197,(R Z5038 u120 120),Z1197,Z1197⟩,⟨(R u101 Z2000 101),(R Z5767 u100 100),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2917 57),(R (R Z7034 u6 6) u70 70),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z758,(R Z4038 u8 8),Z758,Z758⟩,⟨(R u91 Z1383 91),Z5140,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2341,(R (R Z6082 u6 6) u70 70),Z2341,Z2341⟩,⟨(R u121 Z3137 121),Z7682,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3313,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z931,Z4534,Z931,Z931⟩,⟨Z1534,Z5401,Z1534,Z1534⟩,⟨Z2585,(R (R Z6888 u6 6) u70 70),Z2585,Z2585⟩⟩,⟨⟨Z465,Z3524,Z465,Z465⟩,⟨Z1099,(R (R (R Z4864 u8 8) u100 100) u120 120),Z1099,Z1099⟩,⟨Z1652,Z5607,Z1652,Z1652⟩,⟨(R u101 Z2745 101),(R (R (R Z6965 u6 6) u70 70) u110 110),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3821,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R Z1224 u8 8),Z5068,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u121 Z2102 121),(R Z5788 u100 100),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2944 121),Z7190,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z778,Z4130,Z778,Z778⟩,⟨(R u27 Z1400 27),Z5173,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2406 u39 39) u45 45),Z6308,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3182,Z7811,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z188,Z3352,Z188,Z188⟩,⟨(R u91 Z982 91),Z4642,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1550,Z5436,Z1550,Z1550⟩,⟨Z2633,(R (R Z6906 u6 6) u70 70),Z2633,Z2633⟩⟩,⟨⟨Z504,Z3591,Z504,Z504⟩,⟨Z1139,Z4910,Z1139,Z1139⟩,⟨(R (R Z1791 u33 33) u39 39),Z5662,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2815,(R (R Z6984 u6 6) u70 70),Z2815,Z2815⟩⟩,⟨⟨Z678,Z3864,Z678,Z678⟩,⟨(R Z1252 u120 120),Z5086,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2193 u44 44),(R Z5857 u120 120),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2977 121),Z7408,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z806,Z4210,Z806,Z806⟩,⟨Z1447,(R Z5204 u120 120),Z1447,Z1447⟩,⟨Z2435,(R (R Z6718 u6 6) u70 70),Z2435,Z2435⟩,Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3269,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z828,Z4358,Z828,Z828⟩,⟨Z1501,Z5315,Z1501,Z1501⟩,⟨(R u108 Z2480 108),Z6766,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨Z350,Z3443,Z350,Z350⟩,⟨Z1031,(R Z4752 u8 8),Z1031,Z1031⟩,⟨(R u91 Z1597 91),Z5492,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2660,(R (R Z6931 u6 6) u70 70),Z2660,Z2660⟩⟩,⟨⟨(R u91 Z558 91),Z3692,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1180,Z4964,Z1180,Z1180⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5737,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2868,(R (R (R Z7022 u6 6) u70 70) u110 110),Z2868,Z2868⟩⟩,⟨⟨Z742,(R Z3990 u8 8),Z742,Z742⟩,⟨Z1356,Z5120,Z1356,Z1356⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z6048 u6 6) u70 70),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u108 Z3092 108),Z7543,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3285,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z905,Z4470,Z905,Z905⟩,⟨Z1517,Z5371,Z1517,Z1517⟩,⟨(R u98 Z2570 98),Z6852,(R u98 Z2570 98),(R u98 Z2570 98)⟩⟩,⟨⟨(R Z405 u70 70),Z3489,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1070,(R Z4800 u8 8),Z1070,Z1070⟩,⟨Z1640,Z5571,Z1640,Z1640⟩,⟨(R Z2695 u120 120),(R (R Z6950 u6 6) u70 70),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u108 Z604 108),Z3762,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1202,(R Z5051 u120 120),Z1202,Z1202⟩,⟨(R (R Z2036 u8 8) u39 39),(R Z5773 u100 100),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R u121 Z2930 121),Z7056,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z764,Z4058,Z764,Z764⟩,⟨(R u91 Z1388 91),(R Z5144 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2345,(R (R Z6090 u6 6) u70 70),Z2345,Z2345⟩,⟨(R u121 Z3144 121),Z7771,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3317,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z935,Z4550,Z935,Z935⟩,⟨Z1538,Z5405,Z1538,Z1538⟩,⟨Z2594,(R (R Z6893 u6 6) u70 70),Z2594,Z2594⟩⟩,⟨⟨Z478,Z3545,Z478,Z478⟩,⟨Z1106,(R Z4887 u8 8),Z1106,Z1106⟩,⟨Z1656,(R Z5634 u120 120),Z1656,Z1656⟩,⟨Z2766,(R (R Z6969 u6 6) u70 70),Z2766,Z2766⟩⟩,⟨⟨Z654,Z3825,Z654,Z654⟩,⟨Z1229,Z5073,Z1229,Z1229⟩,⟨Z2117,(R Z5819 u120 120),Z2117,Z2117⟩,⟨(R u57 Z2948 57),Z7240,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z784,Z4146,Z784,Z784⟩,⟨(R u27 Z1404 27),Z5177,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2416,Z6572,Z2416,Z2416⟩,⟨Z3195,Z7815,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3359,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1002,(R Z4658 u120 120),Z1002,Z1002⟩,⟨(R u27 Z1554 27),Z5443,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2642,(R (R Z6912 u6 6) u70 70),Z2642,Z2642⟩⟩,⟨⟨Z508,Z3602,Z508,Z508⟩,⟨(R Z1146 u70 70),Z4919,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5692,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R Z2831 u39 39),(R (R Z6989 u6 6) u70 70),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z687,Z3873,Z687,Z687⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5091,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2200 108),(R Z5870 u120 120),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2981 121),Z7457,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z811,(R Z4238 u120 120),Z811,Z811⟩,⟨Z1475,(R Z5218 u120 120),Z1475,Z1475⟩,⟨Z2443,(R (R Z6723 u6 6) u70 70),Z2443,Z2443⟩,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3273,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z836 1),Z4394,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1505,Z5324,Z1505,Z1505⟩,⟨(R u57 Z2490 57),Z6798,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z386,Z3449,Z386,Z386⟩,⟨Z1036,(R Z4761 u8 8),Z1036,Z1036⟩,⟨Z1621,(R Z5504 u120 120),Z1621,Z1621⟩,⟨Z2664,(R (R Z6935 u6 6) u70 70),Z2664,Z2664⟩⟩,⟨⟨Z570,Z3716,Z570,Z570⟩,⟨Z1184,Z4984,Z1184,Z1184⟩,⟨(R u101 Z1986 101),(R Z5743 u120 120),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2874,(R (R (R Z7026 u6 6) u70 70) u110 110),Z2874,Z2874⟩⟩,⟨⟨Z748,(R Z4006 u8 8),Z748,Z748⟩,⟨(R u27 Z1365 27),Z5124,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R Z6066 u6 6) u70 70),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u108 Z3098 108),Z7575,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3294,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z909,Z4502,Z909,Z909⟩,⟨Z1525,(R Z5377 u100 100),Z1525,Z1525⟩,⟨(R u98 Z2577 98),Z6876,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R u65 Z437 65),Z3508,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1089,(R (R Z4828 u8 8) u100 100),Z1089,Z1089⟩,⟨Z1644,Z5585,Z1644,Z1644⟩,⟨(R (R Z2699 u100 100) u120 120),(R (R Z6955 u6 6) u70 70),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u108 Z609 108),Z3780,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1208,Z5055,Z1208,Z1208⟩,⟨(R (R (R Z2060 u100 100) u102 102) u120 120),(R (R Z5779 u100 100) u120 120),(R (R (R Z2060 u100 100) u102 102) u120 120),(R (R (R Z2060 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z2934 121),Z7110,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z770,Z4086,Z770,Z770⟩,⟨(R u91 Z1392 91),(R Z5150 u100 100),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2352 u45 45),(R (R Z6098 u6 6) u70 70),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3158,(R Z7786 u110 110),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3326,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z959,(R Z4582 u100 100),Z959,Z959⟩,⟨Z1542,(R Z5413 u120 120),Z1542,Z1542⟩,⟨Z2619,(R (R Z6898 u6 6) u70 70),Z2619,Z2619⟩⟩,⟨⟨Z485,Z3551,Z485,Z485⟩,⟨Z1122,(R (R Z4899 u8 8) u120 120),Z1122,Z1122⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R Z5647 u120 120),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6974 u6 6) u70 70),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z666,Z3835,Z666,Z666⟩,⟨Z1235,Z5077,Z1235,Z1235⟩,⟨(R u108 (R u98 Z2145 98) 108),(R Z5847 u120 120),(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,⟨(R u57 Z2952 57),Z7270,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z796,Z4162,Z796,Z796⟩,⟨(R u91 Z1424 91),Z5184,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2427,(R Z6658 u110 110),Z2427,Z2427⟩,Z3206⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z3386,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1012,(R Z4678 u120 120),Z1012,Z1012⟩,⟨(R u27 Z1565 27),Z5457,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2647,(R (R Z6916 u6 6) u70 70),Z2647,Z2647⟩⟩,⟨⟨Z512,Z3616,Z512,Z512⟩,⟨Z1152,Z4930,Z1152,Z1152⟩,⟨Z1828,(R Z5710 u100 100),Z1828,Z1828⟩,⟨(R Z2854 u120 120),(R (R (R Z7003 u6 6) u70 70) u110 110),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z698,Z3880,Z698,Z698⟩,⟨Z1307,(R Z5098 u120 120),Z1307,Z1307⟩,⟨Z2222,(R (R Z5956 u6 6) u70 70),Z2222,Z2222⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7466,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z816,Z4258,Z816,Z816⟩,⟨Z1482,Z5255,Z1482,Z1482⟩,⟨Z2450,(R (R Z6728 u6 6) u70 70),Z2450,Z2450⟩,Z3252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3277,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z868 65),Z4418,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1509,Z5338,Z1509,Z1509⟩,⟨(R u121 Z2525 121),Z6810,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z396,Z3463,Z396,Z396⟩,⟨Z1040,(R Z4784 u8 8),Z1040,Z1040⟩,⟨Z1627,Z5508,Z1627,Z1627⟩,⟨Z2670,(R (R Z6941 u6 6) u70 70),Z2670,Z2670⟩⟩,⟨⟨(R Z588 u44 44),Z3750,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1193,Z5009,Z1193,Z1193⟩,⟨(R u101 Z1996 101),Z5750,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2879,(R (R Z7030 u6 6) u70 70),Z2879,Z2879⟩⟩,⟨⟨Z753,(R Z4022 u8 8),Z753,Z753⟩,⟨(R u91 Z1379 91),Z5131,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),(R (R Z6071 u6 6) u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3118 57),Z7628,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3306,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z924,Z4518,Z924,Z924⟩,⟨Z1530,Z5383,Z1530,Z1530⟩,⟨(R u98 Z2581 98),(R (R Z6884 u6 6) u70 70),(R u98 Z2581 98),(R u98 Z2581 98)⟩⟩,⟨⟨Z455,Z3517,Z455,Z455⟩,⟨Z1094,(R (R Z4855 u8 8) u120 120),Z1094,Z1094⟩,⟨Z1648,(R Z5598 u100 100),Z1648,Z1648⟩,⟨(R u101 Z2736 101),(R (R Z6959 u6 6) u70 70),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z618,Z3799,Z618,Z618⟩,⟨Z1216,Z5059,Z1216,Z1216⟩,⟨(R u57 Z2067 57),(R (R Z5784 u100 100) u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2940 121),Z7173,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z774,Z4114,Z774,Z774⟩,⟨(R u27 Z1396 27),(R Z5155 u100 100),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2392,(R Z6146 u110 110),Z2392,Z2392⟩,⟨Z3174,(R Z7806 u110 110),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3337,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z971 91),Z4618,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1546,Z5417,Z1546,Z1546⟩,⟨Z2626,(R (R Z6902 u6 6) u70 70),Z2626,Z2626⟩⟩,⟨⟨Z497,Z3570,Z497,Z497⟩,⟨Z1128,Z4905,Z1128,Z1128⟩,⟨Z1765,Z5656,Z1765,Z1765⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z6979 u6 6) u70 70),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z671,Z3860,Z671,Z671⟩,⟨Z1244,Z5081,Z1244,Z1244⟩,⟨(R u108 (R u98 Z2158 98) 108),Z5851,(R u108 (R u98 Z2158 98) 108),(R u108 (R u98 Z2158 98) 108)⟩,⟨(R u121 Z2973 121),Z7321,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4182,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1428 91),Z5190,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2431,(R (R Z6714 u6 6) u70 70),Z2431,Z2431⟩,(R Z3210 u110 110)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3413,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1018,(R Z4710 u120 120),Z1018,Z1018⟩,⟨(R u91 Z1580 91),Z5463,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2652,(R (R Z6921 u6 6) u70 70),Z2652,Z2652⟩⟩,⟨⟨(R u91 Z541 91),Z3642,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1164,(R Z4942 u100 100),Z1164,Z1164⟩,⟨(R (R Z1844 u34 34) u44 44),(R Z5716 u100 100),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨Z2858,(R (R Z7007 u6 6) u70 70),Z2858,Z2858⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z3888,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1330,Z5102,Z1330,Z1330⟩,⟨(R u108 Z2255 108),(R (R Z6032 u6 6) u70 70),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7478 u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z820,Z4286,Z820,Z820⟩,⟨Z1489,(R Z5270 u100 100),Z1489,Z1489⟩,⟨(R u108 Z2466 108),Z6740,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3266,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z825,Z4326,Z825,Z825⟩,⟨Z1498,(R Z5303 u120 120),Z1498,Z1498⟩,⟨Z2471,Z6748,Z2471,Z2471⟩⟩,⟨⟨Z347,Z3436,Z347,Z347⟩,⟨Z1027,Z4730,Z1027,Z1027⟩,⟨(R u91 Z1591 91),Z5487,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2657,(R (R Z6928 u6 6) u70 70),Z2657,Z2657⟩⟩,⟨⟨(R u91 Z554 91),Z3656,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1176,Z4959,Z1176,Z1176⟩,⟨(R u101 Z1902 101),(R Z5734 u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2865,(R (R Z7013 u6 6) u70 70),Z2865,Z2865⟩⟩,⟨⟨Z728,(R Z3978 u8 8),Z728,Z728⟩,⟨Z1352,(R Z5117 u100 100),Z1352,Z1352⟩,⟨(R u108 Z2265 108),(R (R Z6042 u6 6) u70 70),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3075 u44 44),Z7504,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3282,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z898,Z4458,Z898,Z898⟩,⟨Z1514,Z5366,Z1514,Z1514⟩,⟨Z2556,Z6831,Z2556,Z2556⟩⟩,⟨⟨(R Z401 u70 70),Z3471,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R (R Z1066 u5 5) u53 53),(R Z4794 u8 8),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1632,Z5567,Z1632,Z1632⟩,⟨Z2682,(R (R Z6946 u6 6) u70 70),Z2682,Z2682⟩⟩,⟨⟨Z596,Z3757,Z596,Z596⟩,⟨Z1198,Z5039,Z1198,Z1198⟩,⟨Z2009,(R (R Z5770 u100 100) u120 120),Z2009,Z2009⟩,⟨(R u57 Z2924 57),(R (R Z7035 u6 6) u70 70),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z759,(R Z4042 u8 8),Z759,Z759⟩,⟨(R u91 Z1384 91),Z5141,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2342,(R (R Z6084 u6 6) u70 70),Z2342,Z2342⟩,⟨(R u121 Z3138 121),Z7683,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3314 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z932,(R Z4538 u120 120),Z932,Z932⟩,⟨Z1535,Z5402,Z1535,Z1535⟩,⟨(R u98 Z2586 98),(R (R Z6889 u6 6) u70 70),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨Z471,Z3525,Z471,Z471⟩,⟨Z1100,(R (R Z4867 u8 8) u100 100),Z1100,Z1100⟩,⟨Z1653,(R Z5610 u100 100),Z1653,Z1653⟩,⟨(R u101 Z2746 101),(R (R Z6966 u6 6) u70 70),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3822,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R Z1225 u8 8),(R Z5069 u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u121 Z2106 121),(R Z5812 u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2945 121),Z7197,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z780,Z4134,Z780,Z780⟩,⟨(R u27 Z1401 27),(R Z5174 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2407 u39 39),Z6336,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3184,Z7812,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3353,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z985,Z4646,Z985,Z985⟩,⟨Z1551,Z5440,Z1551,Z1551⟩,⟨Z2636,(R (R Z6908 u6 6) u70 70),Z2636,Z2636⟩⟩,⟨⟨Z505,Z3595,Z505,Z505⟩,⟨(R Z1142 u70 70),Z4912,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z5671 u100 100),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R (R Z2827 u39 39) u53 53),(R (R (R Z6986 u6 6) u70 70) u110 110),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z681,Z3866,Z681,Z681⟩,⟨(R Z1253 u120 120),Z5087,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2194 u44 44),(R Z5863 u120 120),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2978 121),(R Z7417 u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z807,(R Z4214 u100 100),Z807,Z807⟩,⟨Z1455,Z5208,Z1455,Z1455⟩,⟨Z2437,(R (R Z6719 u6 6) u70 70),Z2437,Z2437⟩,Z3234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3270,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z829,Z4362,Z829,Z829⟩,⟨Z1502,Z5316,Z1502,Z1502⟩,⟨Z2481,Z6771,Z2481,Z2481⟩⟩,⟨⟨Z352,Z3445,Z352,Z352⟩,⟨Z1032,(R Z4753 u8 8),Z1032,Z1032⟩,⟨(R u91 Z1598 91),Z5493,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2661,(R (R Z6932 u6 6) u70 70),Z2661,Z2661⟩⟩,⟨⟨Z560,Z3696,Z560,Z560⟩,⟨Z1181,Z4965,Z1181,Z1181⟩,⟨(R u38 (R u37 Z1908 37) 38),(R Z5739 u120 120),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2869,(R (R (R Z7023 u6 6) u70 70) u110 110),Z2869,Z2869⟩⟩,⟨⟨Z745,(R Z3994 u8 8),Z745,Z745⟩,⟨Z1357,Z5121,Z1357,Z1357⟩,⟨(R u108 Z2272 108),(R (R Z6050 u6 6) u70 70),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3095 108),(R Z7555 u110 110),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3288,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z906,Z4482,Z906,Z906⟩,⟨Z1518,Z5372,Z1518,Z1518⟩,⟨Z2571,Z6859,Z2571,Z2571⟩⟩,⟨⟨Z406,Z3491,Z406,Z406⟩,⟨Z1077,(R Z4806 u8 8),Z1077,Z1077⟩,⟨Z1641,(R Z5577 u120 120),Z1641,Z1641⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R Z6951 u6 6) u70 70),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u108 Z606 108),Z3763,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1203,(R Z5052 u120 120),Z1203,Z1203⟩,⟨Z2046,(R (R Z5775 u100 100) u120 120),Z2046,Z2046⟩,⟨(R u121 Z2931 121),(R Z7076 u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z765,Z4062,Z765,Z765⟩,⟨(R u91 Z1389 91),Z5145,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u38 Z2346 38),(R (R Z6092 u6 6) u70 70),(R u38 Z2346 38),(R u38 Z2346 38)⟩,⟨(R u121 Z3149 121),Z7773,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3319,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z941 27),(R Z4562 u100 100),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1539,(R Z5408 u120 120),Z1539,Z1539⟩,⟨Z2595,(R (R (R Z6895 u6 6) u70 70) u110 110),Z2595,Z2595⟩⟩,⟨⟨Z481,Z3546,Z481,Z481⟩,⟨Z1108,(R Z4888 u8 8),Z1108,Z1108⟩,⟨Z1657,Z5635,Z1657,Z1657⟩,⟨Z2768,(R (R Z6970 u6 6) u70 70),Z2768,Z2768⟩⟩,⟨⟨Z660,Z3826,Z660,Z660⟩,⟨Z1230,Z5074,Z1230,Z1230⟩,⟨(R (R Z2138 u34 34) u44 44),(R Z5834 u120 120),(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨(R u57 Z2949 57),Z7244,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z787,(R Z4150 u100 100),Z787,Z787⟩,⟨(R u91 Z1421 91),(R Z5179 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2418,(R Z6606 u110 110),Z2418,Z2418⟩,⟨Z3199,Z7817,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3382,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1005,Z4662,Z1005,Z1005⟩,⟨(R u27 Z1558 27),Z5447,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2644,(R (R Z6913 u6 6) u70 70),Z2644,Z2644⟩⟩,⟨⟨Z509,Z3604,Z509,Z509⟩,⟨(R Z1147 u70 70),Z4921,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1817 u97 97),(R Z5702 u120 120),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2845,(R (R Z6990 u6 6) u70 70),Z2845,Z2845⟩⟩,⟨⟨Z690,Z3874,Z690,Z690⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5092 u100 100),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2201 108),(R Z5871 u120 120),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2982 121),(R Z7462 u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z812,Z4242,Z812,Z812⟩,⟨Z1476,Z5221,Z1476,Z1476⟩,⟨Z2444,(R (R (R Z6725 u6 6) u70 70) u110 110),Z2444,Z2444⟩,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3274,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z840 1),(R Z4406 u120 120),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1506,Z5325,Z1506,Z1506⟩,⟨(R (R Z2511 u33 33) u53 53),Z6802,(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩⟩,⟨⟨Z387,Z3452,Z387,Z387⟩,⟨Z1037,(R Z4765 u8 8),Z1037,Z1037⟩,⟨Z1622,(R Z5505 u120 120),Z1622,Z1622⟩,⟨Z2665,(R (R Z6937 u6 6) u70 70),Z2665,Z2665⟩⟩,⟨⟨Z576,Z3718,Z576,Z576⟩,⟨Z1186,Z4995,Z1186,Z1186⟩,⟨(R u101 Z1987 101),(R Z5747 u120 120),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2876,(R (R Z7027 u6 6) u70 70),Z2876,Z2876⟩⟩,⟨⟨Z749,(R (R Z4010 u8 8) u100 100),Z749,Z749⟩,⟨(R u27 Z1372 27),Z5125,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2313 101),(R (R Z6068 u6 6) u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3100,Z7576,Z3100,Z3100⟩⟩⟩,⟨⟨⟨Z88,Z3300,Z88,Z88⟩,⟨Z914,Z4506,Z914,Z914⟩,⟨Z1526,(R (R Z5378 u100 100) u120 120),Z1526,Z1526⟩,⟨Z2578,Z6879,Z2578,Z2578⟩⟩,⟨⟨(R u65 Z443 65),Z3510,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1091,(R Z4831 u8 8),Z1091,Z1091⟩,⟨Z1645,Z5587,Z1645,Z1645⟩,⟨(R u101 Z2729 101),(R (R Z6956 u6 6) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u108 Z610 108),Z3784,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1210,Z5056,Z1210,Z1210⟩,⟨(R (R Z2061 u102 102) u120 120),(R Z5780 u100 100),(R (R Z2061 u102 102) u120 120),(R (R Z2061 u102 102) u120 120)⟩,⟨(R u121 Z2935 121),Z7113,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z771,Z4094,Z771,Z771⟩,⟨(R u91 Z1393 91),(R Z5152 u100 100),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,(R (R Z6100 u6 6) u70 70),Z2382,Z2382⟩,⟨Z3170,(R Z7803 u110 110),Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3331,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z964 91),(R Z4586 u100 100),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1543,(R Z5414 u120 120),Z1543,Z1543⟩,⟨Z2621,(R (R Z6899 u6 6) u70 70),Z2621,Z2621⟩⟩,⟨⟨Z491,Z3563,Z491,Z491⟩,⟨Z1123,(R (R Z4900 u8 8) u120 120),Z1123,Z1123⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R Z5648 u120 120),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R (R Z6976 u6 6) u70 70) u110 110),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z668,Z3854,Z668,Z668⟩,⟨Z1238,(R Z5078 u100 100),Z1238,Z1238⟩,⟨(R u108 Z2147 108),(R Z5848 u120 120),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2953 57),Z7303,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4170,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1425 91),(R Z5187 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2428,(R Z6668 u110 110),Z2428,Z2428⟩,(R Z3207 u110 110)⟩⟩,⟨⟨⟨Z300,Z3388,Z300,Z300⟩,⟨Z1013,Z4682,Z1013,Z1013⟩,⟨(R u27 Z1566 27),(R Z5460 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2648,(R (R Z6917 u6 6) u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u27 Z518 27),Z3618,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1155,Z4931,Z1155,Z1155⟩,⟨Z1837,(R (R Z5713 u100 100) u120 120),Z1837,Z1837⟩,⟨(R Z2855 u120 120),(R (R Z7004 u6 6) u70 70),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z700,Z3881,Z700,Z700⟩,⟨Z1324,Z5099,Z1324,Z1324⟩,⟨(R u108 Z2250 108),Z5998,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7467,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z817,Z4262,Z817,Z817⟩,⟨Z1483,Z5261,Z1483,Z1483⟩,⟨Z2451,(R (R Z6729 u6 6) u70 70),Z2451,Z2451⟩,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3278,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z875 65),Z4426,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1510,Z5345,Z1510,Z1510⟩,⟨(R u121 Z2529 121),Z6813,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z397,Z3465,Z397,Z397⟩,⟨Z1041,(R Z4785 u8 8),Z1041,Z1041⟩,⟨Z1628,Z5535,Z1628,Z1628⟩,⟨Z2672,(R (R Z6942 u6 6) u70 70),Z2672,Z2672⟩⟩,⟨⟨(R Z589 u44 44),Z3752,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1194,Z5010,Z1194,Z1194⟩,⟨(R u101 Z1997 101),Z5751,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2882,(R (R Z7031 u6 6) u70 70),Z2882,Z2882⟩⟩,⟨⟨Z754,(R Z4026 u8 8),Z754,Z754⟩,⟨(R u91 Z1380 91),(R Z5134 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),(R (R Z6072 u6 6) u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3129 u45 45) u53 53),(R Z7661 u110 110),(R (R Z3129 u45 45) u53 53),(R (R Z3129 u45 45) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3309,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z926,Z4522,Z926,Z926⟩,⟨Z1531,Z5388,Z1531,Z1531⟩,⟨Z2582,(R (R Z6885 u6 6) u70 70),Z2582,Z2582⟩⟩,⟨⟨Z459,Z3519,Z459,Z459⟩,⟨Z1095,(R Z4856 u8 8),Z1095,Z1095⟩,⟨Z1649,(R Z5604 u120 120),Z1649,Z1649⟩,⟨(R u101 Z2738 101),(R (R Z6960 u6 6) u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z621,Z3800,Z621,Z621⟩,⟨Z1219,Z5061,Z1219,Z1219⟩,⟨(R u121 Z2093 121),(R (R Z5785 u100 100) u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2941 121),Z7174,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z775,Z4118,Z775,Z775⟩,⟨(R u27 Z1397 27),(R Z5156 u100 100),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2401,Z6150,Z2401,Z2401⟩,⟨Z3178,(R Z7807 u110 110),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3339,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z977 91),Z4622,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1547,Z5420,Z1547,Z1547⟩,⟨Z2627,(R (R Z6903 u6 6) u70 70),Z2627,Z2627⟩⟩,⟨⟨Z498,Z3572,Z498,Z498⟩,⟨Z1130,Z4906,Z1130,Z1130⟩,⟨Z1773,(R Z5659 u120 120),Z1773,Z1773⟩,⟨Z2806,(R (R Z6980 u6 6) u70 70),Z2806,Z2806⟩⟩,⟨⟨Z672,Z3861,Z672,Z672⟩,⟨(R Z1249 u120 120),Z5083,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2159 108),Z5852,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2974 121),Z7338,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4186,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1429 91),Z5191,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2432,(R (R Z6715 u6 6) u70 70),Z2432,Z2432⟩,Z3211⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z3415,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1021,(R Z4714 u120 120),Z1021,Z1021⟩,⟨(R u91 Z1584 91),(R Z5472 u100 100),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2653,(R (R Z6923 u6 6) u70 70),Z2653,Z2653⟩⟩,⟨⟨(R u91 Z544 91),Z3644,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1169,Z4945,Z1169,Z1169⟩,⟨(R u101 Z1895 101),(R Z5721 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2860,(R (R Z7008 u6 6) u70 70),Z2860,Z2860⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z3890,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1331,Z5104,Z1331,Z1331⟩,⟨(R u108 Z2256 108),(R (R Z6034 u6 6) u70 70),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7482,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z821,(R Z4298 u120 120),Z821,Z821⟩,⟨Z1493,(R (R Z5273 u100 100) u120 120),Z1493,Z1493⟩,⟨(R u108 Z2467 108),Z6743,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3262⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31146 ok31146)
