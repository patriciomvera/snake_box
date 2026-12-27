import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s30606 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227925) (lf 57349) (lf 57349)) (node (lf 6912598055) (lf 1035944475614822484) (lf 6912598055) (lf 6912598055)) (node (lf 1613893) (lf 16577036300) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 108861181181966) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918820095555379332) (lf 3408215) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040468655) (lf 900815592649981998) (lf 16040468655) (lf 16040468655)) (node (lf 14832738445) (lf 1112516664463523908) (lf 14832738445) (lf 14832738445)) (node (lf 17114718415) (lf 140747824168986) (lf 17114718415) (lf 17114718415))) (node (node (lf 7822230220957885309060) (lf 107212988088350) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564839) (lf 9372062967922403770396) (lf 1564839) (lf 1564839)) (node (lf 122609976533143) (lf 1152999579060273166) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040503) (lf 9445804930211334963268) (lf 1040503) (lf 1040503))) (node (node (lf 86322065875085) (lf 1008913530189774888) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472891) (lf 8265006135112823734324) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699579551) (lf 81373255860236) (lf 140202699579551) (lf 140202699579551)) (lf 9445872510601273245884))) (node (node (node (lf 1409392645) (lf 3178801) (lf 1409392645) (lf 1409392645)) (node (lf 11879653513) (lf 1117018065000661092) (lf 11879653513) (lf 11879653513)) (node (lf 56629748359175) (lf 9530433550) (lf 56629748359175) (lf 56629748359175)) (node (lf 15638012073) (lf 9445804900524521013262) (lf 15638012073) (lf 15638012073))) (node (node (lf 927837191354310790) (lf 3539301) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1369129474381430828) (lf 1035937875122503752) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14966972559) (lf 16577708126) (lf 14966972559) (lf 14966972559)) (node (lf 1908913) (lf 8560181059691454447664) (lf 1908913) (lf 1908913))) (node (node (lf 1253401) (lf 139651064135806) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 6862999535715749363752) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 999883788799164442) (lf 16846135515) (lf 16846135515)) (node (lf 1121531563521933496) (lf 127558247841886) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2080595991) (lf 878307492130979886) (lf 2080595991) (lf 2080595991)) (node (lf 139100905906333) (lf 9371981922920320254016) (lf 139100905906333) (lf 139100905906333)) (node (lf 6913040483) (lf 8117450174931155845132) (lf 6913040483) (lf 6913040483)) (lf 70927023841401))) (node (node (node (lf 4764852231) (lf 3359035) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 756690508969213980) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 882803943590625306) (lf 13490512069) (lf 13490512069)) (node (lf 1925347) (lf 8560172037099036901396) (lf 1925347) (lf 1925347))) (node (node (lf 10403111059) (lf 3260783) (lf 10403111059) (lf 10403111059)) (node (lf 11879653521) (lf 9150296715071022415900) (lf 11879653521) (lf 11879653521)) (node (lf 14430150867) (lf 1044957171353976926) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 8781532987974186729532) (lf 2023635) (lf 2023635))) (node (node (lf 85232590957989897410068490) (lf 1144021517937393688) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819341499) (lf 9150620980841263448104) (lf 12819341499) (lf 12819341499)) (node (lf 12839366271999406669852) (lf 1153029265874223172) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16846250171)) (node (node (lf 999903581552459926) (lf 1035935128759353396) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575611) (lf 98415821258766) (lf 12953575611) (lf 12953575611)) (node (lf 15906709733) (lf 8781641047976964751372) (lf 15906709733) (lf 15906709733)) (lf 141304359002305))) (node (node (node (lf 110512261243017) (lf 3227975) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686285) (lf 864777999537930270) (lf 11879686285) (lf 11879686285)) (node (lf 1925325) (lf 891816092325429308) (lf 1925325) (lf 1925325)) (node (lf 15906676909) (lf 103364428267546) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622741) (lf 8486367050803601473564) (lf 12416622741) (lf 12416622741)) (node (lf 117112149942421) (lf 891789701160681484) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566517) (lf 8781541999571487998020) (lf 8389566517) (lf 8389566517))) (node (node (lf 4093878299) (lf 878300893987373086) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860077) (lf 9297969756748374245422) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298154428528259072156) (lf 1153042460013756508) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224768189)) (node (node (lf 1297089473536049180) (lf 1026927930309902400) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 96718788228421268288241712) (lf 120958292656220) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407143526599) (lf 8559982882616152113166) (lf 131407143526599) (lf 131407143526599)) (lf 3514795)))) (node (node (node (node (lf 155655) (lf 3162395) (lf 155655) (lf 155655)) (node (lf 11745419399) (lf 1008923977362178134) (lf 11745419399) (lf 11745419399)) (node (lf 11953868501719538221060) (lf 1062947927746248716) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108608659625) (lf 122055320911886) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1171471) (lf 3195229) (lf 1171471) (lf 1171471)) (node (lf 16040452263) (lf 1144009972528431150) (lf 16040452263) (lf 16040452263)) (node (lf 5302181903) (lf 13289021510) (lf 5302181903) (lf 5302181903)) (node (lf 17248936173) (lf 9445777885523826507802) (lf 17248936173) (lf 17248936173))) (node (node (lf 2080563219) (lf 107214464483380) (lf 2080563219) (lf 2080563219)) (node (lf 2023591) (lf 7379562407478526738462) (lf 2023591) (lf 2023591)) (node (lf 1108007568553853078) (lf 891794099207192596) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089207) (lf 129755660517446) (lf 2089207) (lf 2089207))) (node (node (lf 121506572230797) (lf 1135014319756378152) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399599773) (lf 9298167918430513791028) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371954918371161129118) (lf 7231817308207136849932) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 115457138711704186634747998))) (node (node (node (lf 10000343173) (lf 3375413) (lf 10000343173) (lf 10000343173)) (node (lf 15637749897) (lf 1135033563021803622) (lf 15637749897) (lf 15637749897)) (node (lf 98531217821735768159698950) (lf 1062947927880466446) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 8117261028144852451348) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956873) (lf 3457383) (lf 9731956873) (lf 9731956873)) (node (lf 106114751783081) (lf 1144030863249358932) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101173961) (lf 16577822828) (lf 15101173961) (lf 15101173961)) (node (lf 958547) (lf 129754184122416) (lf 958547) (lf 958547))) (node (node (lf 101715094446217) (lf 878296495538143256) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 9297996775047603634216) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 891809492369981488) (lf 14967070875) (lf 14967070875)) (node (lf 8389615723) (lf 129757942218856) (lf 8389615723) (lf 8389615723))) (node (node (lf 4228112399) (lf 1008913530592428078) (lf 4228112399) (lf 4228112399)) (node (lf 9298023808193998979228) (lf 8486529204579442917448) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1053968771944571074) (lf 9445615748240659480588) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 70927023808577))) (node (node (node (lf 13355786375) (lf 3350935) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723149) (lf 837755302262030364) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490512009) (lf 1044933530176258074) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478765) (lf 120956211920916) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 8264898035527627112476) (lf 483379) (lf 483379)) (node (lf 14430134419) (lf 1153057309192093790) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 8560181066288524214332) (lf 2056371) (lf 2056371))) (node (node (lf 120409073885339) (lf 878300893853155356) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325083) (lf 8264952087519248678956) (lf 12819325083) (lf 12819325083)) (node (lf 123709890978005) (lf 1044943974328762438) (lf 123709890978005) (lf 123709890978005)) (lf 70926889607277)) (node (node (lf 4362330141) (lf 878307492936286266) (lf 4362330141) (lf 4362330141)) (node (lf 12819325103) (lf 135800021909530) (lf 12819325103) (lf 12819325103)) (node (lf 134706081079493) (lf 9445795892225754628108) (lf 134706081079493) (lf 134706081079493)) (lf 141304224751841))) (node (node (node (lf 7379454317793297612932) (lf 3457353) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15906349229) (lf 900812294115098664) (lf 15906349229) (lf 15906349229)) (node (lf 1794243) (lf 1112510066856788028) (lf 1794243) (lf 1794243)) (node (lf 61030076833839) (lf 8117450182627737239578) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 99516339658901) (lf 3416479) (lf 99516339658901) (lf 99516339658901)) (node (lf 16443154581) (lf 8486403079600620503068) (lf 16443154581) (lf 16443154581)) (node (lf 134704470204565) (lf 1071933686255829004) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980582645) (lf 129755526299716) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537051025421) (lf 954870333990141982) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 8486367060699206123566) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690001951) (lf 1062977064535949416) (lf 53332690001951) (lf 53332690001951)) (lf 141304224719069)) (node (node (lf 11611218053) (lf 1144021520621748288) (lf 11611218053) (lf 11611218053)) (node (lf 869299194305118384) (lf 127555362422888) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870068535266164902) (lf 96766553096206) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195149)))) (node (node (node (node (lf 1106053) (lf 3178785) (lf 1106053) (lf 1106053)) (node (lf 10920940896786848227366) (lf 1135024766928781398) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 125908377247941) (lf 1112470481350590478) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915945) (lf 140747018862606) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961593105864873598986) (lf 3162463) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 131404458745999) (lf 900825488254632000) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695943) (lf 1112510067527876678) (lf 1695943) (lf 1695943)) (node (lf 16040927409) (lf 8707709976285125509168) (lf 16040927409) (lf 16040927409))) (node (node (lf 10268893319) (lf 116561319952468) (lf 10268893319) (lf 10268893319)) (node (lf 4362543157) (lf 9150449838557864919070) (lf 4362543157) (lf 4362543157)) (node (lf 6241869907) (lf 1044916486538067988) (lf 6241869907) (lf 6241869907)) (node (lf 13872528070710259515496) (lf 8560289158177139441734) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121508719730837) (lf 878307491996762156) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557138589) (lf 9298167921729048674362) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329693) (lf 96766418878476) (lf 70925010329693) (lf 70925010329693)) (lf 141304358985919))) (node (node (node (lf 1155205) (lf 3506485) (lf 1155205) (lf 1155205)) (node (lf 15772016813) (lf 1144052856904466556) (lf 15772016813) (lf 15772016813)) (node (lf 7896134315035445444742) (lf 1112496870032703508) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255299691) (lf 96766955749396) (lf 8255299691) (lf 8255299691))) (node (node (lf 11879456905) (lf 3195245) (lf 11879456905) (lf 11879456905)) (node (lf 12953460911) (lf 1135030261064368224) (lf 12953460911) (lf 12953460911)) (node (lf 1679505) (lf 17181335680) (lf 1679505) (lf 1679505)) (node (lf 111830139851395718072385586) (lf 8560289146082511536176) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101165338640520) (lf 900827138058944536) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711688377) (lf 8412616109902717845544) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 1062946278210371632) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 140753327095916) (lf 8255135803) (lf 8255135803))) (node (node (lf 122606218076311) (lf 1135014320159031342) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592287) (lf 9371981940512506298464) (lf 4362592287) (lf 4362592287)) (node (lf 64328745918533) (lf 120955675049996) (lf 64328745918533) (lf 64328745918533)) (lf 70926889394241))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (node (lf 15906250925) (lf 963856091828633628) (lf 15906250925) (lf 15906250925)) (node (lf 15638012041) (lf 882803945067020336) (lf 15638012041) (lf 15638012041)) (node (lf 1639378441399517228) (lf 130851816718356) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (node (lf 1532083) (lf 9150359765465805717532) (lf 1532083) (lf 1532083)) (node (lf 51132995510293) (lf 1071986465699643500) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056518695862450) (lf 129754989428796) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 837756402579759250) (lf 954870333855924252) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738222026805) (lf 9150422824656682041388) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218709) (lf 14899282014) (lf 139103322218709) (lf 139103322218709)) (lf 70926889492541)) (node (node (lf 6510092319) (lf 1026927929907249210) (lf 6510092319) (lf 6510092319)) (node (lf 17114325167) (lf 135802303610940) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229124) (lf 81373390077966) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 17249018081))) (node (node (node (lf 122891) (lf 3260747) (lf 122891) (lf 122891)) (node (lf 26941189316623) (lf 864785696119324716) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679557) (lf 1112497972765573188) (lf 1679557) (lf 1679557)) (node (lf 13503516619794991923246) (lf 108861986488346) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136316053) (lf 3383707) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515699) (lf 9150593952646429409308) (lf 1515699) (lf 1515699)) (node (lf 1098995421161226388) (lf 792711608869978126) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549861) (lf 8707854102468317904964) (lf 16980549861) (lf 16980549861))) (node (node (lf 6241361941) (lf 1116999920575774750) (lf 6241361941) (lf 6241361941)) (node (lf 68723570810925) (lf 9150485876150976970798) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658228184424664121374) (lf 1153051256106778732) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139104664527037)) (node (node (lf 15369412781) (lf 1026930679290298440) (lf 15369412781) (lf 15369412781)) (node (lf 1153027620231119024) (lf 140749501956224) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731273498697) (lf 8117414147233648443406) (lf 57731273498697) (lf 57731273498697)) (lf 3326221)))) (node (node (node (node (lf 1597575) (lf 3375401) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 1117015865977405536) (lf 11879653543) (lf 11879653543)) (node (lf 8412670170696942895236) (lf 891811142040076302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899593) (lf 9445723835731228196878) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 783713206245908614) (lf 3342687) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737416622125) (lf 1116998270368809024) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972615) (lf 1071965574978715718) (lf 14966972615) (lf 14966972615)) (node (lf 2105581) (lf 8560172052492199690288) (lf 2105581) (lf 2105581))) (node (node (lf 10671546503) (lf 125357412974692) (lf 10671546503) (lf 10671546503)) (node (lf 4362543145) (lf 7084333443002902364200) (lf 4362543145) (lf 4362543145)) (node (lf 8255168603) (lf 846761401468289050) (lf 8255168603) (lf 8255168603)) (node (lf 13872528070710259417144) (lf 127558113624156) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 990895282651873428) (lf 1035935128222482476) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139101174472861) (lf 9150593972437638709312) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101321437) (lf 8560136003903971360780) (lf 15101321437) (lf 15101321437)) (lf 9445881521099733975230))) (node (node (node (lf 1613957) (lf 3424567) (lf 1613957) (lf 1613957)) (node (lf 15704899756) (lf 1026904287588679704) (lf 15704899756) (lf 15704899756)) (node (lf 1646665) (lf 16577101844) (lf 1646665) (lf 1646665)) (node (lf 1941739) (lf 8560136008302017871892) (lf 1941739) (lf 1941739))) (node (node (lf 5570207763) (lf 3342701) (lf 5570207763) (lf 5570207763)) (node (lf 106114751766673) (lf 1135043455203901560) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843345) (lf 1112518865097424988) (lf 1843345) (lf 1843345)) (node (lf 2007251) (lf 107764756545596) (lf 2007251) (lf 2007251))) (node (node (lf 85231410240267290920763402) (lf 1026927927625547800) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 9298113868637915480104) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 990895281242079292) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 8707908159957497610334) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606218043535) (lf 900827139937992756) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341883) (lf 9150621013826612281444) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681093) (lf 130851279847436) (lf 130307497681093) (lf 130307497681093)) (lf 14167680481138641207360))) (node (node (node (lf 84122371432581) (lf 3293509) (lf 84122371432581) (lf 84122371432581)) (node (lf 12684992653) (lf 1116978479159509020) (lf 12684992653) (lf 12684992653)) (node (lf 12175328519692063621130) (lf 1044933531652653104) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16980484331) (lf 8707863083279293595668) (lf 16980484331) (lf 16980484331))) (node (node (lf 83418980840616371454885892) (lf 3449251) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11363716799950966136882) (lf 9150395794262824747036) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12544308438262509879316) (lf 666609719791747084) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131093) (lf 8781641074365243818044) (lf 8121131093) (lf 8121131093))) (node (node (lf 981886983952621714) (lf 1116999920441557020) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33539064504365) (lf 9150611975841031946284) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976811344076) (lf 17180983424) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 114852675792889672658288700)) (node (node (lf 6510092313) (lf 900827140743299136) (lf 6510092313) (lf 6510092313)) (node (lf 70922862567473) (lf 1114163) (lf 70922862567473) (lf 70922862567473)) (node (lf 108203214782563847118798886) (lf 8781316789903305113614) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162371))) (node (node (node (lf 1206988890263601156) (lf 3473749) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 61027123585039) (lf 1035922481959714860) (lf 61027123585039) (lf 61027123585039)) (node (lf 14832738501) (lf 16577495108) (lf 14832738501) (lf 14832738501)) (node (lf 17114718443) (lf 122056126218266) (lf 17114718443) (lf 17114718443))) (node (node (lf 7822122132367603810436) (lf 3277185) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2023609) (lf 9150611967044938924060) (lf 2023609) (lf 2023609)) (node (lf 52232641470535) (lf 990869992474640398) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443547829) (lf 8707863109667572662340) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537050976269) (lf 878300894658461736) (lf 33537050976269) (lf 33537050976269)) (node (lf 95509714830349899516968988) (lf 9298194936729743179822) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202833862871) (lf 9445372553860781031436) (lf 140202833862871) (lf 140202833862871)) (lf 9445872513900345131196)) (node (node (lf 125356406538372) (lf 1144024269602144328) (lf 125356406538372) (lf 125356406538372)) (node (lf 1614019) (lf 891811141905858572) (lf 1614019) (lf 1614019)) (node (lf 57731273269289) (lf 8117450176030667472910) (lf 57731273269289) (lf 57731273269289)) (lf 3260687))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 90117) (lf 90117)) (node (lf 11745435815) (lf 1117009268907638868) (lf 11745435815) (lf 11745435815)) (node (lf 55531042054213) (lf 1112510063635562508) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282128667113555558440) (lf 8117459183229922230286) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 918828891648401540) (lf 3490135) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524477583) (lf 1008901983707070510) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480269) (lf 1071964475467087940) (lf 15906480269) (lf 15906480269)) (node (lf 17114718383) (lf 8560280126788628873242) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 107213659177000) (lf 1237015) (lf 1237015)) (node (lf 1564823) (lf 9372080982320913285148) (lf 1564823) (lf 1564823)) (node (lf 1108007568553951430) (lf 693635715602530324) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974951) (lf 120959567364166) (lf 974951) (lf 974951))) (node (node (lf 103914386186389) (lf 1026927928699289640) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399665325) (lf 8412580087702768582708) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161194702) (lf 8117234002149041668108) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 2089087))) (node (node (node (lf 4630618117) (lf 3211569) (lf 4630618117) (lf 4630618117)) (node (lf 15637815465) (lf 1135032463510175844) (lf 15637815465) (lf 15637815465)) (node (lf 98531217821735768226848834) (lf 16577052686) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835670185) (lf 7231817312605183361044) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 79724190736521) (lf 3359079) (lf 79724190736521) (lf 79724190736521)) (node (lf 1369129474381430824) (lf 1117002668415320136) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16040714383) (lf 15570722920) (lf 16040714383) (lf 16040714383)) (node (lf 2105521) (lf 120958090969136) (lf 2105521) (lf 2105521))) (node (node (lf 3825410069) (lf 878287699444989976) (lf 3825410069) (lf 3825410069)) (node (lf 8120639513) (lf 7084360464600666636328) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 1044919785072951322) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315186360) (lf 129757271130206) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2080595983) (lf 900827139535339566) (lf 2080595983) (lf 2080595983)) (node (lf 7084401006900703232156) (lf 9298276011418640646208) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504023779) (lf 8560172032700990390284) (lf 15504023779) (lf 15504023779)) (lf 70927023841377))) (node (node (node (lf 9597689991) (lf 3440955) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350157) (lf 774704907478728732) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595147973) (lf 1112496870435356698) (lf 128106595147973) (lf 128106595147973)) (node (lf 2056427) (lf 9445615752638705991700) (lf 2056427) (lf 2056427))) (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 9297870667660967264284) (lf 12953460881) (lf 12953460881)) (node (lf 14698586323) (lf 1112516666208354398) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 9445615774628938547260) (lf 2023603) (lf 2023603))) (node (node (lf 87421711769747) (lf 878288799225069596) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107355) (lf 7379481350381815316524) (lf 12685107355) (lf 12685107355)) (node (lf 12839492374438441861148) (lf 13288669254) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16846119099)) (node (node (lf 999903581552459918) (lf 1116999922052169780) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 98416223911956) (lf 12953575599) (lf 12953575599)) (node (lf 134705812644037) (lf 9445723834631716569100) (lf 134705812644037) (lf 134705812644037)) (lf 17249067257))) (node (node (node (lf 6198790635083801870468) (lf 3293511) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906250925) (lf 900806796556959774) (lf 15906250925) (lf 15906250925)) (node (lf 1695939) (lf 12617932860) (lf 1695939) (lf 1695939)) (node (lf 16980484269) (lf 8560136011600552755226) (lf 16980484269) (lf 16980484269))) (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685058197) (lf 9150449837458353291292) (lf 12685058197) (lf 12685058197)) (node (lf 134705007206597) (lf 9396355084) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852564565) (lf 120959433146436) (lf 7852564565) (lf 7852564565))) (node (node (lf 6241361947) (lf 878304192522305566) (lf 6241361947) (lf 6241361947)) (node (lf 68723570860061) (lf 7084387489496965791790) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976408625308) (lf 1044957168468295774) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 139105067180253)) (node (node (lf 1297089473536032792) (lf 1035935129564659776) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 106115691421873) (lf 135804451094620) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870068535266394310) (lf 8781343811501069385742) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567)))) (node (node (node (node (lf 548871) (lf 3195163) (lf 548871) (lf 548871)) (node (lf 15503581351) (lf 1026938375871692886) (lf 15503581351) (lf 15503581351)) (node (lf 11953940559313576148996) (lf 1071955127001006092) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016103) (lf 127552879132686) (lf 16712016103) (lf 16712016103))) (node (node (lf 9961448981879698046982) (lf 3277149) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12819226767) (lf 864790094165835828) (lf 12819226767) (lf 12819226767)) (node (lf 7449862223) (lf 13288529990) (lf 7449862223) (lf 7449862223)) (node (lf 1958125) (lf 9445795899922336022554) (lf 1958125) (lf 1958125))) (node (node (lf 5838725143) (lf 107214867136570) (lf 5838725143) (lf 5838725143)) (node (lf 2023575) (lf 7822284265248361283614) (lf 2023575) (lf 2023575)) (node (lf 9076798001593970114710) (lf 9933226004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023655) (lf 130855172161606) (lf 2023655) (lf 2023655))) (node (node (lf 121508719730843) (lf 1144021519011135528) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021037) (lf 8265006138411358617658) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918370892693662) (lf 84671790792716) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 115457138711704186634747966))) (node (node (node (lf 1122437) (lf 3391797) (lf 1122437) (lf 1122437)) (node (lf 128104984289417) (lf 1144040762276560998) (lf 128104984289417) (lf 128104984289417)) (node (lf 118210990497927) (lf 1153019920428040206) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742819) (lf 8559982885914686996500) (lf 7315742819) (lf 7315742819))) (node (node (lf 11879456911) (lf 3539303) (lf 11879456911) (lf 11879456911)) (node (lf 97318524493969) (lf 1035945571703898198) (lf 97318524493969) (lf 97318524493969)) (node (lf 1679561) (lf 15972810803) (lf 1679561) (lf 1679561)) (node (lf 1007715) (lf 130853695766576) (lf 1007715) (lf 1007715))) (node (node (lf 828746454143238280) (lf 878297595049787416) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622837) (lf 9150449844055423057960) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 11812274224) (lf 14698569883) (lf 14698569883)) (node (lf 8389615707) (lf 130857453863016) (lf 8389615707) (lf 8389615707))) (node (node (lf 6375596047) (lf 1026927929101942830) (lf 6375596047) (lf 6375596047)) (node (lf 1564735) (lf 9150611991234194735176) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 108861046964236) (lf 1876069) (lf 1876069)) (lf 70927023611969))) (node (node (node (lf 10134610055) (lf 3440961) (lf 10134610055) (lf 10134610055)) (node (lf 1450157) (lf 864776900026302492) (lf 1450157) (lf 1450157)) (node (lf 128106595147913) (lf 1062947928685772826) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792429613) (lf 122055723565076) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 29138736029715) (lf 3359091) (lf 29138736029715) (lf 29138736029715)) (node (lf 417827) (lf 8486258964412544385052) (lf 417827) (lf 417827)) (node (lf 14698569875) (lf 1062977067421630568) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 120958896275516) (lf 1859795) (lf 1859795))) (node (node (lf 102815008776339) (lf 878304192388087836) (lf 102815008776339) (lf 102815008776339)) (node (lf 16845856923) (lf 9150395803058917769260) (lf 16845856923) (lf 16845856923)) (node (lf 139103053766869) (lf 1062958372838277190) (lf 139103053766869) (lf 139103053766869)) (lf 68727732019293)) (node (node (lf 6509813789) (lf 900827140340645946) (lf 6509813789) (lf 6509813789)) (node (lf 12819325087) (lf 98418102960176) (lf 12819325087) (lf 12819325087)) (node (lf 16443613413) (lf 9445804899425009385484) (lf 16443613413) (lf 16443613413)) (lf 141304224751809))) (node (node (node (lf 7379454317793767399558) (lf 3162443) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15906218125) (lf 1008898685172187176) (lf 15906218125) (lf 15906218125)) (node (lf 1925315) (lf 1044938479656304700) (lf 1925315) (lf 1925315)) (node (lf 69826438324271) (lf 8560172040397571784730) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117108525703317) (lf 3441021) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759956) (lf 9150485866255372320796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364932) (lf 1152998479548645388) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114405) (lf 130855037943876) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129237069837) (lf 963877533244899358) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311917) (lf 9298023799943902789678) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701855) (lf 1071984263790706792) (lf 69825498701855) (lf 69825498701855)) (lf 141304224719037)) (node (node (lf 15369347241) (lf 954873085252239432) (lf 15369347241) (lf 15369347241)) (node (lf 9445602264933595545776) (lf 135805256401000) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870067985174806694) (lf 8560081961807954444302) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 1204357) (lf 1204357)) (node (lf 1333122668064743462) (lf 1144031966183538774) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 8412670172896167502018) (lf 846775145766289422) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16712016101) (lf 8560280120191559106574) (lf 16712016101) (lf 16712016101))) (node (node (lf 81605370723245044522893318) (lf 3211615) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 8781505959783715618958) (lf 954868683783176256) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1827023) (lf 1044943977214443590) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 7305793455477668479024) (lf 2105583) (lf 2105583))) (node (node (lf 14429659287) (lf 117660831580246) (lf 14429659287) (lf 14429659287)) (node (lf 3825639465) (lf 9371810767442782191646) (lf 3825639465) (lf 3825639465)) (node (lf 8255152219) (lf 1062930885047582740) (lf 8255152219) (lf 8255152219)) (node (lf 113643749955258445950943288) (lf 8707908146763358076998) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121508719730829) (lf 900827139401121836) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472885) (lf 8265042170506912530496) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510338141) (lf 7231970430594467725324) (lf 6510338141) (lf 6510338141)) (lf 140203773386943))) (node (node (node (lf 13221601413) (lf 3522869) (lf 13221601413) (lf 13221601413)) (node (lf 15772115117) (lf 702645114417414168) (lf 15772115117) (lf 15772115117)) (node (lf 8486430125394151096454) (lf 9932529684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 7231970434992514236436) (lf 16040960235) (lf 16040960235))) (node (node (lf 792713258540826760) (lf 3244397) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11879702673) (lf 1144037460319125600) (lf 11879702673) (lf 11879702673)) (node (lf 1843401) (lf 17181892736) (lf 1843401) (lf 1843401)) (node (lf 2023669) (lf 8781650074967428808752) (lf 2023669) (lf 2023669))) (node (node (lf 101165338624136) (lf 954870333587488792) (lf 101165338624136) (lf 101165338624136)) (node (lf 12416524441) (lf 8486403086197690269736) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057755) (lf 1071953477465129008) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114833147) (lf 140753461313646) (lf 17114833147) (lf 17114833147))) (node (node (lf 105014032031887) (lf 1144021519413788718) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523358271) (lf 9298276029010826690656) (lf 8523358271) (lf 8523358271)) (node (lf 13134604257418583777378) (lf 122055186694156) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 70926620958785))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 1548461) (lf 1008892088102420508) (lf 1548461) (lf 1548461)) (node (lf 1044945627757707400) (lf 891811144321777712) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788191944845590572) (lf 140747421515796) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 46732801187861) (lf 3375481) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466515) (lf 7084333436405832597532) (lf 1466515) (lf 1466515)) (node (lf 64327672045589) (lf 1112519965682810988) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 130854501072956) (lf 2007157) (lf 2007157))) (node (node (lf 981871590655615122) (lf 963877533110681628) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738222026797) (lf 9371810775139363586092) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890928797) (lf 15570370664) (lf 123709890928797) (lf 123709890928797)) (lf 70926889361469)) (node (node (lf 4362313753) (lf 1116999922454822970) (lf 4362313753) (lf 4362313753)) (node (lf 17114325151) (lf 107764153122884) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 8117234003248553295886) (lf 1892455) (lf 1892455)) (lf 17249018049))) (node (node (node (lf 221195) (lf 3293515) (lf 221195) (lf 221195)) (node (lf 34637904994319) (lf 900814493138354220) (lf 34637904994319) (lf 34637904994319)) (node (lf 1810637) (lf 13153894451) (lf 1810637) (lf 1810637)) (node (lf 13503584176538449985582) (lf 8117459189826991996954) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 117108525670533) (lf 3408255) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564857) (lf 9298167905236374257692) (lf 1564857) (lf 1564857)) (node (lf 9003002017000365523092) (lf 846754804398522382) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549845) (lf 8781641078763290329156) (lf 16980549845) (lf 16980549845))) (node (node (lf 4093878285) (lf 1135014319085289502) (lf 4093878285) (lf 4093878285)) (node (lf 68723570810909) (lf 8486529190285791756334) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424395685918) (lf 1153052355618406510) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 139104664395965)) (node (node (lf 98967590600836) (lf 1035937878545055816) (lf 98967590600836) (lf 98967590600836)) (node (lf 1153027620096901296) (lf 806222408020246540) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 57731273498665) (lf 8560136005003482988558) (lf 57731273498665) (lf 57731273498665)) (lf 3162383)))) (node (node (node (node (lf 1597587) (lf 3408169) (lf 1597587) (lf 1597587)) (node (lf 11342766217) (lf 1135030264486920288) (lf 11342766217) (lf 11342766217)) (node (lf 8412670172895966150788) (lf 1112497969141694478) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835899561) (lf 8560289127390813863950) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 927828394321764486) (lf 3514795) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737416622121) (lf 1135012668878323776) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714439) (lf 1153030368271532102) (lf 16040714439) (lf 16040714439)) (node (lf 1941681) (lf 8707746005082144538672) (lf 1941681) (lf 1941681))) (node (node (lf 14429708439) (lf 126456924602470) (lf 14429708439) (lf 14429708439)) (node (lf 4362543129) (lf 8486285992607378423848) (lf 4362543129) (lf 4362543129)) (node (lf 6376087579) (lf 891797397742075930) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284712) (lf 129757136912476) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 990895282651873420) (lf 1116999921515298860) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 103915996946589) (lf 9298167925027583557696) (lf 103915996946589) (lf 103915996946589)) (node (lf 17248821471) (lf 8707709956493916209164) (lf 17248821471) (lf 17248821471)) (lf 9445881518900173848766))) (node (node (node (lf 1105927) (lf 3473719) (lf 1105927) (lf 1105927)) (node (lf 128655344124076) (lf 1035911486843437080) (lf 128655344124076) (lf 128655344124076)) (node (lf 57729259987013) (lf 1112518860265586708) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943843) (lf 8707709960891962720276) (lf 16040943843) (lf 16040943843))) (node (node (lf 10134659219) (lf 3162479) (lf 10134659219) (lf 10134659219)) (node (lf 12953460909) (lf 1144050654458658936) (lf 12953460909) (lf 12953460909)) (node (lf 1008919579920498832) (lf 1071977669606621276) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2007219) (lf 8117450201319434911804) (lf 2007219) (lf 2007219))) (node (node (lf 85232590831888008332066826) (lf 1035935126880305176) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11584834534455804051482) (lf 9298167911833444024360) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 68725987057693) (lf 1044938476770623548) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816747) (lf 8781695136252470034526) (lf 17114816747) (lf 17114816747))) (node (node (lf 122608365592719) (lf 954870335466537012) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228243487) (lf 9372081032898448162936) (lf 4228243487) (lf 4228243487)) (node (lf 15906676963) (lf 140746884644876) (lf 15906676963) (lf 15906676963)) (lf 141304359002361))) (node (node (node (lf 110511187370117) (lf 3342661) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906349229) (lf 1134992877669023772) (lf 15906349229) (lf 15906349229)) (node (lf 1695949) (lf 1112516663121346608) (lf 1695949) (lf 1695949)) (node (lf 139104127639781) (lf 96767358402586) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 83418980840616371656237060) (lf 3473785) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93091568025198314593337364) (lf 9150422815860589019164) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509764628) (lf 693631317556019212) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121131061) (lf 8707863105269526151228) (lf 8121131061) (lf 8121131061))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 6862999539014284247086) (lf 33539064504349) (lf 33539064504349)) (node (lf 8265136760400524181660) (lf 1044956068956667996) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 114852675792889672121417788)) (node (node (lf 1297071879068287000) (lf 954870336271843392) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8657575997) (lf 1466504) (lf 8657575997) (lf 8657575997)) (node (lf 108203214755541699262988326) (lf 9445399576558056931342) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227907))) (node (node (node (lf 1206988891270258698) (lf 3490133) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879702695) (lf 1116987275252531244) (lf 11879702695) (lf 11879702695)) (node (lf 15906480325) (lf 990899682174271556) (lf 15906480325) (lf 15906480325)) (node (lf 17114718439) (lf 127553684439066) (lf 17114718439) (lf 17114718439))) (node (node (lf 7822230220957885309074) (lf 3309953) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564851) (lf 9150620974244193681436) (lf 1564851) (lf 1564851)) (node (lf 12618104422856248672278) (lf 999877191729397774) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443416757) (lf 9445777908613570691140) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129237020685) (lf 878307491728326696) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557187765) (lf 9298276001523035996206) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025162911) (lf 6936642381429482881036) (lf 123710025162911) (lf 123710025162911)) (lf 9445872513900345000124)) (node (node (lf 125356406571140) (lf 963886881576763476) (lf 125356406571140) (lf 125356406571140)) (node (lf 1630403) (lf 9395658764) (lf 1630403) (lf 1630403)) (node (lf 66527500738633) (lf 8707745986390446866446) (lf 66527500738633) (lf 66527500738633)) (lf 3293455))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 155653) (lf 155653)) (node (lf 11342766215) (lf 1135023667417153620) (lf 11342766215) (lf 11342766215)) (node (lf 55530236715013) (lf 1044933529236733964) (lf 55530236715013) (lf 55530236715013)) (node (lf 15638257893) (lf 8560181040999756775438) (lf 15638257893) (lf 15638257893))) (node (node (lf 918828892453732493) (lf 3539287) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015240155279) (lf 1035923581471342638) (lf 105015240155279) (lf 105015240155279)) (node (lf 6375989319) (lf 1112519962998456388) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 8781641055673546145818) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080579607) (lf 107213927612460) (lf 2080579607) (lf 2080579607)) (node (lf 2023615) (lf 7084360459103108497438) (lf 2023615) (lf 2023615)) (node (lf 1108007568553951382) (lf 792714907404861460) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974935) (lf 122059079008326) (lf 974935) (lf 974935))) (node (node (lf 121506572230805) (lf 1035935127954047016) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399665309) (lf 9150449850652492824628) (lf 103916399665309) (lf 103916399665309)) (node (lf 8265145767599913156766) (lf 8559955859918876213260) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023726687))) (node (node (node (lf 4630683653) (lf 3309873) (lf 4630683653) (lf 4630683653)) (node (lf 12416524425) (lf 1144039662764933220) (lf 12416524425) (lf 12416524425)) (node (lf 98530627489893313900199942) (lf 1044933529370951694) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150634525732254580904) (lf 7305604288900155785236) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9731956877) (lf 3408231) (lf 9731956877) (lf 9731956877)) (node (lf 1369129474381414440) (lf 1008922874427998292) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1695945) (lf 16577790056) (lf 1695945) (lf 1695945)) (node (lf 1153052362330144944) (lf 122057602613296) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1261038683667218452) (lf 878288798956634136) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953526453) (lf 9297969753449839362088) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 1071941382837223450) (lf 14967070931) (lf 14967070931)) (node (lf 2056315) (lf 130856782774366) (lf 2056315) (lf 2056315))) (node (node (lf 6375596059) (lf 954870335063883822) (lf 6375596059) (lf 6375596059)) (node (lf 9298023808194401697964) (lf 9372062987713613070400) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772459235) (lf 8707745985290935238668) (lf 15772459235) (lf 15772459235)) (lf 70927023841345))) (node (node (node (lf 10134560903) (lf 3277117) (lf 10134560903) (lf 10134560903)) (node (lf 59927477755949) (lf 783712106733486108) (lf 59927477755949) (lf 59927477755949)) (node (lf 110514274869385) (lf 16577151002) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 108861583835156) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 3309935) (lf 14161240211) (lf 14161240211)) (node (lf 7084346957107568115856) (lf 7379454319987958022172) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14295916691) (lf 1062971569863491678) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 108864268189756) (lf 2056419) (lf 2056419))) (node (node (lf 102815008792731) (lf 878294296783290396) (lf 102815008792731) (lf 102815008792731)) (node (lf 16845873339) (lf 8486285994806401679404) (lf 16845873339) (lf 16845873339)) (node (lf 12839492372788973043740) (lf 990900778800218182) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9372081034554964132026)) (node (node (lf 999903581552427150) (lf 1135014320561684532) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575583) (lf 135799619256340) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 8560289126291302236172) (lf 16443580645) (lf 16443580645)) (lf 17249067201))) (node (node (node (lf 7379382255801213173892) (lf 3375433) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915728511117) (lf 1035914785378320414) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794255) (lf 16577429564) (lf 1794255) (lf 1794255)) (node (lf 9298226494919463764140) (lf 8707709964190497603610) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525670547) (lf 3375485) (lf 117108525670547) (lf 117108525670547)) (node (lf 16443220149) (lf 9371810766343270563868) (lf 16443220149) (lf 16443220149)) (node (lf 121510330671253) (lf 999876092217769996) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852564533) (lf 122058944790596) (lf 7852564533) (lf 7852564533))) (node (node (lf 15944730714125) (lf 878307491057238046) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221977645) (lf 9150422825756193669166) (lf 35738221977645) (lf 35738221977645)) (node (lf 1826911) (lf 1062971566977810526) (lf 1826911) (lf 1826911)) (lf 139105067180221)) (node (node (lf 1306097771362959395) (lf 1116999922857476160) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 141300197744829) (lf 122057804283998) (lf 141300197744829) (lf 141300197744829)) (node (lf 9076870068535266394278) (lf 9445426598155821203470) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 3277083) (lf 548883) (lf 548883)) (node (lf 15503515783) (lf 1035945575126450262) (lf 15503515783) (lf 15503515783)) (node (lf 11953940565910645915652) (lf 1153019920293822476) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257865) (lf 129751902421006) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961593097067773902854) (lf 3293533) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16040583343) (lf 1035926880006225972) (lf 16040583343) (lf 16040583343)) (node (lf 6375989263) (lf 16577511494) (lf 6375989263) (lf 6375989263)) (node (lf 17248936169) (lf 7231970450385677025328) (lf 17248936169) (lf 17248936169))) (node (node (lf 10268893331) (lf 107215269789760) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361316282518) (lf 8265006123018195828766) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1794139) (lf 990873291009523732) (lf 1794139) (lf 1794139)) (node (lf 2023639) (lf 140750776959046) (lf 2023639) (lf 2023639))) (node (node (lf 103914386137229) (lf 878300894926897196) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021021) (lf 9150449853951027707962) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371950412022486253726) (lf 8559982881516640485388) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 115457138711704186634616894))) (node (node (node (lf 13221568645) (lf 3424565) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034123400) (lf 1135043458626453624) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127008023044231) (lf 846775146168942612) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255283307) (lf 8707556838504631844884) (lf 8255283307) (lf 8255283307))) (node (node (lf 9731940489) (lf 3309929) (lf 9731940489) (lf 9731940489)) (node (lf 11879702697) (lf 1035951069262037088) (lf 11879702697) (lf 11879702697)) (node (lf 1843405) (lf 15973376110) (lf 1843405) (lf 1843405)) (node (lf 1007699) (lf 140749300564016) (lf 1007699) (lf 1007699))) (node (node (lf 84122707067016) (lf 878300893584719896) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953526441) (lf 9298023796645367906344) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 999895883427070000) (lf 16846119067) (lf 16846119067)) (node (lf 8389615675) (lf 140753058660456) (lf 8389615675) (lf 8389615675))) (node (node (lf 52228882915343) (lf 1035935128356700206) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592315) (lf 9150620998433449492552) (lf 4362592315) (lf 4362592315)) (node (lf 59930162520133) (lf 8117459182130410602508) (lf 59930162520133) (lf 59930162520133)) (lf 70926889590881))) (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (node (lf 12685025453) (lf 900805697045331996) (lf 12685025453) (lf 12685025453)) (node (lf 15638012101) (lf 1153019921233346586) (lf 15638012101) (lf 15638012101)) (node (lf 1639378441399517284) (lf 127553281785876) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 29139004497941) (lf 3391859) (lf 29139004497941) (lf 29139004497941)) (node (lf 417811) (lf 9150341751067296202780) (lf 417811) (lf 417811)) (node (lf 8043744303020015894674) (lf 1112518865902731368) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859763) (lf 122058407919676) (lf 1859763) (lf 1859763))) (node (node (lf 120407194820755) (lf 878307490923020316) (lf 120407194820755) (lf 120407194820755)) (node (lf 9224227824150620029082) (lf 7084387488397454164012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733455517) (lf 1153030365385850950) (lf 121510733455517) (lf 121510733455517)) (lf 70926889558109)) (node (node (lf 4362330137) (lf 954870335869190202) (lf 4362330137) (lf 4362330137)) (node (lf 17114325179) (lf 135801498304560) (lf 17114325179) (lf 17114325179)) (node (lf 15906676933) (lf 6493920524759159963662) (lf 15906676933) (lf 15906676933)) (lf 17249050849))) (node (node (node (lf 7379454317793767399556) (lf 3195211) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304812884109) (lf 1035920282936459304) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925339) (lf 1071960077420576828) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 8707745992987516633114) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516071190661) (lf 3539325) (lf 99516071190661) (lf 99516071190661)) (node (lf 516135) (lf 8265096193911231774748) (lf 516135) (lf 516135)) (node (lf 990909030104334484) (lf 666610819303374862) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712114389) (lf 140750642741316) (lf 16712114389) (lf 16712114389))) (node (node (lf 1946329101) (lf 1008913529518686238) (lf 1946329101) (lf 1946329101)) (node (lf 68723839311901) (lf 8412616113201252728878) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364418591) (lf 1153049057083523176) (lf 69825364418591) (lf 69825364418591)) (lf 141304224522429)) (node (node (lf 15369412777) (lf 963880284506996808) (lf 15369412777) (lf 15369412777)) (node (lf 1153027620231151800) (lf 129754385678444) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 7231970431693979353102) (lf 1908841) (lf 1908841)) (lf 3260685)))) (node (node (node (node (lf 1597573) (lf 3277089) (lf 1597573) (lf 1597573)) (node (lf 10920940896786848227366) (lf 1026943873429831776) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7822338331541218279556) (lf 882803942785318926) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241481) (lf 8707854072781503954958) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938927759) (lf 3277151) (lf 96217938927759) (lf 96217938927759)) (node (lf 1450033) (lf 1008911879311720512) (lf 1450033) (lf 1450033)) (node (lf 1958095) (lf 1112516664597741638) (lf 1958095) (lf 1958095)) (node (lf 1958065) (lf 107763951239216) (lf 1958065) (lf 1958065))) (node (node (lf 10671546515) (lf 123154966773827) (lf 10671546515) (lf 10671546515)) (node (lf 3825639449) (lf 9371981904228622581790) (lf 3825639449) (lf 3825639449)) (node (lf 6241869851) (lf 1071938084302340116) (lf 6241869851) (lf 6241869851)) (node (lf 13872528070710259515448) (lf 8781695123058330501190) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 846763051944411276) (lf 1008913530458210348) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557073053) (lf 8265096213702441074752) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657838175) (lf 103363488743436) (lf 8657838175) (lf 8657838175)) (lf 9445881521099734106334))) (node (node (node (lf 1220741) (lf 3359031) (lf 1220741) (lf 1220741)) (node (lf 15772115119) (lf 774702708455473176) (lf 15772115119) (lf 15772115119)) (node (lf 8486466154191170060422) (lf 12013699092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726115) (lf 103364025614356) (lf 15906726115) (lf 15906726115))) (node (node (lf 1204243) (lf 3260781) (lf 1204243) (lf 1204243)) (node (lf 97318390276241) (lf 1117019161089736806) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101141137) (lf 1044956071842349148) (lf 15101141137) (lf 15101141137)) (node (lf 2056437) (lf 8781695110963702595632) (lf 2056437) (lf 2056437))) (node (node (lf 1269787) (lf 963877532842246168) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 9150485872852442087464) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605909) (lf 891816089439748156) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599019) (lf 8781713149551467921500) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606218076303) (lf 878304193998700596) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 9372063005305799114848) (lf 4228341807) (lf 4228341807)) (node (lf 13134604255219359170628) (lf 127552744914956) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 14167680482238421270592))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417357) (lf 1026906486611935260) (lf 1417357) (lf 1417357)) (node (lf 876623) (lf 12013928496) (lf 876623) (lf 876623)) (node (lf 1639378441399468076) (lf 8560280123490093989908) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 83417800140907063963435012) (lf 3408249) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 7084360458003596869660) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 1153051258992459884) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389599349) (lf 140750105870396) (lf 8389599349) (lf 8389599349))) (node (node (lf 981886983952629915) (lf 1008913529384468508) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738222026781) (lf 8412616112101741101100) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 15838806124) (lf 139103322218653) (lf 139103322218653)) (lf 68726792364093)) (node (node (lf 6509797401) (lf 1135014320964337722) (lf 6509797401) (lf 6509797401)) (node (lf 1581121) (lf 108863664750662) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 8559955861018387841038) (lf 61029942616135) (lf 61029942616135)) (lf 17248821441))) (node (node (node (lf 1155085) (lf 3342667) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 1008900884195442732) (lf 61026184060943) (lf 61026184060943)) (node (lf 1941709) (lf 13154803780) (lf 1941709) (lf 1941709)) (node (lf 13503584176538181550126) (lf 8191246166121964421146) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117110136348821) (lf 3441023) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515687) (lf 9371954881531346681884) (lf 1515687) (lf 1515687)) (node (lf 1098999269653250196) (lf 891790800672309262) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980549813) (lf 9445723865418042146884) (lf 16980549813) (lf 16980549813))) (node (node (lf 6241361933) (lf 1144021518340046878) (lf 6241361933) (lf 6241361933)) (node (lf 95507501207548606221221916) (lf 9150611976940543574062) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123710025195735) (lf 78074720927756) (lf 123710025195735) (lf 123710025195735)) (lf 139104127525053)) (node (node (lf 125356406571176) (lf 1117002671837872200) (lf 125356406571176) (lf 125356406571176)) (node (lf 565315) (lf 1112492471449255948) (lf 565315) (lf 565315)) (node (lf 66527500755017) (lf 7305793436785970806798) (lf 66527500755017) (lf 66527500755017)) (lf 3211535)))) (node (node (node (node (lf 106662426886276) (lf 3457321) (lf 106662426886276) (lf 106662426886276)) (node (lf 15637749927) (lf 1144037463741677664) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 9529876494) (lf 1630279) (lf 1630279)) (node (lf 16712016073) (lf 9445777878926756741134) (lf 16712016073) (lf 16712016073))) (node (node (lf 927837190414786694) (lf 3391845) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 35737416605737) (lf 1144019868133081152) (lf 35737416605737) (lf 35737416605737)) (node (lf 13893165199) (lf 14765416540) (lf 13893165199) (lf 13893165199)) (node (lf 2105577) (lf 8781532981377116962864) (lf 2105577) (lf 2105577))) (node (node (lf 14429642887) (lf 136352529252472) (lf 14429642887) (lf 14429642887)) (node (lf 8120705081) (lf 9150368779262130241576) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 10335879194) (lf 14967087323) (lf 14967087323)) (node (lf 9445854497302812360888) (lf 130856648556636) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 990895282651824268) (lf 1135014320024813612) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 139100905971885) (lf 9371954901322555981888) (lf 139100905971885) (lf 139100905971885)) (node (lf 17248821469) (lf 7305793435686459179020) (lf 17248821469) (lf 17248821469)) (lf 9408965512754617893054))) (node (node (node (lf 1543626759) (lf 3506487) (lf 1543626759) (lf 1543626759)) (node (lf 15704998060) (lf 1116976280136253464) (lf 15704998060) (lf 15704998060)) (node (lf 180326886875206) (lf 1071955127537877012) (lf 180326886875206) (lf 180326886875206)) (node (lf 16846282987) (lf 107762072190996) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403094675) (lf 3211631) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 1144052853481914492) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 1153042462899437660) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 8560172059089269456956) (lf 2056439) (lf 2056439))) (node (node (lf 85232590957989897477251082) (lf 1116999920173121560) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11585104751533025091634) (lf 8486529186987256873000) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725718556701) (lf 1071960074534895676) (lf 68725718556701) (lf 68725718556701)) (lf 17114816731)) (node (node (lf 855771350710796430) (lf 1008913530995081268) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341871) (lf 98415687041036) (lf 8523341871) (lf 8523341871)) (node (lf 15369789637) (lf 8560280119092047478796) (lf 15369789637) (lf 15369789637)) (lf 17249067261))) (node (node (node (lf 92919001391241) (lf 3162439) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906218125) (lf 1144000076923781148) (lf 15906218125) (lf 15906218125)) (node (lf 1679555) (lf 1062947930162167856) (lf 1679555) (lf 1679555)) (node (lf 139104127639725) (lf 8560081968405024210970) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86321931657363) (lf 3506553) (lf 86321931657363) (lf 86321931657363)) (node (lf 11363716797751741530132) (lf 8265006121918684200988) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 121510330785989) (lf 792710509358350348) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566565) (lf 108864805060676) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946378261) (lf 1144021518205829148) (lf 1946378261) (lf 1946378261)) (node (lf 68723570860085) (lf 7084360467899201519662) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976811344028) (lf 1062970467466182748) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 114852675792886373586534460)) (node (node (lf 1297089471254331416) (lf 963877535526600768) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4362543153) (lf 1114231) (lf 4362543153) (lf 4362543153)) (node (lf 128108608643271) (lf 84671925010446) (lf 128108608643271) (lf 128108608643271)) (lf 3252619))) (node (node (node (lf 9887652997285959254020) (lf 3539285) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12819243183) (lf 1135001673762045996) (lf 12819243183) (lf 12819243183)) (node (lf 13758931085) (lf 1112511166905303108) (lf 13758931085) (lf 13758931085)) (node (lf 16040911055) (lf 129752707727386) (lf 16040911055) (lf 16040911055))) (node (node (lf 7822230218758660702340) (lf 107212585435160) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466535) (lf 9371981903129110954012) (lf 1466535) (lf 1466535)) (node (lf 12618104422856248573974) (lf 1062927586512699406) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298276040562678857908) (lf 8781713136357328388164) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51131384569877) (lf 900827139132686376) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187757) (lf 8264979113515059462196) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862815) (lf 7231790286609372577804) (lf 140202833862815) (lf 140202833862815)) (lf 9445872513899808129212)) (node (node (lf 3154452519) (lf 1008922877850550356) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 12013633548) (lf 1728707) (lf 1728707)) (node (lf 66527500738601) (lf 8781532962685419290638) (lf 66527500738601) (lf 66527500738601)) (lf 3326223))))) (node (node (node (node (node (lf 548869) (lf 3490073) (lf 548869) (lf 548869)) (node (lf 15503532199) (lf 1144030866671910996) (lf 15503532199) (lf 15503532199)) (node (lf 11953940565910847266882) (lf 1112516660705427468) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 136904835916005) (lf 120955809267726) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918828892453707908) (lf 3178845) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11745419407) (lf 1116988374764159022) (lf 11745419407) (lf 11745419407)) (node (lf 7449731143) (lf 13288128563) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 8781650062872800903194) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5838675991) (lf 107214061830190) (lf 5838675991) (lf 5838675991)) (node (lf 1368215) (lf 7084387480700872769566) (lf 1368215) (lf 1368215)) (node (lf 1108003719927611542) (lf 846758102933405716) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2040055) (lf 127556637229126) (lf 2040055) (lf 2040055))) (node (node (lf 103914386186381) (lf 1116999921246863400) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021045) (lf 9371810779537410097204) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194654) (lf 9445399575458545303564) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 69827243663455))) (node (node (node (lf 9463472261) (lf 3326257) (lf 9463472261) (lf 9463472261)) (node (lf 15637881001) (lf 1117019164512288870) (lf 15637881001) (lf 15637881001)) (node (lf 98531217785703672605851654) (lf 1112516660839645198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 84672327663636) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015049) (lf 3424615) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879702701) (lf 1135023663994601556) (lf 11879702701) (lf 11879702701)) (node (lf 1695889) (lf 15839158380) (lf 1695889) (lf 1695889)) (node (lf 1007733) (lf 127555160834096) (lf 1007733) (lf 1007733))) (node (node (lf 84122774184073) (lf 878294296514854936) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622761) (lf 7084387486198430908456) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 1153006176130039834) (lf 16846151899) (lf 16846151899)) (node (lf 8523849851) (lf 140752387571806) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080563215) (lf 963877534318641198) (lf 2080563215) (lf 2080563215)) (node (lf 9298023808194401697948) (lf 9372081002112122585152) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772475619) (lf 8781532961585907662860) (lf 15772475619) (lf 15772475619)) (lf 70927023808609))) (node (node (node (lf 11208302727) (lf 3309885) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 810733704497758236) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012103) (lf 1112510064575086618) (lf 15638012103) (lf 15638012103)) (node (lf 59930565189677) (lf 8117459186528457113620) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 7748434236364146507923) (lf 3342703) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434227) (lf 7822176177757792567324) (lf 434227) (lf 434227)) (node (lf 14698602707) (lf 1153043562411065438) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 8117459208518689669180) (lf 2056403) (lf 2056403))) (node (node (lf 120407194837147) (lf 878296495806578716) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001394393243) (lf 9150368781461153497132) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441811996) (lf 999907978054975558) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 2072701)) (node (node (lf 2080612377) (lf 1144021519816441908) (lf 2080612377) (lf 2080612377)) (node (lf 17114341567) (lf 98416626565146) (lf 17114341567) (lf 17114341567)) (node (lf 15638241477) (lf 9445777877827245113356) (lf 15638241477) (lf 15638241477)) (lf 17249050873))) (node (node (node (lf 7379454313395251101828) (lf 3408201) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992653) (lf 1116979578671136798) (lf 12684992653) (lf 12684992653)) (node (lf 1925327) (lf 990895284127760444) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 107762474844186) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657349) (lf 3391869) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702859460757) (lf 8412616103305648078876) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007206549) (lf 1062926487001071628) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852433461) (lf 127556503011396) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129237069845) (lf 900827138461597726) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221977629) (lf 9297996778346138517550) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701911) (lf 1071978766232567902) (lf 69825498701911) (lf 69825498701911)) (lf 139105067049149)) (node (node (lf 12148121769) (lf 1135014321366990912) (lf 12148121769) (lf 12148121769)) (node (lf 106115557171377) (lf 135804585312350) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076843046387410583718) (lf 7231916388498450808846) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178765)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326235) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1117010368419266646) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 1153057303689166860) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257833) (lf 130851414065166) (lf 15638257833) (lf 15638257833))) (node (node (lf 9961593105863866925062) (lf 3342685) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16040452239) (lf 864793392700719162) (lf 16040452239) (lf 16040452239)) (node (lf 7449731087) (lf 990900781685899334) (lf 7449731087) (lf 7449731087)) (node (lf 1958121) (lf 103365904662576) (lf 1958121) (lf 1958121))) (node (node (lf 10671562903) (lf 109964250185800) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 8412580075608140677150) (lf 1515577) (lf 1515577)) (node (lf 6376104027) (lf 999880490264281108) (lf 6376104027) (lf 6376104027)) (node (lf 2039929) (lf 8781641079862801956934) (lf 2039929) (lf 2039929))) (node (node (lf 121506572181645) (lf 878304193461829676) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557138605) (lf 9371810782835944980538) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843297) (lf 7231916387398939181068) (lf 1843297) (lf 1843297)) (lf 141304358985951))) (node (node (node (lf 10000375941) (lf 3473717) (lf 10000375941) (lf 10000375941)) (node (lf 12550791341) (lf 1144050657881211000) (lf 12550791341) (lf 12550791341)) (node (lf 8486466157489772093634) (lf 882803943187972116) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960547) (lf 7231916391796985692180) (lf 7449960547) (lf 7449960547))) (node (node (lf 11879456909) (lf 3178861) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783057) (lf 1117015862554853472) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101173905) (lf 16577839214) (lf 15101173905) (lf 15101173905)) (node (lf 811091) (lf 8560280138883256778800) (lf 811091) (lf 811091))) (node (node (lf 101165338640532) (lf 878307490654584856) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526425) (lf 9371810772940340330536) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 1044931879700856880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523833403) (lf 130857722298476) (lf 8523833403) (lf 8523833403))) (node (node (lf 87421577519247) (lf 1116999921649516590) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592303) (lf 9371981927318366765128) (lf 4362592303) (lf 4362592303)) (node (lf 59930430971973) (lf 8560181039900245147660) (lf 59930430971973) (lf 59930430971973)) (lf 70926889590849))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 11879686285) (lf 954848892573876252) (lf 11879686285) (lf 11879686285)) (node (lf 13490495625) (lf 1153057304628690970) (lf 13490495625) (lf 13490495625)) (node (lf 1639370194860933164) (lf 129752305074196) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 46731190542357) (lf 3473779) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482931) (lf 9297915703657241051164) (lf 1482931) (lf 1482931)) (node (lf 1744981) (lf 1071984266676387944) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 127555966140476) (lf 1728691) (lf 1728691))) (node (node (lf 120409073901723) (lf 900827138327379996) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548349) (lf 8264979109117012951084) (lf 1548349) (lf 1548349)) (node (lf 123709890928845) (lf 14765064284) (lf 123709890928845) (lf 123709890928845)) (lf 70926889492573)) (node (node (lf 6509813785) (lf 1008913531397734458) (lf 6509813785) (lf 6509813785)) (node (lf 12819226783) (lf 103366106611772) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 7231790287708884205582) (lf 16443547845) (lf 16443547845)) (lf 17249050817))) (node (node (node (lf 106507) (lf 3244363) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1116985076229275688) (lf 1433647) (lf 1433647)) (node (lf 1053962173398220994) (lf 891820490371940420) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 13503584176538450182222) (lf 9445615755937240875034) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 117108257235077) (lf 3359103) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123072213014) (lf 8265105201110486532124) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1098999269653364884) (lf 693632417067646990) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114357) (lf 8560280149878373056580) (lf 16712114357) (lf 16712114357))) (node (node (lf 4093878293) (lf 1026927928028200990) (lf 4093878293) (lf 4093878293)) (node (lf 33538661785629) (lf 8486403089496225153070) (lf 33538661785629) (lf 33538661785629)) (node (lf 105784551419033653416149022) (lf 1071986462813962348) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139104664527069)) (node (node (lf 15369314437) (lf 1008916280780783688) (lf 15369314437) (lf 15369314437)) (node (lf 1153027620231151792) (lf 130853897306222) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 66527500755045) (lf 103363622961166) (lf 66527500755045) (lf 66527500755045)) (lf 3293453)))) (node (node (node (node (lf 1204359) (lf 3457315) (lf 1204359) (lf 1204359)) (node (lf 1333122668064800809) (lf 1035951072684589152) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 8412634141899923931268) (lf 1112496869630050318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241449) (lf 8781641049076476379150) (lf 15638241449) (lf 15638241449))) (node (node (lf 113811198828687) (lf 3318163) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941189365801) (lf 1035933477075992640) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695887) (lf 1062958375723958342) (lf 1695887) (lf 1695887)) (node (lf 1941737) (lf 8117450194722365145136) (lf 1941737) (lf 1941737))) (node (node (lf 14429642899) (lf 123158389719136) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 6641611585233067819048) (lf 8120639541) (lf 8120639541)) (node (lf 6376087635) (lf 1153002877595156500) (lf 6376087635) (lf 6376087635)) (node (lf 13872496543863466164280) (lf 122060555403356) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 990878240020267148) (lf 1026927928967725100) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 139101174472877) (lf 8412724209487914467392) (lf 139101174472877) (lf 139101174472877)) (node (lf 8657838173) (lf 8117414146134136815628) (lf 8657838173) (lf 8657838173)) (lf 9445881521099734106302))) (node (node (node (lf 13221666949) (lf 3408183) (lf 13221666949) (lf 13221666949)) (node (lf 12483674284) (lf 864774701003046936) (lf 12483674284) (lf 12483674284)) (node (lf 8486466157489704943750) (lf 9933086740) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 8117414150532183326740) (lf 16846266603) (lf 16846266603))) (node (node (lf 1812111379) (lf 3309933) (lf 1812111379) (lf 1812111379)) (node (lf 11879686313) (lf 1144040758854008934) (lf 11879686313) (lf 11879686313)) (node (lf 1646737) (lf 1112516666074136668) (lf 1646737) (lf 1646737)) (node (lf 2007267) (lf 7305793462074738245692) (lf 2007267) (lf 2007267))) (node (node (lf 32437673631771) (lf 1008913529116033048) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 8265096200508301541416) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 12617580604) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 9445804943405474496604) (lf 16980599003) (lf 16980599003))) (node (node (lf 122608365592731) (lf 878307492533633076) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341791) (lf 9372081019704308629600) (lf 4228341791) (lf 4228341791)) (node (lf 128108474425541) (lf 129751768203276) (lf 128108474425541) (lf 128108474425541)) (lf 14167680482238152835136))) (node (node (node (lf 110512261111943) (lf 3260741) (lf 110512261111943) (lf 110512261111943)) (node (lf 1941677) (lf 1035913685866692636) (lf 1941677) (lf 1941677)) (node (lf 876635) (lf 16577331248) (lf 876635) (lf 876635)) (node (lf 15906726117) (lf 8707854076080038838292) (lf 15906726117) (lf 15906726117))) (node (node (lf 83418980732527781374738436) (lf 3424633) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64325255864341) (lf 8264952078723155656732) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544200348022960848916) (lf 1153052358504087662) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121131109) (lf 8560280145480326545468) (lf 8121131109) (lf 8121131109))) (node (node (lf 981886983818403986) (lf 1026927927893983260) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723839311931) (lf 8486529189186280128556) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053717661) (lf 15973023854) (lf 139103053717661) (lf 139103053717661)) (lf 114852675792889672658419772)) (node (node (lf 6510092317) (lf 1144021520219095098) (lf 6510092317) (lf 6510092317)) (node (lf 4362575921) (lf 108860778930246) (lf 4362575921) (lf 4362575921)) (node (lf 61029808365639) (lf 8707529813608332689422) (lf 61029808365639) (lf 61029808365639)) (lf 9482770506747171569856))) (node (node (node (lf 1206980094170578948) (lf 3391829) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 61026049777679) (lf 1026915282704957484) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679501) (lf 13154312260) (lf 1679501) (lf 1679501)) (node (lf 16040943847) (lf 120956614574106) (lf 16040943847) (lf 16040943847))) (node (node (lf 6641530511650192507012) (lf 3211649) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515671) (lf 8486529180390187106332) (lf 1515671) (lf 1515671)) (node (lf 1761367) (lf 9530572814) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 8560289157077627813956) (lf 16443547861) (lf 16443547861))) (node (node (lf 6241624093) (lf 878297596123529256) (lf 6241624093) (lf 6241624093)) (node (lf 95509714830349899919622172) (lf 9150620984139798331438) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025195679) (lf 8117206980551277395980) (lf 123710025195679) (lf 123710025195679)) (lf 9445872513900345131228)) (node (node (lf 125355869667460) (lf 1135017070347386952) (lf 125355869667460) (lf 125355869667460)) (node (lf 581699) (lf 882803942651101196) (lf 581699) (lf 581699)) (node (lf 66527500754985) (lf 107761669537806) (lf 66527500754985) (lf 66527500754985)) (lf 3244303)))) (node (node (node (node (lf 1089541) (lf 3522857) (lf 1089541) (lf 1089541)) (node (lf 12416589993) (lf 1035953271707844708) (lf 12416589993) (lf 12416589993)) (node (lf 56630687899719) (lf 12013649934) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712016041) (lf 9445795893325266255886) (lf 16712016041) (lf 16712016041))) (node (node (lf 927837191354318991) (lf 3457381) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1369121227842879528) (lf 1026930675867746376) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16040845519) (lf 16577691740) (lf 16040845519) (lf 16040845519)) (node (lf 17248886961) (lf 108863462883376) (lf 17248886961) (lf 17248886961))) (node (node (lf 7895918115861830975622) (lf 138551552508028) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 9297942731852075089960) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 990876589544407066) (lf 14832853203) (lf 14832853203)) (node (lf 1153058410315284664) (lf 140752253354076) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302559) (lf 878300895061114926) (lf 1302559) (lf 1302559)) (node (lf 139100905971869) (lf 9298194946625347829824) (lf 139100905971869) (lf 139100905971869)) (node (lf 140752589668572) (lf 107761535320076) (lf 140752589668572) (lf 140752589668572)) (lf 2105473))) (node (node (node (lf 2617368583) (lf 3522871) (lf 2617368583) (lf 2617368583)) (node (lf 15704998062) (lf 711654512695427100) (lf 15704998062) (lf 15704998062)) (node (lf 180326886875204) (lf 846775146571595802) (lf 180326886875204) (lf 180326886875204)) (node (lf 1958123) (lf 8117450179329202356244) (lf 1958123) (lf 1958123))) (node (node (lf 14161191059) (lf 3244399) (lf 14161191059) (lf 14161191059)) (node (lf 12953460905) (lf 8264852999531353325596) (lf 12953460905) (lf 12953460905)) (node (lf 6107619411) (lf 1153057309057876060) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 8707746011679214305340) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957988797898440714) (lf 1135014318682636312) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 94905178124558541550665754) (lf 9150611973642008690728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861204) (lf 13154451524) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114816699)) (node (node (lf 999886538786652302) (lf 1026927929504596020) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341855) (lf 135799082385420) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132933) (lf 8707854071681992327180) (lf 130307766132933) (lf 130307766132933)) (lf 141304359002337))) (node (node (node (lf 110511187435657) (lf 3211591) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685025453) (lf 774706006990356510) (lf 12685025453) (lf 12685025453)) (node (lf 1794253) (lf 1071955129416925232) (lf 1794253) (lf 1794253)) (node (lf 16980484325) (lf 7231970438291049119770) (lf 16980484325) (lf 16980484325))) (node (node (lf 99516071190675) (lf 3539321) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685090997) (lf 8412580074508629049372) (lf 12685090997) (lf 12685090997)) (node (lf 121510330785941) (lf 846753704886894604) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566549) (lf 8560181070686570725444) (lf 8389566549) (lf 8389566549))) (node (node (lf 1946378253) (lf 878294296917508126) (lf 1946378253) (lf 1946378253)) (node (lf 33539064438813) (lf 9150395804158429397038) (lf 33539064438813) (lf 33539064438813)) (node (lf 9298167940976811278492) (lf 1071977666720940124) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224768221)) (node (node (lf 10625756967207314882584) (lf 1008913531800387648) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 8657575985) (lf 2023560) (lf 8657575985) (lf 8657575985)) (node (lf 131407277777095) (lf 8117261024846317568014) (lf 131407277777095) (lf 131407277777095)) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 3359063) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702671) (lf 1144008873016803372) (lf 11879702671) (lf 11879702671)) (node (lf 15906611405) (lf 1044942877702815812) (lf 15906611405) (lf 15906611405)) (node (lf 16040911023) (lf 130852219371546) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822230220957683957892) (lf 107212853870620) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466519) (lf 9298275991627431346204) (lf 1466519) (lf 1466519)) (node (lf 122609976631495) (lf 1071934785767456782) (lf 122609976631495) (lf 122609976631495)) (node (lf 991351) (lf 9445795923012080205892) (lf 991351) (lf 991351))) (node (node (lf 51131384569869) (lf 954870334661230632) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187741) (lf 9150422829054728552500) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699612319) (lf 7305577262904345001996) (lf 140202699612319) (lf 140202699612319)) (lf 9335178535360133824700)) (node (node (lf 6912548903) (lf 1026937276360065108) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 9396215820) (lf 1859779) (lf 1859779)) (node (lf 57731139051561) (lf 9445615749340171108366) (lf 57731139051561) (lf 57731139051561)) (lf 3195157))))))
set_option maxRecDepth 524288 in
private def p30606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3616883cb069942ee3a98f1aa1731d5454d50b7879e0f2c82550b58d8a18f42f38686a1672a7454a87a7153142c62cb8542a15f0b441a650ad85ee0fa270cc7510eaa3862283c70d0a0d42ae368863b07fe11ba854c81503b5429e1eb82a0a14b190c36850a387b20dda850c2550479209e4248826a13f1304368509d844a04a403148cd919a1ac282fc02f030202f407f48b19162238c82f509b89be426684386d0a12f008c2d787dca12b043c8115093897212cc5485091803211ba824c1b52091423623c908c8fff238c3ff508d87f242342ac508f89c6137431d508d89c61374840508b807207e2844c5830e1a046c283480191a22002404c80911c22142843c3ff0c8211ba841c6432105421602180a90135420e32086d0a10318ec2374fff8e1a3ffa31dc63d0c761b4283fc3d703c141f6018808082ab14a40aa50618062418283dc3ff0da141e631f907784aa08e2594c26f067208fa592cb2906a22c9283ac32f07d141ce2c88542a0e30f54150506f87f2113c814506d814a41ae12a88aca0b300c482c5069814a22b2833c52902b1419602180a91ead211646188448fe321243f85063851e412a830c255010d20564618814a0bf208c150505d91c62222826c28f2099229e45388d911e9416e31f846ea0b309540f950578a3a162282ac28f20a718fc11c50518de61de2827c0430146026a3c0c0bd0f01413619c904b8c7e08fa824c0bd208f14a40a9445b88be116c822c70d0e12160a821c2fd0d9a1792301c603081541061a18154a07f057c81280b720012036461880c8ec31d843b586d0a07b094c0fb503b850208e281cc247206f40b403c503584be0b12819c755049205fc3288f5b00f540c645b888ca05f0b4c00e502d9eb61942815c28f0139209644b88248c47008c3115029806e11e42728414a04f11fc7bf502580de00840b68076a047019c0328333025d40860ff8f3ca03f008403e8f5b0c9d22de44b88b68b170ccc09845878b1611942c3501d88ce11b42c246818d0219e4237501b822e14127e2c709079a3f123ccc7090f313f7e16780e906520baa43ac87508b113d638384f48e471c1c39148ef9fbe23ba80cc8e311613dd63838f74a02f03ac0cb5015866e3dd2804c61f2011404e1e387c507e14046075812e867f0b2409b833ea01f058c806c2c9067d402e17b82f3037923c647888eea0131c1c19a871ca00f146c0d6813aa00b0c0c1f850039ff601e2429c8e310a5400609d8ffd9ebe1f9a311cffd00ed13d631184f49fff13042834ffd88123fee3f8884910b53fe643088d10fed20b646c882c9fef034416d484191e221027fac16b1c453fce3078ff1840e179a7f7c1c305b5201e3838335100d3fb6383861b0e393fae378865f0eed3f4e37f83171fa53fa638383350dd2187c38e4fe78c2e07ea7f2c32d078e0afc1f5487f81e2156a419cfdf10fd1f8e3f1883285b70b1c16d4fe38e121ccc3ca487791d221da3f0c7e102493f8638586051f8d3f7e47888d29fb70c8437f8fda903b232440e48dd8cc61df2425c84b11af236446b47e18fc223727eec7330ef13f6e10a87171fb3207446488da9faf0b3c19282ea9fab0c8437f82c70db63f4e38b82d9038720ac46a41bf837e0c0c0e14fd18fd23f3e47188129f9b1bd43bd484d8fc621327e5ce8302be36f2454c8c911513f2638386eb1f8e0bd438e48cb8e0e1bbc195871c8fcb1f9446586b0900b20ac4024fc78b46179a415c8e910553f1639f8798906b1f9441a82ee914723c44514fc3841619fc2f448078dd21c723f0c7e1100d3f0616887090e7e1b4274dce9b0e9e3a5a7dfc72d067b0b2419e4fbd91e221fa7ddc7330f2d3ee631c82389f6f035c42b88039186200a7dac4c109e11e0629181528efb1e0435a877c9f671c3408984c10a093ec638386eb1f2d3ebe3838fae9f231bcc3bf43f38e0e3e42099c6b50d8e13ba096c13305ee04b21f7c3f305e60fba7d7c3350dda1c827d6c0bd02a53eae01980809f531bdc2e84fa7866608b2456c0311eb11f7e075802f0101180e42c86030fbe22b27d2c26b090600c404148b39166215646888549f470c041f544fd8e0a13f27d0c481005e063c0404f9f86621c8a7a3c0331e8d10ce1fd84329f3b1c1c27ac3350e4513b627686b909e93e6e35a86c709d5098613080829f33081c2f44f97866a1c827cac0f109e13e4e19b87229f230cdc3904f8f8dd61c6a7c6c29f1f171fa447188228fbb01e43f587dd10aa102a7c4c5af0c9d3e1e3f68f859186222a7c1c4c30da13e0637886d09eff18e42374f7d80823dee13a808e9ef314a4237407980de01e27bbc0af1ee53dd6374871e811f01c40474f73849e3d627b8c27f01393dbe11580669edb0cbc1f84f6b91d2233242ec8e110b93da6177882911e220d27b3c22100cd3d96020808e9ec708a40334f4d87a61ccc7a64f618fce1fce47087f29ebf23844044f5d9016238c3fa4f5b916e225c3f74f5988ee020a7abc49701393d56230846709753d4e29b86df0eb13d461d682c906a60cf27a7c4bd09f53d36384857d0f7e1e62073c0dd01ce00727a5c3cd0e7e0d327a4c4a3014107be0f7801c9e8f11f420b46858e121a147a2c20b0bd52e0e18b831d17053d0e10385e49e83044c2824f3f86220d441f04f3d8b4217620f4c46b03d20072388c6ff0e21) (ReplayFast.packedGroup 6 0x6ac0465183887645e28c0c0410912068c0af917f811a3d8403b517d8c663de28bdc5cd200d45e601185af22ef457c03b51758c7e3de28b9c239047a080c8b8c3c90525177e24d85dea2db120c8b6516f890609ac0188086a2db0974043516b9ff642d2401c8030fd9452e377914aa2d345747b25167891a06b40485165817a00728b1c0f70df603e2815c4a32055108e24385d50845458605e88f8a2bf3fec205515d8fea456e3f48078a2b318dc31a86d0a2af02dc0b288cca2ab07cc0fb85cb05d5454e3f88874a2a3437c368863708dd453e1fc847b08dd45363658504820311ec0805141891a45028a5c32b0e3d452605f84cc8203173486a40fb8202004c07d514784ae07da8a2c5210a4642ba128c63904a208e28a1c52b0da1435e1478fb08ec71dbc3b190df21ae1b42311c17b09a2188a8a0c1ad0119448e12b9122a27f3d847b2513d89a2102289dc7f50fd201ea89cc3270df60baa89bc7e700f944d601c85cd083544ce7b0807c8f3b0f3439f879ca263168c2f2512f9152205a892c80d08b1448e01c847b0b9a106c31c912503f607dc1939122a25b143c2a0512b90b644a63f88076a24f0f24857512588f6172433286f30835448e07a82ea8ef71bcc3bd5115a22a447a890c4c5018d447e05b8167027544763a1834ca2370c3488cc1150232007288bc80d0ff20232324c74f0ca9191e26880250c92191c2a2888b2169445640490b49ef3127c7bc511380920072888c74f0ca1443e87480629f5711f47d5510d913a2292885c6870b0e174c27b8428a213143c43a5107893a013c13780a0a20b145409e510389c21b42880c17b004201f287fc037083543f62f085a8a1e3194422b8542a19b16f42e786d0a16b1344206509b8b8619c284bcf5f0a2a04ec0068838a07f02dc09f50218baa109a431c5c310c5407e015822100c5401e23c803709ca106a800c51b11b13f4e24e804f01413e5613a8f649e9f06b44668f3f8012023279ec62904ea19ca2efc5df086523ee24e804f013523e602483fb118923a6168909a8c070fd430148e78d7a42d2311c06f0c45238e039903e91c301bc80f47dd80461f7246cc021200123461fa9096919f1b6c7e948cd80e6401a464c7032041230e37d8f9491771c0c79e45db8e06176a2ecc7030bb110261fa8408881b0fd4206440787ea101a205c3f508150cee164833a89f71c1427d489b8e0a3d3a38ac6ff0e291c6637f87188e271bfc38947178dfe1c5a3c6c7010f191e2638087888f171c043c5442987ee10a20a0c073028104e60398138827f01cc09f413d80e604f2211c3f70845109e1fb8426827701cc09d409180e2024216cc2c705b10b7616382dc811701c4045409380e2024a046c071011910961fb8424909f0eb479f407780de01da03dc06f00f501f6037807c90931284866481f909e207a3edc8d90fb5203e424880e8ffb21243fe483d91c620f2441c89b110521ee44d887a83cb23240f2489f9192227a434c8c910d1227647488cc912f23a4473489191d22272439c89711f5211e44b884690e3230c47c400f91a2003a430c8d110c120e647088388fb323843ec486f91c222ea436c8e111211ac646786b088b321c422c486b90de116241ec86d08b120ee4398458907321ac22c42ef907a0bba40bc83b05dd1f6e41c82ee83cb205c0f2400f8fb6003a3ecc7d9001d3d9624480711ec9406e0168416a02b1c1c80a4ff18e163fc27f9c70b1fe53fb6264901a9f771c247dd4fc9866a3fb27e1c70b1f85181e3038fc89f8f1c2c7e34fe58f8a3f927c9c7071f253e3e3838f8e9f3f1c1c7cf4f978e0e3e5a7ccc70b1f3110de1fd8436885f0fec21747958e121e523cec7090f391e5e3848796899b0ff426647218e0e1c8238ec7070e391c6e383871a882b0fe420a479b8e121e6a063c2d3018d1c7e383871e85d70b3c17545e78e16179a7a2c70b1e8917ae38585ea8bc71c2c2f14f438e163d0a2f2c70b0bc917a638585e8886b0fec21a443187f610c22d4c3ff0b51104e1fc841288370fe420d441987f2106220bc3f9082d3d063868f408a071c34281450b8e1a142a282c70d0a0914263868508a0870fe487846c38d86410a814c3f92051421624b90849fd31f1c7f44fb184ae3ee230dc61b1f613d1e1fc8f46a1f7133c2ad50f9809e12747b8489591862252800c06f02ca02dc800807ca1ef092c11c50f5849607da879c1f30df23f5a878c03908f2138c2e7841aa1df126c23750df8a42437a462c02b00390a0e141830c8b87225c46245b78b6e170c36850ed8f0a19ca874c04521d143ae015822103ed43a6023830ca1cf102c459c8b30c9d01b6013808080d701ac008806ca07718fc81d4f6b8eaa150a41bc2ef0d623dac41b50e5844e0c32871c4c30a5d43860d7830ca1bf147c368483f85de213c41f480b91c6202a7e7c641047d22267e78888a1bb0fe42388414a19b14a40da90cc8fd3238c3f450db98ce31a418650d987be1d3c54d50d787fa11ba86ac3f90072105a761c3df1da93aee75d874f1d853d2e1688f4aa1a7277c4f487a713c9222e44588c310ad434628e855aa19f1a0c82550cd82a6432e00b809aa1931cf43cc50c78eaa1942862cf8b0541430e2d581f8a1830a2c18650bf808600a403150bd8e1a012c284509b8abe156c39c86f3213542b61e290ad0389)) (q (ReplayFast.packedGroup 6 0x1bc43b487730a6243bc239855b0a3a148c716900715ba072c76d8e650b2a069443e815f1b3600bc04392a705ba2c3492c81be85bb02bc74841cb8dea1bcc37886b505ba072c1b783db17024a9c9108b4906be2df21b7c6b506ce0d6c1b78ad1172a2e5c5c58403215e2e4c18182f300be04c2568d2a724422d3a0e5c6f50dd21ad456881cb15aa075c5c24ad5a54e48845a5835f16fd072e1b3835b06de072c953922116a1072e5c6911d03962c42568c6f50f661e9c568835b06de2b541f78ad7171e44740e58b1295af485c7e283d303962c1a56ac2c315aa3f1415e8b4c95ab0af45a94ad1a5622e1c90b83d303962c1216ec6f50dd221f416e8ad90f664ac456a42dd87b61ba43788ad70d6a1b4c16e8ae3254e4884568835915b50b7618b87a705ba4adc2f792b115ca2b8433d8fe295bf17ec38b4ad795f21ecc9588ade90fb1bd437986e90da61ae45788aed15ae0c5c7a08aef097a136443e87e305b92b7675f8ef91cda36941ed8595034a2b7455f83c5256938b671d83db0a3a148c72c8e2d0b2a05840d28add157e0f140e082f707d943be07d8e4e9d230f7c748505f87f643ba6d2c17302c2369482f8e6c906f168441b52bb82be48ca95cc04f093a10c295bc82b11aa488a95ac32f07d94ace0898506a5630b0c1f752af91222352956c01103f14aae0e182dca55311e420d52a785720fba952c03503f14a8e5198a4701a2293a950c275053d4a7e12a8082a53b1dbc3b48f30821b0434063529b8eea1dcc2e852998db21c5294bc5510de61dda94ac57d01df0f4c3cd40e181de038400e5293a19a49ee01c841a827f02dc010927b027d4a4612c83a8a51f094c11c528d8222043400e528ba1d20072944c02300f10a36144828d06194a1e3b6855c918b11a44624f4f9ebe1fcc2468f4ea50b16bc205528384ae08f28bbc02322ed4a0608b801c954717dc551527f8a0a10da93ec02b03f149ee40687ed00f949e638587090d0d024e0208489012549de12983a8a3ab1b6c8ea52758046400c204527388da08f2938c16900f549be0288432a4db00d407b47dd87ea1f728b3d167119b3d74466526ba1d201a2934c1b52109499e1238650a4cb067c2c252639e7e04ea930c16b0a2a04ea92fc17b246e49767c38540a4b7214c89e44278082109a2b1c62904ea19c22aec55d08be158a92cc477014a0202045c2a1104620843f487f300f2000404551c584ea471292bc15f048e01ea92ac46d029e08fa929c34906961e5a928c119021e0192927c023240949367c28546a497125c25d52498f0a15c2923c7f1118d40b6816807ca48b010421252438eaa151288fc515223d490631c823ca47f222c2a2523d867208da91dc7ef0ff601e4000808ca4730d0c11e5237804205ec03b523582d648ce0118076a46302f4402c34302ad049616e8805024948be0f981f70c26232a916c6d70e2148ae33f820b0bc91cde3008fda8e6b1cd439b846ea45302540e2478b877a1e2a913c01103f5177e22580490bbd186e1fc847908dd106630d8faf0831489631f90f68f7f1ccc3df8776a4471b6c38b5221878242ba90fc04f093a027290ec7270f15486e36f831b06d23fda90cc7bd07a21a0c7dd4bad8e7242bc1e48fb0975719ec3cd4ba98d021e5a59ac47120352cce1cf8fde869b05141a64b3197522cd459985ef16612ea65d585fd0bee2ea25d5cbad0be62eaa90bc7330f3148560578084a0e7143c83952138a3a127c2375211800201da8fdc3f723f54436125846d0a46148411c823d04fa42ba2ecd10d0bb1483e3a3855884c300c4130501d88ce40742c183d30f2d483640e882ea39b47347d6481b842216cc448881aa41711b42ad5209805e063c043510389d2440a903c52903023eb2902c17500ed480e22c8f850a7d480600787eaa3ff18dc31a84e309ba1b428fec1a3011947ee810862910d547e644084faa3ef12842c251f59eb601e28f9c515107947c60108078a3df072415051ed8fe6208221ac3fb0b46007421a843309323fb28f5c48d03560242873c3f50b5e439a8f4c7f323bd479e29481c49077426c41d51e58e7242ba8f1c12101f947860dc809aa38f149c8e345b98a4e14942dc51df80821224046486b90c221aa8eec56f09ee10c28edc27501213dee2478f7aa3b3134489e888b2259475e3a785970a8d475618b8712a3a7157c2ad86f30e6a1b428e8c0b72335473e39f83cd0f2d47361e58156a27b009489e45b98b72172436851cb9f0a11628e4d12d230a1ff444751c78c8611ba8e2c1a3091e024433891c38b861fea84ad09500c947063f8807ca37f046c28451bd8c52193a053c043014d46ee289900ca3731fc481251b78a3a409a8dac48b10710a0e04d8283013946ce19482eaa2bf457c03e51b1880627828d7c0b503f20b5406a51ad89be4562860c287218146ae0dc81bb06190a0e1e78282a3531324283512d8b2644b2053c0a71ee1469e0c280bd02ad469628e8558a34702fc27f84cca34306948cfc51b11c5467617981c0a337069428d813aa333012c026830ca1c300e422f852d0a56433420d5021890e40820d9c1b321c1465e8ac846e90f3227c43c5195897a13ec26c88771101464e28a81a3222e04ea8c8c12921d1463e41a88190429463631d8f78a31720543fc518980a60c328c2c48d2309461e05b80d6a30b) (ReplayFast.packedGroup 6 0x11a400e537988be11b43325377806a0b8c0fd5375802a07ca9b9c0bd02b14dc6386811b061904e60b28138a1db122c876536f8876102a85fc127217d43ae2d590ea814f125c053536d821e04ba5c9c2491725049618a8124886b1afc21a519382c6464a88ac0252229459601a9164a12f01cc84b4e5982d6396209fc165027d191e22b8646a06701bc8194f6f88a23dba98fc317263d4c5e36e93169db7058c76d4adf8dae2b7a938c24924e148a61e792288c470fd431141e58596079285ac0252169233e16388cea683096c9a0530b862e4c2a732c02b1cc94c0e1d99302884f122421352fd87724bf256cc49115b12dfe2f98b7ea473094c91c4b11815a2c425d6c3871759488e18b9222919317cc46448b39166102a904c48124114b2e24092ca9faf0e447eb52838c724a0a0e5c03303952cce37a8b32a6d7044c7ff4fed8e1a3fb27e4c6eb1f914da6404840aa6cf1b4417281faa6cb2aec54e87af1579170612b85c0a6c70fec237505f8a46417a9b0c43b20413d9e02484491ecd4d7e24c83fb236d4d762d58664a6b71fb4919535987be0a829abc3c305254d563ba9344a6a708a403553518c5219c27bfc3fb092211d47bf466b8cd615c2939d2310686093493952498b2249227b7c0b11edd4d3e17386d09ecf00ac7b3534d8df21742900c2cd0596008c9009232a693168c9a4534b859a0b1c010817b01b14d263048f42a2d7008c8b5923695c72c1c57192328f0306143c05347888a406a59ac44f16691f263e49014a68b148c0c58560a3b305c48ec5343849a0d0413e8236a68318e41a0823aa67f164c287925ea67b223c3f8923691d311cc249859911d13d9e0588f669ff310ec8bb4f7d808212247fc8f7ca67700ac7b345c1805608a42e081f69ff73fec8805339866e1c7a99bc5d50c054cd6248843095ab02b401380490922112456a5333893211ba212c0ad0849037e06f801ca663143c2a148e58a2e1f944728758a65f091c468507b87fa41ea8e8c15d23a14cb61358664a30f05748c3532b8dda1c6a840c3f909ba15248405329889a171c5a6448587ee143c2428838a64f15f43cc532588f611342df8416a6471234582513588f644d290ac02d088a105288ec14f2239093e12792148adf06ac24685930a1e15ba990c02f010d46d628791b491cf239c857531fa616070c8ea52258502489298ec72d0eb14c5636e9314a63715a443e531986421c4a98bc37105b14c56325872d06c21d5a989c32325314be61dc92f8a6231b5438a46538ca63d6c03d4fbf90823efa987c6e105b54c3630f8f9ca6171b6c16c53098f960cc47ba5307821e06f223ec6db08f94c161e8879aa6071e94980c7270f194bfe41582d89ffb225c46a4673891e19ca72cc5151cb23ff403d52fd8e5e1e3297dc1ab1cf14be6397856b0f194bce37792f2a5ef02dc06c52f586560baa979c32b0e414bc642287ec9faf1bec07a8fd6a5df057c0ba8e76a5db057c0b68e26a5d7068c0d28e08a5d3059c6c552e7922e0072215c11d08563ffa972c3cf00ca019c92890950252080c1864ebf815a3afa971c00502754b8625c80669f170a947c5807aa5bf1bb41f952dd84160a4a7fccff920413be67c98f9d00d515be77c856ea5b70ccc18652d989ea3e4c03152d7872a0fba96ac09125a747b415052d187b21d4c3da52cf82ea01ea966c02b05be08940f9429f853e0c6415052cb83264ada964c52310094b1e3b986d0a57f147424992bea083148c0c59040a58b0c348608341046d48c60c19230a5870b8c01a81f2a583013c00e422785be089c0f952bf8b32162295ed1ed053d021612c8084a56f00c492e52b58062099c041529d88d61a1a92ec267010d39b61ec8e6c8ce719cc0475253a4a60562922c04900cd485e1a48236a3bb0104810518988c208f2894c339214143ee01e81a701193f7e3778fde8ce71fec2e18672a1df00ac87a4f738162009c7b950d589221124827c04908653f8e2d185e29df322643fe808c9db714540d1813c9d7f009c7ac4e919f1a01ea736c75306ed01b6240818900d9399610d81f29cb305ac09d4e3b9f0e01ea716c2690c7248e26d2c5cb0b761b426cdc4a101352e5e248845297271d54314902c96ff07fc5a9c5a10bb52d461cb877c969f0d0c11d4af989122be25a6c47121a92d2e0548043212a4212130c477015e09825a4c51502c604ea589c1770b26143c7b54b11804e09647ac40a38086028c84a904e960f008c204441388e211042094b058a1e21b43f98593230a06ac01d91dc95f321743f98041248a023427b926495df11fc23686590ac12bb62cc84ba95cb091c03c4ae382b643ea570c73b175114fe204888b0a7d2b7642c88b70c992b6e238844108292b6623b844915af02b425d4ad580ca10c4089902295a305d444dc5432252223a354c0c50999136e92e807a89af136c35484d690fb042c44d476f8e4e1e2223ec3170e29109623b806c80a301448c441cb88fa105202cc6f10dea072c0648059025904ae02e833302550dbe7a787e685bb06d40ac42b582d23d3a0e5c76f03960ad4727818f1b6d0ad6378876f056a393c8038ee880b3017402c81f8856b072c0ad92330fde20943b986f10ede1bd494e8ed11c9e0b7495283db0482083c15a82a51d510d7e243842485bb00d40fd41cb89724a7437a876f0de6))) (q (q (ReplayFast.packedGroup 6 0x452c38f86eb03f144365f180509f5b008c8ad4d458316055c1c59344821b01440868be3a80643ba5e4c1831f592b9e18582f9025d23a616781f291a312840da809a87cf1e040cf91de87c709f41f182c484331124922410d848201443228401016208643508221005643bc9a192cd03e60b3c17285d10d7e1b2c1ff85a5221e43a400e9239021908660288221278d0146a2d88d10432008ca2d85af0816214442e8249244a34f402880ab21f209fc69a88e91ead014610c945b00a22f1c8bc4219a8b62344a2d85af0bda19142008075179208645f194590156097c87c827f1eae08e49d88237009a012c320819705a22b9c2e886b305ca1bc496283e707512b9e2298ae697c72f24011945b0b5e102c42c88b70156125c351847304be09fc04f8f5704724ec411b93430032012c313846d0e8219345d481c10e8e16648d2924b0856160a10ccbc928b617b432284010156097c13f93c726ee3d5c11c8237043e0864025864105a24b1435985d09793516c0288bc928b245e25e4c0510046516c2d7840b10b61fc442887f322f240940af8ced1a06489482093b11a2a067c137848f01212f1e0b681731a0d23a601d90208233062c9644051a8b604640288d3922f1014608c802328b616bc205885b0fe248949e3820f249e2f8c5f08d5f00a24cdc6a24119806a0924011945b0b5e102c42c88b708e62f1c5e88bcf244a44348bc8d3d02b6057ca178d190e8e469c05e8781214a0d241a588e9038a04642739382978f0904a2d92c3041e45e40af922527022f1c5e48d2500a24cdc68d545b8d42354aa2cc17502da343269cc17302ea34e29fad14b03e901469a193c704320fec01a93c7043e0c3402893f4a8af0d0c11b54559eea1c7c3768560a32b041c8ca54538a4623a25a7d23108da2d3aa28c8f10f19513e3d0931ea89b1e0c85987a90f562abaa25cd6d08763532a24c5570efd511e168823ea1cf18a487353e78ea24f9aa22cf19288710ec78154419aa610ec6a151f5a3ea1952a1fc48d107150f646581f8a8773cb46ac85df1e1940ee126903aa7c74f8c3f754398df246caa1bc459286b3e142a250ef844243baa19c74f1d9550c65f58be9061950be314864ca85b0b3c16883a2a857147457c54298c521d440bc902ca84f16ac81e54258fde18a445b8f88a8471afc2e851f5804647d2a10d3c71a152e4e0bf8b92a83f05d4858541d82be069487250b18e9e42c28f1d40b034a478a9d9c5230316157a7b1c04301523d8a972c043015241949729084a14b06149d94c91a72232427e7c23f1f9e42928d2c4730b324692a0dc229207944de0b29389226d0dd616a8374a66305d42c99330a83316ac9e15049830a4122a0bc2d503e94a1e0c89286a82b18a47c453378b5e4cda9b7c0230b5e4dba99bc02308764cda921c4d10a1e490aa09c17b0e9e40b27e9c1b31fa550462d7843b0fb918c619187168a3318c428c8838a81f094c1f4420b841617a2a06c52302b1502e0af919aa81307341504f8d9f1a2b92a03c1b5032950163218238a80716ac3ee540185a2412a7b1c02b1ec5445628a9114a713122c9c453ff817e13aa41dc62910754ff628a84d102ce15022c6c5070b194fee12287550ca94fe644f85b29f773d2c82547c18f823eea9fbc3c307d54fd605d801ca7e718a48da51298c4e44a29f8c629090e20e29f7c629090e20f29f6c3c70f351ee62cb87b8a49b493442b47b987be1d3c3dc53eba18208e29f4c33906ed4f9e3148650a1e309143aa817721e122a645488daa7cb227445288c8a797094c16f81faa3c7077405a91e28c07121c301509b82524f2a301c5d50c0522ce1cd81f88c0716bc314840b1166180c42c829721354f8e45b8654a7c30f141ca83e8a7bf1b2c2e853dd86d24c7a9edc0c100394f667ec8712a7af3f6410953d5859e07e29e9c00516914f463138650a79f0b3c35d86cd0ba207e285fc22504360c3284ec18302ad06e604a81b9213a42fa9e6c10f06194f2e170926ca14f091485353c990ba40829d0c01d0176430204cc09d08c6119c250801d047e026408a93a0a78f094c96153c58322156a9e0c25320a942fe85f81c0837300ac02181b9012a4f0284ec02b0086025484e81b2a75f00ac11293aea20f0a840cf9106a787094c9bb53c1a13a0c3283fc16120fd0a461488fd2a77f0f441e187d6a72312749c853bd848a431a865c4a1036a432c0ac53bba23a08fa9dac51527694ee61ef93ad0c914ede0f188890a8d4ed60b18540a1cb0f7c2ca81e0843b087487253b38a4615829d8c34304a608da9d7c2e103e54496039851b224a47429d6c2a527574064411512d82e21344896538980e64e229b9c52926e54ea62e286d0a74f3fb447c53a58ba21be40f953a3878a0fa29d0c3cb029607029cfc1770b262c4c444907ea0bf120482f51a78a46469a9cec59727370f6c0f05399808600ac8174e2982da057c0ba8e28a72f06749b9819aa72b3e1c03e51e1809647829c9c51502d6150a141c04d05050a16142809ea7231c2c386938f809e10da577c47f15de1992404d13d1012447a7fdcffb22794e363858436a2a311fc8a8538b82ea44b29c4c51b10714e1e28d81a502794e1616982d102ad4e0e83d801ca703148c918537f817a060c01a82e301fd450e2969142a6fb08f48938238975b07ec5d68664a6f7) (ReplayFast.packedGroup 6 0x148c954ef87f211c482d54ed836e0d249b954e38946538aa75c2551d7d499e3149266a9d31b2c35b84eea9cf214442e9360a9cb0ce494154e3a05618fc147801908de027c88e904aa9c300dc56d54df889a40a28edc48f23b5537634d83e695af113c56b50a9a1521fe2a6dc0ab1ead01b6056806c907b11cc1fd84910e6a1a7434b8778880f16bc31483f52032214c41e8407285d53663a787551da9535e129823ca9ab452c07b54d395f21f9a431d1dd10c653462ea8629090e19c2a67cfa90dee1b2c27554cd872a532e1bf823ca993380421d8e0a916722cc0fb54c78d060f443cb54c58026005c03354c381a238f2a60c3c9047952fe3658f40a97b0f3c14953f7879e4dc295ec7a10f4e2e6a915cf1f1dda1344729520f9d2a3a8c2688e308d9f0bfc3678504a2570aa419693f696b3008c907807c96af008c895840c96ab2d5c5aa85f516b1472695e808ea29b4ae40278497086623ec7ab811b229a48aa447c523030a156a296d38b02ea472444780010fe248121a3c52d068d3b5e76b9344a48705f49214179849205e44705397a72e0552999c52907f64cca8b6c02f22d952ee3f98f7aa9730124219934900cd529601183f500de1454a5253c58b324f12a52c8390fce5292029c01100a644c420b54b7889e2bb2042c193010952d6117809ea77b18a49de4aed89262bb2a59c1b50b11423e84794a8a223091c96787ef0fda22dc7c2911108ae507aa58c8fb249615ec95c54af830e4adaa56c1a323bd3b5e0c880bd1dae469a9f2c7d30c261c729eec7af27b94e0e16c920d0425426e3098f8e95df1c0c2d093e4824f13b405e909b15de52b47cd802b21d24e0c0788127217e07e400e86f720f54e0e27680bd15de52b47cd916327052bbe3598aeea95b1b3c35d84eaa243173459a4111821e044404d46358f422a6a2d4d44d1565045631a85a881cb04540a180e5224152ae21d8f7ca9530fe423c9212a94f02741e7809a9b7b529c6de816d1ca9529e0b881751b091cbe397833ca94b05ac03b54a38992045c06354a18dda1c7a848c04f093a10ca7a4c4a321223d22960c2d307f64b02a4fc63308fe484aa4ec26f04ea319a2dfc47b0b7d526ea4b8ca68b7f16fc2218416a93318e4a23540184de5002668c2d120c5319e168904b19a130fe13483a4985b0b440ba816d02be319c61691a7187d525e1689282a92b096ca49c2d1248152461eb8990a91f0954547c2fd05f60b4411b823d0c7e0a4a545c2d1059e2a2c547835d153552368f690a6a91700cc135948aa0cf3d849194cc5849608da625c2d105a6312c8338cc4a3d347a43f3548b859e17340fd489384960884449517985a645e2889c3fb05a600a488950cb8a52432aa38c04328e14e160c58b80972304d40cb4b8b826203da5c4c0b723252e06291938496fb0b441678b8116fa2e441a88b8896fb0b44167835706d22df25c0c2d1059e2e045c5835d173552260af8e72a13b057c84e519b82be347284ecf5f271200348cd4347817a0d1c84e51b5a36a1f9aa43c24927cd52162d5927aa907169c2f2486990d21ac2a40c6f90da151fe0b88da0a79306442b050e7a1ce505400093c9115d51f605f80fe90e306d404f47b58ea24f9c3da88711169518e0da80a0a41f518c3f551b98e9e165c2a391b9111d47de29481b523ed410e23c904300724aa42d585bd0c9a437c907545f88fe517aa2bc24d28ad15c60d291d10a3615c28a7c639229d51ee19c8158a00306948005479836a4dcaa3bc0bd213951d628a8163216147068e088b8a8b71d44a2d54738e9e50ba8acd1591be551c61fc802d205d51be2b3866ea8db425c443546b805a113c97245358d8e1de2089c1130a11101e29a8406917f22f445f885310c2102c0009020a3c312848f054699b5610ec6da4893805623a22b8c80b112615c2a33c48b22492ade3c28ab6a8cb115c2b8546390aa103253cc5d514f136660b08d98a06b09fc81a4cd399a2334c186527f8d9e1b0c93f5461821e070209cc0b70271517e3ba93b2a58f1db49d947678ece4b1aa2ec24d0471485e0ba81731be12f8e26f80bf01f10f9e1f38be3242d516e1ed8376a3cf479c0ab5459873603f2879c221005643cc877542b89a23c6a1f3d42b242e51641f34ae388e64cdc2cc87e710a22b8aa2cc05102da393aa15d28b0bda485c12084012856043290bc0511aa93cfe13e92169693068c79f8b48a857088496153358092112499a5403860e0bd40975395803a08241865363833e4102945c69b25152e5e5cb936308a54cde249859928554b26011817f272a41ce3a99072a51701443508f28a48b1d4c2a343e787ce45da887c5ab006a088c87a50d18b324342886c1a316913b5e1c380fe9d9314a49184e39824e443a6f9c77508fe1992577c6c109d51afe3ba8aee80a3014488643e78b5643ba086c24b0d7d014602880a70492090402886a1021a008c20083f500de0f9c2d7840b10a237cc7b38221005602c4322922521de07cc37c85d1236601ac25284ab210e143476993f11d8937ce028810d0d42090432284010d7f088401588e921de07cc9d786f90ba21afc1ff86c50b4a4df411c80bd04fa4a2a1f3c02300a2043435082491be643bc7b385ab22ee3b24205816d02be05d44288e391cc63b5c3f983e6a32300a4033919100d545e61fd9112a2b7)) (q (ReplayFast.packedGroup 6 0x1f740568c0a951731646678c2519a2324a219c8b10d921aec17e82fb05e20bfc30f869d0d2e1e5c2198cd318be335c61583eb0ef231b454583d90ea212e45d392bd174530ae1298a8e96fb11dc95a462187b21d445b5443384522f2c458947f0c2e187c310869d0d2e0b3ca4e84910866489c01d82fb0d921e5c10782f12392503425c825307d630ac61486c90d761de460983d90ea22df45d387a7174550368e482fb0d921aec178825307d61de4a0651c984ea123c8e4549d916208a417e82fb05260bfc02a81e985a20b4c54781e9047d305660a8cd118dd52266148cd1192d51fe30786c2a80351c464153d580564f528f6c3d905413d1e02094ba99ab4fc43f34cd18082122413a91c8964b14ec3ac4b2185a20b3c59282d1059e0d5c1b48b20993711047a348b191621a5462a4c4b920e472401d902e9163312c4584c618f522472625ccd1291122c634a88b118a930263278bf38b562cd2458d4010d261a5466888b1041e2fcc10782d12096549c129826f185a3a425f9c2d105a630345f983df054a208482588f90fe609bc7b28bf891633344345869328023024167802b03e607e42d58c4b05a20b4c82588f904a609bc4588c9b1daa52347b248b1916231847b291ed26b1312e1688c2b2096094c13788b1182530266048c2919aa52741ef808b033e068c0d58c4aa8031a4c34a868f28fe526c17882fd045a54ac5f8940111622f3c1299526aa5716ac17e82fb05e20bfca1885af17a654a601c93d4aa4f334454755238bea2882a44c295291d51fe34a8bca91631d441ec88b10ca950366158c1315170f6454551978b020f4c08d87990d8e142a801c3bb020a20d22e4c5c9232d2abe5578ab10f422aca023c04700cd103e20784ec9ffb008c801840c9f970ff41fc845d0abe13ca535ca6b0bee2ab2714c74520f5388ea348da2855f0f0c15783f09b5b0f0c15883f09b430c843008716876b0ed419e4d7da91236b259dc3c70f312ce656680b28d5f1abca3f8d7c900738a440141679b1236840b38d7c8d831b042774b3780563f2a567c16302e2388a564cffd26391abe0ba816d1c7d036e01080da89ab236c46a889f10ee16d435784d4958f2b3c564853b0a6e2b1a567cb39167614e45674ac9966e2b22720c16d1c813f2e10d81f685070c241414aa79f96058c73d40ed81da2a9a974c7ad14b1200e6c092e91b610ede22e846b0cc9036e0bd92371006036a19fc3b7067d4a7646b8714a3cf15ac1df93009fb3255c00e4ef1929e007257bc5f70bfa2bda731c4632539366652d8a5d0f4229626c6cfd916030c840fe8212959b11dc0434ac58f5a1e8c5804a77958a2b32539ca7314f617ec53b4b318bda179c5984bb98a4615625a0c8ef25f903b60ad952301d92cde59b853d16752c0e3d68f1e95eb1e9c5814af195e22bcc3d08af495f715b443e4aeb95d636646c64aeb82be05cc7314ae995d23aec7684ae98ea61d447784151878a0542562cac50bea18045654ac5958a17dc574415182a206f2566caeb159a17e457d4b3f833a50340ca4b3196622cf659e85f10bfe17ec5a04b3d967a17d42fc8b3e967b2cf43008bb882a3479c0a855258a7a14ec4fe4099809a0262a91c53d0a762a92634c2b104712fd66348c0302ee2fd2634c17502e631a2553c0ed14a614dc52740ed94b62a9c29c8ab081bf03b406f4205840a0072932c203012a52f2046c0710fe620e4046850d24c94c467b09184a2bb008c8ae918495c714745714a558356476a523ca59148e295436b8714948f29645238a5903da290438c8a590bda18042fb8a4d14ae168ca91840f1f52197c9888a5aaa47296494c8a4e948f11f452355218e761e5235fc1910d7d547e268925eaa3b080c149551b8882350a8e0c02323825052905c461241542f647d90bd01354bee97592fb1bb94df63a1937caa3300bc7bb551787f60fe422955158b2e165478b5513821e54462be81c0aa1f0fec248846e8a135104773442d9fda0074216811d0a1147560c691d4aa17542c7d2519787f216e48cb550d83024182a85c4b70201542623d803707f2124c2278b3521ba1bdc2dc84e1232d541e23c851d200e13941fc8493278a469430d86f10e6a196c3bc4b05891a05d458245bf806e16faa19c15f1e9e1f9c95d472f90821cba7dac6f31f694cfe268933ea7ef18e49be5321898a130c0ab51d5890609b499050bb83fa0a5c108475d84064fda3adc75b0d4e1d72193c2cf064e0c327e7cfcf28663b427e7c75121750d2e1a58fce9fdf1b6c7f791d4a9df00b4222804900d152de0ba816d1c6d2b5e2388ad6a57b1ea495e546b88f252da873c43b21cd0f8e12683e29e7b123c79e53e5892a53ba914c33127c9473605e91cc985b05cc616472f87721cba576c47315d946a6a38946aa34714948d14f6388a23d8a885c10f2451045e08b91a8a103127c885454f8a9e4202051c027014547ee24391faa35f004c8d751d388da474aa82c5650b2a1e144ef8b9d0f2a1484a81c73b08dd540694a9305013d53fe3f39232a9fb10ec1f354fb8e861b42969d2d31f2953e686a80ad004e183c10c52118dea07e2093c0bd239a049a2dbc4e10b6d2c16582856f0fce4842a7bc4cf0a5953d637b84eea9e7123403887f31072002c8c24f5d9eba47429f8c3f727e153c60b5848f0346425c3f392050002) (ReplayFast.packedGroup 6 0x1886219805704820b3c0f98031177914ce0f4805704820bf4178853288670ab402b8241005623a411494971996091c2198c04855b17b40f4805704820bf417882d1292e2a3c11e82ad08d64e64116443380ae07a412082fd05e210ca299c22d055910ce1568ebf045907a634d86a103d10ab636686bb059e07cc0fa80390ba107a602b82410d9a1aec16882cf03d2174415681f483d3015c12082d10072188202bc1e9086600e402b82d10a66188647482ad855a08da299c24b00ad10ce02b843300ae1a842998ca284bf097c11b45338d76015c350869b0d9a174417886a30e3a22c4361853317a62ef42d783e708722cf415b8b548a67098402b44338d362fb20f4c89300af525c65384330c4222c434e86c300ae07a4605853317f243545de4533980a439c5fb9471177907a6458869d18aa015c53981e90a6632ec2398a81249602a45f74a81999e10e4540453398aa22c434e86c300ae125c35d82f105fe18a454190912582013c21b84b7003e3d5c04d927f0e421604572903704de1fbc3a388250a652a0e02b849715062a1425d8ca3087222c43618c5500ae4cbc5438c6f28e22f52543c439265e175448d8a8728e22f6a543d39917a52a16238847318f632d48738c8e950718a402b82fd05e202a425b822d17c22fa45ea952b21ce193c5e988b920521fc48f88bc283d329cc62a88b10d3a015c17e82f1259e1fbc45b81e9015208b45f7952b237907a696787ef104a22dc3f38a83087207a46678a81a65e2a020f4c6c3092e1aec17882ff24ce46f43a385ab03d2013c21b921f11f649fc390858104de14ce83887d683d301bc17e82f1150a505429981e918dd14ce2ea93f10a662ab2542c62900de0b4464993f1090a145466090cb18912a0e96787ef104a05d436182d1249642447aa8471047e08f413790a715062a141298c6a950b170c45b941529a231ba541cccf1932460c6414a7398aa1a7402b88b10b1e166c3ea87d10b3a12cc25c914d15061fbc3f387ed116e3e1464e817521e229cc6678c9923062a06a008bee94e718a48de85ab15023304766825314e52a0603784851911188662a805711622a0454284b919620bc417d83f10d921e5c36682fd07be2a7454187ef104a4d641379065243e17ac3108bee950b0bc417d83f1150222c42198c5500ae32c424b82fd05f60bc417f82d1059e0f7c8888a830fde22dc4129359054a09bc1079065288e08dc313846108da2fbc328864f290e1d1c2d5825303f200d486d80110abe5414766940701412a0e03d815b185a094ca164a8188662ff2310c66d152d10ce836805683d32cd4116952880af315402b82fd05f622c414986c90d760bc417f8621086617b45418c1f15122a045428cd30d321e5c38e81e919ad2a1654088b100ae18842198a8321aa307c54482fd05f60a4c54285ed0d760bc42ea8b1b168a329c34c86610e3a2dcc2fe8b76950b526464b4a819162015c31084331506435460f8a890bda0bf417d82930c8a2a1c2478a8b004e02b45428c4b0bf24f3c2278a80950b02b45424a8b8c8a17b436686bb15162b4c2e893d495a718a46044a8b915e22e443794bb0fe25344000807917f12a1e32285ed05fa0bec14982d1151600ac474823f0c4e2a1a545c2fb05e211dc0138ebf04ce4f3c5458c6c95130bf417d829305a209d45479499047e319c313948f150f17b4605802b27aa094c9e785ab18da113c3279033117232ec3f8902923e230f2541c2fd05f622c41498ad3150652646144a8395a6188421985ed05fa0bec45882930d921aec1788bef17da09d434c87970e3a2fc40f4c1e9096612dc5418a870f4e2a22569c621086617b402b88b1291e2f045f7952b177a2a7e314864f115e22e43f987f11ef6000403c47dd9eb646f2310cc1f11621b0c302805727aa22c436186970d3a0bf417d829317de09d4310443385fa0bec17882ff08661f7434e94308fbb10cc5e088b108661f7413a8bee8fbb10cc17e82fb11620a4c5f486970c4330ac5f68bf10d921aec17d82f1179e0fac3bc86208867015c17e82fb11620a4c178802b27aa23a433084330fba333c61293cf18d609d42388a8b889e10541eb83e90d921aec16882cf16ba2d8c1ae835b16d6512456947dd85fa0bec14986c90d760bc416882cf0d3a184c1f587790fba2a2c58c8b5d16c62da45b583130dc22a7a545c2d1059e2c5c18c8b1d16c22d9c5bd8b7906a21b6c5454b1d86320b441678b1d16ee2d945af81ff06ae1b849c14b1d85a20b3c3d793dd1daa0d5c5ad4b17962e2c749ee8b1e8fbb1f7414d8b2118da09d460947dd85f61b243cb82d1059e1f745d28b87174e2e3c5d08b2f06421b5454fc35d151707fc9c147dd8fba2a2c54d8b9f174612e433692bd19ad2a2e0fe82d1059e2a2c5c28b8d06261b841ae938295171b5458087a1103e237c98c47dd85a20b3c5918b2716562cb41ae944e8867015c015825311d1015e168928300ad07a60f4843316862dc433085ef16d910ce2f885f5168e19845ba41e996de2d145bb86610bf62dca02bc8b105e20bf4219822d05f60a4c3ee805703d11f763ee81eb151d1f76458820f08660bc417e822d28fe43545458b350fba317c6288c5d21ce314a3eecb350fba3054a44941521ce22e460c882725411f7659a82fd05f60bc417f8cd3190632642d7843b153e)))) (q (q (q (ReplayFast.packedGroup 6 0x360a636c4d1249a42d22a2d33d0a892a3e91f90b48f971f2c5474c6b8a4e3692633ced504863ab2631c247239209d40008f8c98bf4c448124c5d8cc61f1c3be4c5980ba162a5cfc333173d314e39986e90f761de2355c6ab0b652c9636a87271649314617982f5012a2dcc14985650cce1dba625c32d057e404a624c253259930f639c877e98571bac2e84c2993621ebc4d74c25844a00ac035832903e52f4ea5b8bd31b2d085e9ec8216808b01149ed4c158a521284a594c139d4e382c0538d529817130c2754c09878a0f0c04f4c058daa1eb438a42a987860aa41f84bf98dc20b6490690ba97ef3efc4694bf180be3a3a5f7c5571f212fb60a283cb10f5028e0cb80a303792ea61d783e095ef0c941c783e891071bac91444fd8a3a157a177c70505de220c27e4ae1aa062ea2563d19901412a261be823e8d8b0c54987467981a6033c496415197da09641e382c30f8a0fc419681511eda12c425b867915122cec9f6873b0d061a047a48019002a01a4059467985860f1c3e283f109620bdc0a88bed06fa1b1439e86788d8b1b142358ae08d8b12e42538585168e0ff4a87850682a305445f6837d219d17ae372938284db4bb46cf4151878e0b0c3e283f106620cb417a82f71eda2fb41cb839506fa2f849f68797252a2fbc2b2857f0b021ad4362873b0036005422e85eb02a2055c07b855f1f9609b44e1893d12b228b45078a03019a1b84a92919484db0d3c5638bf10cc209b4401894915ee233a5f8c0150d4a49642f68803119e25225f7c73b0e7a1f145a393ec96071c0c5814bab8662404a581c20120052b1e4c48981158e2c0a2f5c67b175617ac1fd8b468cf3531c33c879697db1f1495346798cf208fa5f4cfbf10512f86192838f07d52f5680593a297a705c40bb8d7a979f471c84c4bcb875e07f418c918e9787165c9224bc189be139c8554bb78b8e4f0a5dac1eb04712eb61eb81731f152e8601690dc91cf18fc825945d1e96239a5cfc20315092e3e0118ae4971b09a48ac4b8785c6096c1d444458056506a21ac479242a137427193470092111401684650a422dec8bc84350da108362f48fc3041a3d5a5c2c25320a52dee386870b085d1dd63ba876d0d492de65728f611ef52dde5da8bb70f5e2e725bad0df09ba18ec30d4b7385ee0bcc0e24b7181a60b6a5b7d45901f12db601b847909ca3b5a5b5c18d256d2da6248844929712d9ea65808696cb0c9419681f896c70e1411e4b618eca09a41db4b5f84d24dda5aec3171fdd1dc637984ea8ecb1d943b8907a90af215c7c28859116e05f43aa854508ae1932595c2871f712c5e1478fb895571bd41754a9f8c7248e45954a978e6a4142546c30105e608b253bc60f1e8529ae100866d117529461e281c4949b07f414d82108cfb143c58b45a38c52519a02fcd3700be3dcc6ca405f8d4234dc34a8ed3014e017c6f7426388e2110457d4125848e2a7a02fd0ef1d9e3d9c762805f0cce3d9c7f18ecf1d8a175411080b10056092c0f990f30df24bcc8d98a97156a01ac25986a314d61ecc76a405f883a00a46328c630bda049413180b100ba017c5ae8eb9166a40a486e86f71d96133c27080eb26d60fcc0ba852d14ee3b347f1867d0b4612e433d86a70da1098e1318eb916ba1a6ca7e4a41830a148c3c091cd0389098e09285ed083a00a42278b352052437437b8ecb01d64dac1f9817514a2293452c841f0c022d8452082071f8d04960148c6518c604940588b5d1d720fe42278b3508e240a486e8ecb099e13842968ecd0926471c8664125824a3b4c131806b0d16083c5af8ed11d722cd481486950b563b2c7478693048e4ee476a4263889e3ae434a8b5c824b01040928439089e40847be8eb910be3a3c011885329fa102c13190ea824b175433385ed083a00a4064806b15022d7c7cc80451d7228ec81490dd08323b2c2708ab502ea141c52b8aab01ea041c54686db02492d86075817514ad2d7e5af82291d9d2d7e1108b5d88763a3c7be932f1da61a2c768444b8092112c0344b5b830245b25aac639090611ba5a3c493096211ba590c203164208b2102d32908e20fe401c903d279649ec59a84c5040a08b25a2c039219a4d9a5a1d3c7017642fa321c643068a535a59ec0bf006a064417184df01fd231602188c4965f124c292846e965b0cb46d64b2b8c7211ec94185cd00722eb2593c44102012c8ea5381c096430bcc1494b1f84ba3ee258ed28d025d2c6e09080da8a9f138c2a74b198876014258bc071287d2beea58914c95a700d49d04aad9ed22a0a418c53b06e6034c41848338db22bec4198714951f0cc438e4a8b8e8605249104a89878e4322543c3cf22352a161e793cc95071b841b482d88d5b1bb499c46a78a4e160a26cc6a70d5a1362540c02900c929ce199805d02560c1c98f85ed04591bbe37792f49163051404a81be91271b5c38b411d823a4a0243dc38d23c920c636f82db10621f8c43d88ed09b21ab43ac46cda2de12042e6913523fe155c996462181f203f4171819a8a67154427544338c52123c43a42dd91263152156c2d105a614a416e41e98e9e3ab202bc1e9055a10cc62c805704820b3c29981f504522f2a299c1e908660ab462c805704820b3c30b81f300562f2a219c0570482524c02b8433048e526a219c4330a66015c12082cf0c42185c0fd803117f9) (ReplayFast.packedGroup 6 0x3e4c995893b01fa280406883df1c5d0ede2bc8502868b17b4057801500ae0d145f48cb1076e07ec40386f5132e2c7c62685ef0f522894660c709197b1ccc83d4c4d868a2fa42f68cb1076e201c660871c963f27942f789e0932f0d146588be90bda0edc4038997002a07ec2e9869b0726331c58f8c4c99630d140578663197a1c3c65884b30e392a0e1888a82998f44ac7f28e62997b09a43318be9068a1a6c057868b192631341ec8cbd261a1c7265eccbd261a28b265ec4b3015e4c3450c89e50f463f945174cb18bde28543d68a22932f266c2f789968e3b1c74a9189f08e3b17c438e4c8593d617c44ff4be9868a17b400a8be90be617dca1e8a2097d317b400a8019130617c42f7897d130e545c7c984b700c50d16330834517d23034330834517d2197c05784b7097231c44c489870f5a2602638c5f70bf227d21a2c68b068926664cc899298cf27d44fb87a113f10d167e4865f0cc2015c2e9869b015e11ac1fe8c67163e313411e83451b4a0fe41fd8c710baa321264ecc2913412c7e64985ed002a090c6278ebf1eb22c7c0528b2099270fe41fd8e9d0baa3a4a633c999133a266c4c987ad096626525b7cb6f131130366068902989f0fe41fd8d9d0baa369a626c3f907f63adc2ea8ec097d30054917471d8bde27d235dc2f10d761c72303c607145126664cd85f513312dbe4bd87af130d181e51387af13c50e364ec89f50f5e27da1c1c1ab22fd0bee1228ed4815f35641fd8f0d002a006417d80af1ede3274a6e843b1e5902be23580af047a0b4475682fb08ba0fe400a8eed19660e0c01183431d02057c8c08e1101524b9448288ff0872091c1c6917726ba3cc21c1cc671d5a02bc76a83ef292107762818912815f02bc6dd860708d2117400d81dd16de133c6a2860703ba2dbc267838307f248aa1c1c469002a006ca3b8183070603fa5b7cd590c0e33440ee8c930482327494487ed1f0a1fac42a8015160e10e45b78be92716331c66492e497d332f465f92e496df327412092890fd6215458384391ab207746688607002a4e1465992e4854f11741ff83fd0ece4d120eeccd103ba0a9c0548d26854f07746688c9d0c0e00545b7890f1a4e0a9c2288ead1d124cbc1348e8a96df313c626843925ca349a0eeccd10482327494487eb10aa00640af81dd099e2c1c21c8b6f1ab202a447f80eb15012dbe64e824125121fac0ee84cf02be33443f68f8510021f9c7af8023015e2dbc2988d79032e32c468b4b6f8482327494487eb10aa07742678b070872057c22e846317d22dbc47f855309752dbe6658cd083bb057c0ee8b6f17d235640ee815f19a2181c234845d002a32c41d0855909662d2a658c0a911fd2fa666880af032e23fc0548d6096df02bc1fc8531032e48ac4a841dd82be090464e8607069e03240ee8ffd12a20e841cd8395071228144dd89db139a1b7418882db075a2fa20eec0150036181c5b781dd0c0e11a422e83ff07fa3c7c6598cb10ece4f220eecc9d04824a240af8cd10fda205430381dd0a6e356405488ff0742247a0eec15f0242006423181dd033e332c04d4d79a7fa35068c381cf223d324e0da8c9299a30fec7868e110482327494487e70fe6008c303918123be067c7408c9388d2324a606c5f712392a36020915c8c0f181c7568cd104820ffc1fc83fb0d421a5415b82bd0bc6246c5468efb0baa3c02546c6950d361a840578a8d29ba371c6e490e71b952a3600a801907f610e4546460799a23b5412080af07f2005414a83ef0c0e36a46068c0f07ae24347b484b7087633ac6e392e50d1e35e46e5827525a5181e14a83ef19a23b5412083f91e920f5c0b9890d1a8237fc303882310421fa43f992cf00fa52b48ef8ef5004239bc0cf87811c85181e7b483f907f60a9415082751e021a3c77d85ff0c0d35061fc80a91a813d2614a83ef1daa3d241eb8f69921a12dc4ec4f4999a210ec7a4868f1e593d2612092890fde209476a83d705423ccc14a83ef1daa0f5c48682751c22332e0548d588c0f17e430089e113c6181c4f24a8d80ce512a153c01908c60a9c15e809c85f736ec057c2fb04ba02ba3a2c38d047902be00a82fb08ba020c0578ead014a53ac64e83fb0d2e512c3458cca86c32d8c0f942fba9d60d8417d8ead1e623da43a28ed5048a09544c84745a9d60d8417d8f6908ba2dac9658f4885f711ac234845d002a0fbc95b826707220dfc1cc937503f60cb41f8830505f60f1c54687450b8a41ea7b4d4eb08ba0fec7b48ed504ce52bc5b592cb20d235346938d611a02345c05b84890082464a7b4c26107ae3ab27aac9b706ba27227a4c3f909da48ac4ed4ed7a362276a6bdc55301d613b21b0c0151eed0d4e1b0835306ae26721b0c99106c2279a4c7c46b04790d661ac898f06e227521acc35906ba267266bc45d002a020c1ca808099a7117400a925c99a30fec7864ccf8df613c2665cd4d1a0235b47be8d72998312dc48e4cbb802a006496c4cb58de2174264ec3f91dd90d8e4a689c906c6279a2e4c47b0b911f8608383230fc21c5264cc2f72009325e016845f0a4a406ca7a841491cf14741fc84e309ba2f3a29ac6b90a690a0614088e69927006c0a9838902b1323e2ac80f50abd322607d93ff01ed320e28293330a0d31ee02093608a7f143c2c8853e98df05b47fa8e3e97a72f4c0b9817702de)) (q (ReplayFast.packedGroup 6 0x3ea43758559096627946d089d88cab36a44a58da113c90d86373826d08d619541b089e7015e11ac00a81f31f9227943d089e91d6e2ed232ac46b0ca9099e373826708d609b45b1874513cd2d8e057826d16c62794615c7ad13be12e44864b6387f202bc1a28ae907fe252c61580af068a0fe45748015261a22ca4a5c0150c26187c459436187362d8a133c6e707f202bc1a2826715d2094c1b043b787fa0fec1db436187f202bc1a28ae908d600541b083f9015e0d14574846b002a252c7e48b6303f5252e05787af0e8e11ac7608d1684cf11ac13386e70e8b0d143be865587421d12133c94b0dce09b41a280af07f235845168ee9076a3bbc693824107f200541ed8ccb07360e2413388b3138a27542d5930b075a195441488b510823e141ef8e971b1e150c9c991ba9ddf28b418e83ff07f6079c0f58ff3138a288c30386db0bde16842da88a10fc60f6c16c43b5815e28b43d48a3108d63b020d0c99d015e28b43d48a310e120c7437f826d00ae358450d834507fe0fe400a83fd131207dc0f9829d0df2174483d8fc10bda181439289d50c0e0b241d6835303fe084440c8841106a40341da8c9d03421a0c94a89729d8308e475bc46b298e1cfc11e4ded8032118c04d809d0d064a52693c2bd123d252e4a58dec8c230cd41fc83fd07f61c8c95984f50c2228444fb8d2714513a4e37684ea9bdb0d141ff83f91bda3a3637586130ba137b61fc80150036452c4e281f9066a52845028ded127e03f4a614ded8c3e3e4a629c0151f9248ba4a5c6e7068a11ac3be86e90eee1ce44a1c3a104791b9e1368345015e25344a18c5312b21b9c3d887ab12b625743dfc6e90e661dda373c6e71292314c8a589588dcf25546298959128609b44a6834507f200541fe801b05aa0c446f6892301ee3a344ad877d0dd20d3c27987770f7e254439c895d0dce3fdc4a5872f10513a3616a8c5312b2250c136894d068a02bc1ff83f907fa1d1c3d28ae912ba0e9c7748fc10e9e1bb471f80d112a137b66298959002a3e4c99c86eb0c3e07e2629c26d129a02bc3d98955097223fa4a1c26d129a02bc23483ff07f20ff400c846300363a2c62989590f661ea44aa895d0e1248647a6873300ae02840a989430ece41ec7a586f5129625241a88e5f034637b2629c26d129a3a2c1a280af07fe0ff43838e8d12aa1eac4ae80570ece314a746c26d129a3a2c3e489230aa2254400d801501f20fe48a594c312913a2e057846908ba0fe400a83fd0036256c2b087af12b21ab48a586ed1d1303dc2784e418de613c25b3cc2f0ecd0ae600a86f1242109b6235845d002a09b473582c307de2d9c1368e6b058609641f7426d9cde0fe40578469002a006c63483ef1d1236b4197832505724b5c1be839702ae03dc136895b12b21e844ae81511c810ae67448dad057231a41f78015044d3a2615c8c6907de398c2358a889cdf11ac1988dad1cde0aec11c4e6f866236b4235857907e139ae22e801519ae020c15d83ee9cc711ac00a94d706f63f9c0f94e438d0608fa637c95b12b21eb44aa42b998de11aca668c6f08d60ae4158945c85733e7c15c8c6f19ae02bc23594d724720dec1c08e4187f2005400d891d123e23fc3d0826d124203dc197901298ff15f47e24c6f87de31a615d846b18d12fa61ff83fb17d10e3e606891a85734ac423594cd05860ae21a3c3ff07f200542e882e503e50ae615c83450d4a12e4157c0af08d608e411e82af0d060e041988e2e857302bc1cb82b909720d1a15cc4b9003611a41be8157072e0ae41c780af002a31bc07b80ff0d5a3db41e38e2e98df0fe412c826c868f25544ad81510f4625720b3cc6f02cd0a9e1fc8c7f190239040af81751cd63bbc1a382a709ce41ea717ce2f1c8628743d08a1a9c871e9c3d68a309c5f28b451787a31431372e37984f29b930ffc1fd867f1e89371e09b8e5e9b531854309838c9b4f369c51887ab1435369e3d887a5143936768a589c49ac31ec43d98a2c8ec71d8c51687b3143535160688e32868b1a5c1a24d27883e3b72449c323112514ce37985329a2f28bc3d28a2c99a302bc4f389e50f421eb44f4929513bd332e1ed83df1d1931363d7891c91070e041cb823c8ecb1eb44ef47638f5e1ec450c45e7927a1ebc4974345868a0fe47734579878208fa1a2c69b07fe0fec2f683450af2220c331865f0ec631342f385fd0bf627cc7f8897c8ec70ffc00a83fb144e3fc40fb45e79106197c3318057068a17b434d846b08ba0ffc00a8463189a17f42f387090e661d8c3b28fcd03f52fa633d85e28bcf015c0578ccb0f521e9c6648be907fe0fec38585e70eca0bd47d14ccb87fe0fec5158ff1131533261ff83fb13c63fc44bd4c4d8cbe015c05783ff07f6287c38585e30bce19ec3b282f5060228941f587a913c1220e2bc83450bda0ffc1fd8883189a1a2c2f14cb18bfe18045104c4d815e289c51486010f5a27cc5f4c4b3142d220e2bc83450bda1a6c0578883144e181c51489850f420cb48098a2a91070ffc1fd88830bc5265e1ff83fb143e3fc44c1488387fe0fec7f8867b130e26243d0898a8af317b41ff83fb0af2179c17a87228af317b400a85790cc6197c40381f68af317b41a280af145215e451587a51f3e278a2bcc3450bda1a6c235845d0af2278c441866502a2246a2bcc8cb138202bc1fc80150036) (ReplayFast.packedGroup 6 0x1d8c40c88b38972020240cc1a102b602bc1da8763159e2d8c13688b3103249dc7a5481991660ed40d0815b04da0e9c40c48b38342056c05783b50ec62b3c5b188b316ce0b8c40cc1a102b602bc1da8763159e2d8c40c868f252920661fc8c290f5e274c40c897098530fe44ea881912e52d9e1ff83fd1e960b9c7e04b6388d2006c0ab8c7f02a52b3e68b87af0f5228c2459c15b08d211741fc83fd02ce18966678560876b17b41da874506c30d141c381a10036056c234815708d60d840ad845d20c20fe4312817302c23622312c3f90c4a397a3a2c1a102b609b4057801500361d1407f86f31142154445984d7149b1c24399805720f522ce1fc89df0f4e31d463c8cbd13d122860d0815b002a006c07f88058de60fe41fe84ea8e8b0684136834507f20ff437389b7062e1b6c1ad877d069e488c46a882b16e2372c4ed435b815e09b40d0805706b627a43d389df0aa2276c06983f91c790d6e399870902b611a422e83ff07f20ff400d876720f61bcc4ed855b01a63d34719815306b63d2c4e446e7815e0fe41fe87a91c821b9c1a2877d0342056c22e83f9002a1d141a2877d0342056c234801b100922461fc815b08ba00543a2d25d02cd1b9e0d0815b015e11a422e83f90ab61b9c3a283db1c651d160ad846907f2006c3718f4d02a63d2c3a28819136a034c4e6481986aa371a3a2c96101a625a2373c3ff07fa195437187090dcb015c3b346e3940e034c4e3465587fe0fe41fe8c3116cd0ed60d0815b04da02bc1ff83f9002a0ff400d89e504460ed42a88a03049e270c07f836701a630c46178654849f02bc0d0826d13ca0d141c3824e8cab1d9c71943878dea1ce41c38778849f056c234845d07f2006c0ab89d306aa0f6472f8ccb049e18960af8d9287b311ac1b043b587f20ff43b883450efa068423582b90e72099c1b0c39d0479099e501815b002a006c4e180ff01a6099a15cca03068a1df40d0815b002a006c3bb8feb0dea270c07f80d304ce0e2c0fd426787f238fc0ad84690036055c567422382b611a422e83f9002a006c26b8a190e121ccc02b907b0de61bd42ad80ff1406270c29c821181a638fa0d0c26d015e0ffc1fc83fd0dce099c1b08655034208441da855509ae1c2439980570ece41ec15c822319950ed62f680150ec6154c1da8b6f03f2181430381ff0b6a1ebc50289c50db23f6c1ec88ce8b6b12e448e43b58bda0ffc1fd86171fe6181c1da88a111221f8c46a85b513862a0c51645b58f5e488c4e243b5876a1ebc5028a230b421b642da43b5944228b436e87448423068432a836104da0d14057846b07fe0fe410885d10d6a1bc43b183b5138628b468b831115062fa4a63882f0c0e30a440e8625176a2dba312ca4d096631c21dac34507f202bc32a821107fe174437883610ec61ebc15bc4b9123d08460d0865506c2099c373826d015e0ffc1fc801507f607e40fd8ff104221ebc1da860714460adc2f783df1d310ed63d983ff07f63fc41fc85550742135450b82b70bde189475e4211834200540fd81f906c21b9c05783f904220e8415b8cca84230ffc1fd8015034207e47f88655144e28842d089c30dca0d840578763145a2a0c41784b3113e1c742da41a18caa0d8413386e704da0d1405783f9002a1b8c77483b516de08440d087af0ea2345c5f4860705ca22cc51085f31d790b961ff83f9269906860578655068a1b9c13383610dc60ed41fc81a107362d8c48f4211876a02bc1b08655068a1b9c13386e307f2005410886f905ca07dc5b1891f07f202bc1b08655076a084417280150df207dc5b18c4c876b0d141fc80af0caa1b9c13383610dc63ba40f681e7076a1ebc510864b133508462f6834507f202bc32a826d0dce099c1b086e31dd20ffc1fe8b6f0632349c0f886050342181c3d7874903fe345c4cd8fc1053a274c108881910823d42693c3f9002a22cc3508cca96c70af46654655868a0054986865510f30ffc1fc8e8c8dc702bc2aa839f0dea3f7426b462587b23a6226bc4d7143a1ea450c44d78f661eac51744d5942a1ecc51043618dce0d8400a84d511660d3c13689e1068a0fe477484d7136e1b9440389e512963e7226bc39f0736279c325899089ab09b41b089e104ce14c43738345015e0fe426b89e70dba3ba43a8864b13221b8c4f287ad13be154c4ed880703ce25ec2fe8ebd0c4a278c30689d909aa3682312c5d309661892403c9e107fe00541fd89b703f24c2c7f9882f13c6227c2f787458b4216d2371c4d706c2099c234845d002a1b8c2ac86ed22961bbe80481f88dc70fe4057826d09ae279c1a28ee90ea20d8413386e7002a006c2a989db0dc6232c7c989b7125e03f46a246e3802a187c32ad14b03f1135e1b082670a621b9c13685550aae277c4ed826d13c2005426b865513ca201ca1e46558dc609b41a280af0f4e27a43998be90ef2278c37a85ef136e135491144d784da27843718345015e17b426b89e50f4e27a426a873324461de437a89b689af17b44f086e3002a3fa430581f913c61bbc2d080c90b6a21e426b436184ce1b9c1368345015e0ffc1fc83610caa1554378877913be174439989e90f4e184c4f2465584da0d1405789e707f23ba43a88eb886c3099c373826d068a02bc234845d07fe0fe41a7836107420e6c0f589e7136e25ec370831305b220ac46a86550ba2))) (q (q (ReplayFast.packedGroup 6 0x8440d081d3127906860ad80af04221d8c5678b630f5e06840e489708423056c00a801b04221ab48a580fe8423056c00a801b29a906861e9951282cf0f4c99341038342099413680af0f5e059c08182231385040e0ad80af0ec62b3c5b183d506da1ebc1ff83f907fa0fec1638311261e20a40e985e726d6283c27887050d6a531c64e83af04222dbc7f983330c0e040c100883484db056c0578763159e2d8c1b687af08d211742b08a030a7a38dc669880284cb068413682a70bda452c0ad826502ce0db405783d50c16184c1ad874f0e9a14f44dd8a0113fe0c4498785a127f220ba1adce372522360a1a2c08713fa184c15cc40314290a9e13681a102b6021c1fd82a706b60ae41a28d85084a34421a2c43b1afe109468442a78d76452c0ad826502ce0db405787b107aa549471b8e55068a0e9a136c1a12296056c132816706da02bc3d883d5010e0fec13686bb054e391c71b8e55074e10ec15c834506b7545c25a8cba868b1c1c04380af07fe0ff46d38fc10dd628542d78b611cad0ae67c981d312610a9e0ad808707f6549429e816b140e12cc5b189eb1c4a10ec715426d8342452c0ad826502ce0db41fd826d2a4a14f40b58a070c1618745b183b7140227ac712841f13f509b60ad826507aa49dc71b41a18342452c0ad80af0f5e0f540438763159e2d8c111824f1406033c2f3826d0df22884201838684db056c22e91b3256e200a127c3f907fa1bec279422382b611a422e83f907fa18920d0c15b015e1ebc1ea846908ba0ffc1fc83fd07f606842af856104ca2b3c4e18b63058e0c4406685e726d6283c27887050d6a531c64e83af04222dbc7f983330c0e08045568103820604ba108c3af0e0a0c4416381fd150620a441a8103021625c41e99510834302bc00a821102ce068419b930d22b5034e4de80d313f908463d783f91386034c2768a02834319e44dd80cd1265059e1fc84ec810f02bc1fc83450342056c043821102ce088c12782651dd209b4518874f1c7e13b4371426d810e02bc12782a707f206840ad822304ca059c13687a5138a0d9c15c893f019a38cc1d3834311210ae6043824f002a0cdc308915a854f06840ad8087049e088c132816704da0d1405783f913ce26dc774874f1c7e0334069892f0d5a276a133cda713d2279c3d189de849f059c0438345002a3fa443c81f88447059c04381a102b6005400d82228423059c04381a102b6005400d8211044703fc35680f6842309b41278223136e279c04381a102b60d1405783ff07f20ff41328ae9074e3f0437689db0a7a0842127c0870342056c1a2846908ba1ba43998cc10eee0bc4a2a4223810e06840ad834508d211741fc80150036059c11186ad0ac203fc12781a102b600540b3801b010e088c35680ff08ba11a42b083f9138a28141b380d31c6638fc29c8a1b16c62242111c2230342056c0438167002a006c07b8265068a0fe4127c24f1dd10996234845d07f20ff42b086ed09e1093e05781a106da059c0ad826d068a0fe475d83a90d5e09941ef8e9a844706840e9893e82cf452c043c0af06c20a9c04381378b6a1d8a043c3610342021c15389d306aa059c00d815b08d2055c05783f904460ae47a68971026e3104660824f0dea099a153c36102ce0a9c1ad86e7059e1bd466042a786c202bc3d78167076a09b43b18be90c0e0a9c2fa838789660e32153c3610342021c4ea8355076a02bc3b183d907f2368c1538ebc86c3059c00d81a102b611a40438157076a09b41a280af07fe0fe41fd89e513921bfc164836113ce0d8c7748be90daa1d243a787ad0c0e277c461896519a20f4c8cb857d0cce1a0c4ee8799193a1ad410085d113c22c7c2d088bb1dbe3bdc45284f911390d8613689e502ce0ed402b8cc10de21bd44f087450bfa17bc664435b82ce06840ad83f9002a006c1b080ff0de631d46604167803606840ad8469010e055c13680af07f2135c1c389e513d21e844f383d90caa0d6c450816686b709b41c38655136e279405789e90f42279c26b81a102b6005400d855101fe0d6a32ac0af04da0e1c4f289e90f420d844f343d98342056c22e801511650e1e05781a1010e0ed41fc8acf070e1ea44eb835500ae0f6475c83ff07f20ff43b3929b0e16320451285ef14550f661b088a10dcd0e1e0578acf04da135c0d0808713a60d5402b82b9049e0f64133c3f907fa1dc4133424f8342056c1ff83f9002a0ff400d824f0aa21d9c4e180ff1406034c61842b98342056c1a283f9002a006c3be824f0aa2270c07f8a0301a638ca043c1a102b609b41a280af07f2005400d808709ae1b6c5678739070e4a5c07f86e71406270c06983670572195471946db815e09b404384d70342056c1a28015003627944f487a113ce1ce41c39297136e03fc36d835b0efa3fac1a7880689af135c869408784da02bc1ff83fd1f822064043876313ca1d944f340878342056c1a2846908ba0fe400a801b070e1bcc07f855b0efa0e2c04386ae903306840ad8b631e9611ac39f94c7251d0ed613680af076a20644f289e70f4227a45b383cd0e7e1a3c3cb4b678342056c1368819015e0ed44f389e50f5a277c3d089e916c60d141fc8ee90e9e1d4423588c312ca390c66848c39392056c234845d07f20ff409b8e5f1cd20e9c2b081c7118624ba40cc0af076a06840ad845d002a) (ReplayFast.packedGroup 6 0x59c161826682cf059c05782ef019a38bc09b846b07de0a5c15791cf04790a5e05782ef019a099e00a8019003624743d692e682cf04dc05782ef019a38bc1e3846908ba005400d82bb25ae05445f0901307de31bc2af8e6b065e0df407b8157100503362598137020e11a41fe801908c6006c1fd80cd065a0afc62582a919320fc41e283c112ea02840ac858d25f503361778137056e0c6c1328297130e25f44c282670bea1b5437f83c707f20ff48098c9907de0cac187832f064a0d3c4bb892712f20804163871711a62354801882b12be1b147fb857d02ce0324066897f03821ad44a2818b09e50a5e132829713ea27cc1908c71121e0b0c0a8901307de0cac4c98325069e268c5fc89b8852f021c14b832f20261a84153429784ca0a5c513893d0bf20c7c175846b20260fbc1958325069e26bc4e18bf91512266a14bc6d50642180415881fd06b6404c1f78325068a1cdc38b829711aa20ac25c834f121224143628395019a23fa1a2c34f064a24b45fc892902a223f2158c6d5068a0a5415889ad03fe1cda1a2c60120260fbc192834f06563f544cf432ba0260bd423594c70d061cfc9ab823d02a237b218dc1070972248215bc05705de04dc0838087015e0c6c5178215144a319c4c586d5065636b44d981fd068a271c37d82b707e20d6e14a8736868b17ec1fc833f128235ec4ae8373119d0cfe2fd8d8d11250cae00a8b6486370cac09b82ef09720fbc1a7831b07fe0fec17a8b31064a24744678908865731a409b431b87f2404c18d82c3078e1a549f6879715da3e6a18dd0130586021c189c919121e100c48842b9857227f2177ce6f026d099e1618902826f041c081808707fe0ff44f48313136e0bbc136813704ce27844f1892f062a0c6c20185f113b61bb47e09009139225ec1ae81ff0bd50c6e0818f6885df040c17743138206452c177c9e5185602ba164c45d07f63b1c95b8d7c84cf09b44f08087066e1ab44ed840313b2187439141cd87f20ff437684f2838f0f04192837b07d5042ea638238820f040c0578783039a38bc13387a113ca0b2405787a105d6041c1e0801507de0fc41be832d03e5041e05787a113861c9c380846b08d2006c4e983b905d60fbc4c7839512b2055c0838987065a36b411f410799320d7437082c707f60c4c17789af03fa041c1f883c512e20cfc421882d0fb6071c5b8810b127a280c9b58a0e820f0b1c179832f127a033498788292006041c41a42ef86260d7416383c31b9236b4513832f03fe24f4066930f1052210441a833f020f041c4b88a0f0af60702164c1cd020602bc13387a113ca11ac1928dad059208fa175c2c312390b2619283c106f60fb215bc46b08d20c141e08e28854f005400c83fb25c25102133c0af039a1e0c15b8e2e839b39bc3c18103010e02bc13381cd13b609b425989e108062762081c087015e0f5408187830f4a099c56784b3039a09b44fb8105940a100c5114103815e041408182b70ec509963028be8820b09b408241cd87f200541fe801b0d5a1bb4a50826506563a22082c103146204dc5148a23010e0ffc1fe81cd0c3e18744c489f7080628143768fc1020a27520e6c103119607344fb84f5053300540fc41cd9196288c04380150806281437686ee826f182c5f441058d5a24fc18d8d9d0be607fc1a885ea820702bc1ff83fb0f62040c09b8105039a25546d38685298e09b450b86b50e7e285480489cf13020a641ab831903fe17cc30e89ef068a17ac4de832b01ea252c17541cd820a040c09b808706c209b42598dc9042a0edc1e88683298e4a543cd86b50e4a1cfc2b293392012073410883b1059225fc500893313f60a9c4e642c98806260c50f893914162744153c31903fe041c20f82c905dd07364be89eb13e224c44f689cb13e60c640ff86df020e1c1425e82c9075a20da082c103026e021c08281cd06c20d6c15384b304da0852153c087076e31fc94a81670d6a1c9499c84b304da199c153897d13d627c44f689cb0cf61b7c25e82c915de27ca153c67b06da100c4d58983143e24e450589d105361c0c2fc82a686db26944bf8a01126632144fd89cd05361c0c153c107054d0d6e0438fc909ea08540b386b5201108564fc8a250806281a0e6c0af0f620fec6d389a9232e2824986898105320c640fe829b0bda182c309861d142e28544f7841f16a622ac40f8214820b04dc05787b1039a26a44b6930d1302041414cc299142a09b61368c52820b0a6c0578da707fe0ff42f6860b0c3a285c4f78703068a1ab437689371f8204144e782a785922f2a14cc5ab002a50f20e6c137261a040c09b8361054e0904629836b0966021c0e685ed0c160a644d5898306322fe48a589be85331b74325829908060d6a1b0c3f907fa1bb41328e8b09d50a664be89a3053227ca1adc9a512fe280414cc299063207f42d0881a839b0a9c120813718a612cc043801500320fec7c988cb00d20734a20836b13f225f44d189b917d20c645fc85f313e507364b781cd12710a9e0818137010e0fe400a83fd0032006c25982a71d16251c4a7826d1fb2100c7498950854f04dc25982a70972243a153c265010e12e4482891108062464136c66110f109961fc83fd0aa63a4a111c9ab08062692108c96f080625a20d0c3ff07f627cc7f9897c826f02bc3d78137015d040e05787af0206)) (q (ReplayFast.packedGroup 6 0x240c068846b07fe0fec7f987cf1106331a09bc6170cbe1a92068c13701a2005400c81cd00ce084c30e891c842704dc48e81cd01a2005427a81fda5e607e209bc0d1026e247c3cf82ed0daa07f42bc8321042617b410b42138d321a4c1fd83ff0bc60fe400a8e9f1d2a3aa47538eab0bee17f48738a1f04820b940f941fd81a2240c19081fd06321c3c09b83d50fae14e4068829b120e37241c7801b002a0064973891f27ae30120fec70f121a07f42f6891f026e1954312890683fb034409b870f07fe0fec34985e3071e04dc190891f0daa1e7c98c88d311b623c440e81fd04250c660688015003207342598066839b04dc30385f301a2005400c801b0f3e240c48f8625120e0e443e887c30fa621e49738921121a246414e83190dba24142b785b311e6225c415872703ae073447f45b3874e187c98141cd8eb23d4c2988911039a032407a930f12110e4606889030be616cc48f8625120e1954486829d120a08bc48e86d5072115be1ab856e8cab1e7c48e891f0daa034448183210e26234c47882ed002a006400d87c50faa248497383a71202163497e890b045e241432a834f06e24e8c19289088cab1c9c36a83210e26235444b8fd51ea62c9448489111fae23fa312c79f002a006400d829b121a1f143ea87d312424b9c48e83bd06421b5438a88d311e20e9c980861f8b1a24022d9c60707fe0fec2f685b312361a4c2f146198aca159c3368a0c8c2335a469d87551ab5181e34c81368be70bb41ff83fb123e033434e86990d26178c48d8d2f0b67034448185f3181a21e448c458d8aca159c33689128af30344481456f845e242a29ec02322bd13d637580150032019c031861907e510862b589008787263498f899a83874c2c0e1929887830ffc1fe82cf29010ee627a8f54872303343cf85b31219034648f83b907fe0fec7f98057019a034425987d10b3a166c48e891b121e0fe400a83fb0bea32947908ee71e0e3c64284841f084215bc97294c886f70bdc183822c86bb11a41fe846307f6140c0d8c50702361622068c53d019a1a641dc82ed0d0a1954066853d0ad21f14196846305da11a400c801b01a20fa41e294a7078216240ac92fb1201034629e8569019a0f9417683b90d321a4c22e846307fe0fec7f987d30f8a0d741e18611065a1e7c02b846907f2005400c801b04360dec04e858d0af20e441bf81fb0ba23ea4359855901fa42fc0cb815926e206c406889211226181c48840d1943228244fe89bd01a21f822bcc91703aa23fa1bdc0cd07ca0cb4176846b08d211741fc80150032118c00d951d0136535c1a1875d06fe0dec2c1855f01ee13b4401895112ba2554303895287870cb42bc83c3281d15e6196846b0af22a241f4457988d615e21aec32d08ba118c2348015003202040418cd727c20fa404d858907860f04312866103d6079c97d861f06ba25b44ba85671d991956066879f07fe0fec7f9891b121a23f419687d30f8a08b4308891d1242080c19187150e4e195448346858a7a0f542b4453d88ba118c25d83b90a7919e618b92ab08f919b61fe83fb0236142a330c46900364e8c0ac465591de16d2312c3fd07f6140a30fca0d1426282450789a7141625ac33685ef0ad63cea308c3ff07f21b4c36a86dd0ba228822c6c93b128224dc2c6893c8c171b8436a89c28c0f159c29b8f168bd70f2494145e78e3a265c4f985fb144d163636a80cd0f3e163447a88d70e2211f42f7892d03da24e22c6c727019a1e7c1d389250b6a24ac2c6875d0cce24d42b387888b6b19b43c54569802a006400d890d25ce076447e43b98ad2247c1dc80cd0f8a24821dcc569123e0334346879f07720f0430b85ed07fe0fec7f982ed0e4e16d4a8e891b1232241c535866d114e1e2a2dac56907720f0419682ed0032118c04e822f1cc60fa21dcc569065a185c30f85ed07fe0fec7f98057026e1e7c3ea87c512420ee45148a2d1446275450d922d11a6228c4788a6b25fa4be44d8856712e61d7450843b98bda187c30b8569065a04dc3ea87c512421e7c39383ff07f63fcc02b80150032006c48d891d1232242c97383b9245a234c45188f114d61e341d389070ace24043ae8912867b1cb41d68357067916ce48e890b063a1c4c1d6835717ed163610194bc8ad3187c2f6856903ce243448f890927ba24722beca2313c228849ee89be8ad3185c30f85ed07fe0fec7f981030f3e247c48d891d1232243448286d5063a192c2d08713255e16ca081c103019a279a083c0cd020e28c229ec0612a2d0bb629e891e83fb03343cf83ff07f60bb40fe81ff0a72241c48d89211e8a199c90e453d8d46033229cc3ff07f607f40ff89070d0a246a1aec96306ba258228cc10f14a113e62b48a1289eb0da41ab89b4897b0eb41ab83e088c310e41f343ed88da40721ecc3fd165d0c5618a8ff6876f522c3664099850e02621dac44f2a350ac628e82b08553008415443af8bf6224a1d4c02308150e9e3d191e6871b09a454f4085890202121c3c32f26d90db636c8da086c311cc868435b855649921a2c6e90f950cae2278ba0863f0dfc545431b878e1f02066c74701990c3e0af91e285df008489b42eb8042504a15dc3f524010ade23091d2856311cc9e242af849643ca154c24928510a5e245851884cf0fdc9f7416782ee4e7209bc91f019b04dc05782ef019a) (ReplayFast.packedGroup 6 0x237c4fe882b109a12f44e78fc10df626f41b49317175214cc4ca4095943202bc3de8a1b0daa0c7402b870901a2099450b85f503421c4c4fe88d511be20ac42684bd139e1cfc1e683c1137a0da4987921b07c22ea40698937076226a44b68095028a4c1a09bc5ed0c0204da1a2c0a300ae0c6c0e881d7015e1a7406883fb288202a405686a31bd2364474f80410912008c8bf431b8ec6330415f86f109aa100c4fe87b314050c663788cc08343286418e83ff07fa0afc37b876314363f0436a89cf0e26212c25e413797d2179a096c0af0f7a2b7c6028719144617d41328a28814704dc4f781a113b2028c09689f50f6602bc13683190f7a27dc4ec89f5063a1ecc068846b002a006400d81d703a23bc44b383d3021e301446f884d097a272c39f82ed828a0d340de8389012a08e2136c9d913de04b44fa87b3015e0c7400a801900361f5c0eb81d103b23bc44b3893116662fb44dc856f1396212c427412d93b204ac4fc87ab05da02bc1a787c713ee0da413689b88257015c09540a380ae068409b8313014604ae3e1836d0205028e09b81a1062627644f789f50f660c7405787bd13ee0c640518c0511a6210406880150032006c0eb81d11de2259c075810f025625f414e829b1326268c117833d1395028e4fa89f70daa276418e89ef0f6611a422e80150032118c00d89eb0ab214dc94c88d510ee225c0eb81d107ae3bc44b38f53263a0f4c08784d9139603240a280a302590c664ec831b13dd0c4e4ec89ef13f21eac057831313ea1f5c1eb831906370764498431993de27e400a801900360c6c4f5831903ae3bc218dc31d0f56005400c801b2532075c4698ef103a2259c5f6872f13950c4e3d580af0f8e27dc176836b06d20d5c4c989b91396079c4be829b045e268a176c7ab015e1f1c4fb82ed11e6225c39380150032006c7a989eb03ae07440ec8ef112ce24c419b810f20210bb698183a70aca159c4b3866d13d909b600a80190036075c0ec8ef11fbe24c20d0c1a104da034416dc01500ae054466086f10dea07ea136c1a1026e27bc4fc87cf015e1e9c98489f4834327dc06687c513ee03343cf813713de034423480150032118c4fc8727034225f41ae858313da159c16d89f30fa627d463886d505861c4446988f10b6a09b498092fd1346259c1d589cb22163144458809507d201a41be8b3885b70d744fb80cd0fa627e44f789ed0ace27dc39380cd0f3e27d41908dc9180a268c46983bd28a106864fb89f9019a04dc4f7820f0fa606841ae89f50daa03343cf89ed0ace0b6c47a88d70e2211f438e81ed13710b6e39380cd0f3e03442da826d0ede268c4b3866706b509b61df856d26010736066879f0daa4a7447a41378972034609b81cd05b609b406842178426280a068c2db042e0734068808685b70d1409b4217896604da109c9f508062882068c31309ea07340578c6101a21bc41c741dd9262100c49c41cd826e1f340684137826e243400a801900364b9c0e680d107221ecc17641cd839a034410b855712220ffc1fe80af0ed21d7c0ee89090622084c1a8890b05a22fb47e086d1120224843868707122620cc48e421381a207343af87690eda084a10bc1cd01a211a422e88ff0ab61bcc18d80af0eda1d7c0ee890906ce084e02b821683bb03440e6875f0ed21db409b83ff07fa0b3c36882f9155615a4234845d166621fa0e6c0d1002a117416d808301020e8423483fd0032118c00d83fb25ce198c62e8421123a1e7c3de82131212073423e873917da234c5f789010b123ef4488931b03b9084e16d80d108ba0054040808308421ef44908137121a0e8462e891d0f3e198c00d801925ce1bd459982130efe23f4488872507664c4a2b7c31908fa1c5436c89ba839b005400c801b25ce2474490890b039a24245a0847c842703d410943b38766234c47881cd0f1914ce11789a888430e8446e42db8a660b6c18dc391122d0b6e05782db01a21f1c48e42db8a660c6c16d80ae86371c3c21042db81a20c6c09b856906322ccc48b890d0f3e0344235831d03a22444484929912021b6446a8bed1056242c1a882db0192250c0ce45398cf226da299c0d10dd214cc48e8917015e04dc3d9890c8a670c6c29980d10dea2422299c0d10ed60674374891d01921e7c369867889eb04dc4864421826e034452684d6872304dc48680d10f560e3e5268920863704dc00a80190036243447f81d725cd085e00d801500324b9c068846907fe0ff42318cc10da2248482281cd1d9904de06887cf01a2015c09b86f31982248418d80d1015e1e9c10b431b8636245a1b6c6e919810d1606883f907fa14ca18dc0d107f20ff42998136863303ac18c4137826e244218cc6f304250afe3798cc084270fe41fe855709e5034e0698954826f04dc0688213057e0c6a176c6e912390afe33380d10e661c2410783ff07fa015c33d86d112361bc437486f5181a246448e8909119222a491142138426248210bd3091239084e2678213042e245c09b80d107fe0fe4136891d06420afc378865f0ba217b430a8605121e246c1b681ff27ad0afe2678213042e245c15f808684db021c13682bf89660c4a10bc087015e03443d3891d04da0d1430e831284271f3c06841cd8b1a108209bc4cf12060734068831b12420afc3e78fe9026e02bc043891d06261e9c2598916839b))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae2050c07f01421a4c08340a1814601fc10a821701a211ac0508ed705861f3c44183ee81431ea434980ae812b0774499407f8146034402b807f0f8a0b0c066809504ca0c645148a2d0bea02844e283252025028606887c500ae0c640a8846b01421cfc08540a181a205443e280cd06b2312c7ea8988812b01fc3e280cd01a20b0c1e38f6d0146025449f8a2d14460c8c1d786d711aa20ac05089c505b20d3c1f740a181a205443e282c308d6071c11e409581a20b6c03fc0d10972028403f83d7012901fe06980a300ae028418d80cf00fe042407c89bd01d211f207cc0a1019e01fc07c81d7129103e6051805701420c6c069807f02120c74074812c80ff034c067860b0146015c050831b01f204dc50c89c300fe274c39f83cd01a211ac0ec81d1127a25c408782ec80ff03441d6872d034228840a281c9263a4c54298899b150601fc4148841172240320e4c8eb105a2a0a0a2c0eb028906861fc83fd0dee2a0c3f188ed03b24c7449e853101d613ca09bc0d3019e182c051805701420c6c18e871501f2034c067860b0146015c050831b0e120ffc1fc83fd11aa20ac44b81370dee1b4439287590a622a0c27989bd01d60764496413791aa225c46d889f014203e406980cf0c16028c02b831b026e06840e480e9137e07c4355875683e314c4469884101a21d2c32583c300fe07c44da83ad201a076409a9017125907c639f8389069a07444b041c990562a0c4de41a1912e20ac3058057063602bc3de87590eb64c74392857d1506192c4da83c307120d344b081d1137903e606980cf0c16028c02b80a1063602bc3de83ff07fa03e420181c90dfa0ae41098b831f8214dc0968ac903410726051805701420c6c06980cf01f209940e480af0f7a11742348559015e07c434e845d08d2156478c41f181460feca2141c98a6e134450c89bd142e17d45ae40f98c16028c02b831b140626ec18e871501d323544158a82819f034c051805701420c6c07480cf01f20ae40f88a03063a1b5438a88d310820cf40d0873f039107c605182130db20c7438a88d311aa210444b833d1ea6068439281c9870a0d340e882108343273420189d081f30fe41fe86fb0689033e050810908d21174051805701420c6c05787bd0abe03a40698709063a1b5409b871311aa225c0e480f90df6033c0d340f980ae1c241ff83fd0da21c940d040cf802a006c07c952503ae392449b80cf13f9072636a846908ba157c05183ff07fa0ca40f881a703920844a92810f0eb21c94765934f025d069e4a8840312ad03a606980a300ae028418d80af0f7a1c24234845d07fa09941e087250f1e1cfc074855f02120c7436a81a11e82069c09688d5112e3d4c3ac853b12a207c6078824e834f1b5418e801b08d2055c3928a17139e255450485f5075a107c38988d31082403c16441a1834224dc0e9895483431b5418e812d11aa225c3ac853b03b2248a084ca1903ae2562074c0a10df2034c04a8109034203a48d981ed0736261c14e899a834328640a2c1d91279042638483c10e4a028c02b831b015e0c7436a871511aa225c3ab86450d3a0b92069c0a300ae028418d80af0f7a02543848a2d14360c7409688d311aa210441580d304ca28a42fa8145034227540e8897307a64c2c4e283c10e4a1e3c08441a1815e1ef414a870901a20ffc1fe873f1f820f0436986f7138a28145ae8315019224fc5398989053a0a6c4ce822f136105163de870908d605144ea873f078227141b2899d045e26c414d8bb5131105161a8835303e22712069c0a300ae0c6c05787bd145a286c18e812d11aa20ac46988410e120ffc1fc83fd1446100c50280d3138a1bec7e086d113aa1c943c7879102120d541a2895a82130eb4806813503a207644b99461127d034e1eb930a8143015c05180a113ce0afc18c8ed68143277c05189e5012a1d1c36a87ad0142278409b8403245a276c46988d511be20ac44b81091392034c1ab83628213278420189db0f5a0ffc1fe873f1f820f3437d89b7062e4c5c4c8822f261626844db89e1080a100c36a834f06e642bc4a6814512ca0eec4db8317058e1bfc1ff801507f614e40fc820f1fe60a944f1882304022c0c3ff883f0212035a050c9df0f5a1b543a386ff0e1211a422e83ff07fa0064231826513c617d438888d511be20ac44b83670e7e3f041e086f7136e276c2ac82c7062e14dc418894d26160d3c1b8834d132208bc4b289a101420eec10085c5107e069c709409580ae1c24051846908ba0ffc1fe809513be27940d0826513c617d418c810313ce1e7c36a871111aa20ac44b83670e7e3f041e086f7136e276c2ac8537261603441b88991057a1714757436793ce1b54081879f1392034c1b181f106a50d8e3968f53263a276c298853b049e03d44a641a1812a028c4f2805713c204dc20189db057e040c3cf8693245a235444b836300ae100c4ed82bf02061e7c91688d5105606821b1c057057e040c3cf89e713ca1b5c4ef80d107fe0ff437d8fc113924c544c882bd06ae4c74747853b073625321abc6fb07f20ff41b1834581ea13c20d0c057057e279c4ef846908c60fec4db80d30e7e0f343ce930b069e0dcc857894d028a25942c281cf26d624ba069c9b707724c2a04ac05701460ffc1fe831b015e1ef41a28a1914360c7436a8095026e2854389840311aa) (ReplayFast.packedGroup 6 0x5232189c17717850c161eb8ec285db462c0b342e580e647ca16dc49f04250b660cf826f2101011686f822e802b005402242cd802a2f3a165c01515c10b2600a8a96858700545a342c1802a446215fc015150d0ae600a9394823b005408e42af802a2c72153c01516a90a6e00a928c81bf005406f4299802a10b2136c01522f9099600a8ad2849f00549cc423d802a4542070c01501c108ee00a91b6845f005482d4223802a45d210dc015205d085e00a8734842b00549094213802a471a108c0152319080600a8f7883fb00548b241f1802a409a0f7c0150d01079e00a81ee83bb005423740e7802a039a00ec0150039075e1a0828b0475073612d8b16839315fc05741c7855e0b120e1c015293d069e05d93ea834323348a0415389a215020a2d37d047904de88b9104825b40eca71412b82fe3daa087c2cb059a1f62085c2070c123f1a084cd3f014e37da083cea32a3236c2082cb09161e100c58541038dee427a074d33521aa2cd419593491f6653ba069c51511c503460c78523002a02f40178153239a44640e240cf8f4a1ea455c40cd808212248c98005230102be00a90c92a061e62051c4790942239a050c51d192d021e0af8086812b005423984930b3211bc8439045056d021e89d94ac80ff0d0c11f4053892211c4220843100a610ba00dc47306c2124c473401581a212dc00a808701a211ac1ff83f907f6006c2f686990d261a8c77485e300fe025410785e703d626640508c93048e313c05680a5164241da050c3f9002a021c34c801b0bda01fc1ff83fb0d26178c04a820f0bce07ac4cc8fa905ca033c3cf8a29144e2704500831706e2070a03fc015010e1f4c095801b0bda0ffc1fd86930bc6034425c807f0d3221e408383f901a60d747758ee51dba03342ea80a0812b025400d80a30c0231c451340a3930e17d44c24095803617b400a80870f3e0fec4be89f518e20c842fe89f313e237245f48fe3134627e43338689077a033c4fb81cd243901fe189826c8037005404383f90d3a3b9a00cc1750705005600a8095015e03a408181050fa2006400d807f01463b5c0ec82b88037006c7d78104820f28942f88a2a812b006c08280151f5e005400d83fb01a212dc0518019012a0174a204015802a006e05780e90d3a040a00ac105003200540fe40198032184c30a801a8033005400c83fb00fe028c00d94410dd60fcc7cb806881d303a406882c3096e2eac00d410580fe006a07cd42b1c9d03a6057810700fe1f4c00d40af81a202bc25b801a819f0ffc1fc8cb4815f1f1c374871b0c261ba438f833522960a62050c619142d01fe25b80d080370ffc1fc801b014201fc378865f0d3a174203fc01b01d2033c0f580a10d3a028403f80a301a211a400a801908c60fec15394410fae0d742c180690152146406680ae81d3028403f80a301a20b0c160869f054e1f5a067c0a100fe034407480cf0142006c05180d108d60fec1f286930d3a03e4a20821b01520a4c94740f98d321a741a340cf814201fc06880cf01d312e43eb40cf814201fc051846908c60fec3ea835d0b0602bc066807f08d2118c05087d506ba160c05180d107f642b434e80a9288102be782869d08763c82050c01b00fe041c37883ff07f2197c2e8861700ae02bc06884b90d42135c06780f905f20c141f583970141033e3be8b5101430e4c9ba401b80fe02840678105019e034408480ad015202c405180e9014201fc1fc801507fa006c1fd805709721a4c34e8699026e043c0d0810b06ba201427684eb019a1f5c5b983c50a320fa40c19162821711ac00a83fd00320fec55381bf019a4dac285806905ee0c0ca8e810b07d21f5c11f86f31879042e3cf83ff07fa0d3c3b0810b0fae079c1ca8949263e2562087c69301a212e4054846b08d2005400c846307f6160c2c4936b023601a41ad810f037a0f2c11f410f80ae06dc85f40cf81a2042405680a90162028c07480a100fe11a423183fb021e04b4349869d0d32051406781a19e223cec79c8eb11c363714123815184ea008c8b441458d321a7434980d1015a02a405883fb028a3c547898ea11b5e38141238a551ec24a220a2c0d1016202a4056869d0d320fe41fd8e231d4e3ca40118ae50fce1fcc70581ab23bd04de234846307f641146668c9518b6309c6038cc30082091c8ae412d80fe0284087805701a2042405880af01f2135c17c830507e1043e2a8859d020d0426084807f01a2005402b84b9021e02bc08384d7058603e417c830507d60e5c1c981fa81f301fc05784d7020e0ffc1fe80f8821f028c1fd869d2881042605180a100fe0fec0849440821700549bb824f03f5042634e8105900a041a07cc76707dd03a61ff83fb0bda32c438e85e7132e3fc42fd8986819b033450e84f912e90336066896d0ace25aa066c56b0ada2822050c0a300fe085405080cd042e03e42fd8403020e03a4082879f01a20ffc00a83fb09721a7415c87d70bc648b450088d3114623c453583a7044608449df835b18a240f41f440f981460334082807f020e0344234845d07f627fc25c869d0ab20ae429b944481d3034400a82bd058207da069c46908c6033e1ae8582819b033405787cf0f9a01fc05182b908d2118c1ae858301463b5c068846b03b2075c0e88095034e08445f6910b047d033603f8215042e028c06887a70972)) (q (ReplayFast.packedGroup 6 0x72e0e585531f551b9e24984788c03098475145f98872083c30085f900d64b7c55a46e3966a113c7f18aa08dbf11cc64d803300a62b6c37b870d09ba047428285990932195c2d280570d4a4b2c86682b70f1e1d7c0c492bf20162f5439087d68db74bec53146d9a6be0a6236bc36109be025224cc4990a3a0772081d4e9020507c628e849303e11b562d788be8a7314e49e346d381be07ca366c3850a6e07ca362c5ab282d1b063f392048d77068c8bf46af80560a1c62482be82a713440a946ad9dc201046fe46ab844200ac877824b287207ca0e3c221038d10469bb934925850b3620886f70599026604c825327964b1234fc52903b915e62bc91548d1b4b2c24d84810c7e08bc12a905f0289182695d81a30c111a269418fb103e20f248a24675a20e076a1edcd8109a236c2193c25725063ec48a383db16560f2419346658e021c0c33a4281a16e0a02162d405198a4884162416982d23472170c0351f620f6c170826485b718e40ee41c58a363472060c11920824d0c06081c483ff0b6c33281fe8d0b4e9487a46818c4e410a274d04508f107fe94990cd09d207fc881445980723ec42e68257164207da1b8c3f70a2a01bc3148459101a099c45e885f0baa47ec211866f001213dc3c183708cf71fa440593d3240919e60d180d28c6f1d0431b466d89c21412332c4e1234504ae124812a8cc3143ca7946558c724cca31ed23908da48c231bc74303b9054e05b80250a2a058c0a990b5222a073c7db4635a77a09d445c8827214d1896294939680ff18fc03f46238932084a310d03308ae04aa30fc03d0b51186601590bf00c5185e12182471da1185626085588c27091c7fe460b9c3237c203cc247007a01e2304cf6123b500f63f7803d0fcd181e12190c500f517f631c825b22e50a361468b848bf72b7485a42eb82f61d3c88082eb0fda115ca1a44058b5e10122fbd04f0be73ec42f592dc88d30fd491a85150fe210ca218c4690861108601584208bcf16bc29e45e38b5e159a2c3c3f70b0d0b6624482d88b8b14e48a345b5a3d201ea01ec8250b861fcc01e45b3a4ae399a2d4c24723e10ad615a8eb886830d043c042b5856a1f9c93843418a4600d40c2834085ff123428d816105fd1086114844a85ff108483f42fd85fe0bf402a821a8b1b05748b3456987ea15a22c4c5af216915a62b48a5481231fd404845878ad23e522bec6b30d8115e617a82928adf46fc85e429fa472200a07fcfed053e03fa095c17f1c7604aa2b6c1ab273d11be31491b48217143c0ba859309b5011e7e3810b008d0efe237819c853f3ecc07b40f181e20aba0ffc63b21f9040e0998102807b091c3148275091e04946318f7b1e7a3e548ed829f0ce207fc5bf803d077e44ba2b5d1db0ad31ff421945678046091c9f18ae48abf1dfc7c885cf0835155ea0e8fd1257515460118ad08a7754843ca873d03b913d63a984f48a733ec429bc5eb2a3911969c88fd2839311940e443f984860fe21ddc2450775025628e809486971b1c1a544d985a21362299c46d26f9040e3868102828b11b40a2428385fa0a0a15dc06f05750f3e1c69122822b16ec08a41b9879e06e228cc0251af1142e01a862088f311e447344f984862eb21a5c6bd069510ce038843285070c1c14144f582fe226a116c2f9061208b2279d37b099913c653d8a7d0f4229fa26cc74309961b420fac32503e9135e2928c6a89ab00940118cd8897b42cca2685a90f662aea23ed09b019d11ee9748a5a88df48e40cb4013802607ca235c02b044a0ca40314469a9460072067d365019e18d454c43d387a602ba231caf1158a2bd457f445d96ee4af45d987a5173110be386938c87b7095c0fd4127817a00d409380fe82cf1d4c0b383db033e51ec1bb43fb835605cc1fd417d82fa41ca216cb2301351086409881110161fcc93143fd89c62dd2186c3fd0619054e85a888b02a5107e12192c8880b1344547436f82d60dbc91a43ffa1d20eca1fec0291c710fee2ca939a85e3172c36842cf85a60b3c17f82f117150fe60bf8e6c87e70f7c2cb81e087d700840b6913323090fa621d862287cb11ec31985cd226a0e3494182570cca1ce4344877a87c30b541bc43cd817e02f429740f981f23ba21b4c4cb018d06060c0836887970bc417e822d11d10f1612482471d1d0f0e12191ec878338b468e41c78496071a1ded13f20490eee3a890a2877300ac1d9c0bd00390ec623f935486e7139c8d64341a39a0dca08fc2e3006a18fc12994d718924a3c7328341051a0afc8748b430536047408f43af84ae3ec49418b3722e10eae00981f8874f496c42f43658c6e0d921cdc1fb06f60c9a1c1c3831c0d0e566ab80a71c1d0e4e68992311da10e463828428871f515c0ce4383814e353a1b9c2c103890dc6930819f0b0d0db63f3923685b301043f9885d011e0b648ef436b8a3a127c822908e86d308bc31f8144834301040d043678a1a07721b2c52703b90d8e1f7831d15210d76250946286b718fc91c410d84424f1c08643598686432a1abc529229d0d56251822e86a7148c0f843518c720d3612d8df2868f148c1174345893e14748228481042a18f40c78bc124150cf628e822e86471204190c63f04290c761828ead07b63a3a15cc2f505710c6e28e84a103b90c6624f822f04263e0a18bc58926e2160a18acf9504ea) (ReplayFast.packedGroup 6 0x15631f8054842b11cc10a405588e61262019c63f00660bf412a9079214241841448743029214cc1c2905903f60dec11685bd0b9e433402a84d90986131c2794345888212545bd8471007248945a685bd15b602cc2e7874900ae0c620c0cb6b03010a36624828c85cf02b423b857508920b9a167c74f0c9907be0c78fa1005e0d1405682ce838716640e1851d093e12042128ad503261a4c0f787410b0614d426091a48ec310940c78ad48ebf148c0ee43678c720d9a3aec4a703b91d6e261822e8eb31d549f44757830a1b5a043cdc10eae3a140438f0e8eaf3cd41238dc08e9b12e45ca46ed88e61bb239bc523030a02f48e68a4320ea2bdc936457588ee2b6486a93350aea19de33b950e830309540c090608e430a541e2824519bd1b969d393348bc30634017872085a318fca6b82d1023d140e0b1947511120fca173c4950e6d079e01b917903cd044e347845315d903fe281811317c501160c884730052125486a93350e1617840228473061a13fc3724045832203fc36782e70089142e5db850a8e9753dc1954435886a4f923a4c471092a110439b474588e60d847da830c8e83166428e9089257d1ce6239873904291cfe23b82228e7b0f7c3a793b68e7319dc86a43458b320d12190c4730641157e10b855e868f2b8c75941ff892a0d1a0f3c32b09c2113c59a802d08e2125499a804916f607fc7a08fed03ce01a239bc4bb0d26167a39ac0b128d51cce05880f0868f11cc1a3472f9f0e4b3a396d16f04d61b369418fb10d9a0f2238dc71b00a5176e8338a548b17096c31c90d51f72530496e44639b3212e423142b9817a53b41498307057100fe3148275091e0f5c1228315214e4b544118821035606a480c87f310de19449f391bd1ef64d4479e85ad007e4c0445385da858f143c2b44219815a53e410c40d582da008413a848f048e16a45bc858b0fd60024332880101aa0b1c30f4727a8060a4c18182f3025d1c9601b93248e430964566471f88ee1c7a2c5c8bd118e170c3f48827247647bc03d450b806e18f412993c72786190c1e5837b045a16f4866858b220602fc285471f9d7e02b459a832b089e07ac3ef806a8d3f124c34f42cd8a520b3238ed1a7030a514c1a0435789260d5a009c2df00251c6e22084ff07fd1c660c886d68183062c08c80c1018a02521c7c38f208d1c5e3ee807a849702c4195844f01e30884035802b049607cc61280f08e2b05cc124875120591afe05a904686e737cc1b986be8dc72cd422785ed005a011c19585f914d22a8c3714103888211c456d8103082d17e62f685f900d629b496f85f514dd0436350810c8e274ca401c849108820e7c56d8b7b08f10ffe8668b4c85b7124c16d427b844200d412593c704f63cfc9d783fe8e23124c109470f88e2124c1ec85c88e1b058c0d1946d27691c1617287f523f90f8e1f191908c474ca4311839e8af300ac1e4c63904ae4a0c7d89173079215e213ec04129cd08662248049266a435410c827d00c91c0631c82130d3e1aa236ad3b11d1d0b2624982c88abf00e42af46d3806a1b4a301c43b0c051b2621d86d48d53095c9fb434b8d920d2a141c2f505050b4e29586a884db11d4136416782ee059a0dcc24f0371069e16981a68a33134428c465588ea1952274c51d09d11bfe9958f8f24f51bf60fb913903f51bee9e186168cdb18a412490c68c474ca401c844100a62b6c5a684ff0b9e13ba2dcc5b9229d16de08e866c888740c4a394415888600dc20a84170c4616da37cc0c50ecd1b7e1548e8e8d0b092403e43b7876e53ac67b43b7a9d60edc6a9467387ae068c0b08684876f53ac1db92cb04c234fc69586df0ce6355236fc2751a6e091485393ab28291a1685491da876f199ca75868504c21b7c37c92cb17d634ec6a483b7062a35a237cc2611d4d1a16a7586670d0a0a5436f8bdf076e1b666aa82c31a851a16a7582611a5519ce240825d2412342c3398d4328823df2339c63926be543c6a8852314aa3d7468e429b853636c214cd3350532435216dc52905b5179634b8db4873f12442208b4d0072014c56d85bd0982141418385e524dd0a6e1cf8ce282630a6c098439f9aea1b642e0848f0d0a0e7c86a85d31b2236dc13a86290ce247144638d8b104e1ff485391db26c636521cfc6d904521a1401586671b2236dc6d582750c520104339839f1b661e1437ac69d1b751bb62ce92c6873f1a742cc84930a3a11cc10981dd07da04742838fff0d7246941b08779073e0e840f946d99aea1a140158d910dda44846cf86d91b6a36aca348f7c8ddb36446da8c010cce36dc1618dab266a43540248449040e1bb2161c2751f2a470ca684207803a0a6426480e78b32147436182c32906169c17a8301040e0adc93580e728051bbe0f9934d03ed1bae2ce84930a3a41142278b4d06561374866878f0dd6160a342c69b1aea1a847b38221005636dc6d58db50dde367ca3490e710c6090413790ef0d0a169487b46ef9ece36ac33386a11b6a175411080b10056113c5a6906f28d601ac7f18db303560abc35182f316e636ec3cd878516291b9e373832a8db34cd436c90d48ddb11cc248844909761674352430d8b3213f2162c029266a4354024844904322a04576827da97e3d0a13dc24b275e0b1413e827b06190b1612582c4859316641b082c909f91bae7ff811b257d))) (q (q (ReplayFast.packedGroup 6 0x7a457287e702ce126c34782cf1aa2354c997843928660f6c13642cf82ce01fc146c029053107a60c980230c7e07a410a92251d4605d490287ef0fda22dc7c2868f1d4e16bc16786931d5907a60c98023244a3a94a198e5b03fe3a8c0ba85930a1e226c34981e884db353c9918d508327059c24d807f04da338c146816703420a7c6c581a305ce064c6d842e782ce06840d1807f0e7201143498db31b2a0bfc6dd429f82ce458403f428d82ce126c03f92251b2209b623b818083431d84173416783420a7c0b3826d0eb20a347748e67019a07c4771428d804646043b1426d82ce0a7c0d0826d1dba39c495d87ed1f0a0c847819475051909b619092ef04da3b8c0668e6684db008c8c191810d1e39ea0b3c29f034201fc136852903fe059c7748f091e36008c244804102ea493c8bf87ef033e211c9b98bc906723b4434a8ea907f207463498f3082cf01fc0ff829f0a5202f40d081d11dba3c0c92787ef0fda211c40a8ec91d8a09240b3828c83a3068403f829f0a5207449188eb904923ae40d0807f03fe3b8c14f8529017a4b3c3f787ed108e20540b3831283a301fc0ff8529017a48c40e88295048e2e3c2db87490fde067c4239373208e0ce40ad832309621a3c76743238d1e3c620e8c07f0a52008c918804109122fc40b982490d0a45fc3f7819f108e4dcc19c864906461d541bb81d10c410c8e3498f1e853f0a7c0d0832305da022497d91df0fea1fa434692bb0ec71a2c73e4323853e06840ff83230eb31a2c78443238d1a008c34582eb8082122479180191e350a7e044829f25f6068424a82ed23be0bac3fa84730fd24bbc3a49233048e489474a42ed86463b72175d1df0fea1fa4117850d05da399c5c782ea85db477c3fa880b2302057c97142eba44a396a14fc1ff03420bb4123829f0e9206ac78b911105d51d262da91df02ea1fd47d68ee285db06840ff82ed17e205cc124807b0fce1fb43f98f850e9206ac58991df1e051d2634a8ea485db18f403f41a183421d8c03f81ef0eb21d242f087650d163c2473e8ed10d26068c1768f308ecb1a2c78d47638e921d023acc749034209b439f8db68e9301fc3a48477092a06023a4c1a1244a36443a48db10eb2362c0d181938a06064a3accdab00fe14a49188d95048a0f5c3aa81770eb2067c9b9833906ee211c422888d116a1a4c6dd859721e11d6617681928e930c840d042ed85da477a0d0c73d03421d063458db68343068439ec477092a060403f41a199c636cc9128d91034236c40d5939f0e7a36520d0cdb303fe362c6718d9f1b5601048c287f510a61cf46ca816103421a3c0028db528d24a1239ec07f17fa300408f468d8d163ba233bd0b91da919260b9945a859f42c422b82ce8c8f229481b88390e5622722f8c5f1085116de1e29410826f04dc8948704837b42dc16081bc8aeb402c15f453f87ea4422280c77d07de0c7476a874f09722e6a205c59507be2c3203fc68b00fd0c8e78294331ce10bae3498f268447165c39e40938d263cb203fc07f012634fa0a4c43929a64092049c07f1aaa01fc0a480930816088c6a1802315ca1fac42a936f06421a3c6888d5b0d260baa111c07f244a34aa049c07f0292350c03f8d0b0816024c23b807f0646353c02084891712088c68e432381260c8c205c07f0292350c03f8d0b00fe0524012840b1a9e354426886931ab21d3c29f868f2881102e020807f1aa246143fa880b23a20f6e0ff8d1c8127338c03fc07f1dd248940a4807f01263b7471e8e9500424604733833d83fe3b8c88883138d263bb20e1c3d70eb1024e76e8e3d1d2a367c244804108ee10940498ee31712399c0c38eb90ada088c77240939d7e109405680890a0101fe0a4809300fe1a547228e311c9e2e3c3f5885526de1a3c726407f8292024c912807f1e123a7c0e1829f9e064444146c6931e19070e24a847303860cf478241c3a86607fc738407f812640943f68f850fce1fcc912802323023d9413781c31cfa01fc0ff8ed10d263c6ca1583131e61070e011918102da460c3478ea71cf607fc3498f1922223cb20d6c2231cf9024e0a494eb1b02024c0128db11b6e0f6c34794691b6a10242d7885910ae22dc6ca863f0d2636ec1678649053e191a0c9c6931b75024e34a8093011206b405684251d7e01b40c98e2703864bac0df828c835b3604049d4eb1b6e009423984950c7e07fc11782150a1a36ac6c58db30d1e02dc0d694691b6a16bc20588510fe63d7c0498b29028114060368193038606fc97d828d8d264b5c14644b187ae1d541bb428d863a2982100c1ab21c90526912814904020a3469f42eb848e13448b585af05d635b2146cd551a56342c1468d510c7e08546a7916b0b5e1a3c6a9428d971e1fb47c287e71ebe455c68e81ff06b6353c9218d36840300ac2248049266a1b9428090230c7e23e4a5184b10401052614685751a7e35546718d0b08ee126c31f90a1045e418434781491aa634742d7815285ff165417f4575851a353c146868d19c50a362ba8531051a0b9c6cf428d8a620a341738db6851b14c424d8049085e4cd42ef82e70a6200ac5fe8db51b020f6c2d78025081a215c6ca811d051915d637290d50aea36c4239851d0ced14ce841875e89e7124c2744053806e53842db8052898f1ef42c1449f9a664cbc6b544998de6302a17ec1032669) (ReplayFast.packedGroup 6 0x9bc42e848900820dd462f816d057643ec01091810fd6100402a83f5019201d403884d122d616ac1388d631ad235ac69185ad04ee003c05a838e86cf021c75190250fce1fcc16c885d091201041ba8c5f02da0aec010918102b2021c3f68f850fd601d48b583e91d521344200805507ea475c2d68ead0d3a477c0d4819f1eca09bc24490fb008203240388eb11d6a397413b93b1001e067435f42d9810e3a7c20080551e1605641f384391e0613448b585ab04e240943f58801269621543f8816d00420fd46a58bd7086609ce20485ad0b621444289886884e302c499d8221255a01ac16a8b1a82b3021c0ac869b1d4505660ac869b0d32124c23a8ead0b2e0d9ca8f415989a21a6c0f740d5a30239fa043c40100aa035404382d904de3ec4797408785b209cc138840100aa035465590250fd61f9c42e87f30fde211c1fa816d004201d4038824707fa12240209181151a477c8c190fb033e10f45ab85ad0b620dd400781590172021c21484fb1102227431688390e5640e2043c64504e609c41378cab00e222ec23288a5115620e444e883f0e561cc428983dd06ee021c9d88ed886eb1c0c1c841598b56091c42e816d0042003c05a80b902b2124c28e85990b0a13dc21488bb08ca191a0acce871e76359c291904102b200ac1148ecd067207e41eb8374887b0ff41238a8d0802015406a8f2509a20ff4200805501aa10f478e44658c5618b42ec443d899e469457187470806159a204c40916ae16bc21e43fd8802015406a8f0a85b3035481287e70fe6100402a8f651e15035614a90250fce1fcc7bd8f9514aa182400480d5048e0b6478440d5a04a1f9c3f991db1ef600243048a551f2a0a543f7882505b23c2413a940901a90b66200805502da02240648fb104ae14dc16c83fd1cea07c473943fd8c7211d4716869f079200ac6a343f98112350c738802b1c5a0f220f2c403087a035c06c886702464bfa007c801001e035c0f28123102d0f862c9850f0356198433591ea87b705b401086ba86971ad41a543cb856e1d7a1d3c03921b90c660228ee906323baa1b7c0451d52396c74a8ea308d23aaa1b1c69b1e450d6e7748ee3068b2e4c02f433d8d16355a191c17b0a890c6674a8c7718e6187a189c64307fd0b9e0028d5685c34d8421d83a685b348cc3f58801004213448b586c501b10a7e34c8d5884fb09f49b742898712432c0cb422d84ba05120f4c26f08c9079e17180370c864f0c9e382530b8e173c2de83cb045a1b44881947c83a34ef43aa83d703a222d4107884507c241620e8d3bd07ae4eb20ded1350b9a00e41c682570dfa064e01a82e100960c9a002c29f00ea011423892250c7e022400281d1068a06f434f8693019a064c64f91111965064e14f9225000a074402284710c7e06f434f92ef011201d41a280cd048e01ec3f3932901661a4c37f871107b24f9402b850d092a191494984cf056a353c26d855f0336163c23d81931e1903367518e9f019a396a0dec29f000a0744044804527ca489403a80b300ae34ac1238d4f03ce133c0de835b03d243820dec075008a00e404492ef037a4bec51f8a5f04a6066a0f3c52d1aa10746044804500724f9491280750166015c238863f03fe52a40de92fb17be148428f90cd2526401c2a692ed147d001614f804508e218fc59a832b0b9e16f416c805703a21a7c3498319188a32cc0028c9e83a301149f2832b09860a7c16c8057099e48940e881ef03ce07a66508c9f0ada31920f3c495008a4f9419584c3166a173c2de81e90512191414f82d908e207442af9225078a13bc0f38075007202248a1857525de4bec0cd85b515861a4c781874f1e190b6602293e50656130c59a85bd0b9e4ca423880390c7e02240ff906f29521484349854d0a92152c0de92ed25f61bfc5608ac3157e015c3d68cb30da10ad68668253168a4f0ca74429f808a022414f82b500674f949948471092a489401c863f291e4284019874308822dec56d84c307fd0ad6671829f808a4f942388495244a2cd419585cf0b7a130ca758c0117fa364418c83fd1b6607446d8856d1b2907be751852d1d4907ae3498d5883430984994847100722cd4227832b034202b475f80470d264ad40f585f906c507a631f927929f608fa0e8c64306b614ba0c9c63f0fe63d9416c826f1f75061e12282a4800b14540ba85970e9e507c44d8887000a3d7c88641679a1a057468f407f830e1092022c68b00aa3ba4022807f1b3e34fc02a81670d2a3a5412381931cce068c47c8739016a3964771419380aa1a5419e8e9480ff011402a8ee900fe54640f78e951dc61cfc73381a30a060c4a022c0551a7e0154774873d1b3e3b940b3849b00fe112499a84f7160a3b8c0ff8e67008a0ad20c0cd511a3a0dbc6a740558d1601540c98d5480ab1a2c0c980550302008c78d869502ea481475487ed102a0a7c73e81a307e6074202ac1e900aa059a0f4c19303d20b3e3458d5483d31a2c0b38193266a13dc224818109363c8ca198b051cfa07fc78d418180fe064c3a0847702ce126c0c04193832607a416782e70c7e085417fc6931ab244446a742e78d2601fc0b3819303d20b3c347849b009210bc8b091130e72008c57287e71ebe1fcc3f788b7048e107417385e31f12115417f8f1f16923a0217fc645023e3f3a173cf19222250ea167c1930046)) (q (ReplayFast.packedGroup 6 0x30402b87128183003c04680c90c4502e602e8bdb02da02246a880b91e9e1a8c68e8d5901820fec02f40b980ba003c24880211a9e09b4360408d80ba003c0228441000a04046aa4069800a0b3a02ec00f1ece017403485df0d2e02347978eab1e3a444434e8f32811b032400780690bbe023c37240698056003c99a80c9017201a40028045194e10d4081406981720174034847308e240943f588551dd63cac79785891e3901a600790d5089200ac02480c9011a169ca418f4305ea0abc034408d801e4cd422484910056012400e84c90192023205cc00f1ece022486a8449020201142f9408d823a320c218405d8cce05b4015800f1ece1244024842f21aa112499a8021019201d404488f922f20474a5184c9011a408c04790250fd6200405c805d00d23d0c85f85a7036e0d2491c862480bb0324090805d280644c48d740b9805645e447c80c90842177411481210e4e46bc1a593a8811f00ac99a811d0892012481188f9294614a42649179092210bc86a84730b320254103814308421a7482b812f05e60b2a046c6e5001d021e2f990d4808f11cc2ac400f8192021c066808d001e00ec02083b51e0a350c0d580b1166a00b4350804700ce4254783841914c629942fa8a66801f003c04680f1010e0a545f8808f0552317c3518f26811f021c0468c5f06c5003e007808f0112021c02b80c0811f03c424783db011a317c73c408d819a003c043873501e2015c0108d432302347400cc0890d361a8c6aa8d590552030402f400f81e2199c0668087001e1a8478c86a31a9e02c42278ef904421b8a007c01901e2033400780d50aca023c01092050fce1fcc7b2827904ee2174247804106ea01c41fb810f23be43ec3f68f8502da023409181cf200620fc4328885087e175421484fb10fa12fc2a0408d804248143f3885d0292023426783a6811b15940478021240a1f9c42e848f00820dd403883f7021e1fcc7b290fb0fda20543f588010fe2124c0b680db01ae02e4046832310ea1ca4370862f0cd222748fc8428811b1fcc7b2827904ee2174247804106ea0fdc87d856508ae144c0d4842909ee13ec04688850b1e20fc18881e2835317542eb843f10ca20d416b87e4811f008490287e70fe63d9413c827710ba123c020837500e20fdc08790fb0fe20d7c21386690bae21d4288851309f62204442889d011e20fa0a4c439089e11348ee8d5281ab03341da80cd010e350c05880d4803303c40108019029248143f38f0502b321b43f9848f07c10526781801981e2021c020801918be3c5a00cc021230201042478295240a00643f38e790fe63d94137945717e23ec45c982ea81e3033404386950496355a06ac0f10655033600780451dd60334043800f01aa052401091811cce3b8c90287e70fe63d94137945704a20d6a0a4c0b1004246040208e670a46317c77284930b32052457640d5801e34fa066c00f1db9023e09184d305ae036a043c159010e0084066808f01aa06a478191811ced06a601092050cf21f9c7a38e7081ab3c7433c8e7e811f023c23a815901aa3c2c0208c5f05b63c9206ac0cd010e03541008f0281ab033413a808f02b2003c01092050fce1fcc7b28edd06ae071a066c08f08ea056404380211d563a7c75180cd091e010400c82db1d49023e0ac8087004203547558ea91d3e3a8c066848f008248143f787e7116e1fcc047826f0cda1b5206ac00f06320564043802104e201040d48b7901aa008402081a916f2317c79284710d3e14a431381ac84e33c2c6458c8700f23c220d6c49302da0084244804103522de412385a922fe3c743f787e7033e444445b885d1e66166c34e858515f23cac27b85f10c9d06a67978f1b1f2a3d849024159810e0084002804508e21a2c7849181035a0baa043c0870d16021c00280211e1246040ff8e7c810f06a40ac8087038e080613a83bc838f00840648f051916321c52a80790fea3c2440591d107f106a60438159001e00840d48c8b190e01e40f88f088353166428e8493208a05b4010804123023e545bc87f50fd201f412181a903e2329c30b8e7d0316006a0d4ce671dd2517c75c4159810e003c0b681c71e1615940d487e702b1071e0e3808700423c2c7928f33008246041f58e7f04861bb476941c7810e003c785816d0082045c0ac87e71e4a06a603a8089266e10e457680570166166428e8493208a1b9c7754159804216a403e82431e4a0564797838d1da505660f88efc822f08048c59184810f021c08b8ead001e00847558e9f1d2a460472d85990a3a124c8228c55229e006c754818b0dbd045e007808718aa3a543758d2a810f3a7c0208c5f1d49003e04381591d3e0564043804118be3a942008055204a1f9c42e8087001e05640208c5f03521fcc8ef819f00424604249851d0b324afc2c28e5b1d4e045c34e9252835301049b0843b068d056600790250fce217420080550352010462f815926c210ec5718f248353003c81287e70fe6100406481a90bda071c78282ed18be47ac6a1803b04de02c480f93b10d55071e34d83e7087251040588aec83531a847834159a51610e40ac8aed0d4202c4a2041598d423c82007c3670d42056416c836729fa40943f387f31eca09bc01091810192003c6ad8e830162515c0e3400f82b20d9c1f3843905b253f481287e70fe6477c0d4819f1eca) (ReplayFast.packedGroup 6 0x342c078869b007b00646aa8095009218a401e808b003200dc02f900709ca16ac8d2836105621d1c0ad8bf10492194a02fc019006e025401e808b009202e469580571a7e4aec36b87ef03221a8c45b805f290e356205cc0950116006401b80570eae347201ec019001e342c05c8049024a16ac0459007052a006469f803d171d030603d8f5b24cd02e600c8d548117006404580b91a9e00646aa80191a7e493c01ec04900322f645ee803d1a5502e604580950032012424780371aaa353c69f86290046529468e8ec90689025600c800f1a15022e00c800f1a16006403a8089011602cc04a93291a56354c02480190db102562388019006e124c024866708822dec25d80570b361054352408b803201246aa8d4f0c5253c468e92732066017a034cfd107e5012600c80691aae006600c829505ba003c024869501623944657827a8093022c00c80b100920a5416e8095089e02e204ac08b003202c4024829505ba025405ccc7904f5025619587330031022e00780491c7a00b400c80b10cce2cd45b4844f06560884994806b1c9a4b7c371404981160124200810d0031012600c8049001e022ca7e86a11c99022e34d80188093012400c8c8d052a0b740078e45010f02c413d40499ece006604580870032396c06094331d490066024847505b6021c75280191d3e0104045840100aa3aac02491850fee21849b080b88033022c2008055010e3aac024802309220d4c00c8ea2810f025401480490116100402a8089010e033473f80bd01a90336045840100aa021c06094331e490306045840100aa02540248475011202fe24980f0810f022c04a80490802015404480870116182401480490802015404480d50b8202f473d94ab1ce10256024808b001e100402a8e511c6218e423a86091c4e38b434f8e351c9605cc2ed407988ea00ac31c80d50b8a3ec494183c90bfa172c2dd85eb298a0a4c18484d90eb9012603c808b0802015400780cd1d563cbc060802315ca1fac42a87e70fe61fbc423840100aa32bc04480491e16477c9b7819f1e5608a49e38ed323022a340b98e7f1e4a1c749b981c31e3901267af844921aa01246568caf005223e414c83b9016a02fc73f910d012a3c72066c0790052022c2008055019a0b7462b8ea901b6012486a844911f20a641dc80bf06de025604a8aed01c6039c302860f24f9036e0458e9f04fa3a9c62b8023011208a49e3918117e2396c38e8b931d450336011840100aa033406d8271008205447ca86170fee21849e3936104523ca206dc0cd0c12458473e40cd84ea123c011840100aa091c06681510ba6435413840798116008c00780d71c9e30dc61980791c6103365c7924726a1022e007808b01b6040c0879121021e003c06680d6821f011477540cd865613848378b350b5611c400780c1019a001478e8f25259e1fbc3f388b70fe63d7c32784550c4e2d2434f8e7e819b2cd419586f708e2003c0608f2f019a329c6548f23042205d496786931cfa1fb479881a3102a0fca081c2dd1d4a315c74a8e311d560014a848ea881b7022c00780db05ba3a9462b8e951c62124c59a832b20de138475195091d5218a4a7882cd1cb5036e04580db22423b94249800f1c7a11d4333808901e314e438040db801e036c2278b35065611c42d581251c9e329c6548f2309c21c441ff40db801e022471e8c7318f231dc774803d048e16cc967871d1dc5022e007856501163a54718832b20de133c0f740d79ca20014727408b8116036c00280452242035a06dc00f1dd63944195906f099e14b478e40d7801e3ba43a580cc8183091c30b8e4f19520b44797408b8356003c52a87f50116035c1238e4f019a030433d8e7c81af29543fd85c3104a1fd480c87e904ea06ac246800f259e03340928ae524ce429c79e935126b219942d580070dba1e1c2d08b350ad631cc47240cd9c9e3ba48378f1a8117003c0d580d704ea199c06683d70115035e333800f048603360449121019a38f206acfb10bd60074104829280a7143c9244037811a199c00780891aa2342c06a8d4f0a1e035c69f80db1a5600dc2c38d550e4a116201bc08d01b634ac06b8d3f08e2003c68580370cce350c1da8053082e16fc2d581251aa9036e06b8d3f011a199c06d80f11a85036e0468d5101b6010406a8d4f0a1e01c413387f5230903c6350839e81af02346a880d51a9e143c06b8d55030203c46958e2d1a6e090c964829e81e302346a880d51a9e143c06b80db8d36355206bc3f508661fc492740d597be003c685808901aa34fca19871d1a3903560078d0b200e40a4a6f85ab08720ed46a980d522f6355206ad1dd10be4064020800f1a1601c443191fb237a09bc28d8241049234745a78d36819b14e475c40c18c7a185a05cc6971d4d0236173833d1aa901761f28044803348140ac87e6801f00642b280c1011a01740078d3f1aae4094a1987e70fda34743f98159102a29546a78d2b0a4602e47bf846080330304046816d00ba003c20e8d3f17b22f746ab8d5107ea40943f387eb0fe23d7c42a80cd1a5603546aa83e7086610e406b8d4f15da006415e82b31a3a068c91e813881af0084268827322d5006602e80cd1a5602346ab8bdb0031035602e80cd0d3634aa066c08d0182017469f90251aa2355c5ee8bd9001e182401e8d1d0caa3552060c00f011a)))) (q (q (q (ReplayFast.packedGroup 6 0x3c04a8645019a00fc75f80ad00da1d8422893530482024457681210ce63b3201fc0e301aa033401780e301aa036c2f692cb012a34dc01f8d3e805f035407180db0902003c0818ea50926166401780ad08a212ea017c1031a55003e0468009001e00bc08380e3031e546406b402f805e02342468095000a002407180891a9e3c7475f8425035609040c680e91d9502260718095000a41bc0668d56805f0234071802f0aca025400280090112109410c818f031a3c0c78e83151d950226071808d0aca025400280090112353c69f8d5701a207142b440cda652036a046c0e3012a001406680ad1aae038c04680e70d3a036a066d06b01c50236071826101aa039c071808d25960332046c0e3011a035e2128d2a811b0254046848d01ae035431483f5224a039c07181891cb503560718095000a53ac6ab408d812a0014322810301aa023435240d581ce038c965810301b64ca474a80cd8356123404a80d5019a0bea081c26101c5035618280d4811b039c0718565012a0014044808d1d7e109456a80ad00da114496b815b037e06ac0818e9d0d5a045c780410381ce038c04a800503963ccc2058eaa81cf038c1308095000a002478e80e308ee035c04a80091d46295413a87fb01ce209473b90a7295e3b2a078cb1101c503a61eb80d481cf02dc2c640e3812a0014004800f01120a6c6dc40d7801239240078d8101c6098496580d7012a38f406d8e311c6a17b401f40d7812a191499480db01ad038e04a80051ca1035613a92d4819b295413a80cc812b025406a80e300123e940568d4e81c709ac018826101124b2c904868b0791036e04483b681ab0254a758d54812b003c04a8db6819b1fe444a87fb0b86123c3c285950356519487640958012003c044829b0d1636e2029c6cb0d6e16ec5c640498a623b542cb8500808b16048e781548067110c8eb400d87da01742c1400b8c8a0a54298877d07de0c7486c8676801300cc04a8d1d001a098404a8d2b008a003400581a302c61454247805323b61fd4405813b001203340248ee8819b01140d191db0fea202ca728eda808b014c0228d57012b53ac00640919cce396c7308e711cfa439c01f4053801a4ca4a858053000a3ca40d08d5480a714c4006803300a6542c99482610c4653ac6aa8d57001639ec73882c31cb501c6363852700ba06c42c1405d8a4e1cec0ee40558afa04cc20782050569014e006950b001a09840198053000a015472d800b1d550156019800d08ee2dac0298055000a3b4c0058e6080ab014c00680050e3e18d46ab4053801a1c7c6aa4033801a11dca57803104c20224029805504aa418401980451d72043c74a86cd0c6a3ba2019c00d08ee4184a7582610a62022499483cf0066188c6aa805d1aae01c41618d2a80e33a9c31a8ece80bb3a7c0028ec50c6a3c2a02ac00d08ee5432029c00d08ee52bca86800d04c2014ca758d2b001a53ac20080551aae0034a758d550c6a34da029c40100aa0034018826101121cb200cc43b00324d82020c5d50a1e18a43aa93f104ce221c42f88bd0a8651bc214400d801e338c00780411b6a00346d9850f00a636dc02e8db900e2367c07486a11b56161c6c84071801e01046da8451001a36cc029805d1b7236dc3148c0117fa0fd4163867d1b22221c058822b162644b46ca83e31b0101060078ce300a601746dc8db7001a36cc287848f0c5201c401582991b560fdc02080910baa47ec6cf883b08720cac13a87331b210036007800d1b3e4ca46da847109263004029805d1b7236dc5fe82130e3636ac671844f06561ccc1618d90801b003c00680cd1b75003600780951b020034267840107ea014c02e8db9091e36dc3148071006e362c9bf8d950c6a36440868ce2806f14548e59474801b003c04a8d8100a601746dc8db70c5203346dd874f01aa00dc8eb888d116e0034326910f1b69035600780951b02014c02e8db91b6e18a424780cd1b76165c3868d8b017a0fd43a78071240614340ad817702ae0d0c6ca40cd801e02546c080cd02ee058c6ca8ec91b1503363518037801e02546c0840100a601746dc848f1b6e18a46008bfd0a6202246c882750c6a00dc6ca8d8b03060b8c01a85290572291409380b2812b0fd4007805300ba36e42478db70c5201c40b880cd1b6a025441c888721621bd204ac5130a22003c0668db500a601746dc8db70c5213440b88bfb17fe1a746dd874f0bf616c42d6889d11aa02548eb888d10e61ee43188222819b124c007805300ba36e42478db70c5216bc2fd90b50e9e21644288dbb0b86217463d8dab19c61a8c224904f1b22174c2b140958d42364202ec00f000a36da029c0530a620172029c00f0bca003c6718639001e014c6d98c0117fa02546cf80b98e1e2cd204ac00f00a636cc249869b012a11d404480b91b56010417080f11b0102e600780531b66124c34d8089089217da029c00f0d3236ec0d58095091e1a6c007805311321ff452a8d90812b003c6dc409187ee123c038886b18f5022e21c913c80bf1b24a68400d8b5e50ba005c05f0016123c006805f8a2a18a4247870508660024407910c806f00dc005800d801a464a024c3f502c6068c09b403da3aa09ac7d2916f006218e483b92830d9a0e141559058806f068c17280908033101c42f400f807a11d400c803709260124333800f0112) (ReplayFast.packedGroup 6 0xbe31c815d04b600bc11c415d8c72041c24b847503ba3ec40ae8169045a338a0b4c26d1a7e041c7d8827f1a5605741378d37048605a4011807d0fde209434c83c31ab100be0838bdf17b606f412d8639020e125c23a81dd1a7e00bc3a19240805f00f467186991ab2057468e810704fe34ac31c849708ea077401785250aae3542017c699020e0a3c01e8ce31ab209fc6958639092e11d40ee8bdf17b61a5c0178da506a100be2868d4f0b2e00bca8f820f2841057601e84750c72041c34f8d51092e1d7c6a7827f1a56338c13686991c5a34fc6ac841f1a6d00be6ab8d53005e35541239425171d00be27c8d370d3235640178d510aae0f02017c10717be2f6c23a81d1092600bc67184f91a6e09a40f886390d32353c1ec81dd1ab2369428693790b2e05720d0c0a9089252c20c6c4a1009e098c47d857b0aee10dca418b96824b1a6c13e81251a7e2c9c0d0412584fa124c1408125034606342dc8b34850304ec99a84ff0bda4354361849308922dec23a85c9268d09f60188165004600c40b28107031e1a6405685971efe162c28684f5027909ee34e80ac84f31a5c08b42778b562d3213ac48706e107de0118d3e835b1474249904506c2130415b41718a6a18520b7c4ab0836114a0b3c39b03ed058e32b81dc82c316ac209415d8e8e1542042c273035a02940ae8d0302e205bc68f80851a31057613981ad014a058c0ae816102ce021468341ad835a05740914273a336336c0ae8cd884e3042c6a7426d820e2f7c5ed81bc84430a3c24b80ab10e20882135c24700de164c967891508dd086686591cf182906ee2ea8bb0814706ec142401b8146006c8d2815b0431098623b8497036a432c34f8235013d09760528b7c83830a3c815809f009642dc92a81c0838f1e5c0dd81c684ab125ca8084af0a75080628793f0815f0f4405741d189420d920e3c3d1013d05160068d5e807b00bc018c0310d160522018c26104ba199c241803d16b6418401886cc807b097445681450cce00f20a9c1c702a608020a2c25d028a129c153417782ee09140e84251a9d6041a127c6290276063c0a880d1040a0fd4243912484971ae49ef423d88e6156c1cc8046845702240b2813b22d60542111c2472001025e5c083432082420c11f80970ebd014e0298373167a172c11e4221894609fc14190f90d220a0404f42198e8e0302002c005072904260028108842300146094209800a5322103c005182d08160028ddc840300146f241ef800a33f20e7c00519fd072e0028dfa8393001467841c7800a376a0e1c0051bad06e60028dcc836f001460841b1800a378a0d6c00519dd06ae0028de0835300146f541a3800a30620d0c00519e9063e0028e00831b001460d4189800a33e20c0c00519e505960028d7482b300146e74157800a37520aac0051bb105460028dd0829f00147104149800a383a0a0c0051c2d04f60028dee827700146fb4139800a37fa09bc0051bcd04ce0028e1a824f001467d4125800a37d2091c00519d9045e0028e0a8223001470e410f800a387a086c0051a01041e0028cf68207001461040f1800a308a074c005183d039e0028c1c8187096c5958639008600ac1df8c490c8600749628053069a030c17840e38d720eac17480c681bf061439b8a4a81b71e1424585950ae1035e00b801101ed035625081b5296a51e2068c0051c11030612380c0819b001470640ad800a384201fc03f011902561e291c0811b00146f4403f98ae0b7401592e4801b00347518005070500366a7803f001a53ac6d8808d015a025404840ad9ec6419484280a9049e094c357870b192229e465b4095805642141609065050e53ac02180a9092e529c1278bf517a642fc0dc40918056010c832826f015201ec74887ef041e22dc03191bd0b5607e423580df055d0236002802b0c5253ac6bb808d04524ca46fc8023251240dc3f788b7237a16ac81e869d0c15023600294eb1aee384c046921702be05b46ef863d1ba502360028717238216ac59a8df8807f353c0068f1b0112199c31c808d292a096c0eb8b2b092e02a4842906508ea1a640ee81c9250600fc35783810e0e13c465f408d8c720224046928281130014703402f814a3e92007cf5f027900360068d4f053a00bc0078241053a00bc3338b2b0c724a0c044808d892e421423a911d03b902261ea803f9892190c716802b008600747d892830c72093c24b80a9210a11d434c81dd057e473c65f84cb0a5e15dc38384bc805f001412082950cce3afc6bb8243048e37c470a8e2d0b1617cc2e08fb10a7200ac29b8ddf1c06384c6e986cd02ca1754565400d800a090414a86671a9e003475f8d770486091c6f88e151c5a162c1c685c10a720ebc6ef8e031bf2384c6e985ab02ca3fe2006c00d001f4214832824f001e185c1238cb90d5d003e1208ebf049e41948428dbf180609143578d96801b010c12084970152421423a800d0056018c088863925061b4c0ee801d029e0da2006d06504de090410782a32926208c405849708ea18e40ee850d20ca080c842819f0056089494188c5057e0ce40a780b50282311a004c00d03b9001600480e3005e1804004802f1a9e0024017800501e23b2a002c02f012a00140048f1d091e003c78b80e3048a0c540748f03033e068c73b920715aa353a017c02f052a035407192cb01b6)) (q (ReplayFast.packedGroup 6 0x3d7c6a88d1d23a2342a065c1ff016b05a402a80b3899e09c40058d50815734fc3478107092a05a402a84cf001649d421c94412722424495c86cf0982141417b8303023619fc5634055805e090402a905503dd0156120800f048e41540e44049801600bc6b2810b1ab90066005800f005e34c46b285571ae1002e0bb800b19c5000624386030002000c00c4045848e006a005c00f0082002c1238d2a8017041c0058045089a34fc21c9275099e01040fb804908e60c6c8d286270e8e40da024c00b0d3a0122022c00b0d3a01040078177008a0724059810d15da44440c44045808a11cc02440458092006c005868f0082166418d80450c4e1fbc45b86510c9e1d1c2d591a509fa02ac02a80f301ea07e2055c5990926002c347851d0012010418d8627003601143f788b70ca21d1c8d280570156183c8488ffe80ab1664249800b0d1e147400480410636189c00d80450fde22dc3288747234a015c27e815b016a133c3f588551a7e2c1c0fb84c10c9e1b743f68815100220940558d0b00aa002c2f680411aae3564283948707be107433a80cb03c902d62cc84f280ab056c267859902ee07dc68580d925ee02d468e81b5031630548e78b3e808b0104017925700f634740ad804505910126020800f1ab2353c8888d2a8017002c02481231a7e01546a786932a0d0156005800f1a5601540204123801601040078d531a5616bc8fa86130e8e133c8d282fe80ab44440f540498016010400d80491a7e2e3c3f787eb116e21540208d531a1616bc7c490b50c4e08546a740498036010402485a91a150126005869317be2f6c3f788b7003601040058d592222353c2cc821506d61a0200dc00f1a55002e0078d2b1aae01046a9800b233601ec3f788b7238234fc3f38d1d092601240a285990a3a41140838bdb00350126020806f0a2a4fc40208629076a0572005cd53001601143f788b71d92010431486510e8e505469f84710092193c2d5800f020e0ab40ae805524f501262cc93b2808b01042d48b8f259e01ec69f814502b62db42cc86ed024647dc0228c1480170104249800f02ee002c0968439009211cc28e8aed208a015c059831b0c4e05bc1eb817309f2181c03d826f0fde22dc328864f0e8e17fc27e91a509d2142402792b909fe0d7484184e7032905be024847302ee003c005812d08722bb4059831b0c4e010469d8d3d02ba22e43f892570b5234748248d0682bb0104327941502b90126005812d087201040a28d39259e1fbc45b8825009234ec69e91c10e2e057613b8d3e809301049de83d71ad6061c2ff93fa80170104007802f0b1e16642cd814500161884024412d808200bc09681451a724b3c3f787e7116e21740ae80c1237a4ef430885ab0b5e060469f8b4d088234d413a84231a3a13dc8fb415d828a4b3c3f78847116e34e4020800f093e34f469f84f907ae1d541bc93fb041e0b542d5908a825b0104239812d234a0d843a3815b018201ec0e787ef063622dc9e8412d8926147482284cf24ea34fc249805708f102ae17b8303060e0b2c18b40a38a16344a008c471088252c2007c02f1aaa041c05590f9001e355c08380ab014634fc238812c801f003c6a8817719c6350c3508d5300de0044006850f04ce22f424586290baa19bc3c286a31ab1028e3508177042e338a008c10704fe1a54002800f1aa21a8c3508d591aa6004408380ab243e350a008c5950f0a003c08386a301561a8490f869508e6125c29d820d02d2536c0088b190baa057469f84b320524374685855302da2bf2007c1070d4206b405590f9001e085c69f400f835a124c055827f013e06d48cd8d1d033e3dc4008822102ee08b40a285150146163c25990dd099e4ed466288870672003a051c22102ee124c35180ab08e2084c1168145035a09fc04f81b5233634747b8801121f21a8402b802f249610e4051821f0e9e165c57987771fd61bcc0b7421f9ae635b413a8d4c8147071c13f809f036a0a0c051819b049a517411b846d06fe0c5c10f9034845b02ac249827f013e06d4351805701461664274950706c246940ca887b04bd06b624980ab014608840bb8bbd045a1a8c23985990a3a0c6c5768219001209fc7b89087085606b48d2887b198908b60bb822d0d4633aa116c221028a05dc67486290156124c13f90f9013e33840da83f7090e347401bc073006d08861108106842f510402842118d324a0c7d8825703a20fbc1f88b2d063e38b41c083312586200c23141bd8ea6090c0de41d1973a12e454e41bd8b2e05d439785428377085c7c041a3a94a35442458d5682ff125c0ee416982ee338a0aec785037500ee6a78d55007634da020c02f1aa900ee083815d1a5602ac0bb8ce302fe01bc1a784971ee243e413f803b1a86027c0cf81690d4211c410894e31aae18a43368487115e425c0208d1d036a35420b4c10702ba34ac05590f902ee338c69f80510d4251020aec17719c605fc1248755069e041c24b816902ba077423881f700fa1fbc45b884724ce355c147904b06720eec0f54177a0da041a0b4c62720650576236815d2776057423685311a6e00bc6aa8245020e125c04f80a5047e338c19c8d39259e4bc4258415d9a6e00bc6aa8107051e355c9de88b51f0a05745898d5082bb041c69b802f1aaa0a3c6ab93bd11721fc4236845f0d3e347492b817719c5) (ReplayFast.packedGroup 6 0x45c2d780cc803f00340a0401b84a2059200cd329022d003e0078ead0d420442007c6a30d3a06a2005c53902a1001e34b80cc8007041c0bb8ce3003e4f040248019028a000c69f8041000e002c6a88d571a1613440554007803e000c69f93c100320514003937f001e006c1298035044e0b8c09880fd17be069a00dc00b0c4e068c68e400f803e4f0c2d5803505c6094c9e08411278e012400c8145000634fc02084970016003c017837b00364a3c2d285d10d7214149c7806f28820ea429e8851048e011200dc00f000634fc24b800700160a1c7d380fd002e3fb421b944122ed000e02080190076051400d80491aae091c2388007001649ec2d591bd115e22e43f8807d00063542024c01901690116005800f1a5a34cc1008d2880774f0400fc02f0076006602a8045003e125c005800f005e05dc00c858f0b3a095418e83ef00e601246738cdd19d233ac66f87210f0a1ed2024c59d00e634fc239800f005e07dc0248d3d1ade34cc6b985570e2a3474313875e8093003c017807b1a623a3c0248eac80f7003c18e858f000e00bc30b92890fde22dc03d8d710f0a074203dc58f237a424c201874d152501ce005802f02ee33946b28ecd1ace3c9c0fb80498c521c5200cc055003211cc00385590e8e156c0ad8169001e355c695802f0182355200cc055008a007c0bb850d0a46347400c804900e6338c02a8045003e34fc01781f702be185c03e87e71aae0fd401793890c523552039c0731a7e0fd4007802f02ee33746988e8f1a6607dc0af86290916454c34240499a7e002c007802f02ee33946b28d6702be025434e8d628033148c68e8055008a007c69f8019003601ec68e81770092338a03dc00b001e05dc6728d2d1d9a3c9c6b3815f0ea2030202ac045003e34fc2398497000e002c007863f051e08bc0ff94e32096148425b86931e96451488e9221063a1a1c18082911a3a3f8408281a51aa1011623984970016028c022822f09720702022c045003e34fc23980070016025c9a280851a3a01ec02a8d5080f7002c03d8d66812f355c3a380450016003c0178177012e33946b28d2d1a1e05b406040978ee6028c2aa8045003e34fc23980b31a3a04640628bdf012d02ce09a808500a9028e022801f1a7e11cc24b800702ee028c2ae920b0ab61d1c3af850d016602dc0658d1d04e60152065c473092e001c905875f001e00bc0bb8d6f1a663454692822319d102de82a838b20c502ce0bb84d50016003c0178ce51aca34b46878d2102da091c09f902d067218a48318d668147002c6a8818b1a3a056c00f8d3f008a01549e0807b801e00bc0bb8d6f19d234cc1118d1480ab0fd4017817700aa339c2d18cd880ab146c0d2802f00aa18a44718d1280ab0fd49c494fe808b05a400f8d3f000e01149c08d1d0016003c6958d510093155c6ac4019805e05dc00c8ce6808b1674943401f805e355400f8473000e05a40228055009243fc81485ab1a3a006c92b87ef116e46f46ab84b729c5015602a80498092342a02ac00f0322079a00fc04908e6125c003800b02ee148c84380a300aa01ec05b801f177e2ef40598cd8816f125c2918473000e002c0078bcd18aa3414059d0ff29c202f43c090a5037646fc266407b88e6001c9c28b6d268a04645e286f8803f11cc24b875f0c4e148c003800b016622e43f88ae500f6007c0ad8173178e30b456d92a901fe15845e89149037502ce23994850c9d028e2918473000e003c017817719ce34c46898393111e40a45b6824307ae05cc25a80de80ab11cc003800f00ae028c12383c5179a0152051c473000e003c0bb8bbf19ba01543904049809205dc020804519c5012601780491aa901569a286f9023101262398497000e01243af862702d205b4a4288e0809305a4239806f23e21fbc3f388b71ebe012405181c500aa001c69293f1237a058468d40a3800e002c6b394852379015605b8f5f00de502c003800b1ace4fc48de81611a8d01260b68473092e08bc2868d1d209a40fa003c1690036133c0518d3f0082091c93a81070146001c020816903ee0124239806f0036015457287e70196342c5ed8bdf1aae139c26f93f10a1a02ca065c00b1aa201546ab816902da028c0fb801b00822b943f688150fde21cc4128d3f099e184c1238007083a510434e8d590f0a0f7c2ca9359054a1edc19f81e2814700bc6aa80a300aa18a46ab40a380aa355c0178d55020e006c0b482470196012426e84e309ca11cc00383f7092e2f6c5ef8d0b05de028a065c04909ba138c272800702d201bc00d8055001600bc0938d6517ca2f9c6b38d0f092e091c841861b23e2143466a40b3a10605fa003cd430016354406c8049000e34fc22080550016041c95c86cf0e25028e2998d1c800f041c0b4848b0036133c00580410c52091c5c792750fde1f9c21c85c3213a424495c8d1d0ba61b3c26085050ce20bdc18381e88007000c00393f2809305dc671801b0092091c05940498036032c69f8055028a133c005800f005e05dc6b280490a1e164c30b925f0145036602a8d56819701546ab802f1aaa100427681690196006c2678055028a002c011824701562e4c5ac94191d99032e0b48055016b05d40a240ab8a1e122c314806f07ea008c29f93f3286e1fc4428807d0c96103202ac169015602d427280550016032c8cd807b0fce))) (q (q (ReplayFast.packedGroup 6 0x11442268447000e3924002844d1c7a0fd42238e450d3a1a3c34b84b30432394c7288e4f1c4e18a42438036800f00148f084a10a3a11cc2cc81130d3a002403881c71ca61a5c7ff84bd047a001a011d0d70009007e0028477014a41f400f8004804300140158b4a803f098412e819880370014227802d169500668f08506802b00142cc8473094214740ca830d0e8a131a005d06d0009001e00291e115da166423984a10a3a111c34e800902e2141a002c0070d2e0064003868b002a007c34c869b003600c40b280050192023405680d1083e002c09e4019800e1a2c34d8475017e001200ac015092608ec0034015800e1a6434d801b0802009400d80070d321a6c20080150006001c34c869b00360064018816508ce1294011803f037e008421d86da804b129c00a4023800a00a400384750f021d7c52084a524a1006e09d80450035006600c8279000d006600c81490d16001a00dc101000d006600c8089031e199c0038005000604941464019800e1a6c3338007000a03240c7849100161a2200ac0070062059409d808d01a202b41a9801a800f001400a8007011241bc0014015800e0224066813b04a205940018019002a008c08b808d0b5e091c0ff8ffd23ea081426787470d264694056855701a1008e34780148037155c1024015800e0224066813b04a205940018019011a008c0a486290036063c3018117006603440128205000a18a40198029002a2902019c08d048e11cc002869d206e02b43a38715061a064409e40258c520fd49c487e724ad006e06681490c52001c09d825102ca02240018019011a091c01183f5000a2e3c3f787e7116e505408b801b068203449c482048033001402880b10d4200641044021826604442ab81aa80371664249847308a2015c25d851d208a0014014933521aa13fc2ee8a770896006c8d280eb0619006e23987470ece077441e8627206e016200cc6950589003e2248002800f006c001800701d203c40438004800f001c066808d0276444412392cf015a1fbc45b8003166a1a4c2d580410291001e04680cd222209ec0ba8005011a48cc3f780cd116e045c07480f1006616bc00193fb023e04f2002c0050112000c007803102ca1a2c34d8057000e00640128021007606dc0ab81250c7202e47fc81588077003c34d868b00420064890803102ca1a2c34d847500ae124c8b58207075e135c0b140218b560eba007c007001e1a8c349802102ae070c0dc8155004a09440b2824723821c5c5f981588043003c01d80cd0032166c2498ad702ca11c41958b350b56133c02486930d46023491b87eb10021f9c7af87ef116e0084123804111c2115c31384db0d3e35040d8403b8092003c34986a3000e04ec019c08d04a201540b2400f801e0544003803300da00ec039874f019901b603681ca8077012485a885b0fe203343a794d902a601fc9198164806700cc01d813a80e7044408785af027100ce02480330b2e044408781390bf6115c2024033809231b409d402582b605d4012400f82a203340248b350b560cac267844f00320284056803327ca0522003c007265205441288165000601242f6807300ee1a3c34e800f029e0304015822922d6509ca6c40778d3a04e2039c25102ca44440398109026d01ce128816502a2000c02484d1237101260ad817b004b10940b2401980e60094024801902760544068868f04124762039c019009201cc34580cc80e7001409d80030bbe2b5408b85af045501b63a781388093001404480d1003201240a8813b02920334268825102ca05ec055404981a200640a8803102ca4cfc09d401980320342020c2472379006600c80e90006063c016800505f9009600280888033000c0028019092a00942388b350dee1d6c277401987ee0014044814902a2000c59a80190b9a033200cc25102ca01bc9f9836c800b001400c8b35000500660028041004a001400c849501d203c42a74041800a006424a8473008212ec022c44f00050106002801900ae125425b8045008203c4846852107fd010600284b7008a006402b86f10081011626e83a680831254078863b0c36152c012c32b0005006600181510292001400c85ed076e059459a85ab06561374227802522420332012c0f101d218a40bc83130279006600c800582a2000c09d8041000a034402280cd004a059434a8048804b009403687610d1e081408b820923a216bc9b44049811a091c80081ff04090116068849508e600c431981650ebe4bec8cf8204800b04ec0128041000a0114018816502da034403b87e70fd63d7c42a91d1040a01e4018816508722c1c26783b10af10116002813b00820114024816529f201b40a4824f01990126002804102760114228803f0bda0fd4037816d24661fbc3f3882510e6040c0738149019a03443148297048e0304245883911c21b7428b85ad0d62207434e80ad07be4d642ca8785054a2c043db4045808a05940b68049089200fc02ac149019a045c12391c0809305b406681172306063a022c3b702910016350804502ca0edc00240458d4204ec34d83e71ece0822020c4930b32147482280030082015c37340418276006c001815102da0c8402086a10d2e1a7481287ef116e052404680cd015a18a4a43824711c204f42d584448083000c0a883210082023c1044041892608ec0b691770077) (ReplayFast.packedGroup 6 0x40c6dd86a90a5616443c28da525a203c447b8d8120ba05f2002c0250009005e0368688800b11cc00280a501f200240078dab00da010c04b80171b6e1a2c6dc85d50d3201746dd803903e22adc6d9401784de00446cf808700be36e2002c00509720432002c5991b6616746dd847300da36e400280171b02036c6c5875f0972189c6dc8dbb1b02036c6c5858f00da006c2598db909161e14036804300f2025c0cf826f21da230444a857309ee02bc05f805101dd02fe0368043017e2ff4600821d0056019a077cdab0022367c004946901dd005e2cc806d0972005c099c04300520072098c043005201e404b812d80ce2e7c001403b804a003c01d406584a61042001c0650005019e033800280c7018c001406b80d6000a094c129000504ae112800280c3018400141278452000a02dc05b000503e62288002804f009c00140298052000a021c0430005005600880148147112405140eb81d6067205ec53101f1005e05e801680bb017429d40498e0e012201cc60d0071041e2498106824b124c38041098cb60422091c7bb0f7d047e2a584988233124c353406580860192033c04300cd018e0218062805f170401741178926411203ec07d2681044e0388f5880df013c03784368223004463c410f815a3232082c3c701770cb403f40a3888e028c25480890209005e00b80bb01cd017602e810680e701cc34f40ef8baa2eba054c0ef260a01ea048c011012101ce0398493015208d403d410d8006010c055410b88ea18e408141098b4a32d2008c0110005001e0038e4a800b09540024107838e0012082c18d0009040e0bf800482030c6c00240ff839a001207ac25d000903ce2b7800481ab035400240f183260012075c289000903a6193800481cf10b4002403180620f12070d0690009037e018831c81b34f0400240d380623262068cb2b000903360188774819700c45f040c998120012062c0311d59030e018920e8183424400240bfa94e001205ccd9b000902de1328004816b478400240b391a20012058d1ab000902be95c8004815b4e4400240aba0560012054d0cb0009029e0d98004814b492c00240a3a43e0012050d2c50009027e01892d6813b4964002409b9092001204cd0630009025e04e8004812b00c4352404d809a0012025c04b0009024e0188ea8812300c474a408f8062315a046c0311cb502261438004810f0a3c002408580620fba03fc03107e101f614580048087010c002407b813e001203cc09b000901de7ab800480e706d40024071814a0012037c49d000901b624b8004809f013c0024019800a00642b74011889e004202cce811e3e034c6dd4055a1820012029c0311b210146106800480930cdc5424045800a01341018f56808300141e980af013d00fe51e8a390bde28ea01cc005096e3f0c7ab402da0aa0012010c45d00421eb43d387b3174d008601087ab0f622eea010cba30f462e92008c00528e200b402192e501520cac17c806501c20aba004c005001241b46da4009800a002424b8ca5194600440108f2904ae014c3444021800a004401a80750012008401f87e700723d7c79581ff20c64f0473d833915d64e1a01fc031000a3a9c92b8e7b0006010c1d94039800a00c431480211d4e091c0088035001211cc24b8ca50fde1f9c45b909d237a39ec2d591a70a461d7c0c283b3239a08cc021804d02cd0086790800500623a9c0088009209239ec92b87ef116e057c2cc851d048e00d42398ca306aa1c647958ecf237a030427c85ab0e8e083c64781f8802300c40028ea7001211cc726816d00223c8428e80211e52091c1aa8f2b0122000a010c1f1001100467268011234239ea008c02b00223b9c00180051c9a05b424b8ca5194602a402190850042006ca5384390c3242fc8bb936d0652430a008c005194a46a400140098062001424b8ca519463a9c78c800b1b6a01bc0088f2100123ca4123810b259e133c3f3803f1c9a400499f8e7b1dce11c4870803903ba2b6c31384851e0d00fe0188ea7001636d478c80091e52091c96787ed102a1f9c7af80111e42042c26785930a1e04ac767937f006a0b8c1878e7a8013004400486990b3d002600280311e32004479085930a1e3a9c0058db5092e010479580091e5a0f7c88881bd0f0a3ca476784750c72096c29d817f03ae0842004c03100823cac78c80111e423a9c0058db5007e0014004826a808300c40058db51d4e3c643458f292222024a01fc6991e5100460028009000a00c475380111e521a647968f1908ea47840058db5194a328c31c817f0a1a06f476784d7013200ae0158002802300c40028f19001636d4753806f048e44449678f2d0fde1f9c3f587ed116e3d7c4008f850d263cac9de80411d9e16ac1ac8e7b0a2a4fc478380111dce14649e1800680772bec002403394a600cc519403785ee4672019c1d9149500c601880048037001402581af0135001e012800720d63602003c025003639340038aed0d2e1a747248e4f1ca644443508e308037001400d8e310063029c001401b800a30d461c8003210a4194934801b04de389c71e92bb0fde20940188e4f214e1abc71a4031800a000c9348e2700ea006c71e92bb0fde2094976906504de17b40128c35187211d43458699034239441058e531c8a17541e18a57018638d2012c005001302a400140078c3a)) (q (ReplayFast.packedGroup 6 0x10c03c802f00ae3c9c8ec84390045016602c805d01bd016600280691e4e01d40218025017202cc0cf8007001e001402c4069801e001403180df00d203640068f3680d3001499f8e5280c700140088eec80bb03d4000405b8bce0022022c057005300a402180af016d00b6007802508ee009c0408199004a010c0368079005e11dc0138083010208c40a381dc804700ac0964005804a001200cc2530141001601680050482008c036879f008a0064067807f017607d2022c02d000a09043cf930d27e900b6002824100461e7c00c847d00da1e7c01580bb00da1e7c002824103e60c9403f4019805a00648e791888047008c002824101c20002020c65f16bd008e00282410e8e0044036804300f2067c0118091048e01042cb817507e6204c82e867b2662150c2a3850d008a310c0598c7c808b015c036804300f200ac017801101ca042c02a80af01790106007800d005a3bca011c00500460904007802d017d008e036804300f2067c3a3879f0b2e05d4011935b02ea01b40218079033e20547c293312726151c26784d1006e04840ef80df011a4dfc003403780da010c03c802b00ae018c0748045011e029c046402382ea01a49194021a1c6042a00cc06d00f50016007806b0f3e001400c825911ba003c010801f0f3e11dc02e80cf0f3e426c986879f22964a92010c00f08ee0964036879f0b3e010402d809e8033003c002806b0f3e008c00c859f006e008454a405b801e237201bc00f2a2900863cf80de8033003c3cf8037033602ac0398019013203bc036804300f21e7c038810b0aee029401040378136035402d4023800a01ac042803700ae01b43cf80230e1201742558130804700bc043879f00e601b4021807900ee00842bb802280e700a402b806d0e0e01cc07c8130804700bc256802280ef01b402180790f3e02942bb8077005e015c03680a9026212a401140a9801e1acc35e8776814b015c036879f0cc6025407c813108b6029201bc085006e003c3cf859f002201b425e809f0dd240548a58f7507420e2c17b80fb01ae039c99084ea806f01b43cf8036810b02143cf806d0162016c1c48099015102c6042806d0f3e02ac01bc037015102ae007809b1006003c00884ed1496293c1ef80c2810b003c00884ed0f3e02141d0839d0156167c2b2809b000e200c9518a4b14ba1f243d48a588157003c008879f0156030c1ef84bd14962a5480a81d5146d02ae007801109da2aa454987ab15490216007879f010a167c04fc09f153a2a6c3d18a94813f027c55e87b11565027e3d287ab15610216007805b0136200c52e8a4b0f4a296a002c06b00da1e7c042807f072e0cc40558005001e1e7c2cf9515155d0016007879f00d602ac036807f066202141cb809f01363664002801f10050016007879f00d6027c03680bb00fe0cbc04d80c90196034c00880048157003c036807f065e02141be80c90196027c00880ab0aca017404d8477016213b40038803254502c6007801101f63e6c04c81068157003c036807f065e02141cb80c90196027c008859f167601047cd847701f600040768e4902da4a8a039c723066e0cd4031406b80e629fc0558a710f4a1eac3d48a7d14ea29ec7f487c9096601aa055c07314fe01b43cf807f01760cbc198806b14f61e9c2598a7480e701b43cf807300f70174020407380da1e7c255807314e2041403f832f00d501ce00784ad14ea11d43d987b114f6048c53e405d80da01743c982cb0d0615fc03d407180da11d4345805c80b7003c075404780223ba201bcfc50131008e1188102802f0ecca01401594ea28d40ec8a70801f005c0718473004a010c05580a501f202540368079009a00bc02b8071001e040428e811700e602c41188235004604a41c38329002a03341d2402381c60094007804300da01e428e8117009a015c07480b0801f005c0718473004a010c05580a501f20254017801100da03fc29186ed0ebe421c1188235234e003c0868fa90212011a007c02f00da11cc3af8235234e148c84380e3004a029400780f3002e010c05580f9012a01e4026805715ce016c01b8022821b009401580670dfa07ec555804681ff009403680f7808601e407380e580560b02011cbb90ebe0b4c0114037803a0afc26280e5079600da038c48100e2009c94f40ef80720252074c02b00cd038e01c8025008602ac00b859d0129036e0088e3c802f009400b83511c5a07c431c804300ae11fc036810301ce148428f830b1b49031e0ad91771dd901fe064807e8177032405d40bf801a3c72044c00b000101de23a865d02050136026808900ed02be09480678256018a029c241048e044c0004051808601b40128079005e0044015803900ce07e412581f304620074063814d0956077201dc00f015d008e3b490828033124c02180250052086c0178f4b224e1af43638711026212a400780190231001601a80fb01ee322437b80e28003008c6db80051b6200446cf806d00a62ff46008043004a00ac0178079007200240438089057e36e4095800100ce003c6d540398056009409380f900cd00be0368043004a025a011c02308ea01b46008043004a00bc015803b00f2014408a80390b96017e23a92830c72007426c810280730b04074402381fe365423a80051b6201b40298bfd1802008c94181250c7236e434c86371b66) (q (ReplayFast.packedGroup 5 0x44402481751ff6016c61d400b808607f40024009800a009400d4007826a001601c8025005e00cc02c80010112015c004802b000a32a40208e7d0126011c00f816b087248cc8bb88090fde16ac72788250df600d2002c089004a00cc021802b000a09040188053009a03940478019003a04ac0094005811200940178033005600142d7804f0a7a10e421d810f003d0016012802f0112016401d81110022145446c804501b5000634c8025005e000400a8044800300bc02c80250016021c0028063005605d492787eb0fda215440a8001007e164c09080070116000a005c00b004a00bc006803d00420112005c063001e002c011400f801e00a2006c025005e00cc01380210056007a002c00d0009009e01280f5004e00b404e800301ba04ca01ec02f01f2021c01e809480b3067c019405784de00ba019c043004a00ca00cc0570031007e02b812c801f003c00f401b80da006a006c00f0019015602b8a84809f003c977404b80ae0152000c00103c101260078c9e8083003c78d4005800a003c79b403f8002076a008c0111ccd00d600082a0806701b403c4029800a36ea010c005181d0006019802500020f5c02b802f011e00a2000c033004a0004017805718ca00a2000c025000200cc02b8011006a1a649e18043005e00e405780b70d66508a000c001002b00146594001801e037c000826908ea00cc171803500ae01b41ea8015007e30fc31b810b00fa03c49e380d1004216ec2e583cd00be03f402592da807f0004019804101bd00560008033002a008602b810b09ae03c200ac00f00223e6c00a80210001005600084750066037c00883d503064dfc5c3811f0cb2040a000c03301be18f401980df0bc200540008063000a003c78f800502ea3cc478691830072002200ac03301be0054024806e802b00cc06f85e1002201640608447002a00040078005018210e4171803527864f1c2d594cf023a316406380fa802b003c0028059018200fc2238439015a013c01980df05c617840628057002201b41ea809700f2046c07380a30002094c9e193c7016e16aca67833301f600540ad824722ee3bfa02cc03301be0126032803f81b2037a01dc00f00223b8a019c03301ea00b2019c0590d32003c002806d004a00cc01c80f7026a00ac0218079005e015c00884ed010e013400e814302963fb401d85e9007e293c52480c3075a0f741eb833b1086235c52387070092019c053403f801e0f545e98dbd03a648e4129864107461bbc0f682df25e64db401f4033801e0094021805907aa007c2cd8699016a02cc0cb8803006604bc194833300a1008e00780051b86303c6c3806d004a) (ReplayFast.packedGroup 2 0x250056000c002800100cd0016017800900950006012802f0086001401980010012000c015801700aa0ca4005801f00c20142001c089000e0094005800315ce00341238036801b00046544003804a0224000802b00162b9c00184390072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30606 : (runProg 6 (evenMask 217) (s30606,get4 s30606 0) p30606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h8 h16 h38 h44 h80 h82 h85 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s30606 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3415,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z954 27),Z4604,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1712,(R (R Z6076 u44 44) u108 108),Z1712,Z1712⟩,⟨Z2667,(R (R Z7138 u44 44) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R Z295 u69 69),Z3718,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1178 85),(R Z4816 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1940 101),Z6556,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2840 120),(R (R Z7382 u44 44) u108 108),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z511,(R Z3984 u8 8),Z511,Z511⟩,⟨(R u91 Z1387 91),Z5191,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2214,(R Z6747 u4 4),Z2214,Z2214⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7768,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z702,Z4288,Z702,Z702⟩,⟨Z1530,Z5601,Z1530,Z1530⟩,⟨Z2427,(R (R Z6910 u44 44) u108 108),Z2427,Z2427⟩,Z3210⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1027 82),Z4684,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1775,(R (R Z6143 u44 44) u108 108),Z1775,Z1775⟩,⟨(R u120 Z2692 120),Z7172,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R Z352 u69 69),Z3783,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4863 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1999 101),(R (R Z6636 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z7656,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨Z565,(R Z4048 u8 8),Z565,Z565⟩,⟨(R u27 Z1403 27),Z5340,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),(R Z6774 u4 4),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3102 u108 108),(R (R Z7823 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u16 Z725 16),Z4380,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1546,Z5746,Z1546,Z1546⟩,⟨(R u57 Z2490 57),Z6995,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3265⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,(R Z4752 u8 8),Z1095,Z1095⟩,⟨(R u104 Z1845 104),Z6254,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7253,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3822,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u120 Z1246 120),Z5070,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u121 Z2093 121),Z6674,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2937 121),Z7695,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z644,Z4120,Z644,Z644⟩,⟨(R u85 Z1475 85),Z5409,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2351 u38 38),(R Z6847 u4 4),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z773 u80 80),Z4452,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1580 91),(R Z5958 u4 4),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u82 Z2580 82),Z7025,(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3294⟩⟩,⟨⟨⟨Z187,Z3645,Z187,Z187⟩,⟨(R u82 Z1133 82),(R Z4773 u8 8),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z1892 101),Z6498,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2792 120),(R (R Z7346 u44 44) u108 108),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z489,Z3866,Z489,Z489⟩,⟨(R u82 Z1347 82),Z5143,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2152,(R Z6722 u4 4),Z2152,Z2152⟩,⟨(R u57 Z2953 57),Z7739,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4204,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1509,Z5519,Z1509,Z1509⟩,⟨Z2380,(R Z6873 u4 4),Z2380,Z2380⟩,Z3188⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4532,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1628,(R Z6006 u4 4),Z1628,Z1628⟩,⟨Z2632,Z7064,Z2632,Z2632⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3441,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z979 91),Z4624,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1734 u38 38),Z6090,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2677,(R (R Z7153 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨Z300,Z3743,Z300,Z300⟩,⟨(R u85 Z1187 85),(R Z4825 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1971 37),(R (R Z6574 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2887 120),Z7394,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4000 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1391 91),Z5258,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2221 u108 108),(R Z6755 u4 4),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7779 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z706,Z4308,Z706,Z706⟩,⟨Z1534,Z5636,Z1534,Z1534⟩,⟨Z2432,Z6922,Z2432,Z2432⟩,Z3232⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1031 82),Z4704,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1791,Z6158,Z1791,Z1791⟩,⟨(R u37 Z2703 37),Z7182,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u104 Z386 104),Z3789,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1232,(R Z4875 u8 8),Z1232,Z1232⟩,⟨(R u104 Z2048 104),(R (R Z6644 u44 44) u108 108),(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u57 Z2917 57),(R (R Z7670 u44 44) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z605,Z4064,Z605,Z605⟩,⟨(R u91 Z1423 91),Z5361,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),(R Z6820 u4 4),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3110 57),(R (R Z7827 u44 44) u108 108),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 Z732 16),Z4396,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1552,Z5774,Z1552,Z1552⟩,⟨(R Z2537 u81 81),Z7000,(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1115,(R Z4756 u8 8),Z1115,Z1115⟩,⟨(R u104 Z1851 104),Z6278,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2762,(R (R Z7272 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5081,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2106 121),Z6688,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2941 121),Z7701,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z654,Z4140,Z654,Z654⟩,⟨(R u85 Z1487 85),Z5436,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2356,(R Z6852 u4 4),Z2356,Z2356⟩,Z3160⟩,⟨⟨(R u16 Z780 16),Z4472,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1590 91),(R Z5968 u4 4),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2584,Z7035,Z2584,Z2584⟩,Z3302⟩⟩,⟨⟨⟨Z191,Z3656,Z191,Z191⟩,⟨(R u82 Z1139 82),(R Z4789 u8 8),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1898 101),Z6512,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2819,Z7356,Z2819,Z2819⟩⟩,⟨⟨Z497,Z3875,Z497,Z497⟩,⟨(R u82 Z1353 82),Z5152,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2163,(R Z6729 u4 4),Z2163,Z2163⟩,⟨(R u121 Z2973 121),(R (R Z7751 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z679,Z4220,Z679,Z679⟩,⟨Z1513,Z5537,Z1513,Z1513⟩,⟨Z2389,(R Z6878 u4 4),Z2389,Z2389⟩,Z3196⟩,⟨⟨(R u82 Z921 82),Z4552,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R Z1653 u80 80),(R Z6014 u4 4),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2645,(R (R Z7111 u44 44) u108 108),Z2645,Z2645⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3469,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1011 u18 18),Z4644,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1755,Z6104,Z1755,Z1755⟩,⟨Z2682,(R (R Z7157 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨(R Z324 u8 8),Z3750,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1194,(R Z4849 u8 8),Z1194,Z1194⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6580,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u120 Z2892 120),Z7640,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4016 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1395 27),Z5265,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2281 37),(R Z6760 u4 4),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3073 u44 44),Z7787,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z716,Z4328,Z716,Z716⟩,⟨Z1538,Z5691,Z1538,Z1538⟩,⟨Z2438,(R (R Z6975 u44 44) u108 108),Z2438,Z2438⟩,Z3241⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3569,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u85 Z1072 85),Z4732,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1813,Z6196,Z1813,Z1813⟩,⟨(R u37 Z2714 37),(R (R Z7231 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u104 Z398 104),Z3811,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u120 Z1236 120),(R Z4887 u8 8),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u120 (R u104 Z2053 104) 120),(R (R Z6650 u44 44) u108 108),(R u120 (R u104 Z2053 104) 120),(R u120 (R u104 Z2053 104) 120)⟩,⟨(R u57 Z2929 57),Z7678,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4084,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1427 91),Z5376,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2329,(R Z6826 u4 4),Z2329,Z2329⟩,⟨(R u57 Z3124 57),(R (R Z7831 u44 44) u108 108),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z763,Z4416,Z763,Z763⟩,⟨(R u27 Z1559 27),Z5846,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2558,(R (R Z7016 u44 44) u108 108),Z2558,Z2558⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1125 85),(R Z4760 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u104 Z1863 104),Z6454,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7276 u44 44) u108 108),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z475,Z3854,Z475,Z475⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5099,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2135,Z6702,Z2135,Z2135⟩,⟨(R u121 Z2945 121),(R (R Z7715 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4156,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1501,Z5451,Z1501,Z1501⟩,⟨Z2367,(R (R (R Z6864 u4 4) u44 44) u108 108),Z2367,Z2367⟩,Z3173⟩,⟨⟨(R u16 Z787 16),Z4492,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1597 91),(R Z5988 u4 4),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2588,(R (R Z7046 u44 44) u108 108),Z2588,Z2588⟩,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3666,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1154,(R Z4802 u8 8),Z1154,Z1154⟩,⟨(R u104 (R u101 Z1932 101) 104),Z6536,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R Z2829 u56 56),(R (R Z7363 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z501,Z3881,Z501,Z501⟩,⟨(R u91 Z1378 91),Z5175,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2167 u108 108),(R Z6736 u4 4),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2977 121),Z7756,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z684 16),Z4244,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1518,Z5548,Z1518,Z1518⟩,⟨Z2406,(R Z6882 u4 4),Z2406,Z2406⟩,Z3202⟩,⟨⟨(R u82 Z927 82),Z4568,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1657 u80 80),(R Z6026 u4 4),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2650,Z7122,Z2650,Z2650⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3508,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1016 82),Z4664,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1762,Z6134,Z1762,Z1762⟩,⟨Z2687,Z7162,Z2687,Z2687⟩⟩,⟨⟨(R Z347 u69 69),Z3757,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1203,(R Z4856 u8 8),Z1203,Z1203⟩,⟨(R u101 Z1995 101),Z6594,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7648,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4028 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1399 27),Z5329,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2290 37),(R Z6768 u4 4),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3077 u44 44),(R (R Z7819 u44 44) u108 108),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R Z720 u80 80),Z4352,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1542,Z5735,Z1542,Z1542⟩,⟨(R u104 Z2463 104),Z6988,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3260⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3575,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z4745 u8 8),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1818,(R (R Z6208 u44 44) u108 108),Z1818,Z1818⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7244,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u1 Z415 1),Z3817,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1241,(R Z4901 u8 8),Z1241,Z1241⟩,⟨(R u120 (R u104 Z2057 104) 120),Z6664,(R u120 (R u104 Z2057 104) 120),(R u120 (R u104 Z2057 104) 120)⟩,⟨(R u121 Z2933 121),(R (R Z7690 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z639,Z4100,Z639,Z639⟩,⟨Z1447,Z5388,Z1447,Z1447⟩,⟨Z2342,(R Z6833 u4 4),Z2342,Z2342⟩,⟨(R u121 Z3138 121),Z7843,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z768,Z4432,Z768,Z768⟩,⟨(R u27 Z1566 27),Z5854,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2573,(R (R Z7020 u44 44) u108 108),Z2573,Z2573⟩,(R Z3290 u56 56)⟩⟩,⟨⟨⟨Z178,Z3639,Z178,Z178⟩,⟨(R u85 Z1129 85),(R Z4765 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6478,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u120 Z2781 120),Z7284,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z484,Z3861,Z484,Z484⟩,⟨(R Z1329 u18 18),Z5124,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2140 u44 44),(R Z6714 u4 4),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2949 57),Z7721,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4180,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1505,Z5496,Z1505,Z1505⟩,⟨Z2376,(R (R (R Z6868 u4 4) u44 44) u108 108),Z2376,Z2376⟩,Z3181⟩,⟨⟨(R u16 Z796 16),Z4516,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1621,(R (R (R Z6001 u4 4) u44 44) u108 108),Z1621,Z1621⟩,⟨Z2616,Z7051,Z2616,Z2616⟩,Z3317⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3712,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1168,(R Z4808 u8 8),Z1168,Z1168⟩,⟨(R u101 Z1936 101),(R (R Z6544 u44 44) u108 108),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u120 Z2834 120),(R (R Z7378 u44 44) u108 108),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z507,Z3890,Z507,Z507⟩,⟨(R u91 Z1382 91),Z5180,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2181,(R Z6742 u4 4),Z2181,Z2181⟩,⟨(R u121 Z2981 121),Z7760,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z688,Z4264,Z688,Z688⟩,⟨Z1526,Z5579,Z1526,Z1526⟩,⟨Z2414,Z6900,Z2414,Z2414⟩,Z3206⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z4588,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6066,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2657,Z7131,Z2657,Z2657⟩,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z967 91),Z4612,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1726,Z6080,Z1726,Z1726⟩,⟨(R Z2670 u56 56),Z7139,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R Z296 u69 69),Z3722,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1180,(R Z4819 u8 8),Z1180,Z1180⟩,⟨(R u101 Z1941 101),Z6562,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2841 120),Z7384,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z512,(R Z3988 u8 8),Z512,Z512⟩,⟨(R u91 Z1388 91),Z5192,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2217 u108 108),(R Z6748 u4 4),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7776 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z703,Z4292,Z703,Z703⟩,⟨Z1531,Z5602,Z1531,Z1531⟩,⟨Z2429,Z6911,Z2429,Z2429⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1028 82),Z4688,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1786,(R (R Z6144 u44 44) u108 108),Z1786,Z1786⟩,⟨Z2693,Z7178,Z2693,Z2693⟩⟩,⟨⟨Z380,Z3784,Z380,Z380⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4865 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z2000 101),(R (R Z6638 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 (R u104 Z2905 104) 120),(R (R Z7667 u44 44) u108 108),(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨(R u16 Z577 16),Z4052,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1404 27),Z5341,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),(R Z6775 u4 4),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3103 u108 108),(R (R Z7824 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u16 Z726 16),Z4384,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1547,Z5750,Z1547,Z1547⟩,⟨(R u121 Z2516 121),Z6997,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3593,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1109,(R Z4753 u8 8),Z1109,Z1109⟩,⟨Z1847,Z6256,Z1847,Z1847⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7256,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u120 Z1247 120),Z5071,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u121 Z2096 121),Z6676,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2938 121),Z7696,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z645,Z4124,Z645,Z645⟩,⟨(R u85 Z1481 85),Z5421,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2353 u38 38),(R (R (R Z6849 u4 4) u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z774 u80 80),Z4460,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1584 91),(R Z5962 u4 4),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2581,Z7026,Z2581,Z2581⟩,(R u120 Z3295 120)⟩⟩,⟨⟨⟨Z188,Z3649,Z188,Z188⟩,⟨(R u82 Z1134 82),(R Z4774 u8 8),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1894 101),(R (R Z6506 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2794 120),Z7349,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z491,Z3868,Z491,Z491⟩,⟨(R u82 Z1350 82),Z5145,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2160,(R (R (R Z6724 u4 4) u44 44) u108 108),Z2160,Z2160⟩,⟨(R u57 Z2954 57),(R (R Z7748 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 Z675 16),Z4208,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1510,Z5521,Z1510,Z1510⟩,⟨Z2381,(R Z6874 u4 4),Z2381,Z2381⟩,Z3192⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4536,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1634,(R Z6008 u4 4),Z1634,Z1634⟩,⟨Z2641,Z7066,Z2641,Z2641⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3443,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z980 91),Z4628,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1735 u38 38),Z6094,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 Z2678 120),(R (R Z7154 u44 44) u108 108),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R Z321 u8 8),Z3746,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1188 85),(R Z4827 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1972 37),(R (R Z6575 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7396,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4004 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1392 91),Z5259,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2222,(R (R (R Z6757 u4 4) u44 44) u108 108),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7780 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z707,Z4312,Z707,Z707⟩,⟨Z1535,Z5656,Z1535,Z1535⟩,⟨Z2433,(R (R Z6925 u44 44) u108 108),Z2433,Z2433⟩,Z3233⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3564,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1034,Z4708,Z1034,Z1034⟩,⟨Z1800,Z6166,Z1800,Z1800⟩,⟨(R u37 Z2706 37),Z7184,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u104 Z389 104),Z3792,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1233,(R Z4878 u8 8),Z1233,Z1233⟩,⟨(R u120 (R u104 Z2049 104) 120),(R (R Z6645 u44 44) u108 108),(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u57 Z2923 57),(R (R Z7671 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4068,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1424 91),Z5370,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),(R (R (R Z6822 u4 4) u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3111 57),(R (R Z7828 u44 44) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u16 Z733 16),Z4400,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1553,Z5776,Z1553,Z1553⟩,⟨Z2541,(R (R Z7002 u44 44) u108 108),Z2541,Z2541⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3616,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z4757 u8 8),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨Z1854,Z6282,Z1854,Z1854⟩,⟨Z2771,(R (R Z7273 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨Z462,Z3833,Z462,Z462⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5083,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2109 121),Z6690,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2942 121),(R (R Z7712 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z656,Z4144,Z656,Z656⟩,⟨(R u85 Z1493 85),Z5440,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2361,(R Z6853 u4 4),Z2361,Z2361⟩,Z3166⟩,⟨⟨(R u16 Z781 16),Z4476,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1591 91),(R Z5982 u4 4),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u82 Z2585 82),Z7036,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3303⟩⟩,⟨⟨⟨Z192,Z3661,Z192,Z192⟩,⟨(R u82 Z1140 82),(R Z4792 u8 8),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u101 Z1899 101),Z6518,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2821,Z7358,Z2821,Z2821⟩⟩,⟨⟨Z498,Z3876,Z498,Z498⟩,⟨Z1356,Z5154,Z1356,Z1356⟩,⟨(R Z2164 u108 108),(R Z6730 u4 4),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2974 121),(R (R Z7752 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z680,Z4224,Z680,Z680⟩,⟨Z1515,Z5540,Z1515,Z1515⟩,⟨Z2392,(R Z6879 u4 4),Z2392,Z2392⟩,Z3197⟩,⟨⟨(R u82 Z922 82),Z4556,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1654,(R Z6016 u4 4),Z1654,Z1654⟩,⟨Z2646,Z7114,Z2646,Z2646⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1013 u4 4) u18 18),Z4648,(R (R Z1013 u4 4) u18 18),(R (R Z1013 u4 4) u18 18)⟩,⟨Z1759,Z6126,Z1759,Z1759⟩,⟨(R u120 Z2684 120),Z7159,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z326,Z3752,Z326,Z326⟩,⟨Z1199,(R Z4850 u8 8),Z1199,Z1199⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6586,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7643,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4020 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1396 27),Z5267,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2284 37),(R Z6761 u4 4),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3074,Z7791,Z3074,Z3074⟩⟩,⟨⟨Z717,Z4332,Z717,Z717⟩,⟨Z1539,Z5710,Z1539,Z1539⟩,⟨(R u16 Z2439 16),Z6982,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1077 85),(R Z4733 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1814,(R (R Z6205 u44 44) u108 108),Z1814,Z1814⟩,⟨(R u101 Z2729 101),Z7238,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z400 u80 80),Z3813,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u120 Z1237 120),(R Z4888 u8 8),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u120 (R u104 Z2054 104) 120),(R (R Z6652 u44 44) u108 108),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u121 Z2930 121),Z7680,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4088,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1428 91),Z5377,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2332,(R Z6827 u4 4),Z2332,Z2332⟩,⟨(R u121 Z3132 121),(R (R Z7832 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z764,Z4420,Z764,Z764⟩,⟨(R u27 Z1560 27),Z5850,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2563 u18 18),(R (R Z7017 u44 44) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 (R u82 Z1126 82) 85),(R Z4761 u8 8),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨(R Z1868 u108 108),Z6458,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2778 u38 38),(R (R Z7277 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z478,Z3858,Z478,Z478⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5104,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2136,Z6704,Z2136,Z2136⟩,⟨Z2946,(R (R Z7716 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R Z666 u69 69),Z4160,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1502,Z5463,Z1502,Z1502⟩,⟨Z2368,(R (R (R Z6865 u4 4) u44 44) u108 108),Z2368,Z2368⟩,Z3174⟩,⟨⟨(R u16 Z789 16),Z4504,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u91 Z1598 91),(R Z5990 u4 4),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z7047,Z2594,Z2594⟩,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3668,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1156,(R Z4803 u8 8),Z1156,Z1156⟩,⟨(R u104 (R u101 Z1933 101) 104),(R (R Z6541 u44 44) u108 108),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R Z2830 u56 56),Z7364,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z503,Z3882,Z503,Z503⟩,⟨(R u91 Z1379 91),Z5176,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2168,(R Z6737 u4 4),Z2168,Z2168⟩,⟨(R u121 Z2978 121),Z7757,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z685 16),Z4248,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1519,Z5572,Z1519,Z1519⟩,⟨Z2407,(R Z6883 u4 4),Z2407,Z2407⟩,Z3203⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z4572,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R Z1658 u80 80),Z6030,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2651,Z7124,Z2651,Z2651⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3509,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1018 82),Z4668,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1763,Z6136,Z1763,Z1763⟩,⟨Z2688,Z7163,Z2688,Z2688⟩⟩,⟨⟨(R Z348 u69 69),Z3763,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1206,(R Z4857 u8 8),Z1206,Z1206⟩,⟨(R u101 Z1996 101),Z6598,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z7649,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4032 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1400 27),Z5335,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2291 37),(R Z6770 u4 4),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3099 u108 108),(R (R Z7820 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z721 u80 80),Z4360,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1543,Z5736,Z1543,Z1543⟩,⟨(R u104 Z2469 104),Z6989,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3262⟩⟩,⟨⟨⟨Z88,Z3577,Z88,Z88⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4746 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1821,Z6224,Z1821,Z1821⟩,⟨(R u101 Z2738 101),Z7245,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3818,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u120 Z1242 120),(R Z4902 u8 8),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u104 Z2059 104),Z6666,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z2934 121),Z7691,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z640,Z4104,Z640,Z640⟩,⟨(R Z1468 u21 21),Z5401,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2345,(R Z6835 u4 4),Z2345,Z2345⟩,⟨(R u121 Z3142 121),Z7844,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z770,Z4436,Z770,Z770⟩,⟨(R u27 Z1570 27),Z5872,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u82 Z2574 82),(R (R Z7021 u44 44) u108 108),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3291⟩⟩,⟨⟨⟨Z182,Z3641,Z182,Z182⟩,⟨(R u85 Z1130 85),(R Z4766 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1889 101),Z6480,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2784,(R (R Z7336 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨Z485,Z3862,Z485,Z485⟩,⟨Z1330,Z5135,Z1330,Z1330⟩,⟨(R Z2143 u44 44),(R Z6715 u4 4),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2950 57),Z7724,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z671,Z4184,Z671,Z671⟩,⟨Z1506,Z5509,Z1506,Z1506⟩,⟨Z2377,(R Z6870 u4 4),Z2377,Z2377⟩,Z3182⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4520,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u16 Z1622 16),(R (R (R Z6002 u4 4) u44 44) u108 108),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2618,Z7052,Z2618,Z2618⟩,Z3321⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3713,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1175 85),(R Z4810 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1937 101),Z6546,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 Z2837 120),(R (R Z7379 u44 44) u108 108),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z508,Z3891,Z508,Z508⟩,⟨(R u91 Z1383 91),Z5184,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2193 u44 44),(R Z6743 u4 4),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2982 121),Z7765,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z689,Z4272,Z689,Z689⟩,⟨Z1527,Z5584,Z1527,Z1527⟩,⟨Z2415,Z6906,Z2415,Z2415⟩,Z3207⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z4592,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6073 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2661,Z7134,Z2661,Z2661⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z970 91),Z4616,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1728,Z6086,Z1728,Z1728⟩,⟨(R u120 Z2674 120),Z7141,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R Z297 u69 69),Z3724,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1182,(R Z4821 u8 8),Z1182,Z1182⟩,⟨(R u37 Z1969 37),Z6564,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2850,Z7386,Z2850,Z2850⟩⟩,⟨⟨(R u27 Z518 27),(R Z3992 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1389 91),Z5236,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2219 u108 108),(R Z6752 u4 4),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7777 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z704,Z4296,Z704,Z704⟩,⟨Z1532,Z5605,Z1532,Z1532⟩,⟨Z2430,Z6913,Z2430,Z2430⟩,Z3219⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1029 82),Z4692,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1787,Z6154,Z1787,Z1787⟩,⟨Z2697,Z7179,Z2697,Z2697⟩⟩,⟨⟨(R u104 Z383 104),Z3786,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4869 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u120 (R u104 Z2043 104) 120),(R (R Z6640 u44 44) u108 108),(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u120 Z2907 120),(R (R Z7668 u44 44) u108 108),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4056,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1421 91),Z5350,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),(R Z6777 u4 4),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3105,(R (R Z7825 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z728 16),Z4388,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1548,Z5751,Z1548,Z1548⟩,⟨(R u121 Z2519 121),Z6998,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3602,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1110,(R Z4754 u8 8),Z1110,Z1110⟩,⟨Z1848,(R (R Z6268 u44 44) u108 108),Z1848,Z1848⟩,⟨Z2753,(R (R Z7258 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z450 65),Z3824,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1248,Z5078,Z1248,Z1248⟩,⟨(R u121 Z2100 121),Z6678,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2939 121),(R (R Z7698 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z647,Z4128,Z647,Z647⟩,⟨(R u85 Z1482 85),Z5426,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2354 u38 38),(R Z6850 u4 4),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3155⟩,⟨⟨(R Z775 u80 80),Z4464,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1585 91),(R Z5964 u4 4),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u82 Z2582 82),Z7027,(R u82 Z2582 82),(R u82 Z2582 82)⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z189,Z3652,Z189,Z189⟩,⟨Z1135,(R Z4779 u8 8),Z1135,Z1135⟩,⟨(R u101 Z1895 101),(R (R Z6508 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2804,Z7350,Z2804,Z2804⟩⟩,⟨⟨Z492,Z3873,Z492,Z492⟩,⟨(R u82 Z1351 82),Z5147,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2161,(R Z6726 u4 4),Z2161,Z2161⟩,⟨(R u57 Z2955 57),(R (R Z7749 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z676,Z4212,Z676,Z676⟩,⟨Z1511,Z5529,Z1511,Z1511⟩,⟨Z2382,(R Z6875 u4 4),Z2382,Z2382⟩,Z3193⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z4544,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1636,(R Z6010 u4 4),Z1636,Z1636⟩,⟨Z2642,Z7067,Z2642,Z2642⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z982 91),Z4632,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1737 u38 38),Z6098,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u120 Z2679 120),(R (R Z7155 u44 44) u108 108),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R Z322 u8 8),Z3747,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1189 85),(R Z4833 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1973 37),(R (R Z6576 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2890 120),Z7633,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4008 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1393 91),Z5261,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2276,(R Z6758 u4 4),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7781 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z714,Z4320,Z714,Z714⟩,⟨Z1536,Z5660,Z1536,Z1536⟩,⟨Z2434,Z6928,Z2434,Z2434⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1040,Z4724,Z1040,Z1040⟩,⟨Z1811,Z6190,Z1811,Z1811⟩,⟨(R u37 Z2708 37),Z7185,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u104 Z392 104),Z3799,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u120 Z1234 120),(R Z4884 u8 8),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u120 (R u104 Z2051 104) 120),(R (R Z6646 u44 44) u108 108),(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u57 Z2924 57),(R (R Z7672 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4072,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1425 91),Z5371,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),(R Z6824 u4 4),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3112 57),(R (R Z7829 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z739,Z4404,Z739,Z739⟩,⟨(R u27 Z1554 27),Z5780,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2547,Z7003,Z2547,Z2547⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1123 85),(R Z4758 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u104 Z1856 104),Z6290,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7274 u44 44) u108 108),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z471,Z3835,Z471,Z471⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5085,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2112,Z6692,Z2112,Z2112⟩,⟨(R u121 Z2943 121),(R (R Z7713 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z657,Z4148,Z657,Z657⟩,⟨Z1496,Z5443,Z1496,Z1496⟩,⟨Z2362,(R Z6855 u4 4),Z2362,Z2362⟩,Z3170⟩,⟨⟨(R u16 Z783 16),Z4480,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1592 91),(R Z5984 u4 4),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u82 Z2586 82),Z7041,(R u82 Z2586 82),(R u82 Z2586 82)⟩,(R u120 Z3304 120)⟩⟩,⟨⟨⟨Z193,Z3663,Z193,Z193⟩,⟨Z1141,(R Z4794 u8 8),Z1141,Z1141⟩,⟨(R u101 Z1901 101),Z6526,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,Z7359,Z2824,Z2824⟩⟩,⟨⟨Z499,Z3879,Z499,Z499⟩,⟨(R u27 Z1371 27),Z5158,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2165 u108 108),(R Z6731 u4 4),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2975 121),(R (R Z7753 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z682 16),Z4228,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1516,Z5545,Z1516,Z1516⟩,⟨Z2401,(R Z6880 u4 4),Z2401,Z2401⟩,Z3200⟩,⟨⟨(R u82 Z924 82),Z4560,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1655 u80 80),(R Z6018 u4 4),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2647,Z7118,Z2647,Z2647⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3472,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1014 u4 4),Z4652,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1760,Z6130,Z1760,Z1760⟩,⟨(R u120 Z2685 120),Z7160,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z334,Z3754,Z334,Z334⟩,⟨Z1201,(R Z4852 u8 8),Z1201,Z1201⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6588,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u120 (R u104 Z2895 104) 120),(R (R Z7645 u44 44) u108 108),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4023 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1397 27),Z5306,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2285 37),(R Z6762 u4 4),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3075 u44 44),Z7792,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z718 u80 80),Z4344,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1540,Z5718,Z1540,Z1540⟩,⟨(R u16 Z2445 16),(R (R Z6985 u44 44) u108 108),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3258⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3572,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u85 Z1083 85),(R Z4736 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1815,(R (R Z6206 u44 44) u108 108),Z1815,Z1815⟩,⟨(R u101 Z2732 101),(R (R Z7241 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z406,Z3814,Z406,Z406⟩,⟨Z1239,(R Z4895 u8 8),Z1239,Z1239⟩,⟨(R u104 Z2055 104),Z6658,(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u121 Z2931 121),Z7683,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z618,Z4092,Z618,Z618⟩,⟨(R u91 Z1429 91),Z5379,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2335,(R Z6830 u4 4),Z2335,Z2335⟩,⟨(R u121 Z3136 121),Z7840,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z765,Z4424,Z765,Z765⟩,⟨(R u27 Z1564 27),Z5851,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2565 u18 18),(R (R Z7018 u44 44) u108 108),(R Z2565 u18 18),(R Z2565 u18 18)⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨Z139,Z3635,Z139,Z139⟩,⟨(R u85 (R u82 Z1127 82) 85),(R Z4762 u8 8),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u37 Z1880 37),(R (R Z6466 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7279,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z480,Z3859,Z480,Z480⟩,⟨Z1307,Z5116,Z1307,Z1307⟩,⟨(R Z2138 u44 44),Z6706,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2947 57),(R (R Z7717 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4164,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1503,Z5467,Z1503,Z1503⟩,⟨Z2371,(R (R (R Z6866 u4 4) u44 44) u108 108),Z2371,Z2371⟩,Z3178⟩,⟨⟨(R u16 Z790 16),Z4508,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1606,(R Z5994 u4 4),Z1606,Z1606⟩,⟨Z2600,Z7049,Z2600,Z2600⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨Z247,Z3670,Z247,Z247⟩,⟨Z1158,(R Z4806 u8 8),Z1158,Z1158⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z6542 u44 44) u108 108),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R Z2831 u56 56),Z7365,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z504,Z3883,Z504,Z504⟩,⟨(R u91 Z1380 91),Z5177,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2169 u108 108),(R Z6739 u4 4),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2979 121),Z7758,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4252,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1521,Z5574,Z1521,Z1521⟩,⟨Z2409,(R (R Z6894 u44 44) u108 108),Z2409,Z2409⟩,Z3204⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z4580,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6060,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2655,Z7128,Z2655,Z2655⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3512,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u82 Z1019 82),Z4672,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1765,(R (R Z6141 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u120 Z2690 120),Z7169,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R Z349 u69 69),Z3776,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1212,(R Z4858 u8 8),Z1212,Z1212⟩,⟨(R u101 Z1997 101),(R (R Z6630 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z7650,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4040 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1401 27),Z5337,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),(R (R (R Z6772 u4 4) u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3100,(R (R Z7821 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨(R Z723 u80 80),Z4364,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1544,Z5737,Z1544,Z1544⟩,⟨(R u104 Z2475 104),Z6992,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3578,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z4748 u8 8),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1843 u4 4) u40 40) u44 44),Z6226,(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R (R Z1843 u4 4) u40 40) u44 44)⟩,⟨(R u101 Z2740 101),(R (R Z7250 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z437 65),Z3820,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u120 Z1243 120),(R Z4903 u8 8),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u57 Z2067 57),Z6670,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2935 121),Z7693,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z642,Z4112,Z642,Z642⟩,⟨(R Z1469 u21 21),Z5403,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2348,(R Z6837 u4 4),Z2348,Z2348⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z771 u80 80),Z4444,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1571 27),(R Z5954 u4 4),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u82 Z2577 82),Z7023,(R u82 Z2577 82),(R u82 Z2577 82)⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨Z184,Z3642,Z184,Z184⟩,⟨(R u85 Z1131 85),(R Z4767 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1890 101),Z6482,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2788,Z7339,Z2788,Z2788⟩⟩,⟨⟨Z486,Z3863,Z486,Z486⟩,⟨(R Z1331 u18 18),Z5141,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2148,(R Z6719 u4 4),Z2148,Z2148⟩,⟨(R u57 Z2951 57),(R (R Z7734 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z672 16),Z4188,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1507,Z5510,Z1507,Z1507⟩,⟨Z2378,(R Z6871 u4 4),Z2378,Z2378⟩,Z3184⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4524,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u16 Z1623 16),(R (R (R Z6003 u4 4) u44 44) u108 108),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2623,(R (R Z7061 u44 44) u108 108),Z2623,Z2623⟩,Z3322⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3715,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1176 85),(R Z4811 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1938 101),Z6552,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u120 Z2838 120),(R (R Z7380 u44 44) u108 108),(R u120 Z2838 120),(R u120 Z2838 120)⟩⟩,⟨⟨Z509,(R Z3976 u8 8),Z509,Z509⟩,⟨(R u91 Z1384 91),Z5186,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2195 u44 44),(R Z6745 u4 4),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2998,Z7766,Z2998,Z2998⟩⟩,⟨⟨Z690,Z4276,Z690,Z690⟩,⟨Z1528,Z5591,Z1528,Z1528⟩,⟨Z2418,Z6907,Z2418,Z2418⟩,Z3208⟩,⟨⟨(R u27 Z941 27),Z4596,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6074 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2662,Z7135,Z2662,Z2662⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3437,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z971 91),Z4620,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1733 u38 38),Z6088,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2675,(R (R Z7152 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨(R Z298 u69 69),Z3742,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1186 85),(R Z4823 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1970 37),(R (R Z6573 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2858,Z7390,Z2858,Z2858⟩⟩,⟨⟨(R u27 Z522 27),(R Z3996 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1390 91),Z5247,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2220 u108 108),(R Z6753 u4 4),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7778 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z705,Z4304,Z705,Z705⟩,⟨Z1533,Z5607,Z1533,Z1533⟩,⟨Z2431,Z6916,Z2431,Z2431⟩,Z3225⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3551,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1030 82),Z4700,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1788,Z6156,Z1788,Z1788⟩,⟨Z2700,(R (R Z7181 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z385,Z3787,Z385,Z385⟩,⟨(R u120 Z1231 120),(R Z4874 u8 8),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u120 (R u104 Z2047 104) 120),(R (R Z6642 u44 44) u108 108),(R u120 (R u104 Z2047 104) 120),(R u120 (R u104 Z2047 104) 120)⟩,⟨(R u57 Z2915 57),(R (R Z7669 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z593,Z4060,Z593,Z593⟩,⟨(R u91 Z1422 91),Z5352,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),(R Z6778 u4 4),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3106 57),(R (R Z7826 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z729 16),Z4392,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1549,Z5752,Z1549,Z1549⟩,⟨(R u121 Z2525 121),Z6999,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3603,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,(R Z4755 u8 8),Z1111,Z1111⟩,⟨(R u104 Z1850 104),Z6272,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2760,Z7259,Z2760,Z2760⟩⟩,⟨⟨Z455,Z3825,Z455,Z455⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5079,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2102 121),Z6686,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2940 121),Z7699,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z648,Z4132,Z648,Z648⟩,⟨Z1483,Z5428,Z1483,Z1483⟩,⟨(R Z2355 u38 38),(R Z6851 u4 4),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3158⟩,⟨⟨(R u16 Z778 16),Z4468,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1586 91),(R Z5966 u4 4),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u82 Z2583 82),Z7033,(R u82 Z2583 82),(R u82 Z2583 82)⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨Z190,Z3653,Z190,Z190⟩,⟨(R u82 Z1138 82),(R Z4781 u8 8),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 Z1896 101),Z6510,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,(R (R Z7355 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z496,Z3874,Z496,Z496⟩,⟨Z1352,Z5151,Z1352,Z1352⟩,⟨Z2162,(R Z6728 u4 4),Z2162,Z2162⟩,⟨(R u57 Z2956 57),(R (R Z7750 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z678,Z4216,Z678,Z678⟩,⟨Z1512,Z5530,Z1512,Z1512⟩,⟨Z2388,(R Z6876 u4 4),Z2388,Z2388⟩,Z3194⟩,⟨⟨(R u82 Z920 82),Z4548,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1643,(R Z6012 u4 4),Z1643,Z1643⟩,⟨Z2644,Z7108,Z2644,Z2644⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3449,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,Z4640,Z989,Z989⟩,⟨Z1752,Z6100,Z1752,Z1752⟩,⟨(R u120 Z2680 120),(R (R Z7156 u44 44) u108 108),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R Z323 u8 8),Z3749,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1190 85),(R Z4838 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1974 37),Z6578,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R (R Z7636 u44 44) u108 108),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4012 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1394,Z5262,Z1394,Z1394⟩,⟨(R u37 Z2278 37),(R Z6759 u4 4),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3052,Z7785,Z3052,Z3052⟩⟩,⟨⟨Z715,Z4324,Z715,Z715⟩,⟨Z1537,Z5662,Z1537,Z1537⟩,⟨Z2435,Z6972,Z2435,Z2435⟩,Z3240⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3568,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1070 85),Z4728,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1812,Z6194,Z1812,Z1812⟩,⟨(R u37 Z2712 37),Z7228,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u104 Z395 104),Z3810,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1235,(R Z4886 u8 8),Z1235,Z1235⟩,⟨(R u104 Z2052 104),(R (R Z6648 u44 44) u108 108),(R u104 Z2052 104),(R u104 Z2052 104)⟩,⟨(R u57 Z2926 57),Z7674,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4080,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1426 91),Z5372,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2325,(R Z6825 u4 4),Z2325,Z2325⟩,⟨(R u57 Z3118 57),(R (R Z7830 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z761,Z4412,Z761,Z761⟩,⟨(R u27 Z1558 27),Z5782,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2553,Z7005,Z2553,Z2553⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1124 85),(R Z4759 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u104 Z1857 104),Z6292,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7275 u44 44) u108 108),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z472,Z3839,Z472,Z472⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5086,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2117,Z6694,Z2117,Z2117⟩,⟨(R u121 Z2944 121),(R (R Z7714 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z660,Z4152,Z660,Z660⟩,⟨Z1500,Z5447,Z1500,Z1500⟩,⟨Z2366,(R (R (R Z6863 u4 4) u44 44) u108 108),Z2366,Z2366⟩,Z3172⟩,⟨⟨(R u16 Z784 16),Z4488,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1596 91),(R Z5986 u4 4),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u82 Z2587 82),Z7043,(R u82 Z2587 82),(R u82 Z2587 82)⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3665,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1148,(R Z4796 u8 8),Z1148,Z1148⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6534,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2827 u56 56),Z7361,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z500,Z3880,Z500,Z500⟩,⟨(R u27 Z1377 27),Z5165,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2166 u108 108),(R Z6732 u4 4),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2976 121),Z7755,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z683 16),Z4232,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1517,Z5546,Z1517,Z1517⟩,⟨Z2404,(R Z6881 u4 4),Z2404,Z2404⟩,Z3201⟩,⟨⟨(R u82 Z925 82),Z4564,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R Z1656 u80 80),(R Z6022 u4 4),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2649,(R (R Z7121 u44 44) u108 108),Z2649,Z2649⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3483,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1015 u4 4) u18 18),Z4656,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨Z1761,Z6132,Z1761,Z1761⟩,⟨(R u120 Z2686 120),Z7161,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z346,Z3756,Z346,Z346⟩,⟨Z1202,(R Z4854 u8 8),Z1202,Z1202⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6590,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7646,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4024 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1398 27),Z5327,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2287 37),(R Z6763 u4 4),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3076 u44 44),(R (R Z7818 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z719 u80 80),Z4348,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1541,Z5732,Z1541,Z1541⟩,⟨(R u16 Z2451 16),Z6986,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z4740 u8 8),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1817,(R (R Z6207 u44 44) u108 108),Z1817,Z1817⟩,⟨(R u101 Z2734 101),Z7242,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3816,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u120 Z1240 120),(R Z4897 u8 8),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u120 (R u104 Z2056 104) 120),Z6660,(R u120 (R u104 Z2056 104) 120),(R u120 (R u104 Z2056 104) 120)⟩,⟨(R u121 Z2932 121),Z7688,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z621,Z4096,Z621,Z621⟩,⟨(R u91 Z1430 91),Z5383,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2341,(R (R (R Z6832 u4 4) u44 44) u108 108),Z2341,Z2341⟩,⟨(R u121 Z3137 121),Z7842,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z766,Z4428,Z766,Z766⟩,⟨(R u27 Z1565 27),Z5852,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2570,(R (R Z7019 u44 44) u108 108),Z2570,Z2570⟩,(R Z3289 u56 56)⟩⟩,⟨⟨⟨Z177,Z3637,Z177,Z177⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z4763 u8 8),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R u37 Z1885 37),(R (R Z6468 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2780 120),Z7280,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z481,Z3860,Z481,Z481⟩,⟨Z1323,Z5120,Z1323,Z1323⟩,⟨(R Z2139 u44 44),Z6710,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u57 Z2948 57),Z7719,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4168,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1504,Z5494,Z1504,Z1504⟩,⟨Z2374,(R (R (R Z6867 u4 4) u44 44) u108 108),Z2374,Z2374⟩,Z3180⟩,⟨⟨(R u16 Z793 16),Z4512,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1620 16),(R Z5995 u4 4),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2606,Z7050,Z2606,Z2606⟩,Z3313⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3708,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1167,(R Z4807 u8 8),Z1167,Z1167⟩,⟨(R u104 (R u101 Z1935 101) 104),(R (R Z6543 u44 44) u108 108),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u120 Z2833 120),(R (R Z7377 u44 44) u108 108),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z506,Z3888,Z506,Z506⟩,⟨(R u91 Z1381 91),Z5178,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2170,(R (R (R Z6741 u4 4) u44 44) u108 108),Z2170,Z2170⟩,⟨(R u121 Z2980 121),Z7759,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4260,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1524,Z5578,Z1524,Z1524⟩,⟨Z2412,Z6895,Z2412,Z2412⟩,Z3205⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z4584,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6062,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2656,(R (R Z7130 u44 44) u108 108),Z2656,Z2656⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨Z35,Z3515,Z35,Z35⟩,⟨(R u82 Z1026 82),Z4676,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1773,(R (R Z6142 u44 44) u108 108),Z1773,Z1773⟩,⟨(R u120 Z2691 120),Z7171,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R Z350 u69 69),Z3780,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4862 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1998 101),(R (R Z6632 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2903 120),(R (R Z7653 u44 44) u108 108),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z560,(R Z4044 u8 8),Z560,Z560⟩,⟨(R u27 Z1402 27),Z5338,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),(R Z6773 u4 4),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3101 u108 108),(R (R Z7822 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z724,Z4372,Z724,Z724⟩,⟨Z1545,Z5745,Z1545,Z1545⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6994 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3579,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4751 u8 8),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R (R (R Z1844 u4 4) u40 40) u44 44),Z6250,(R (R (R Z1844 u4 4) u40 40) u44 44),(R (R (R Z1844 u4 4) u40 40) u44 44)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7251,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3821,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u120 Z1245 120),Z5066,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u57 Z2076 57),Z6672,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2936 121),Z7694,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z643,Z4116,Z643,Z643⟩,⟨Z1470,Z5405,Z1470,Z1470⟩,⟨(R Z2350 u38 38),(R (R (R Z6841 u4 4) u44 44) u108 108),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z772 u80 80),Z4448,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1572 27),(R Z5956 u4 4),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2579,Z7024,Z2579,Z2579⟩,Z3293⟩⟩,⟨⟨⟨Z185,Z3644,Z185,Z185⟩,⟨(R u82 Z1132 82),(R Z4769 u8 8),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1891 101),Z6486,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2790 120),Z7343,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z488,Z3864,Z488,Z488⟩,⟨(R u82 Z1344 82),Z5142,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2150,(R Z6720 u4 4),Z2150,Z2150⟩,⟨(R u57 Z2952 57),Z7737,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4192,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1508,Z5518,Z1508,Z1508⟩,⟨Z2379,(R Z6872 u4 4),Z2379,Z2379⟩,Z3187⟩,⟨⟨(R u16 Z800 16),Z4528,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u16 Z1626 16),(R (R (R Z6004 u4 4) u44 44) u108 108),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2626,Z7062,Z2626,Z2626⟩,Z3326⟩⟩,⟨⟨⟨Z287,Z3716,Z287,Z287⟩,⟨(R u85 Z1177 85),(R Z4812 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1939 101),Z6554,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2839 120),(R (R Z7381 u44 44) u108 108),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z510,(R Z3980 u8 8),Z510,Z510⟩,⟨(R u91 Z1385 91),Z5190,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2207,(R Z6746 u4 4),Z2207,Z2207⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7767,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z691,Z4280,Z691,Z691⟩,⟨Z1529,Z5595,Z1529,Z1529⟩,⟨Z2424,Z6908,Z2424,Z2424⟩,Z3209⟩,⟨⟨(R u27 Z945 27),Z4600,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6075 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2663,Z7136,Z2663,Z2663⟩,Z3413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30606 ok30606)
