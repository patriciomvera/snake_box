import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s34802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342673) (lf 57349) (lf 57349)) (node (lf 125905424130211) (lf 1135012668878323776) (lf 125905424130211) (lf 125905424130211)) (node (lf 11953940559313576148996) (lf 990899676335603763) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742819) (lf 7674737344151785357360) (lf 7315742819) (lf 7315742819))) (node (node (lf 9740205152083657170948) (lf 3383707) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15906152589) (lf 756690507358601244) (lf 15906152589) (lf 15906152589)) (node (lf 14966972615) (lf 90169080578056) (lf 14966972615) (lf 14966972615)) (lf 8121131109)) (node (node (lf 10537345171) (lf 1135014319085289502) (lf 10537345171) (lf 10537345171)) (node (lf 516147) (lf 7084360464600666636328) (lf 516147) (lf 516147)) (node (lf 15101255833) (lf 8707745985290935238668) (lf 15101255833) (lf 15101255833)) (lf 1720444884832141406)) (node (node (lf 121506572230797) (lf 1080981571400237142) (lf 121506572230797) (lf 121506572230797)) (node (lf 11658900736126696767516) (lf 999897532962947084) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 9371954918370892693662) (lf 8707601877799440515098) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3277089))) (node (node (node (lf 1335431) (lf 3162463) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 131951059992688) (lf 15503515811) (lf 15503515811)) (node (lf 1035941177349128326) (lf 13288128563) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639378441399517284) (lf 107764756545596) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1206980094170578948) (lf 13087408200) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 855780697969049742) (lf 8412553052910864777244) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1080987069898670284) (lf 8117459179931387346952) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1040503)) (node (node (lf 1237015) (lf 954870335063883822) (lf 1237015) (lf 1237015)) (node (lf 1368215) (lf 1008901982096457774) (lf 1368215) (lf 1368215)) (node (lf 16846135515) (lf 129751768203276) (lf 16846135515) (lf 16846135515)) (lf 16980385985)) (node (node (lf 17044242358287) (lf 138551552344184) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091061) (lf 792718204798894106) (lf 16980091061) (lf 16980091061)) (node (lf 15101305041) (lf 107762474844186) (lf 15101305041) (lf 15101305041)) (lf 3211569))) (node (node (node (lf 13221568645) (lf 3359083) (lf 13221568645) (lf 13221568645)) (node (lf 11342766217) (lf 6641611576436974796824) (lf 11342766217) (lf 11342766217)) (node (lf 12175328519692063621130) (lf 14764925020) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1657386792527724592) (lf 8191291225207982391364) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 113810124972175) (lf 963877532842246168) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751783057) (lf 8265096193911231774748) (lf 106114751783057) (lf 106114751783057)) (node (lf 1531274456545771588) (lf 7231763265011608305676) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 17114833147)) (node (node (lf 10268893321) (lf 878307492936286266) (lf 10268893321) (lf 10268893321)) (node (lf 12416622761) (lf 131949449314376) (lf 12416622761) (lf 12416622761)) (node (lf 12839492372788973043740) (lf 8117360104038119899150) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3383707)) (node (node (lf 999903581552459926) (lf 1008892088102420508) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114341567) (lf 936847139790258212) (lf 17114341567) (lf 17114341567)) (node (lf 13134604257418382426148) (lf 7674638258362913259556) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3522875))) (node (node (node (lf 9597689991) (lf 3506547) (lf 9597689991) (lf 9597689991)) (node (lf 1450149) (lf 7084261378811794538524) (lf 1450149) (lf 1450149)) (node (lf 14832738501) (lf 6493893499862860808200) (lf 14832738501) (lf 14832738501)) (node (lf 811059) (lf 8707863110767084290118) (lf 811059) (lf 811059))) (node (node (lf 792713258540826760) (lf 1080971123422527516) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1482931) (lf 1080949680529866780) (lf 1482931) (lf 1482931)) (node (lf 14832804037) (lf 7674584201973245181964) (lf 14832804037) (lf 14832804037)) (lf 14020088513050138345532)) (node (node (lf 981886983818403986) (lf 1135014321366990912) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 138001528610971) (lf 999897532694511624) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825364418591) (lf 8707754993589701623822) (lf 69825364418591) (lf 69825364418591)) (lf 3260687)) (node (node (lf 1297089473536049176) (lf 810740301567524904) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12953559225) (lf 1062947930162167856) (lf 12953559225) (lf 12953559225)) (node (lf 13208400238163494748198) (lf 8117504231320823922724) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342661)))) (node (node (node (node (lf 155655) (lf 3490133) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 9664659528) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276495052932) (lf 13153894451) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846266603) (lf 108863462883376) (lf 16846266603) (lf 16846266603))) (node (node (lf 92919001325701) (lf 3506559) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941189316623) (lf 7084333436405832597532) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 8707655911099364409352) (lf 1712209) (lf 1712209)) (lf 8389566549)) (node (node (lf 10537345157) (lf 878307491728326696) (lf 10537345157) (lf 10537345157)) (node (lf 93696104730989123072213014) (lf 1008898681950765096) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14363033752) (lf 8191246158425383026700) (lf 14363033752) (lf 14363033752)) (lf 17114816735)) (node (node (lf 14832607389) (lf 1026943873429831776) (lf 14832607389) (lf 14832607389)) (node (lf 106115557187741) (lf 9396215820) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338141) (lf 7674638252865355120666) (lf 6510338141) (lf 6510338141)) (lf 3227941))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 6198808653873847435288) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 1062963868517138483) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980484331) (lf 8707755018878469062716) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731940485) (lf 125357412974692) (lf 9731940485) (lf 9731940485)) (node (lf 62126769446959) (lf 9371783744745506291740) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080987069898670224) (lf 8117504215927661133832) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023655)) (node (node (lf 10671562903) (lf 107214061633582) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 8855446060660679245876) (lf 1515577) (lf 1515577)) (node (lf 14967070875) (lf 7674539167076483022862) (lf 14967070875) (lf 14967070875)) (lf 139654889996480)) (node (node (lf 52228882882575) (lf 864774701003046936) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592315) (lf 1112503467505221658) (lf 4362592315) (lf 4362592315)) (node (lf 7181475939) (lf 8707755000186771390490) (lf 7181475939) (lf 7181475939)) (lf 3375413))) (node (node (node (lf 1613957) (lf 3244397) (lf 1613957) (lf 1613957)) (node (lf 11342749833) (lf 8855247886883911794712) (lf 11342749833) (lf 11342749833)) (node (lf 1925325) (lf 16577708126) (lf 1925325) (lf 1925325)) (node (lf 16175177937) (lf 8707854102468317904964) (lf 16175177937) (lf 16175177937))) (node (node (lf 927837191354318991) (lf 1080971123154092056) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16174686377) (lf 9298113862040845713436) (lf 16174686377) (lf 16174686377)) (node (lf 14832804051) (lf 8707502790911056789516) (lf 14832804051) (lf 14832804051)) (lf 17114816747)) (node (node (lf 1253513) (lf 1026927929907249210) (lf 1253513) (lf 1253513)) (node (lf 12416524441) (lf 806234502379896840) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218653) (lf 7231970431693979353102) (lf 139103322218653) (lf 139103322218653)) (lf 3211529)) (node (node (lf 4362330141) (lf 1144000076923781148) (lf 4362330141) (lf 4362330141)) (node (lf 12819226783) (lf 12013830180) (lf 12819226783) (lf 12819226783)) (node (lf 15369789605) (lf 8117414159328276348964) (lf 15369789605) (lf 15369789605)) (lf 3309885))) (node (node (node (lf 10134610055) (lf 3408249) (lf 10134610055) (lf 10134610055)) (node (lf 1548453) (lf 8264852999531353325596) (lf 1548453) (lf 1548453)) (node (lf 14832738445) (lf 8190993954647226564616) (lf 14832738445) (lf 14832738445)) (node (lf 2007267) (lf 8707854109065387671632) (lf 2007267) (lf 2007267))) (node (node (lf 936845489248256136) (lf 878297595452440606) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1482805) (lf 9372080982320913285148) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 7674638245168773726220) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980598973)) (node (node (lf 4093878299) (lf 125357412614216) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026805) (lf 9127780360) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664121374) (lf 114358739402766) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375385)) (node (node (lf 1351843) (lf 1080956279210246184) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 882808893070671932) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 8707854084876131860516) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3473751) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 1008923973939626070) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848834) (lf 936857586157355078) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941613) (lf 8191345257408394657840) (lf 1941613) (lf 1941613))) (node (node (lf 756683911430455428) (lf 107212853870620) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11142112670088899641358) (lf 8264925057125391384604) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12396716473473078771784) (lf 8117414143935113560072) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 7852433461)) (node (node (lf 14295670937) (lf 1026927928699289640) (lf 14295670937) (lf 14295670937)) (node (lf 1515671) (lf 1008898683561574440) (lf 1515671) (lf 1515671)) (node (lf 6376104027) (lf 8191291194421656813580) (lf 6376104027) (lf 6376104027)) (lf 17114833137)) (node (node (lf 2080595991) (lf 125357412778084) (lf 2080595991) (lf 2080595991)) (node (lf 16980091067) (lf 792711603165724686) (lf 16980091067) (lf 16980091067)) (node (lf 15101321437) (lf 7231970438291049119770) (lf 15101321437) (lf 15101321437)) (lf 3408169))) (node (node (node (lf 2483101701) (lf 3391845) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 6198817661073102192664) (lf 31338833158153) (lf 31338833158153)) (node (lf 1477220814650114056) (lf 13960110160) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16980484325) (lf 122058407919676) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 138551552508028) (lf 1171471) (lf 1171471)) (node (lf 1369155863667154990) (lf 8412580074508629049372) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14430150867) (lf 8191345235418162102280) (lf 14430150867) (lf 14430150867)) (lf 206716307161144)) (node (node (lf 10671546503) (lf 107214463893556) (lf 10671546503) (lf 10671546503)) (node (lf 8120639541) (lf 954868679756546112) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 7305649321597894688782) (lf 1810525) (lf 1810525)) (lf 3162371)) (node (node (lf 122606218076311) (lf 711654512695427100) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341807) (lf 12013748250) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 8707800036183045177370) (lf 1876069) (lf 1876069)) (lf 3522869))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (node (lf 6789194545579406164104) (lf 1008889885857742872) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794243) (lf 16577822828) (lf 1794243) (lf 1794243)) (node (lf 16174948529) (lf 129755526299716) (lf 16174948529) (lf 16174948529))) (node (node (lf 114908697059469) (lf 878294296783290396) (lf 114908697059469) (lf 114908697059469)) (node (lf 132503030800529) (lf 8412724189696705167388) (lf 132503030800529) (lf 132503030800529)) (node (lf 14832804051) (lf 7231817308207136849932) (lf 14832804051) (lf 14832804051)) (lf 2072701)) (node (node (lf 85232590831888008332066826) (lf 1144021520219095098) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11584834534455804051482) (lf 882803942382665736) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9298167940976811278492) (lf 7674728318260832927758) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3195149)) (node (node (lf 6510092319) (lf 864777999537930270) (lf 6510092319) (lf 6510092319)) (node (lf 4362592317) (lf 891809487940640816) (lf 4362592317) (lf 4362592317)) (node (lf 15906676901) (lf 8191237164420267802660) (lf 15906676901) (lf 15906676901)) (lf 3440961))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (node (lf 1941693) (lf 9297870667660967264284) (lf 1941693) (lf 1941693)) (node (lf 6376005711) (lf 7674539163777948139528) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 129756331606096) (lf 2023651) (lf 2023651))) (node (node (lf 5570256915) (lf 107212987498526) (lf 5570256915) (lf 5570256915)) (node (lf 12685090997) (lf 864777994706092062) (lf 12685090997) (lf 12685090997)) (node (lf 14967038151) (lf 7231970430594467725324) (lf 14967038151) (lf 14967038151)) (lf 16980549821)) (node (node (lf 51131384569883) (lf 138551552344136) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860085) (lf 806234502648332300) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862815) (lf 8707863079980758712334) (lf 140202833862815) (lf 140202833862815)) (lf 3162395)) (node (node (lf 1351717) (lf 864790094165835828) (lf 1351717) (lf 1351717)) (node (lf 811075) (lf 1062952878165819452) (lf 811075) (lf 811075)) (node (lf 16175112361) (lf 129753378816036) (lf 16175112361) (lf 16175112361)) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3195229) (lf 1204357) (lf 1204357)) (node (lf 6912598055) (lf 123154966970464) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821735768159698950) (lf 999907980940656710) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930661) (lf 122057602613296) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 106507) (lf 107214061830190) (lf 106507) (lf 106507)) (node (lf 97318524477583) (lf 9371729701549977747484) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513271053890756680) (lf 8191237149027105013768) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16443547861)) (node (node (lf 954862087519273106) (lf 878300895061114926) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1466519) (lf 1026916379263565870) (lf 1466519) (lf 1466519)) (node (lf 6376087579) (lf 8707854071681992327180) (lf 6376087579) (lf 6376087579)) (lf 17114734785)) (node (node (lf 6375596055) (lf 126456924405862) (lf 6375596055) (lf 6375596055)) (node (lf 12953559197) (lf 12013649934) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 7305793443383040573466) (lf 1843423) (lf 1843423)) (lf 3359023))) (node (node (node (lf 4630814725) (lf 3408231) (lf 4630814725) (lf 4630814725)) (node (lf 10920724715757726105608) (lf 8264852997332330070040) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 876623) (lf 1062970470351863900) (lf 876623) (lf 876623)) (node (lf 62129722499121) (lf 8191246189211708604484) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9961593105863866925062) (lf 878300893584719896) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879702673) (lf 1008892084880998428) (lf 11879702673) (lf 11879702673)) (node (lf 8043744303020015894674) (lf 122054918258696) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389615675)) (node (node (lf 1253401) (lf 1080971125033140276) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 1080969471201968192) (lf 3825541145) (lf 3825541145)) (node (lf 68725718556701) (lf 90169483231246) (lf 68725718556701) (lf 68725718556701)) (lf 3326211)) (node (node (lf 122606218043535) (lf 837755302262030364) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 846775147242684452) (lf 8523341855) (lf 8523341855)) (node (lf 64328745918533) (lf 122056126218266) (lf 64328745918533) (lf 64328745918533)) (lf 3506487))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 1532067) (lf 1080947481506611224) (lf 1532067) (lf 1532067)) (node (lf 14027432133) (lf 7674476113383164837896) (lf 14027432133) (lf 14027432133)) (node (lf 958515) (lf 114362497499206) (lf 958515) (lf 958515))) (node (node (lf 97316510998665) (lf 107212853280796) (lf 97316510998665) (lf 97316510998665)) (node (lf 434227) (lf 9371954881531346681884) (lf 434227) (lf 434227)) (node (lf 16443416773) (lf 84671790792716) (lf 16443416773) (lf 16443416773)) (lf 68726792364093)) (node (node (lf 120407194837147) (lf 1026927930309902400) (lf 120407194837147) (lf 120407194837147)) (node (lf 105016045559963) (lf 936847137911209992) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034775) (lf 107761669537806) (lf 53332690034775) (lf 53332690034775)) (lf 3326221)) (node (node (lf 6510092313) (lf 1080950781652107294) (lf 6510092313) (lf 6510092313)) (node (lf 4362543153) (lf 990888681219186736) (lf 4362543153) (lf 4362543153)) (node (lf 134706081079493) (lf 8117459195324550135844) (lf 134706081079493) (lf 134706081079493)) (lf 3195205))) (node (node (node (lf 9740061028098481635332) (lf 3391869) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906250917) (lf 7084306414808068325404) (lf 15906250917) (lf 15906250917)) (node (lf 6375989263) (lf 6936714436824497684488) (lf 6375989263) (lf 6375989263)) (node (lf 1859763) (lf 129757271130206) (lf 1859763) (lf 1859763))) (node (node (lf 1728659) (lf 1026927928028200990) (lf 1728659) (lf 1728659)) (node (lf 16443154597) (lf 8855446048566051340318) (lf 16443154597) (lf 16443154597)) (node (lf 122609976631447) (lf 7305793435686459179020) (lf 122609976631447) (lf 122609976631447)) (lf 139104664527069)) (node (node (lf 51131384569869) (lf 1135023667417153620) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311901) (lf 1112497969007476748) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161194702) (lf 7231862351899992031258) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3293467)) (node (node (lf 10773348927599102173218) (lf 1080966174814896186) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1859779) (lf 891820486345408580) (lf 1859779) (lf 1859779)) (node (lf 15436906664) (lf 8117450194722365145136) (lf 15436906664) (lf 15436906664)) (lf 3211601))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 117657408553032) (lf 12148056227) (lf 12148056227)) (node (lf 11953940565910645915652) (lf 990899682174271556) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255283307) (lf 8117459201921619902512) (lf 8255283307) (lf 8255283307))) (node (node (lf 84122371432583) (lf 3408255) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906349197) (lf 9371702679952213475356) (lf 15906349197) (lf 15906349197)) (node (lf 13893165199) (lf 7231916385199915925512) (lf 13893165199) (lf 13893165199)) (lf 8121131093)) (node (node (lf 12147957907) (lf 878297596123529256) (lf 12147957907) (lf 12147957907)) (node (lf 417831) (lf 8264952085320225423400) (lf 417831) (lf 417831)) (node (lf 15101239449) (lf 107761535320076) (lf 15101239449) (lf 15101239449)) (lf 1720444884832141374)) (node (node (lf 121508719730843) (lf 117660831383638) (lf 121508719730843) (lf 121508719730843)) (node (lf 11658900734477227950108) (lf 1062947927746248716) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9371950412022486253726) (lf 90170288537626) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3326241))) (node (node (node (lf 1597575) (lf 3211615) (lf 1597575) (lf 1597575)) (node (lf 11745419399) (lf 1135039057157390448) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575395639430) (lf 13289021510) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639378441600868452) (lf 7674737350748855124028) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 147335430619140) (lf 116561319952468) (lf 147335430619140) (lf 147335430619140)) (node (lf 1450033) (lf 8855274910680699322396) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 8191246156226359771144) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 974951)) (node (node (lf 2080579607) (lf 963877534318641198) (lf 2080579607) (lf 2080579607)) (node (lf 2023591) (lf 864790089333997620) (lf 2023591) (lf 2023591)) (node (lf 14832853147) (lf 6051225688587089690638) (lf 14832853147) (lf 14832853147)) (lf 16175079617)) (node (node (lf 52228882915351) (lf 139651063988344) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091037) (lf 846775146571595802) (lf 16980091037) (lf 16980091037)) (node (lf 1843409) (lf 7674737332057157451802) (lf 1843409) (lf 1843409)) (lf 3244337))) (node (node (node (lf 1155205) (lf 3441003) (lf 1155205) (lf 1155205)) (node (lf 97318121808009) (lf 783709902878392344) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695949) (lf 1062971569863491678) (lf 1695949) (lf 1695949)) (node (lf 1974509) (lf 8707800059272789360708) (lf 1974509) (lf 1974509))) (node (node (lf 96217938911367) (lf 1008913529116033048) (lf 96217938911367) (lf 96217938911367)) (node (lf 132503030849681) (lf 8412670146501176623132) (lf 132503030849681) (lf 132503030849681)) (node (lf 1531287651155091538) (lf 7305550241306580729868) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16980599019)) (node (node (lf 1253527) (lf 107214866546746) (lf 1253527) (lf 1253527)) (node (lf 12416622745) (lf 1080987063925211232) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441811996) (lf 8191147080333092323342) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3424519)) (node (node (lf 999903581552459918) (lf 1080949682140479516) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819325103) (lf 1112503468176310308) (lf 12819325103) (lf 12819325103)) (node (lf 13134604253569890156580) (lf 8191147092427720228900) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3178813))) (node (node (node (lf 10134560903) (lf 3539315) (lf 10134560903) (lf 10134560903)) (node (lf 1548465) (lf 711654507863588892) (lf 1548465) (lf 1548465)) (node (lf 15906480325) (lf 7231763262812585050120) (lf 15906480325) (lf 15906480325)) (node (lf 111830139851395718072385586) (lf 122059079008326) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 936828446616682632) (lf 107212853674012) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1532083) (lf 9372026939125384740892) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 90169349013516) (lf 1761367) (lf 1761367)) (lf 14020088509751603462204)) (node (node (lf 981886983952621714) (lf 116561319460936) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16845856923) (lf 1062947927477813256) (lf 16845856923) (lf 16845856923)) (node (lf 105785658228184424664186958) (lf 108861181181966) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3293455)) (node (node (lf 1297089473536032792) (lf 837761899331797032) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12953559217) (lf 11811577904) (lf 12953559217) (lf 12953559217)) (node (lf 15504007367) (lf 8191291207615796346916) (lf 15504007367) (lf 15504007367)) (lf 3162439)))) (node (node (node (node (lf 286727) (lf 3359063) (lf 286727) (lf 286727)) (node (lf 125905424130181) (lf 1008922874427998292) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412670172895966150788) (lf 13154803780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941739) (lf 8117504237917893689392) (lf 1941739) (lf 1941739))) (node (node (lf 92919001391241) (lf 3539327) (lf 92919001391241) (lf 92919001391241)) (node (lf 34637904994319) (lf 783712101901647900) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412361) (lf 96766150443016) (lf 53331750412361) (lf 53331750412361)) (lf 8389566517)) (node (node (lf 12147990681) (lf 107213658587176) (lf 12147990681) (lf 12147990681)) (node (lf 1515699) (lf 1080956277062434856) (lf 1515699) (lf 1515699)) (node (lf 15034138776) (lf 8707754992490189996044) (lf 15034138776) (lf 15034138776)) (lf 17114816703)) (node (node (lf 121508719730829) (lf 1035951072684589152) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685107381) (lf 16577036300) (lf 12685107381) (lf 12685107381)) (node (lf 6510338129) (lf 8191147086930162090010) (lf 6510338129) (lf 6510338129)) (lf 3260709))) (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 22542605918217) (lf 7084252369413516525592) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 1062963873282097232) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177957) (lf 108864268189756) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537279629) (lf 126456924602470) (lf 10537279629) (lf 10537279629)) (node (lf 62126769446953) (lf 864776895194464284) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898653840) (lf 8191291192222633558024) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 2023639)) (node (node (lf 14429659287) (lf 1135014320159031342) (lf 14429659287) (lf 14429659287)) (node (lf 4362543157) (lf 864793387868880954) (lf 4362543157) (lf 4362543157)) (node (lf 14698569883) (lf 84671925010446) (lf 14698569883) (lf 14698569883)) (lf 1144052859925168320)) (node (node (lf 52231030431759) (lf 1080947483117223960) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362592303) (lf 990890334647713818) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 108861986488346) (lf 15504023779) (lf 15504023779)) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3260781) (lf 13221798021) (lf 13221798021)) (node (lf 12416589993) (lf 864774696171208728) (lf 12416589993) (lf 12416589993)) (node (lf 1695939) (lf 15838576691) (lf 1695939) (lf 1695939)) (node (lf 132507057660081) (lf 120959433146436) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 927837191354310790) (lf 107212585238552) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12953460881) (lf 9371900838335818137628) (lf 12953460881) (lf 12953460881)) (node (lf 14295916741) (lf 78074720927756) (lf 14295916741) (lf 14295916741)) (lf 17114816731)) (node (node (lf 1515673) (lf 1080971125435793466) (lf 1515673) (lf 1515673)) (node (lf 864792845361676440) (lf 1112479277041090568) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9298167940976811344076) (lf 7305757407988951777294) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3227913)) (node (node (lf 6509813789) (lf 756691608480841758) (lf 6509813789) (lf 6509813789)) (node (lf 17114325167) (lf 11006828580) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681093) (lf 8707709969688055742500) (lf 130307497681093) (lf 130307497681093)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 1351821) (lf 8412426952121298173980) (lf 1351821) (lf 1351821)) (node (lf 15906480269) (lf 8707502788712033533960) (lf 15906480269) (lf 15906480269)) (node (lf 2007251) (lf 120960238452816) (lf 2007251) (lf 2007251))) (node (node (lf 936845489248239752) (lf 878300893987373086) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93091568025198314593337380) (lf 756691603649003550) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248573974) (lf 8191147079233580695564) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 139105067180253)) (node (node (lf 6241361947) (lf 126456924258376) (lf 6241361947) (lf 6241361947)) (node (lf 35738222026781) (lf 16577003528) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424395685918) (lf 8191345238716696985614) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3408153)) (node (node (lf 15235063971) (lf 92368641392680) (lf 15235063971) (lf 15235063971)) (node (lf 565315) (lf 891816092325429308) (lf 565315) (lf 565315)) (node (lf 16175128805) (lf 120957285662756) (lf 16175128805) (lf 16175128805)) (lf 3408201)))) (node (node (node (node (lf 548899) (lf 3490135) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 1144031962760986710) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 1112503470458011718) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129722712165) (lf 8707854091473201627184) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 756688309476966532) (lf 86871082819614) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1360121175480778766) (lf 8412499009715336232988) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1513262256791076936) (lf 103363220307976) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549861)) (node (node (lf 14295670941) (lf 107213658980392) (lf 14295670941) (lf 14295670941)) (node (lf 2023609) (lf 810743595270570030) (lf 2023609) (lf 2023609)) (node (lf 6241869907) (lf 8707800028486463782924) (lf 6241869907) (lf 6241869907)) (lf 17114833121)) (node (node (lf 2080595983) (lf 1135032463510175844) (lf 2080595983) (lf 2080595983)) (node (lf 139100906021021) (lf 846754799298174990) (lf 139100906021021) (lf 139100906021021)) (node (lf 123710025212113) (lf 7305757414586021543962) (lf 123710025212113) (lf 123710025212113)) (lf 3424553))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061833) (lf 6641539518842936737816) (lf 31339370061833) (lf 31339370061833)) (node (lf 1477224663142137864) (lf 13959618640) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16980484301) (lf 129754989428796) (lf 16980484301) (lf 16980484301))) (node (node (lf 43433863667727) (lf 139651064135806) (lf 43433863667727) (lf 43433863667727)) (node (lf 1369155863667154984) (lf 8855301932278463594524) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14698586323) (lf 8707854069482969071624) (lf 14698586323) (lf 14698586323)) (lf 2056315)) (node (node (lf 14429708439) (lf 954870335466537012) (lf 14429708439) (lf 14429708439)) (node (lf 4362543145) (lf 1008911876090298432) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057749) (lf 7674584203072756809742) (lf 68725987057749) (lf 68725987057749)) (lf 3195139)) (node (node (lf 105014032031887) (lf 756690508969213980) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 16577151002) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520133) (lf 114359544709146) (lf 59930162520133) (lf 59930162520133)) (lf 3359031))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (node (lf 1433763) (lf 1080947480969412632) (lf 1433763) (lf 1433763)) (node (lf 1925315) (lf 6493884492663606050824) (lf 1925315) (lf 1925315)) (node (lf 16174948529) (lf 8117504250012521594950) (lf 16174948529) (lf 16174948529))) (node (node (lf 97316511015049) (lf 878300893853155356) (lf 97316511015049) (lf 97316511015049)) (node (lf 132504104607889) (lf 8855446047466539712540) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832804037) (lf 7305604284502109274124) (lf 14832804037) (lf 14832804037)) (lf 68727732019293)) (node (node (lf 85232590957989897477251082) (lf 107215269199936) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11585104751533025091634) (lf 1112496869227397128) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298154428528259072156) (lf 8117450176030667472910) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3244301)) (node (node (lf 4362313753) (lf 963857191340261406) (lf 4362313753) (lf 4362313753)) (node (lf 4362592305) (lf 1112497971423395888) (lf 4362592305) (lf 4362592305)) (node (lf 16443547845) (lf 8707745998485074772004) (lf 16443547845) (lf 16443547845)) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1941645) (lf 9371657643955939688476) (lf 1941645) (lf 1941645)) (node (lf 5436465167) (lf 8117261021547782684680) (lf 5436465167) (lf 5436465167)) (node (lf 2056419) (lf 8707863122861712195676) (lf 2056419) (lf 2056419))) (node (node (lf 10109185075051814371347) (lf 954870333990141982) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 12416622757) (lf 8265006123018195828766) (lf 12416622757) (lf 12416622757)) (node (lf 14967038103) (lf 7305757406889440149516) (lf 14967038103) (lf 14967038103)) (lf 16980484317)) (node (node (lf 4093878285) (lf 139651063988296) (lf 4093878285) (lf 4093878285)) (node (lf 68723570860061) (lf 846775145632071692) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699612375) (lf 122055320911886) (lf 140202699612375) (lf 140202699612375)) (lf 3195163)) (node (node (lf 55528088969251) (lf 1008905282241953844) (lf 55528088969251) (lf 55528088969251)) (node (lf 1614019) (lf 12616958003) (lf 1614019) (lf 1614019)) (node (lf 16108011748) (lf 103365904662576) (lf 16108011748) (lf 16108011748)) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 1135030261064368224) (lf 11745435815) (lf 11745435815)) (node (lf 127008023044231) (lf 1062958375723958342) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788193594314408036) (lf 129754184122416) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 122891) (lf 107214464483380) (lf 122891) (lf 122891)) (node (lf 105015240155279) (lf 8855247889082935050268) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085556881) (lf 8707745983091911983112) (lf 123709085556881) (lf 123709085556881)) (lf 16443547829)) (node (node (lf 954862087250788484) (lf 878304193596047406) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1564839) (lf 1080959575597318190) (lf 1564839) (lf 1564839)) (node (lf 8255135771) (lf 120955675049996) (lf 8255135771) (lf 8255135771)) (lf 17114603713)) (node (node (lf 4228112399) (lf 1135033563021803622) (lf 4228112399) (lf 4228112399)) (node (lf 16980123837) (lf 16577052686) (lf 16980123837) (lf 16980123837)) (node (lf 15101321425) (lf 7674728324857902694426) (lf 15101321425) (lf 15101321425)) (lf 3440943))) (node (node (node (lf 9463472261) (lf 3424615) (lf 9463472261) (lf 9463472261)) (node (lf 10920724719606218145800) (lf 8855148807692109463576) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 647179) (lf 1112518865097424988) (lf 647179) (lf 647179)) (node (lf 202317723697232) (lf 8707755023276515573828) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 9961593105864873598986) (lf 878307490654584856) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 106114751783081) (lf 1080949679992668188) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 129751499767816) (lf 1744981) (lf 1744981)) (lf 8523833451)) (node (node (lf 1677910025) (lf 107214464286772) (lf 1677910025) (lf 1677910025)) (node (lf 8120639529) (lf 105561169920064) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861204) (lf 7231916388498450808846) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3514795)) (node (node (lf 122608365592719) (lf 864776900026302492) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575611) (lf 882803944261713956) (lf 12953575611) (lf 12953575611)) (node (lf 59930162274341) (lf 129752707727386) (lf 59930162274341) (lf 59930162274341)) (lf 3522871))) (node (node (node (lf 4764852231) (lf 3391859) (lf 4764852231) (lf 4764852231)) (node (lf 1925307) (lf 6198817663272125448220) (lf 1925307) (lf 1925307)) (node (lf 14832771277) (lf 8190984947447971807240) (lf 14832771277) (lf 14832771277)) (node (lf 1007715) (lf 8191345269503022563398) (lf 1007715) (lf 1007715))) (node (node (lf 114908697043081) (lf 954870333855924252) (lf 114908697043081) (lf 114908697043081)) (node (lf 483379) (lf 1026906485001322524) (lf 483379) (lf 483379)) (node (lf 1745093) (lf 6493992581253686394892) (lf 1745093) (lf 1745093)) (lf 14020088513050675347548)) (node (node (lf 837756402579759250) (lf 1035935129564659776) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12685107355) (lf 1112503466297262088) (lf 12685107355) (lf 12685107355)) (node (lf 69825498701911) (lf 7674737325460087685134) (lf 69825498701911) (lf 69825498701911)) (lf 3162383)) (node (node (lf 1297071879068287000) (lf 1134993977180651550) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 11806208975238779568176) (lf 999895880608145456) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9003074083391570215076) (lf 8191246171619522560036) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227973))) (node (node (node (lf 9740205143286557491204) (lf 3416479) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12685025421) (lf 7822176177757792567324) (lf 12685025421) (lf 12685025421)) (node (lf 14027448519) (lf 8117306057544056471560) (lf 14027448519) (lf 14027448519)) (lf 9224480056518695862450)) (node (node (lf 10403111059) (lf 1035935127282958366) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 1008893186003435550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 7674728317161321299980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104127525053)) (node (node (lf 10537361549) (lf 1144030866671910996) (lf 10537361549) (lf 10537361549)) (node (lf 68723570810909) (lf 936847138179645452) (lf 68723570810909) (lf 68723570810909)) (node (lf 8265145767599913156766) (lf 7305649328194964455450) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3440927)) (node (node (lf 10773348921001831055364) (lf 1008911879311720512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1613893) (lf 1112497972765573188) (lf 1613893) (lf 1613893)) (node (lf 16108011688) (lf 8191237171017337569328) (lf 16108011688) (lf 16108011688)) (lf 3244369))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (node (lf 12148088997) (lf 123154966773832) (lf 12148088997) (lf 12148088997)) (node (lf 954875284410613892) (lf 999906881429028932) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1630370142566047842) (lf 8191246178216592326704) (lf 1630370142566047842) (lf 1630370142566047842))) (node (node (lf 92918464454791) (lf 3441023) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062952877964951692) (lf 6641611578635998052380) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14966972559) (lf 7674638242969750470664) (lf 14966972559) (lf 14966972559)) (lf 8121131061)) (node (node (lf 14295474323) (lf 878300894658461736) (lf 14295474323) (lf 14295474323)) (node (lf 417815) (lf 7084387486198430908456) (lf 417815) (lf 417815)) (node (lf 15034138836) (lf 7674737324360576057356) (lf 15034138836) (lf 15034138836)) (lf 1720444884563509310)) (node (node (lf 12684861581) (lf 1135024766928781398) (lf 12684861581) (lf 12684861581)) (node (lf 11658900736126696718364) (lf 9395658764) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1843297) (lf 7231916395095520575514) (lf 1843297) (lf 1843297)) (lf 3178789))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 1144046256412147824) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489704943750) (lf 13288529990) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127639781) (lf 8117459208518689669180) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 147336437276682) (lf 117660831580246) (lf 147336437276682) (lf 147336437276682)) (node (lf 35737416622121) (lf 837755300651417628) (lf 35737416622121) (lf 35737416622121)) (node (lf 1080978823360118928) (lf 8707754990291166740488) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 974935)) (node (node (lf 5838675991) (lf 1008913530592428078) (lf 5838675991) (lf 5838675991)) (node (lf 2023575) (lf 8412580087702768582708) (lf 2023575) (lf 2023575)) (node (lf 14967070931) (lf 6493947546356924235790) (lf 14967070931) (lf 14967070931)) (lf 139654890127584)) (node (node (lf 34636696870927) (lf 756688309945958424) (lf 34636696870927) (lf 34636696870927)) (node (lf 9298023808194401697948) (lf 882803943590625306) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1859683) (lf 8117459189826991996954) (lf 1859683) (lf 1859683)) (lf 3260721))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (node (lf 11879653541) (lf 783709906099617816) (lf 11879653541) (lf 11879653541)) (node (lf 1679555) (lf 14899634270) (lf 1679555) (lf 1679555)) (node (lf 16175177937) (lf 114362363281476) (lf 16175177937) (lf 16175177937))) (node (node (lf 927828394321764486) (lf 1026927927625547800) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12953460905) (lf 8855392004271011168284) (lf 12953460905) (lf 12953460905)) (node (lf 1531287650685304900) (lf 7674485122781442850828) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 16980599003)) (node (node (lf 10268893321) (lf 954870335869190202) (lf 10268893321) (lf 10268893321)) (node (lf 12953526441) (lf 135802974158899) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766813) (lf 8707655914397899292686) (lf 139103053766813) (lf 139103053766813)) (lf 3490055)) (node (node (lf 999903581552427150) (lf 85771571626012) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819325087) (lf 1112518861339328548) (lf 12819325087) (lf 12819325087)) (node (lf 15906676963) (lf 96768029491236) (lf 15906676963) (lf 15906676963)) (lf 3195197))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 1450125) (lf 7822131141761518780444) (lf 1450125) (lf 1450125)) (node (lf 13758931085) (lf 7305550239107557474312) (lf 13758931085) (lf 13758931085)) (node (lf 2023669) (lf 129755660517446) (lf 2023669) (lf 2023669))) (node (node (lf 7674638247921714299016) (lf 1135014318951071772) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1466531) (lf 1134992876326813724) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 7231916387398939181068) (lf 52232641470535) (lf 52232641470535)) (lf 16980599021)) (node (node (lf 1286173) (lf 117660831105096) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029082) (lf 9127223304) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105784551419033653416149022) (lf 8117504219226196017166) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326223)) (node (node (lf 1335331) (lf 864783497096069160) (lf 1335331) (lf 1335331)) (node (lf 12953526449) (lf 12013928496) (lf 12953526449) (lf 12953526449)) (node (lf 15503777959) (lf 114360215797796) (lf 15503777959) (lf 15503777959)) (lf 3211591)))) (node (node (node (node (lf 548871) (lf 3408215) (lf 548871) (lf 548871)) (node (lf 12148056197) (lf 1080980468466057300) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 13154312260) (lf 1630279) (lf 1630279)) (node (lf 1925347) (lf 8707800048277673082928) (lf 1925347) (lf 1925347))) (node (node (lf 6198790635083801870468) (lf 13086818315) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1360121175547961382) (lf 7822203199355556839452) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 62127843434569) (lf 7231970428395444469768) (lf 62127843434569) (lf 62127843434569)) (lf 7852564565)) (node (node (lf 14295474329) (lf 954870334661230632) (lf 14295474329) (lf 14295474329)) (node (lf 1564857) (lf 8412724196293774934056) (lf 1564857) (lf 1564857)) (node (lf 15034122392) (lf 108861046964236) (lf 15034122392) (lf 15034122392)) (lf 17114587327)) (node (node (lf 990895282651873420) (lf 123158389522528) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 103916399665309) (lf 738668407637180430) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510321745) (lf 8707655920994969059354) (lf 6510321745) (lf 6510321745)) (lf 3309861))) (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 8264843990133075312664) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 1062963869255565392) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980517101) (lf 114361826410556) (lf 16980517101) (lf 16980517101))) (node (node (lf 13758603405) (lf 131954482741360) (lf 13758603405) (lf 13758603405)) (node (lf 1369129474381430824) (lf 7822284264148849655836) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 5839167571) (lf 8707800026287440527368) (lf 5839167571) (lf 5839167571)) (lf 206716307161204)) (node (node (lf 10671546515) (lf 878304193998700596) (lf 10671546515) (lf 10671546515)) (node (lf 3825639465) (lf 8412580091001303466042) (lf 3825639465) (lf 3825639465)) (node (lf 16846119067) (lf 6493992582353198022670) (lf 16846119067) (lf 16846119067)) (lf 139654084690112)) (node (node (lf 86441664369572064459407374) (lf 83572548370456) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 1062947928685772826) (lf 4362592287) (lf 4362592287)) (node (lf 15772475619) (lf 8117504225823265783834) (lf 15772475619) (lf 15772475619)) (lf 3473717))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (node (lf 11879653513) (lf 8265006119719660945432) (lf 11879653513) (lf 11879653513)) (node (lf 1794255) (lf 15839158380) (lf 1794255) (lf 1794255)) (node (lf 1974481) (lf 8707863109667572662340) (lf 1974481) (lf 1974481))) (node (node (lf 79724190736521) (lf 1135014318682636312) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174686353) (lf 8265105201110486532124) (lf 16174686353) (lf 16174686353)) (node (lf 1745107) (lf 6493947545257412608012) (lf 1745107) (lf 1745107)) (lf 17114816699)) (node (node (lf 12416393353) (lf 107214866939962) (lf 12416393353) (lf 12416393353)) (node (lf 1531963) (lf 846751500763291656) (lf 1531963) (lf 1531963)) (node (lf 8265136760400524181660) (lf 103363622961166) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3326217)) (node (node (lf 4362330137) (lf 810734804009386014) (lf 4362330137) (lf 4362330137)) (node (lf 17114325151) (lf 16577232932) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 103365099356196) (lf 16443613413) (lf 16443613413)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 1941669) (lf 8855148809891132719132) (lf 1941669) (lf 1941669)) (node (lf 1695823) (lf 78074452492296) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 8707863116264642429008) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 878304192522305566) (lf 1204243) (lf 1204243)) (node (lf 11363716799950966136882) (lf 8264898036627138740254) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967038163) (lf 8707655913298387664908) (lf 14967038163) (lf 14967038163)) (lf 16980549869)) (node (node (lf 33537051025421) (lf 131954482479176) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 806229005090111500) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025195679) (lf 8707854072781503954958) (lf 123710025195679) (lf 123710025195679)) (lf 3424537)) (node (node (lf 1368227) (lf 864786795630952494) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 990895278289027123) (lf 581699) (lf 581699)) (node (lf 15504023721) (lf 8707863092075386617892) (lf 15504023721) (lf 15504023721)) (lf 3457353)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154452519) (lf 1026943870007279712) (lf 3154452519) (lf 3154452519)) (node (lf 98531217785703672605851654) (lf 990900781685899334) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930667) (lf 120958090969136) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 756688309946753158) (lf 107212988088350) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11879702695) (lf 8855220867485170778140) (lf 11879702695) (lf 11879702695)) (node (lf 1513271052884099144) (lf 7674728314962298044424) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16980549845)) (node (node (lf 810733705035399300) (lf 1135014319756378152) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1564851) (lf 8264952088618760306734) (lf 1564851) (lf 1564851)) (node (lf 8255152219) (lf 114358605185036) (lf 8255152219) (lf 8255152219)) (lf 17114833089)) (node (node (lf 6375596059) (lf 1144039662764933220) (lf 6375596059) (lf 6375596059)) (node (lf 12953559221) (lf 1112496869630050318) (lf 12953559221) (lf 12953559221)) (node (lf 15101321437) (lf 8117414153830718210074) (lf 15101321437) (lf 15101321437)) (lf 3457321))) (node (node (node (lf 2483134469) (lf 3506533) (lf 2483134469) (lf 2483134469)) (node (lf 10920724719606218145828) (lf 7084261376612771282968) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 647235) (lf 16577593424) (lf 647235) (lf 647235)) (node (lf 9298240007368016167116) (lf 7674737355146901635140) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961448981879698046982) (lf 878287699444989976) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11879702697) (lf 864776898415689756) (lf 11879702697) (lf 11879702697)) (node (lf 14698602707) (lf 120955406614536) (lf 14698602707) (lf 14698602707)) (lf 8523849851)) (node (node (lf 14429642887) (lf 1008913530995081268) (lf 14429642887) (lf 14429642887)) (node (lf 4362543129) (lf 1026926274868215872) (lf 4362543129) (lf 4362543129)) (node (lf 53332555767837) (lf 8191093037137563779086) (lf 53332555767837) (lf 53332555767837)) (lf 3227907)) (node (node (lf 122606218076303) (lf 783712106733486108) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228243487) (lf 792723697793630244) (lf 4228243487) (lf 4228243487)) (node (lf 59930162520101) (lf 8707854079378573721626) (lf 59930162520101) (lf 59930162520101)) (lf 3408183))) (node (node (node (lf 4764803079) (lf 3441009) (lf 4764803079) (lf 4764803079)) (node (lf 1532079) (lf 8855446045267516456984) (lf 1532079) (lf 1532079)) (node (lf 1925339) (lf 7231754255613330292744) (lf 1925339) (lf 1925339)) (node (lf 1007733) (lf 8191291226307494019142) (lf 1007733) (lf 1007733))) (node (node (lf 114908697059465) (lf 878304192388087836) (lf 114908697059465) (lf 114908697059465)) (node (lf 8855301943827497287824) (lf 1008892086491807772) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16443482325) (lf 7674539165976971395084) (lf 16443482325) (lf 16443482325)) (lf 68727732019261)) (node (node (lf 85232590957988797898440714) (lf 954870336271843392) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 94905178124558541550665754) (lf 891811141637423112) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976408625308) (lf 8191237152325639897102) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3260685)) (node (node (lf 6509797401) (lf 1008893187614048286) (lf 6509797401) (lf 6509797401)) (node (lf 4362575929) (lf 936845484885434416) (lf 4362575929) (lf 4362575929)) (node (lf 16443547813) (lf 107763145932836) (lf 16443547813) (lf 16443547813)) (lf 3547567))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 12685025445) (lf 6420223628153316507676) (lf 12685025445) (lf 12685025445)) (node (lf 6375989319) (lf 8707556831907562078216) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 122060555403356) (lf 2056403) (lf 2056403))) (node (node (lf 1237139) (lf 963877533244899358) (lf 1237139) (lf 1237139)) (node (lf 12685058213) (lf 1008893184392626206) (lf 12685058213) (lf 12685058213)) (node (lf 14430036119) (lf 8117414146134136815628) (lf 14430036119) (lf 14430036119)) (lf 16980484285)) (node (node (lf 6241361933) (lf 1008922877850550356) (lf 6241361933) (lf 6241361933)) (node (lf 35738221977629) (lf 882803942651101196) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699612319) (lf 129751902421006) (lf 140202699612319) (lf 140202699612319)) (lf 3244315)) (node (node (lf 55528894308389) (lf 1080962876280012852) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630403) (lf 12617932860) (lf 1630403) (lf 1630403)) (node (lf 131956832239784) (lf 7305793455477668479024) (lf 131956832239784) (lf 131956832239784)) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3293533) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 1144037460319125600) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575865442498) (lf 1062958371697426502) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1639371844329750628) (lf 7305793462074738245692) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 221195) (lf 107214867136570) (lf 221195) (lf 221195)) (node (lf 11745419407) (lf 7822257242551085383708) (lf 11745419407) (lf 11745419407)) (node (lf 132505178579089) (lf 107761266884616) (lf 132505178579089) (lf 132505178579089)) (lf 16443416757)) (node (node (lf 954862087519223940) (lf 878307492130979886) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1564823) (lf 95665565270062) (lf 1564823) (lf 1564823)) (node (lf 14967087323) (lf 8707863078881247084556) (lf 14967087323) (lf 14967087323)) (lf 16980517089)) (node (node (lf 6375596047) (lf 131954482544752) (lf 6375596047) (lf 6375596047)) (node (lf 139101174472861) (lf 806234503587856410) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101305041) (lf 8117450182627737239578) (lf 15101305041) (lf 15101305041)) (lf 3457327))) (node (node (node (lf 1122437) (lf 3457383) (lf 1122437) (lf 1122437)) (node (lf 11342766245) (lf 711652312061558808) (lf 11342766245) (lf 11342766245)) (node (lf 876611) (lf 14764703795) (lf 876611) (lf 876611)) (node (lf 202317723697200) (lf 108864805060676) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 96216999387271) (lf 107212584845336) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524493969) (lf 1134992876326420508) (lf 97318524493969) (lf 97318524493969)) (node (lf 51132995625029) (lf 6051171644292049518604) (lf 51132995625029) (lf 51132995625029)) (lf 8523833403)) (node (node (lf 3825410057) (lf 1135014320561684532) (lf 3825410057) (lf 3825410057)) (node (lf 8120639513) (lf 1135012667535720512) (lf 8120639513) (lf 8120639513)) (node (lf 12839366271999406669852) (lf 7305703364793423233038) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3547567)) (node (node (lf 855771350710796430) (lf 85771571232796) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 891811143516471332) (lf 12953575599) (lf 12953575599)) (node (lf 64328208785445) (lf 7231916400593078714404) (lf 64328208785445) (lf 64328208785445)) (lf 3359035))) (node (node (node (lf 4764917767) (lf 3424627) (lf 4764917767) (lf 4764917767)) (node (lf 12550791331) (lf 6420178592157042720796) (lf 12550791331) (lf 12550791331)) (node (lf 15906513101) (lf 76974940848136) (lf 15906513101) (lf 15906513101)) (node (lf 1007699) (lf 8707854103567829532742) (lf 1007699) (lf 1007699))) (node (node (lf 114910844559501) (lf 1008913529384468508) (lf 114910844559501) (lf 114910844559501)) (node (lf 417827) (lf 9298185919634883772444) (lf 417827) (lf 417827)) (node (lf 2007253) (lf 7231862344203410636812) (lf 2007253) (lf 2007253)) (lf 14020088513050675347516)) (node (node (lf 981871590655615122) (lf 1080971125838446656) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 138001394393243) (lf 990890333439754248) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690001951) (lf 8117459183229922230286) (lf 53332690001951) (lf 53332690001951)) (lf 3211535)) (node (node (lf 1297089471254331416) (lf 1144001176435408926) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12953575613) (lf 999895882286219312) (lf 12953575613) (lf 12953575613)) (node (lf 1892455) (lf 8707755005684329529380) (lf 1892455) (lf 1892455)) (lf 3260741))) (node (node (node (lf 9740205152082650513412) (lf 3539325) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15906250893) (lf 8264898035527627112476) (lf 15906250893) (lf 15906250893)) (node (lf 14966989007) (lf 8191093033839028895752) (lf 14966989007) (lf 14966989007)) (lf 2007157)) (node (node (lf 14161207443) (lf 1080971123556745246) (lf 14161207443) (lf 14161207443)) (node (lf 466995) (lf 783718698971414568) (lf 466995) (lf 466995)) (node (lf 15101255893) (lf 8117450174931155845132) (lf 15101255893) (lf 15101255893)) (lf 9335178535360133824700)) (node (node (lf 12684861595) (lf 1008923977362178134) (lf 12684861595) (lf 12684861595)) (node (lf 11658630518499585720348) (lf 1112503466565697548) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 9371954918371161194654) (lf 8117306067439661121562) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3178785)) (node (node (lf 10773348927598900822020) (lf 1026926277821235264) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55531042054213) (lf 936856486645727300) (lf 55531042054213) (lf 55531042054213)) (node (lf 16107995304) (lf 8707746005082144538672) (lf 16107995304) (lf 16107995304)) (lf 3260753))))) (node (node (node (node (node (lf 548869) (lf 3473749) (lf 548869) (lf 548869)) (node (lf 15369314469) (lf 131951059927112) (lf 15369314469) (lf 15369314469)) (node (lf 1026932878448541828) (lf 1062957276212330564) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726115) (lf 8707755012281399296048) (lf 15906726115) (lf 15906726115))) (node (node (lf 92918464454789) (lf 3473791) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 6862972507520915324956) (lf 1433647) (lf 1433647)) (node (lf 999913480378695822) (lf 8117360100739585015816) (lf 999913480378695822) (lf 999913480378695822)) (lf 8389566565)) (node (node (lf 14295670931) (lf 878304193193394216) (lf 14295670931) (lf 14295670931)) (node (lf 516135) (lf 864783492264230952) (lf 516135) (lf 516135)) (node (lf 123159665344664) (lf 8117459182130410602508) (lf 123159665344664) (lf 123159665344664)) (lf 14093884496544902398014)) (node (node (lf 14832345229) (lf 1144031966183538774) (lf 14832345229) (lf 14832345229)) (node (lf 12953559227) (lf 12013633548) (lf 12953559227) (lf 12953559227)) (node (lf 53332690051153) (lf 7305703371390492999706) (lf 53332690051153) (lf 53332690051153)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 15503515783) (lf 5829873772398985314328) (lf 15503515783) (lf 15503515783)) (node (lf 44535120453701) (lf 16577511494) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726117) (lf 8191246184813662093372) (lf 15906726117) (lf 15906726117))) (node (node (lf 1206980094170578948) (lf 123158389719136) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62125695688745) (lf 9297996768450533867548) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855446076609906966672) (lf 108860778528776) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2089207)) (node (node (lf 5838725143) (lf 1026927929101942830) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361316282518) (lf 1080962874132201524) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846151899) (lf 7231817309306648477710) (lf 16846151899) (lf 16846151899)) (lf 139654890127552)) (node (node (lf 52228882915343) (lf 810731505474502680) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564735) (lf 891811142845382682) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 8191246166121964421146) (lf 6913040483) (lf 6913040483)) (lf 3309873))) (node (node (node (lf 1351813) (lf 3195245) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 8264952076524132401176) (lf 12416524453) (lf 12416524453)) (node (lf 1794253) (lf 14899142750) (lf 1794253) (lf 1794253)) (node (lf 16175177905) (lf 8191345268403510935620) (lf 16175177905) (lf 16175177905))) (node (node (lf 927837190414786694) (lf 1035935126880305176) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879653521) (lf 954848890963263516) (lf 11879653521) (lf 11879653521)) (node (lf 1531287651155091524) (lf 8190993956846249820172) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 16980598971)) (node (node (lf 12416393353) (lf 1008913531397734458) (lf 12416393353) (lf 12416393353)) (node (lf 12953526425) (lf 806229004821676040) (lf 12953526425) (lf 12953526425)) (node (lf 123709890863261) (lf 96766553096206) (lf 123709890863261) (lf 123709890863261)) (lf 3178761)) (node (node (lf 2080612377) (lf 1134992877669023772) (lf 2080612377) (lf 2080612377)) (node (lf 17114325179) (lf 11006271524) (lf 17114325179) (lf 17114325179)) (node (lf 15369789637) (lf 7305757420083579682852) (lf 15369789637) (lf 15369789637)) (lf 3277117))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (node (lf 1941681) (lf 7895918118056491204636) (lf 1941681) (lf 1941681)) (node (lf 15906611405) (lf 7674485120582419595272) (lf 15906611405) (lf 15906611405)) (node (lf 2056437) (lf 8191345275000580702288) (lf 2056437) (lf 2056437))) (node (node (lf 936845489248256140) (lf 878294296917508126) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1466515) (lf 1144000075715772444) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 7305703363693911605260) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980599005)) (node (node (lf 1946378253) (lf 123158389325896) (lf 1946378253) (lf 1946378253)) (node (lf 1548349) (lf 12013600776) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424664186910) (lf 8707800029585975410702) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3391763)) (node (node (lf 11208532131) (lf 1008898685172187176) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305118384) (lf 16577331248) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 127008828350631) (lf 8191345250811324891172) (lf 127008828350631) (lf 127008828350631)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3424599) (lf 286739) (lf 286739)) (node (lf 15369412773) (lf 1135023663994601556) (lf 15369412773) (lf 15369412773)) (node (lf 56630687899719) (lf 16577495108) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056427) (lf 114361021104176) (lf 2056427) (lf 2056427))) (node (node (lf 684626317392527492) (lf 107212585435160) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1360121175547961358) (lf 7895990175650529263644) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 62128917192777) (lf 7305757404690416893960) (lf 62128917192777) (lf 62128917192777)) (lf 7852564533)) (node (node (lf 12147957893) (lf 1008913530189774888) (lf 12147957893) (lf 12147957893)) (node (lf 1515687) (lf 8855446054063609479208) (lf 1515687) (lf 1515687)) (node (lf 1794139) (lf 8117504218126684389388) (lf 1794139) (lf 1794139)) (lf 1148555360443547838)) (node (node (lf 1302559) (lf 1135030264486920288) (lf 1302559) (lf 1302559)) (node (lf 12685107357) (lf 738668412200583182) (lf 12685107357) (lf 12685107357)) (node (lf 1585320401457348688) (lf 96767358402586) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375401))) (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 702645112806801432) (lf 26940786647049) (lf 26940786647049)) (node (lf 1477224663142154308) (lf 13959299123) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 139104127590605) (lf 120958896275516) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918820095555379332) (lf 13087408248) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1369155862660497448) (lf 8265006121918684200988) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 6107603027) (lf 114358336749576) (lf 6107603027) (lf 6107603027)) (lf 1693419988264583224)) (node (node (lf 14429642899) (lf 878307492533633076) (lf 14429642899) (lf 14429642899)) (node (lf 3825639449) (lf 1080966172667084858) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675162) (lf 7231862345302922264590) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 138554573062336)) (node (node (lf 87421577519247) (lf 1134990678645768216) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523358271) (lf 10335182874) (lf 8523358271) (lf 8523358271)) (node (lf 8634112179769926238370) (lf 8191291202118238208026) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506485))) (node (node (node (lf 1006706695) (lf 3342701) (lf 1006706695) (lf 1006706695)) (node (lf 12416524425) (lf 864774699392434200) (lf 12416524425) (lf 12416524425)) (node (lf 1925327) (lf 15838666860) (lf 1925327) (lf 1925327)) (node (lf 1974449) (lf 122058944790596) (lf 1974449) (lf 1974449))) (node (node (lf 97316511015053) (lf 1144021517937393688) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751733905) (lf 9371909845535072895004) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510330785989) (lf 6936669403027247153164) (lf 121510330785989) (lf 121510330785989)) (lf 9372081034554964132026)) (node (node (lf 1269787) (lf 1135014320964337722) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 846775145363636232) (lf 34638710399003) (lf 34638710399003)) (node (lf 9298167940976811344028) (lf 7305793436785970806798) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3178765)) (node (node (lf 6509813785) (lf 837756401773658142) (lf 6509813785) (lf 6509813785)) (node (lf 1581121) (lf 846773490995847216) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 8117450188125295378468) (lf 15906676933) (lf 15906676933)) (lf 3408193))) (node (node (node (lf 13355901063) (lf 3473785) (lf 13355901063) (lf 13355901063)) (node (lf 1548429) (lf 711654511084814364) (lf 1548429) (lf 1548429)) (node (lf 5436465223) (lf 6051225685288554807304) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 122059750096976) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 878307491057238046) (lf 1812127763) (lf 1812127763)) (node (lf 11363716797751741530148) (lf 8264952079822667284510) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430134471) (lf 96766418878476) (lf 14430134471) (lf 14430134471)) (lf 16980549853)) (node (node (lf 51129237069837) (lf 13087211592) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504349) (lf 1112473779751305228) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025162911) (lf 120955809267726) (lf 123710025162911) (lf 123710025162911)) (lf 3490073)) (node (node (lf 1859747) (lf 1080959577745129518) (lf 1859747) (lf 1859747)) (node (lf 680003) (lf 990895284127760444) (lf 680003) (lf 680003)) (node (lf 16175128745) (lf 122056797306916) (lf 16175128745) (lf 16175128745)) (lf 3490121)))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 1106053) (lf 1106053)) (node (lf 6912548903) (lf 1080987065535823968) (lf 6912548903) (lf 6912548903)) (node (lf 98531217821732469624815622) (lf 1112510067527876678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792478821) (lf 8707863098672456384560) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 756688309946753156) (lf 107213659177000) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879702671) (lf 783712105122873372) (lf 11879702671) (lf 11879702671)) (node (lf 1513271053890756686) (lf 8117450172732132589576) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980549813)) (node (node (lf 954848893111255172) (lf 1144021519011135528) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1466535) (lf 864786790799114286) (lf 1466535) (lf 1466535)) (node (lf 6241869851) (lf 8191345237617185357836) (lf 6241869851) (lf 6241869851)) (lf 17114734817)) (node (node (lf 2080563215) (lf 1080990367493259366) (lf 2080563215) (lf 2080563215)) (node (lf 106115557138589) (lf 9529876494) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101321425) (lf 103364428267546) (lf 15101321425) (lf 15101321425)) (lf 3506473))) (node (node (node (lf 4630618117) (lf 3359079) (lf 4630618117) (lf 4630618117)) (node (lf 10920688686960707141640) (lf 711652308840333336) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 745551) (lf 999920075568562268) (lf 745551) (lf 745551)) (node (lf 1974385) (lf 8117459212916736180292) (lf 1974385) (lf 1974385))) (node (node (lf 9961593097067773902854) (lf 878288798956634136) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12953460911) (lf 954848888547246108) (lf 12953460911) (lf 12953460911)) (node (lf 14430134419) (lf 8707863076682223829000) (lf 14430134419) (lf 14430134419)) (lf 8389615723)) (node (node (lf 7895918115861830975622) (lf 1026927929504596020) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120705081) (lf 1035933474257174592) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 8707601871202370748430) (lf 68725987057693) (lf 68725987057693)) (lf 3252619)) (node (node (lf 122608365592731) (lf 810733704497758236) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341871) (lf 846766893926080548) (lf 8523341871) (lf 8523341871)) (node (lf 55531981545509) (lf 120956614574106) (lf 55531981545509) (lf 55531981545509)) (lf 3424567))) (node (node (node (lf 1543626759) (lf 3457393) (lf 1543626759) (lf 1543626759)) (node (lf 1925295) (lf 1008889887468552216) (lf 1925295) (lf 1925295)) (node (lf 1053962173398220994) (lf 7305541231908302716936) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 958547) (lf 8707800060372300988486) (lf 958547) (lf 958547))) (node (node (lf 114910844559503) (lf 878307490923020316) (lf 114910844559503) (lf 114910844559503)) (node (lf 1466419) (lf 9298167905236374257692) (lf 1466419) (lf 1466419)) (node (lf 1810645) (lf 8117261023746805940236) (lf 1810645) (lf 1810645)) (lf 68727329366109)) (node (node (lf 102815008792731) (lf 1008913531800387648) (lf 102815008792731) (lf 102815008792731)) (node (lf 11585104751532957909018) (lf 1112497968739041288) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 8707745986390446866446) (lf 1826911) (lf 1826911)) (lf 3293453)) (node (node (lf 6510092317) (lf 1026907586123563038) (lf 6510092317) (lf 6510092317)) (node (lf 4362575921) (lf 1112503468981616688) (lf 4362575921) (lf 4362575921)) (node (lf 15369543845) (lf 7674737337554715590692) (lf 15369543845) (lf 15369543845)) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879620749) (lf 6862945485923151052828) (lf 11879620749) (lf 11879620749)) (node (lf 5302181903) (lf 84671522357256) (lf 5302181903) (lf 5302181903)) (node (lf 2056371) (lf 129757136912476) (lf 2056371) (lf 2056371))) (node (node (lf 1269907) (lf 1008913529518686238) (lf 1269907) (lf 1269907)) (node (lf 16443220149) (lf 1080950779504295966) (lf 16443220149) (lf 16443220149)) (node (lf 122609976631495) (lf 103363488743436) (lf 122609976631495) (lf 122609976631495)) (lf 16980353213)) (node (node (lf 6241624093) (lf 116561319755860) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311925) (lf 891811141905858572) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699579551) (lf 6493992588950267789338) (lf 140202699579551) (lf 140202699579551)) (lf 3277083)) (node (node (lf 10773132748219717271556) (lf 864793392700719162) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1728707) (lf 891820490371940420) (lf 1728707) (lf 1728707)) (node (lf 131956832239784) (lf 7674728336952530599984) (lf 131956832239784) (lf 131956832239784)) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3342685) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 1080989264559079524) (lf 11745419427) (lf 11745419427)) (node (lf 963883583311200390) (lf 1112518863621029958) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1639378441600868458) (lf 8117450201319434911804) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1155085) (lf 107215269789760) (lf 1155085) (lf 1155085)) (node (lf 12819226767) (lf 8264979100320919928860) (lf 12819226767) (lf 12819226767)) (node (lf 132506252353681) (lf 7674737322161552801800) (lf 132506252353681) (lf 132506252353681)) (lf 991351)) (node (node (lf 954862087519273092) (lf 107214061240366) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 2023615) (lf 8855446057362144362542) (lf 2023615) (lf 2023615)) (node (lf 14832853203) (lf 122055186694156) (lf 14832853203) (lf 14832853203)) (lf 16980517057)) (node (node (lf 6375858207) (lf 1135039060579942512) (lf 6375858207) (lf 6375858207)) (node (lf 12685058205) (lf 792718200235491354) (lf 12685058205) (lf 12685058205)) (node (lf 1843421) (lf 8707745992987516633114) (lf 1843421) (lf 1843421)) (lf 3178801))) (node (node (node (lf 11074084997) (lf 3506535) (lf 11074084997) (lf 11074084997)) (node (lf 11879653543) (lf 8264898033328603856920) (lf 11879653543) (lf 11879653543)) (node (lf 876635) (lf 14765416540) (lf 876635) (lf 876635)) (node (lf 202317723467824) (lf 8117504248913009967172) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 96217938927759) (lf 954870333587488792) (lf 96217938927759) (lf 96217938927759)) (node (lf 132503030849705) (lf 1144000075715379228) (lf 132503030849705) (lf 132503030849705)) (node (lf 64327672045637) (lf 6493893502061884063756) (lf 64327672045637) (lf 64327672045637)) (lf 8255266875)) (node (node (lf 1261038683667218440) (lf 1144021519816441908) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953526453) (lf 1080987063388209224) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861148) (lf 7674638246268285353998) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3358983)) (node (node (lf 999886538786652302) (lf 954848892573876252) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 1112497970618089508) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418382426180) (lf 7305703376888051138596) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3440955))) (node (node (node (lf 79187223900077411688054791) (lf 3473779) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 128655344124066) (lf 6862900449926877265948) (lf 128655344124066) (lf 128655344124066)) (node (lf 14027432077) (lf 6051171642093026263048) (lf 14027432077) (lf 14027432077)) (node (lf 811091) (lf 120959567364166) (lf 811091) (lf 811091))) (node (node (lf 114910844559497) (lf 1026927927893983260) (lf 114910844559497) (lf 114910844559497)) (node (lf 417811) (lf 9371972895929856196636) (lf 417811) (lf 417811)) (node (lf 134705007206597) (lf 7305649320498383061004) (lf 134705007206597) (lf 134705007206597)) (lf 14020088513050675216444)) (node (node (lf 981886983952629915) (lf 107215269593152) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325083) (lf 1112510063367127048) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701855) (lf 8191246159524894654478) (lf 69825498701855) (lf 69825498701855)) (lf 3244303)) (node (node (lf 1297089473536049180) (lf 783718703803252776) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12953575601) (lf 1112511165563125808) (lf 12953575601) (lf 12953575601)) (node (lf 1612353544697692198) (lf 108862657576996) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3293509))) (node (node (node (lf 9740205152083657170950) (lf 3359103) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12684927117) (lf 8855193845887406506012) (lf 12684927117) (lf 12684927117)) (node (lf 14027448463) (lf 8707601867903835865096) (lf 14027448463) (lf 14027448463)) (lf 8389599349)) (node (node (lf 14161240211) (lf 107212987891742) (lf 14161240211) (lf 14161240211)) (node (lf 466983) (lf 8264925063722461151272) (lf 466983) (lf 466983)) (node (lf 14430150809) (lf 8191237151226128269324) (lf 14430150809) (lf 14430150809)) (lf 2089087)) (node (node (lf 14832345243) (lf 1026938375871692886) (lf 14832345243) (lf 14832345243)) (node (lf 11658900736126696767540) (lf 990890333708189708) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 9371954918371161129118) (lf 8191093043734633545754) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211553)) (node (node (lf 10773348927599102173188) (lf 1080969473349779520) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 11953868501719538221060) (lf 1112503470323793988) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925227) (lf 107763951239216) (lf 1925227) (lf 1925227)) (lf 3293521))))))
set_option maxRecDepth 524288 in
private def p34802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c114843b086a3e3401780a5183e306c6ee87570eb220943e587c90fc20e141c082e9069a084412f85b10b9217542eb84550c1e19ec71d84031f1312ec27684b89f0b1f2c3ac4e27887211cc7138d611a96187c239884b10a2206c7d28d5d109a20943ab8f21198611c47c78d5e9e4310ec7c44e279f3a063c23884391f0a389c71481b50c3e364c425885110363ed46478f2119e600ec0668fb302ca05ac05784691c493c8621d843702ce3c827dac4390c3e212c428881b08e2389c7c68cf31f6605ac7da4fb388e2389c7d98fb59f1e38927d9c4370b1a14fa7c7c51d08d2061c2ca8fa29f0b11c4236843b1f1e3e141eb8847109a21dc41287a10eae0ac41438fb31946018406380cd1f1234227d9cf8f08e23e141eb884710ee1e841598e611f1a08bc684826b1bb53ec642887809f5f21dc14387a105613eb60b9816919a53da67b4825e9f1f3e740c781b51f1d3eae43b88189f47135c2a64f8f887610e421b8e651f4636ac30f83d702d23c8442288471a1a21d443b87710efe05440ed80ed0272061c0218f8e9f3b11cc7ce8d629f4b10dc7d24f9d9f3a38aa7d4c83b10da22127cfce651f1a34327cec46d1f3a3e5c7cf8ca69f4f11c47314fa58b1a3e527d1c439086e399472f861f0b1a05dc7d0c84b1d7e14fa7cfcf9d07ae10e4732861f108e21dc3d082b3045e09ac6ef4f9d89120a8c23683d71f1621dc3d082b1050e3e6e0648f99819601840754f8b8872211c30f8f8a9eff14747bf4f9780c203340624f9582ee14fa7c9c3f308ca01142eb84069f2303dc5824f8f89ae045a7c6c02f1ea53e2e685843b0ea23e260b980a49f0f03dc294815c9f0b10e430f8e609f071d4442384390c3e32946858f81805e028a7bfc5910afd3d4e21c8f529e9f122c21d84350b0a15442a78f4f09763d127bec44708863dee35586a70af13de621d8437088a05440768f7783d200aa7b9c02f00f93dbe1ad815e9e9f3d3c7b7858d1ee53dd630f8e64872f045c1cb811a9ee711847b8c46f1cbd3dbe7a7846f1c793db637b8f6a8eef21443bb4f6b89ae06242a74f6983d20a127b1c1e904bd3d3e7a784730b1a3d8a7b3c04101251bc637486f10cf53d9603384209ec711142218f6300da3b427b1cd5908c235ba790c845109a21d441287710eae3c827a9cf5301453d3e7a78f469ec3136c08b4f5f8db205e47aec61f1d3202927adc61f1eb33cf440e4f57888a3d5617382e500553d4e74c861e9ea308bc0fb4f4f88e216342308e749e9b04e40ec809304520aca7a5c4d70a0d3d2641287a69e8f11c47274f45806e3c627a1c24f028e024a78ec04908c23c727a0c4671d7139ee10b8e7a9e7f163424c4f3d904a21322c0c04b081115f62c0844d0af93cee22784550af53ce602084089e6f1ad4381c6a10e051d6e3ad88750e8d3cd632684a68feb1fd42204f338fb21fe2798c0370146124c797c7590f962002781c8650e9521fe781887e9e5b21dc42347b38f660bb2795c16b06ab0b6c1aa4f2986220c340de4f27910221fa792c519034e0542791cf1701453c86050800302a13c7e3ae87d990ee1f6278ec4d308093c6e74e874e9e3302841ff8f178eb21f2c3f04f158fce21943af4f138d4639ea788c149011d1ef644087bc9e1f171433d4ef39de60bb2786c4f10af53c2e264867a9deb1a7c1988ef49e13052408d4f07846a3a9e1848ea70f1d1ec610a8f008e7b1cf43d842ed85b20bb2782c87b10093bee77d813e9e0722044334f0186763be634f8ef89dff3bdc11d479590b21e5277ec7d110d721b44354efb8e7621c277cc23b0d5e3bde3ca885910dd3bd635782eb1de71eac4344ef1879a06f20e1c4d7023906fe0df831d03853bbe0ee87511ddb21dc3bf47d38e7a1f4a775c59d0a991db6436876c9dd3204441ec85910791dae43d876a9dcf202c3b447b38f9e1eae43d87aa8e831d043d983088f2721b43c94837910220da42bc85910ad1dbe2138b548e771cec3b74ee585c61a9c366867a85f70b8417d4ee38292024a770c6b906a70b6c1a94edf906e22043c7480b9102202a76ecc5918aa109c62b4b058a460572580ca7916020dbc5824edb8d2a1bf276cc0f702b93b5e02280ae9dab010c0574ed387ca0f7c1934ed189e2107a767c8491d9b21943ed44eb8d4a13aa765c4690086061c0574e8f808a3a3a3cec79b10da1eda210c3f508410a4635083b70e0a0a4444388590f393b2601a80a3055e3b1e3a888770f413b1606280c70122023c09983c91d870d24749473781461d4c39b87db08013b063aa8ebf90a2206a75ec3eb0b76100275dc3eb0b7600e42004eb98c16115a75bc7df1d6b20943c64e97806a3a5c051c09901453ace01c822f08523ac602a807c9d5f026c05c4ead852e031a755c4e70cc62034754c87b10b51f8e43a87e29d4f22043d94ea580b602e2751c24901213a863a78e9f90ea1d6a74ec8750ee13a6e3b988770eb93a6642688250ead3a5e0fd87530f1321943c444ab88fe031a254c4a9088612aa74ac5330d121b7a414c82b1051042625684e682030404084802a9d271aa410e83269d230f1c366836484170804105802a9d1f11942034e8d8d4e3a2e11285e89d1308641464e8789f604ac2864e858b4e1702741c2c71d0302ac1424e7f849608fc1934e7d86560da41ed4e7b8b4e177a356c69f0d59) (ReplayFast.packedGroup 6 0x10ec21c8da71a0a38d405283d70eae1d444128877109a1e9c3bf861d056216ec1438c651bad369e030846d087610e42388d091c720f5c05287570ea2209443b884d0f4e1dfc30e82b10b760a1c6ed8c65819600fc0c78c64900b3e9c72c476b82ca0a8c07380eb00c201d42308531016611b421d8437086a369c72b8d0b1c760f5c05287570e9e1d44412887510ee1e9c3b8877f05620acc14380cb031e06d40ed81df1b520ce424581511e8a03bc0788689098604fc3b588049b4f05946aec46118ad31960ed8f4d03bd315e15180e701d6018423684391a1a38f41eb8f210eae1d3c4128875109a1e9c3b8861d056216ec1438ddf019600fc0c781b51ef236aa059c0b31c551e8e09c811682bf14a40af437f83de097a059c0b302ca369c713837f1f7a1e8a1bfc0b307ae369c713843906fe036c1358e231eea0aca1bfc3d706fd1e0622b825387f219ea059c43918ae369c6328e2704a63d741eb8d5d0166396422f846d0f013dd6653822f1bbd35762368439086e356c6b0845f0c3e212c428881b1d96128c6ae85850a7d31966d382531c4e10e41eb8e5901b63d7463280b31f06315c1eb84390efe076c732861f109621443e3838505d204e46d580f71ee93e0e21c8c5707ae10ec21c84370efe076c09c8e650c3e2114425887510a21dc43e38151070a03b41748f75808634c6055811498cb10e46b08c650c3e211c43b87a1056608bc1358d309ebb0f5c21c8f5c9b4f369c0b98d0c9b4f10ec21c8e650c3e21344128757014a34323d1c1770f451f1643b87c49b470d1c1f34c9f85d207fa3edc2f302351e8e7658e52895710ec21c8e651a1a3d7c72f42539c561f6c713825302ca0f5c7df837f82ee059421c8e571f76394c30f804301ee148c425816110a20d343e3837f05d2070a129ce270fb6094c21c83d70f46063c6d18c9f18ae117c068877f0f42077c15882870956005c0578da70b1236ac0c08e5e9b4f05ec6d34c9f8fb6389c3d1818f0872327c7ba4da387ae10e472a8e570c3e211c64f88771b461dfc0ef85850b12394c23481810a463e8a3d1c3d71c4e1f6c23684390f46034406482871ebb0ac4711c7a118af21dc4238f748f471e8c23684391cae3ee430f47db9c5610e43ed816507ae3eb40b981771a16341c30f80f70a46211c425816110ee21441a687a10f8e0dfc15982e9038600f40238c57045e337a669c3f31e391f6e129843907ae388c0c787db1eba3dd41eb846d108e21dc3bf87a103b6077c15882b3050e334c03080c69ebb0f5c711818f029e3ecc68647db9c4e3d7412983d71c46063c21c87db01aa3e0c43b877f0f42076c0ef82b319a6187c7cf8ca499a704e41eb843b1096213442888250f8e1d5c1c280a505d234246698c570b1208bc6838cdf008e03dc0bf81149ebb10ec21c8e571eba34123edce270872053c7c5818f1f66341468580d50fb6187a7c5c3d71c4711b421c8f8b10ee1e841588287019601847ba87db887621344128757014a3e7c62b42539c4e1f6c12981651f6a3efc7114fb584a605943ed8e271f6a06d47dd8fbf81a23ef622f8ed49f7705a46d14fb584a605943ed8e2708da05a40bb8fb501a2117c7dbc0c5002e02ba7dacda31f22394a129c2530fb6389c711874b88be03442368fb484a71f6c713846d08721d2c0c781bb036a06e41eb82531b52368c30f80d108be211c43b87818efe3eda129c3d71c4e10ec21c8437193e187c60f8c1b1cae034422f826b1bba3eec6528061007612ac143829d04a60ac419387a10f4a21dc42887730f0205440ed80ed027200ac0468345113d3eee236822f05661e9442887811f6f3eec0ef4c9f87ae11b421d8437108a211c425887510ee21443b8877f0f421f1c40d815103b60ac4159838501da04e414382e91f6e08bc64f80c7002e0184765811b194212ec2a04c9f819a034464f4fb788da3edc06880c7002e10dc765811b097615041358dd89f77161479a474b8fb60f5c713874b0f453ebe29481628f4711b47cb8439193e3294068861f01923ebc423474b88da10e421b8fb90c3e395c068845f018a032400f80170046013414382b10f421e8c43b88650f8a20643a5838505d209ac12b8ddd08ae08bc018851d00f2397409c85410976046a7dcc84710ee1e8415882b3050e08bc06480d11f6f09ac6eb4fb58c9a166c25347db8fb605947d28cf302ce05d46c98e25036a3e427d2cfa5036a3eb27d2c1651f0e3eb23edc43b08721f6c7148f5d19e51f6e713843b087210dc1eb87db031e06d47d98d0519a6342c30f8845108e212c43a887710a21dc43bf87a10f8e05440ed82b105660e14076828705d23e947da8c569f4b04e41178fa519bd3ece1eb8e27087610e421b80a50eae1d3c3a8882510ea21dc42687a70f921dc43bf861f05620acc1c281db1cae36a414382e902a203b47d98ca51f6b018406a84aa9f6704e41178ddd1f4b011c08a8f9d8236135c0c64f8990a21f1a3edc46d087610e47c588770f420f5c1588287019601843ed8c571eba32923edc46d1f1621dc3d082b1050e032c0118021002e007c1598229087210d41178f9d16ee2de46858cdf0c3e2124425886510a21f6c3e3838507020ba41a682110b6217242ea85d704be33e422a860f0066100c7c4867a9f3b3e2c43b87a1056608bc23682b1050e032c0118021002e)) (q (ReplayFast.packedGroup 6 0x206c42887dc998f057462bc01f0189211636c861e84af095c22b479d853e0c9a040c48b016611dc23a846d08721e7462b80811ad635c436c81770c3e313c4268585104a1d5c7d68845198d02062458081016611d43ce8c571eb90236030803d01193d7621d84391cea39e47af8d1e98af122c2ce8c5686cb0b8c1e28364998b0efc1f383110381315e7cf848a8f3b122c059847708da1e742cd8c5719893c860b9816902ee335a662c165198a3c847ae81771add3d7622f80d1036a3eda790c16902ee36da662c17302ee346a62bc16508b614742a8854d0d2a147422d816502e605a462b8b99173634ac07b84d102c21b1c7da4c578a3a331462b8cd8998b03447654c57836a3b62627c439086e1b646624c4185c60d92423c3f308b210123cec48b0166315c7e084770f3a117c236859b1e99211622f8f4c8f8f0ba408d479d831e1e746258d751a42313c0da8fbe8f3b063c21d84390f3a06d47ae8cca8f3b0f5c21d8439086e06343ce86d90c3e2114423884b109a21d443b8851104a1dc43bf87c710361d5c1c285411f5a0ba425d8cd902a203b479081188f3b310461e8d1b0f3a36da7dfc79d1b75315e24580b308ee11b421c84371f82315c22f874b1aea35bc36c861f1096214440d853f0b0a3d327c3c3d70561315e7e080b308ee10ec21c8c57199635d47aecf5f1add315e7e0848b016611b421d8f5d18ae39dc6908cbb07ae02943ab88250f4e1f2415882b3050e08a411780cb1be2005c010806b1f7e166c7c34fbf98a20e141748fc29f0f11b43268fb31ca210a47c34c579f82122c7df859b18ad3efe2368f5d0872187c7df884710962e2c62e887710a20f5c3d087c705620acc1c28287045208bc17480cb19c6005c010806b1f87193410885fb0b9217a262bc46d1eba10ec21c86d91a3632d41eb80a50eae209442687a70f92187415882b30b620a1c114822f019637ac00b80210c9a315c2504fc18916164c7cf4fbf8872187c42688250eae3eb27ddc60f0cf520ee436883a9f4312c433d4c2d8b221542245c0b3091630b2662cfa10c3d30b62378e2c90b7216c331448b816611d4237848b1cdd30a621d84371859122e059848b08de39c2245cc29091602cc23b846f198a35a26d6c04302f603dc08e4cc5998a11bc0da8fbb02d205dc6d64fbb998a06d40c783d708de10ec21c84371cd636cc36c861f108a211c425887510ee21443b8877f0f8e206c0a883850a82010c07682e90976046c790c13903b5331623b846f1ad211bc2368f9707ae10e47358caf0db2187c42388770f420acc117826b1bc930a624580b308ea11bc21d84391852399c6888f5f1cd930a624580b308ee11bc21d8439185233146b28f5f1acd30a6059846f08ee0f5c151846d185202cc237848b087610e47358f5f1a29122e2cf848a9b6305a466a4c2d8702054c3e1ce9d0f8530a66148c2d1a263c843ab88250f4e0ac41438f9b031e06d43ce8db09f5b10ec052448b816611bc2458e708f3b05a41eb843b086e3c843ab874f0ea2209443a88770f4e1dc43bf82b1056605440a981db042a0ec4077833906121e74149448b8166122c7c78fac9f7315342688fb59eea19ea245c0b30872122c30f884d104a1d5c255c46f1e423452245c48b0da202cc2558fad88ea11bc737448b81663eb4368847508de39bc28e848a9f5b11bc68a846108de10e472283d702e63c843ab8825109a1e9c3e4861d05620acc2d885bb050e08a47d68de49f0f00dc0518f171e6902062d180809e6b10d41ff8533167d31960da8f8685e7211c43b87f8816702cc715408188be11b479a407f8102000403f40b39cca02cc1798c649f67193422c84a09f5b07a40238c569e3300dc21d84350aa2152c0b284bb1e310bce179859d1f3e0bca7d2c4e11f470fcc024840a9f3f116c2368f4c9f171d547d881e29f07036c2514f3581a23cd2407c86d101d3de60f482109eeb0fe430684569e9f183c7a74f5d80c203540624f4f8c1a19ea7a6c64d094112ae234851d095538d603080cd018d0bce05982f31cca319636c8e5e85e70bcc63280b29c4f03347654e2380c200ec066809098cb11a436881870b3e31926ebc8010f071f2c3c14da78a3a11a42ca84ab830e1542179c2f3095535761eb81de9a0b13842aa4c6589ae155262bc44904220ba41be834d04bd0bce17988048ed70cfc1f3454787e6010420342f381660bcc368851d0b2a122e26b854a85e70bcc2398e5885e720143b58461054611b421d84390a8e122c6098e571a0a38d46ad80a507ae1d5c412884d0f4e187415882b30b6216ec14382291bae032406381bb0372005c010806b05e60842245c547091639922a3cfa502e6330a245c54713860f5c4dd87231382122c4de45479ac6151c7be846107ae315a179c2e1064e0bcc1424c5788da10ec21c8d0d184638f40528757104a21343d3861d05620acc2d885bb050e08a46ef80c9018e06ec0dc8017004201ac10882f3064d1dae23082a301ce03ac3b58c571cae34140b98c6498af11c46848e6102e6369a3b5c2a301ce11847d2876b18ae395a3b5c2a301ce3e943b580eb00c2111c05986d108da10ec6ae8d0b07ae02947a787570ea2209443b87a70efe0ac40ef8287031e032a6aec2a301ce3e946ae476b88c205943b58c651cae11c47304c658546039c075806108da) (ReplayFast.packedGroup 6 0x20ca3f6c8590fd920c643d885a81e721ec079482590f621e2410c87b10611816440860480bf220402f479991021e623e4c8250f911cd643287348fcf21943f3476790ea1d9a398c8750e611fce43a88208cc7218c33147f190c2198a3dcc85d0cc51ede42f86628c0b210430247b590861812220c7f308811d9e3f8844086131ee418447458f6e0c2239fc7b5061103ce3b380f280bf1cfc02f47438e86017a399c74500bd005639980148e731ce400a47358e6a0052398c73100293a9623b809b1d493c761f98f389e0f0edc79b458187e61602212c3f5084910761fa841c8e1f1a9c38744b987ee12e2202c3f308093a2e3548e8a8bd31aa42f4442387ea108a20fc3f5083d16be1fc85ae88170fcc205440987e61022203c3f3080d13ee35584fa9d1f0fcc7474ead80da120c7564edf804a09640b04ecf8fb21d22754c5e30cf510d629084349b630fd478e4da7807e3dda663c4811e1930a6221844d0a990a6614c8326935f04e4283482d8b8e174c33d40b980b6026c1f687490eba1f9403d807d016e02e42098125076a0854416484f806e16ec39b484d80c621323b8c0990ee121360328326905b3dcc03d83391e0d0a3618487b710da1e6c14648059dbe08d23d3cecf0c391e3601d80ae8143109c01b80a109291dc601787708e9b1f2c3a64771812e02863fc88510141025e2158494812b025400b80968eb30fcc23084d3009610123a8c6d90a7d023602a8f72810302340408e2c81670c243318ea90f690206040846f0c7238a2046c081011a02cc12b4573848e0c9a255c6930df910ee0d78326886b147c33d4257900a11d473740b388de11c431c8e60815b20941a687c9070102367e0808d086a020431b8437016639ac738817707ae1b6421d8257031e02b42c28fbe8917093c19340ad810206ec61a863705463e342ba8c31186a0a8c2368fbd138e3edc0568f7484af0f5c7358e710db205dc2368599018a01a40358017003e03246188c35053e0c9c24582570e5a15fc1a3833f0a4e3b6c08d42578b3211b4062802301921c2476d87150ae626ec05682568917286c50089db068e073c4d7443b9ce239ac36c8177186218dc2368439086e12ac3ab8759104a1f2c426881f0c4214fc2a085b10b0a12ec7bc8061018a14342fe85f3037606e40a68e92869f05cc6d8408d9eba3f0421a808108da39c4046816502d2331c6d9408d87ae16542ab884f031e06d46d9878d18520d3c76583d708da10ec21b84ab0eae1d3c3a8882510ea21dc3d387710e921dfc0a881db03be000c0778139091632bc030808d1e6a031a3c6c84f036a36cc0c785950aae186476583d7087610dc25587570e9e1d44412887510ee1e343b887490efe054c0a881db03be0dc41a7800f000603bc09c81fd1bca122c65782490119122e6178c330a6204f4245858f045a20b43ddc3090faa1eea427c3d70a3a18dc23680c9018a0a1c0118f7f109e12ac2348256909f1d5c3ac88250f961e9c6d3884e9eff11b47bf80c9079603140348c31186a01ac19385950c6e1b447d6872e9ef310ec21c84371cd639c468a8caf0db2029401787570eb21d4441287cb10ee21343e4881f0e9218842a085b109763f0c11482ab045e0e146f282e9008e3de27e1c05500f204e42864fc1810211bc0594fbf83be206429f477390ee1dca7cfc34507cd10d62cc8f5d08de020473884351cd605dc1eb86d9186230d431b82a31f3e063c0dd81b5017e36cc614834d06fe3edc7de8f8d9f1a1cb27dec5770e123b6c2824fb78e5e1c941f385770e120d1c28384cd09ba19ea1bfc60d06fd3e7e7ae846f086a020461a86371f3e149c7db86fd0cd21a4c2fe85f3043a17a22b9cc31186a11b42b9870d0a0e052c0a18fb9864e01ac14e80ca9ddb078c40cceed10313ede2378c350c6e0a8c397872507823e327d6c34519e93e7e2378081186218dc236857f0af61c343848f9f0dfa3b6c34984f31d8714342fe8ec30be53e7e2378c350c6e0a8c3978f8d87ce0d141878cf58bfa17ec2d585e8909f10e44278cf49ebb02cc0404f35850e369e11482ac9b2b1b4467ac6210e9716c42fe448b80aa01f403c842902723914269850c886b10d404080b308de30d4618859508d214742368da70dde1b9c0c38fb8886b0a8c04080b308de34541eb817319a61654722846f1ce23454075843b087202943ab8759104a1f2c42687c90fc210d41c2862105d216c42dd8de5007e09247bc4435806e18dc21a86d10c32100c25d872f0e4a1434386814d07cd02ce73286391cb1020604080b308ee353404080b308ea38c43a581650102122c2368cf51f7a3652663c529036a331a6cacf5d08b6164c2514cf589161d2c04080d11e6a3d72667cd95199e05ac67a4d9582ce05d46ca4f5d99ee05d47174f3589160354068874b02ca020422d851d0b2615443688e3319ee3e34649474b810202cc23a874b1c6135ae3a4885190ee1d422d0c5a109411d2e245874b10a202042458d6b01653c662cb84a09d230fcc02584069ad711b421c8e3319ee38bc7d687570eb220943e5884d0fc2187c2cd8f4d08b2388401b864d1e6a10a425480d519252146059848b010214742c9845b08da10e47198cf71f5a1d5c412884d0c3e1b444288c9301aa128a428c54b1ad610a44284d6b8a963c64428c4e11c41206e1718e908fbb))) (q (q (ReplayFast.packedGroup 6 0x3f243fb50fb8b1a064c23990f7092543e63b28800a1ef1fdc74f8ec4a1eb064c05b50f38b1a124a079c74d1001005600a80f30e7d43c6379854aa1df1f9c3fd50ed9e5e029a875c4850af53a6674c80a2a1d33cbc05150e78a2e11023cfce9f0f3d43967a482b2a1c7179419350e19d3e42f286fc01f0125437629481c4a15f03dc85750db88ca3f4286cc7d907fd435e3b287f49e3f00cc23b84291d8a3c7c20040c1889a030476c50b58d3642d286ac14b022d434e20087df0fc23ad43a681fb21a3002c03e50c7885200cc86350cf8d8e3102866c13902353ade75b81faa1971d3403e50c98b32141a863ceb30b763b3a84ac5272129431629385250b95430e02184651f7943062938456a17f00e42dd8402a17b016c23b80b6a17713d420f50b780660ffc85b807aa173166428550b789761e8a85ac20f05f53e5e7cb83c91c6942ce2b290b189c6107a857cedf005542b624180670842218c20f50ab80ce4282854c3310d5d05360a6879ca14f060429184570b3e42962a8854d0d2a1b0c33d50a380da42861fa882aa13f0f140b0509d89e2141284dc8250db9412e0ce85892095172e2e585d90cf542667eb903b212f1d9440f50958c1e115a849c1931d8942460228465211f134c202508d8b22152a845c22905d207da245c241091540fe0a6903e8f031bac80c8780a11307a41af825ea10f14747a04299818a0a64063508587fa2562841c15704bd3b8e1248ee28f3b0a743ce5081837206ec193507f89c6104214cc3c905313f5e2c48fd6a0fb05fc07b8160a0f7214477a44f989f212e283cc0f920ef13dc25c507585d207f264fc13900ee327a839c5d70b0141c611485fc8cc71f04331506f832a41b628c8150a0d7161428650698b3e152a3edc14b0fb5419e2f485f4a0cb01a40358326a0c70d7c0b1443b836610ea3f8c8090fe1418680c8456900f12b42d384c30b8220cc403505f842e2014420505d895a139c2618f051019416e2318fd0a0b3023c82a8092a0af13c4240852920ad20562318fbc8f771eec40a84e70212144c29e50578b3215ea7e3c51703263f1c0a85055849a039a829c147109941460a58143064d413e09e904d8f762052825d03b03ba41267d88760a08f173c7d14e7b829239ea822c24d208700f4771504182fe39ea81fc141064d40f60388326a07711e40ce80b6a07303dc81ac03d09ae40d281bc03d206b052408b503389da12e2818c05b08ee064c0b3902f816e3a84053502d8bba17e2268c4d1097140ae027807aa05340740535027882a3c5405b50258bca108a811c1ef0b5d408680d8ea4a03f045434e8116a03b3c5c200501b8eba214405150198c12181c33d5017822a045c80ac69d05f5404e368853a993f327c08c411f823e07da808c6090c0e3f6a807c4350cf6182422b500d87e6118c22b500b8a5a0d8c0b050099cfe17ea7b0c0491ec1401e23185cf0092101a7f9c4791fe507ae0f585e30b5d3fe61178ff9011940162e882450bf9047e1748119823e006408c50039f0235ac7b950018a5619ea7ffc055005e1d3c3a987e31e063b3420a808d08020ffc2d382170bbe1a347fec839104217027facff5014d3fee7598ff99ad63e027fbc8511f013fd63a98f0300f53fce0d380b69fe31adc3dc87b49f9701047e54fef8dda19ea7f6c4671fd71bcc31a4fe98eba21440524fe78c8618d27f2c6d10c693f8e397872d1fc31b043874fdf878e1b343874f0f8b9a3c3a7eec5c110661eda7edc4cb09b219ea7ecc51702a93f5e288853c9fab1f847e9cf85014d3f460208fbc9f9f21440534fcd808604727e5c067011d04c6096813100553f2674f80b69f8f1ddc3b080b69f8b1a642ed4fc3803e023a7e0c407080a3efe26586990b8e19ea7dec4db08093ede033802a9f5b13fc20f4fa789e210727d2c5bb045e07ea767cecf08013e3634d820f06860bea76bc4651dad3dfe27185049ef320c441c4f778bba138c20c4f5d8a221fd27a6c2870195079e0f3802a91171f044454f458c3e3d0e21f853e9e7317742f94f259d3a145c79281508e8b1d144424f35897614f2792c0110ecd3bd601780a69da311847d24ec5809e02da743c04f1d5d34162308d049cfb120c03680ca9cf703dc08b4da78146000475748818492024a43dc1a7108621e600480b690ef120c03680c490eb013c3a78e9f1d5d2196240886490db019c1fa8da690cb1474786486380c23b12430c0991e891cde01b873690bf1aac743477188de1dc204bc46f012d21763428ef4909f0fac427485b8b463d3242cc03d1e85210e04e8f2490831a8c73d482b89023b422f0c6a30bc1177e35185de87ff0fac1ff440387d6100a200c3eb08010d5e16d835686a30b6c1a844e78d4a139a084c6a502111ac634f86b08d5f1a7c35744e98d4a13a2382c6a10e091c0635087008e0f1a84383441987da10620aac09d02a9054e04e815288230fb4208441787da105a20ac3ed0829054604e81508177026c05d42eb85b20baa177c2d905dd02d604d80b4816f026c05b441387da104a3eac3a91cf9029604c80a4814f0264053425784ae1f2e2378fa68f831f543e047b990da1ee23a2c86d0e891d0e43687428e731f2c39c47658f961d92220c8770881005643b80148f0f21dc3c3473390561cca409c82b1025202641588088fdf20ac3f7483390b2) (ReplayFast.packedGroup 6 0x144490b528781ee058a942c65101c14a0e23990f2a50311e405b50cba1961f8293fc47d094d488e06d922291170ecc35e835311161c0a93ec0f702b5079e1fa807103cd49ee279857a9e431ae436f4ccf9e42333a93cc55d23b549de10c8f12a4eb0cec3575273867a46ba938c33b0d61495e1d992569dc31ef4770526f866649b6342910ca4d719fc35752698d160bb2933c68505d5499634b82faa4c71ad4383526188e645ee8bd8ef48f9b1f347938702a4bf00dc0518f17217d497639a80a2a41b145c9068f1b0149496e37b8550a4b31af438352578d7a157c3835251a4a2054292ac24901c1494e7c48754a4a310dc05b524f8f2608d2926cf0300f1492e453802aa49300f4788524785663b1c0525217a42e1592922c765104d490e0ba80a4a483061408b523f82f2029291ec03b00c203347884ee3807e3b8a8a7c523229d48a63779228a477135c28652318a3a11f49184f6f8a46060c7b75239845e0aca91bc22f055d48d617686910d1615028a8c17d22a101460288078a46701b401552318b2615fa917c17b1da946d623c91b48f3f1e7c157522d8b1a125a915c34904a148a6373867aa42701542159212a44f120c0368877083e063c2718564a44b0c84128522388be46f2909d213012d3e9e2408fa6a44313c48ea521f8272078a02bc057032e02da90ec14901294406880807aa4370f3c0ef521988f63d9290bc8270eca02da251c47b09454856239804f092a484e079807ca423145c0c98152a41f05dc6ae4c6582fa3192906c16f02a1482e76080a4a413121406252078b0e48162388496a22711bc8895203833a46b2900c19b1d8945de23b9176a3ff191422e84a4a3fb0f5c15951bd8b2e46f27c1c03b01b611ec8988f82a3f7145c0b58150a3f305dc2c485110ea1459e0b980a685e70bcc30e4f97806610b41ff4e359c6a3e5c8b351f7806e0ffa7bcc5a70c063de478950b38a221fcc74f85892076067402690b2a2ef1f8c74f805b22ca02dc2719176a3eb116c2d051f388f6167425151f180aa105230dc6d10c3547be21c861ca3db116c42d51eb87fe1f7429d51e78b2e479a8f4c5a30951479e32684a8a3cb168c2864f8388be3e0a8f1c1751fa714fc7e9881ea13b165c84e51e18a5213dc07f84b8a3bf11742cd8649094147768b980a4a1e3147432bc46721e1131e15481de8983131c32b84c0a3b7049c08451d98a661a2426347018d6a1c023c6c45f0f1940960389024a07b01bc81e51d788ca1012888c181222126be27189aea33b18dc8ce51d58a3a12042bc51d3808a102a881d10300f547460a4850ca39f217c28251cd80aa10a403d51cb804a006c08d51c9846a471e77b86aea27b0bbc3d5913ca38b12b4261513d90d244f23adc04f08e63b143ad91a8a387059c8a951c180da120c20f51bf885a124a8dec47d094546ee023811b004a08428dcc47722c946de2398492a36b069c76251b388c23e8a8d8c189023146be34186aea35b013c880807c83870b8417381c2a35700cc76791a9885a00cc03d51a7806e028a8d2c4731d5d3f3617082e71f99468e01980311775468637b854ea33f1fdc24a487b9d3a3a7c23c887aa33b21443fc8494a337175414251998b8a10d2814c037205104be097802aa32f1ddc3aa80a6a32b135421a519388e602ea8c8c473092942a634290a8a31f21ac42a518d806e3c8c1ff518b88de12528c4c04f00f9461e02381148e6f0fac39b51858be63a6e103825090873a6c4215183909a024a415c3f5215620ac03680e0a30312ec8bc517f8c72125a8bec6150ecd45ee0278fc99f921d3a8bcc61d0b6210228bbc18f0af545d60b7851702a145ce760853ca2e31d4c4288ecd0ff20ffc24984bb0b0a153a2aac05b0829153e2a784470aa945be0b380a4a2db117c252516b8892097a8b4c0372209459e0478091043640fa8b2c05b0825458e02090aca2c31f742a0515f88d63b528aecf2f092d456e21390f2828f051c8acc2f102291cfe30b853e834b015420941a180660fac28b809d0ff21fdc3fd87d908823a7c78183ff0c02180c05b807b00fa12fc25e88310342069419c82150e7d455e79983fea2ab05bc8a9c037014d096e00f85230302115c12d8160a2a303dc8a7c35b02c1453634086aca29701dc780514980563d5410f83268d871b0c3628456a28f02fc0e25145876e1c0a8a1c427092545061f9846108ad44fe1f5842d0e6d44f634286aea2770eec62051398d1214e436f513780da120c06351358d120cd4899c37705d944c6033841f0a02023a897c4590a8d44b60ab8364a25710e43fd8494a25318e404b512788e6125487c8eaea24b191486bc45d0941417e04d81a70a32435c05b4ebd8ea621447668ebd20be1002891c0350145448600080a6a23f43bc04b511d879a1c3a878c59f21e1446e7bc85dea2331b442a551178c7a215488ac83b101e177c32f84e6a0bf01543a487e500f601f420a833920bd42de78190b68f5b1e543d6509fa13e3b623c8c2350f221702889c05500660fac3a487e50ff201ec20984930276162c0ea80a710c21d4c82e8ecd0d1a1002888c5230a991e464108790a21f11542a6510d8d5e3bf41ed50198992135480c510b8a5205ec76c5109a20e3cbc8795107805e44160ba80a6a20703cc24951019f921d1a87fc5cf1da11cd639a8752a1fb)) (q (ReplayFast.packedGroup 6 0x9c49688293806e028c3ab87c908ba0b6c16c860b04ce2f3c1c186d10e6a191431a405f8ed209c402f81ada58638b202fc2a3035a4b4421e805f0da22fcc01b80a30eae3ad43e4826d176e4ad442887f90eaa3afc1f5809905ba0b7c3a787311e9210f416d82d906fa0f3c155864305261614397476997a2099c3b44bd1806e028c42887f9013e2f641338bd522b62f449668075085a03ac9508877036a2f6a966c03707d6026416e82df0e9e1cc43ab8eb5087a0c1418187330f2e4b341368bb4a59b0bf4181823b25692f661338bd8a58312ec8ee5253814e494c1be52bb8b461282902c5970afd2ede95d8bb69897148c8a84bed81ee05f402382f502391dee06a92cc8e8714b480047358b6242bc2e88bb482ab0b7c16d803707d602645e78173014e1cd43a78851009a3a743fc830117b61d0c5cf8155086e02848508bd08e8700dc05388510ff20c045ed81b50f150c062c5920485270c1417e83030602125c24c843708de10b429e87430e660ff43cd8797215e0a4c11c82ae8ed32e7c6258bd880bf017c0d6c03717da4b045ec405fa2d205d42c6805f0eaa10b48848ebf086e14fa02fcc4b060a0bf4181830107d602648b481750b1a1d5442887351f623afc3fc853f22b614443a1805f0ef61da40d6813f03b94b6e8ae80a6a5b3121406552d78d360bea96ac6ab02660c9a969c6a90be94b460b9817517d94b3e2169108a59b11fc8ff52cb82520a62799c4011e664a8275bc0391d6d417e23c905e9f8f05ac7e34f25813a3c92937c2ab24dd369e2398da6a41b05bc906520388f2480a12dc46904b5456e237915aa35710b48d54f5f81323d7a7a8c0311ea1459623b9164a42305ac90852c98d021aba8b3c02f22cd051e01e8146a28f0f248a3485d85b22172933c33124cd49661d792628aab11dc2aa51df876649628ebc47d23bd40ce29290329f7b01247de47a78f4e10028e9c04523ad408e23291d28c1b18348114b97887a2e5a962c495257f3ccc20050af806e42ba95ec17f20714a5e09481c4a4bb019c821515989020fd4843512f877a0a82857c0a30eae3ad44254f918a22159275cc3f508f6117475c4f89a2a2111c42d4f1b82964562625c16f22aa3c6c6254e7b807a39ea625c2df05b63f6239ac2df05ba00dc39a9152985f1b443114baf8b3213c426d850490970b7416c803503f91e161f588608e73010478e84ff0125168623983eb01360b7c16e804f085a00cc24a8739100110f604d843d17c616845b2804f0f0a0b7c16e82d9005e028c3ab874f1d6a1f2439883eb181209841318267178e2fcc62581fd258a16c47688c3c8f1705fc7c8478584ca2e122d0c43d17c616841308bc68b4310f45f18785087a2f8c1328b85006a168461e82dd05b21e2c3ab8eb503fa16c42dd8c0908c2151a3c5c43d17c609948918b848b4310f45f18265170a09845e38175087a2f8c1328b85006a029c3ab85a10f0b099c62545a18f924b141318bf2887b44bc137827304d62fcc6258bc70b422d9401d925d087a00e4604846519a630f420284bb02ee1b6416d82d907061f247c4881d1096150421f8620887b44bc1398c4b04d62f1c1378bf30b422d9492e803b01360b7c16d82dd05b210f40fe87850f161cc47c4804d00b630841fa8c2f0db230f41eb837d02ca05a45d78523215d30be3c488490f163e2416d82d90c460e0c31c81650f1a30ba92ec5b10b7630242328546887b0b7416c83eb087a0fb46048c2108ca151c2d881fd0f12212430e86370c7230bc06d92968b43026c16f82dd009e00c47a887850f121cc442483eb087a0fb46048c2108ca3a3c2d8861d0c4218dc31c86d9185e30f423d85a0a25f026c5c2912f16ca013c92e87571f0149760178eb50f923d445e3826904da2fcc62592c524ba30f41f5875918113d4616e82d91ea144be5c282a301620b7416c912f257e2fcc1348271178e312c01a9123257a1d5c6108eb500ce07f40fb85bb0452302402080e701214afe95f8757258f05cc05252c585b60b640bc86d907054af602d83ed0136497295ac2dd05b200d40fb512fa57a2f1c1348bf3256a30848978c09258700dc960c0a30eae4afe3e492bb85b60b640b992baa25f019c23d841f007e211c897820709fe3d9a95ac09b07da016c92e92b5006e302292ec2df05ba497295ec09b05be0b7401a92bd18420fb402d925ca57b00d416e82d9257a010460480a30eae3ad40fe81f70b6216ec1148c4b0c8a17f295ec06708f6107c01a82dd05b2028c3ab8eb503fa07dc2d88229225e024c60485bb1896140489252bb87ae0df295cc05523514ade237842b23e1423628e908ca56b11647e851f388b647ca831c52920c54ace23e91f4a56300f406a80611e214abe81f8092a55b48b47979242a55711ec20f52a990d61efa953c4271d751e3606d878c9117222c2b452a59ad601fa951c10300554a86238858709254a2e238928aa53f013c81d529d8a2214fa129c3f704a54a6e2348187008603dc2918dad022e154c94cc697068609ac17d529788f6129294ac079001607ea949c3ed0a2211d43b3504788c6411a948c47921654a3e0208404a11f118484750f788e643dc879528d8fae1f847668e9f0e9a1fec757807d054e1252888c46922213ade75b8400a517162c24952898ca247d28b2c42922c9485e0ce84790b12) (q (ReplayFast.packedGroup 6 0x2e460198bcd0ff21f642008f970d1a1fec78187f70fc618e45c48b851a1a11bc90991f1034a4ae404b822d108212b409d883f1ef209a44098cf71722139a5e6d1291a192f061498c5c812f00cc04b92130ff21fdc11687d90fc60ffc20091f1034a1a3478991c5176f202441f47dd83ba03b48664293852630d41498b0d0fba2f9c62887a78c7209ac5db84390f4e2f325dbc639092a1fe43ec8ebb17991f765c5829385262c3468992f704d62edc066848504de38b47658de51cd639bc75d87dd23f12ede01d806107f62edc33686791eaa4bcc5e052f785263452440c03f1101344e149923d1a254bd61bb885c8f4f00e42dd87a6a5e7176c2dd8968a5e30b9c170811aa5df163470852ed890a2eda149d23d05254bae2378e64a5d313cc28452e7807a050407a811685270a4c69052e58292142283fc4e30a112f6628485dd20fd0a4e6778b0d17b211bc31c82930ff21f6475d912b19c54b8e0be8160a5c3204c08452dd8dfe1c9a8d8c129064d2f6631c8bd9161a44ac83e8cdea257018477150e3805603d43ce4137828203d409b50af832a2fca66dc1890a992f6603083f517b2033401d8f5521592f666908bd5161a2f6466d8ebb21564b7283ecebb007216ec766912b0f4d2f6683e8bd89e2321648718420892311c42c584909c4715dc3944c9f85ea46c25f9c1691ab92de65ab8e7d077e0f343944b5787960ef43944b0d961a2de441a8b5716b610a46094b57885a109c5ab4835890620d25bccb0d00c22de47888b7c96f31aac35480610846109c7888b78961b42bc5f98b0d2221315e24281b518ae058a586ce23215e2fcc58687e10e9a1f5c3ef8eb504d639c4707806d07ea3a748508caf1cde3794019822f0b7607ec005800f03ca01e4021802b01ee36cc0ca906f23f6059473584d7193d42be91e8e239a2a2fce216842717e6388c6534f178a2e42ba711cbf3085a3c5a5f9d23d17e6109c6864bf39c462fca96eccef1d9a1fec31c83011a3d2c365868e2316f648f45ac842918220fd403680431ea93c46066803b1e21388e216842716ce19e433683fb00c241f45bb8c1b019a00ec7118f5504922ef42ed85bb115141f603083f51eaa00ec5c34b0d961a41f496e91108b07160c280857ea5bf078c40c8542a53703d407c84faa52b3ad47819294a22339642148caea15f05ac29e4f0ba15e167c37386ef1e164442582c4d7253503ee09480fb16094b7691e907d1a294b4607b817d022d15ce11e8572a59b16148e852c388a6097a83ec427085a2c3483e8ca6a50f12ec09c8508a0fb48f483e522980c2492283ec427161a34327f3c48b20852c360368fe720fa34548508e71161a383a5c9cb930a99429e79e8620961b2c347374f5b832a14642b24b0d890601b421085e50bc6107c1fa84ef04d62c325c8d1f90db23d6a586ccaf1bca08bc85f85bb161a36cc0ca8b911cd616241378e2d23f220649074b91a452167c234818717212c3625d90a71cd6162402180f702f636b480581170cf614041a1869b04a22c328cac0f702f6045a853c469214d461e07b817d230d42be23481810b3e2e4283ecfe709062edc68a4305813a0c12807c529250d3f9e2168bf31e2f317478b8c8a9f37167c8884f17885a32ec03690a100da120c20f863909c6120c0368cb908e2162c18087f90ffe1fdc7968f490fe63c5c21f8565031e032c1438f871ea309bc6494f179c6a09ac6404e358b7618725f9c483176e33bc5ecc483176e348403690a10c72120c5db806d083e138c68f84710b1613d418087f90fee3cb43f98bd519c616ec30e843f0aca063c7cd88590f392f560368ee297a3060c2a74bcf877e0f9a5dbc061019a00ec71a42f385e60c025dac1770b1247e440c8d5c97272e443778434972315448ca854e969b05cc0ef4b458a4641f2425d287031920d635486ab00da10923cbc0a71e2e0ffa3bdc4711ce91da62378ca68e6700dc375d0e9092906e603481b909e603d40a181368cc31aa4212465988ce403a314c1751fad11b6233863508aa152a1c1d2bf25150c1628c8766860704e4114807e85fb14640ca815285af14fc2a1843707fa124a0aac2e705c6058202fc15500be10f4961827117250a4e213849482ab017c21e82671721017e02f803701461d5c0aa82710f921da20aac05f04e211b40b9829280bf09c40aa805f0de60b5a16cc42723150b5e01b80a30eae1f2402f84670c1609b45db90af0b623f9a0aac03701461d5c3e4827105b60b64236883502aa1b440b9838282ab017c23682d708aa00dc05187571d6a09b43cb884b0b62119c31a863704ce055216bc03701461d5c75a826d0f2e212c30882d905ba198432c830305fa0c1421e83eb01320b7c3a787310e660ff425d88510ff21f2402f846705b61dec36886eb0df218a41c182d702ca124c2c2854c906b099c5ea477b806e028c3ab8eb504da1e5c42588510ff20fac04c82dd05be1d3c398843d060a0bf418186590cc20b64308877b0e6511b61338bce85af0b5c236846f08ae0fd45a282528ef712ec233854b0b0a1dea3cbc26717691dee2d883fd093218dc39ac60b0c691cce01b80a30ea63b343ab8eb5231a3e5c20184270e661e5c41a823b03ee170202fc735006e028c3ab87c900be09c43b4c76904da2eda3b4c03701461d5c75a8f5125861dec5a6473580be) (ReplayFast.packedGroup 6 0x1fe43aa8ebf0e9e11c42c583011bb643a670a90cd8b3e3db27b8d0ab1c313af62468089084e38226edc09902ea14445ead17d0a7d1236044842d1bb618e465d8ebd09060224030841f09ea138c6ed8639215639e441a848d091e18dc04b8c4d17aa1d3c3a987550fe63b3475f8f710b3e39dc0ba85111f2214fc2b1818f0da23c4437f8e7d077a1c9a7b8cf7123a13e6e34985da9ee3120c03084210bc6313420f84ef09ea20d401b84bb080618a42d88e770bfa1354245867b0dce2de25ead12317aa37c275ecddb0c7202242138e649c5321fc3814ddb812e02242168037014621443fc8ddb1c520c0481c4e299bb602242168427194d376e04b8e291bb63af48558037014621443fc87571e7a0c047b884391c6a37ba7b8c037014621443fc83010ea63b343ab8f3d092e161424180610842179485588351bde31142dd90bf0c4612ec28686d116f240fa75ecbd51bb512460a484909bb744ac75e8097006e38a405188510ff21d4c76687571e7a022421383011ee2376a75ec097006e38a405188510ff21d4c76687571e7a3af47b8c5bb217e47bc25d92cd092d3af62ab8089084e44ac6e54e29811210b465d8097006e028c42887f91d7a38a27b6c14924753af618090cc9c53025c0448427006e028c42887f906023984975922d1cba1d5c24b8f4900c23db47148ebd23f93db628e85851ed93af611490428607143418185fc97c343a48c5408997c2022404b8e1b19163af48518f711c313af601b8f9b1c123af40514f6b88de3af25f0c097006e2f8431c884f014621443fc918b092a11c47b58dcb9b96377a7b5c09717c218e401b80a310a21fe424c918d092a3d4c29986d10b0a11c48c587571e92022404f80eb1ed644dc14390a31f0e43461348e30a073428c65c4f6b81021f2c7b58e5e97c3025c044803717c240e405188510ff24be281ccdf11cca3fec65d4be18112025c04f80eb17c232ec8518e7908e2162c8848a050b3e39da7ffc33f064d2f860f8809725d6399465d8fff1f01022604b808921a200dc8559039109e2f846e250399c2e40e4876928aa1a3022403090ab012e00dc8688639109e028c42887f9092a11c47718deea1a3025c04490ab1cf23dc6238858b1e612f865ea808890c711c473c408980c2025c7b88089109e3b8c6e24861849217f2044c03701320fac7038be108de40e405388612052028442884bb0b6218dc3fc84932516161470b84850bfa17cc28685050112022c431503982ca059c0ba8d8d2072384a7b8c097006e434431c80a3231a21443fc849509323d4c04085850da214cc3e58f711ed714747b550d1a5d6025c8c68f3109764b32751c03f1d4541f62b7850885f3137417c811a9eb33d643114f9b88de38227a2c4e3031e3e4279fc6ab0d4e15f2776c6d90c453ade3fc92a09d670bc41a54dc78db205c429f4c3ba146347a5dbd1c5176e2102586c48308411e8e27187a2852719d43874097961a0a4c04b8c3b1b8e383a6eec1951bb93aae2c491f902ee3bb26eec16903b5371e6578e7104d637943f0c0331d7616ec11787e11d6e1d348684d7b897e12f47554c9f9026139a61dc0971a291e9e03d807d027208a48dd411f899a047a248c4d7193d025e1498b0d0922025c3d384711c3211bc61d47a7812e1e9c1358d7b1bba371a6bdcf8f1af637763fc87d91d7637126e3d28b1c3135ee8798e149877428c7044c1f8ff23cfa402c841042e04f440247a7812e386a3d1c59f0a0d0c8e07b81c0823f03e481940979e8a047c41a87a70ce2199419183130d5200cc1fd8c1f012e09442ed8bc5045e484c31b85f4812f00cc0f880971876456c3fc87f70ff61f643f18f031f2e1004346907c812f1a9c18f83130a6209fc04b83e70c6e167c396411f9e8a09ac08f87a30c722e446bd8f3f1bd535ee5c887f91b8e16347d58f2d0c72344c6bd4dc7972237aa6bdc26f1b9930b61378dc68f471e8c9458e790f46428c73b915b1cc91e8e3fc88010fb21e0c7cb8c2d214612ec021826f0f4530b63fd8f031bba3acc732411f84d63d1408f8639172235ec894928b092a30b46e5d0a31bdd30b62348ddb0102062c6164d7b84d6047c3fb87f90fb235ec7a28f970fe62e44851848300da12ec20f84e31b952e4e0c38b929b9737bc7cd84710b163d6c6c14d7b9e8a1fe43ec8f97097620043c1811f172209ac7c78dcb1bb63e6c2c5826f1af642bc6e34dcb80661fe43ec84010b623e5c25d87f70fc611bc8f885dd08d2061c7e6860d1725047e1358f45023e372a97cd28b219b01b48508e789b974a2c979411f80661fe43fd88010f0e1f6478187831f2e12ec6e5822f00fe01f409c800b030e047a6e5cf9b04de36046e590cd1f1e37b26eec0330ff21f642008f970d1a1fec78187f70fc63772616c6f71859377683e8ddc935f167c0d289af25714bde2718f5a812f11bc04b47a39c6639e473b83d70b1642bc0bb87a31b754bce7c78e788f4705ec07b87a303c52e4e26b859f172543362c590aea0fb11bc02a91f100fa3ff61168bc0985b14746164f4584d632ec5c88c808fe312b43f891c49a271b645e6c1771e892f062d38ffd0bbd124667784911a422c346718b918c7241f2248cd21161a2f045e682870c722e440368d130922428468f4d138c721ffc7a48f8704d233da5e6cbc11a420a4c0758b0d226e))))) (q (q (q (ReplayFast.packedGroup 6 0x403a9acc0f725c51d2e327874aa6af0cec11a53558db2150a3a2c3d50e894d4e1328d0c9daf05ec76b48279f0a209a9a8c2651a3d4d3e1f980411ea94d3601a80a6a69740fc047534983ea21729a3cebf23f12dbe5b78b6d064d4d162388d1ea687059c6db5341989a31441935035831240d299dc51d08ce165499d52cba596456a99fc4d70cad4cf609481c0a6771bcc3cb5329a2ba028a966c17502ce31ca959d0dd02c14aae1cf811a90f3064c43c91fa9dd7135c775527980ce4aaa8a1c46f228545260f785e88447452411183269fef46fc7fb87f8a16311ec85851b78ca24c6284ec47b094140b6990806519e934a60ca8d2898eb099c63a4ca58bba17ea63acc7526520934652824d00ba00dc051918d0e9e1d4c42884bb0fc63b343fc84010b624b3482180671cae40b42aa4f71806e028c3a98ecd080221443fc874f0fc63a7c8c69279236d32b674f87e324f1329606f921c98eb4ca46568f710ca2017401b80a3231a1d3c25d8e9f18ea32cc84e8cb708f240ec02d8ca508f642ca84ec47d0b2e12842239177213a329263ad2b3266632dc0b2817f10f631d2786c59708f63c32656d32900ba00dc04f80e3267632b405184731e624c743a78753231a162c74f87e31d9a32dc02b84010d1a41748dc8ca5140713c4501533b80ba00dc2d98e70a67307b412f5337804a006c08a53358b6246ea999c4d72663167461491f4a65f064c8fd532d8a524542966d2cd236d4cae0e581d522014ca602e8d74a64f067485e53239d3e4c8a829c09120a6025293cc555237242f475282191e263ba493c405d8e6e16c4993805c81a7034c9145327849a34ca76cc17d1db14c96126925ca6471e2c0c790bca6431aa42fd531f81be093490e531da5064b2e7979168a29f4b2c06241838306453a98dc3cd0af14c6623d91f4992305cc0ba8c9080bb098402e530581ae471202ec05d26094c5e73f85fca5ff165c254513f824a41727ffc2e11ffd017602e8f71806e028c3a98f03231a12ec39b85b11ee1129632884a490eb3dcc406c229237516ce05188510ff21d3c74f8473261e3b140e791b680bb0984427805d1bc9146e3f1874e895f193c2fa40b3852e39f202ec0b310ea44fc01b80a310a21fe4945874f0fc61cdc2d985b90b624634427809907d61da46408ca716d22d9465c8f310dd643cc122864f090a16143098cb50ece14742fa84af0bba104420a84e300ba15ec08481b5101a31dc28d8830a5a73c9c383513f90ea02cc01b80a310a21fe494590389ed73b4c6e5c59f1fc521d613088749a67193c2fe4875806e028c42887f9251602cc1518f6b109e372a059c87504c202ca43ac875013e038c01b8d33109e44fc39b80a3261616c43a786370fc6320412282d525a617d42ee8555194d4b4e39b85b1006e4c2c31b884f08e63cc4640824525a6162c1f283df16ce32e481e90a0a27f31b4699c0371a6611cc027930f1f023cc43a78e9f039e02da699c875013e038c151803701463dac6b18037014621443fc913f0b624bfc122864f25a60b541f283df17324a2c81e90a11ae521d643a8d33195d41c62cc8cc69a6721d432780371a66013c7c087370ea616c4781907100f934ce32793171a6521d63278875109e4c5c64048758c9e21d498bc2450bfa16c439b4875909e0a1c69c803708e621d4051531585c60b9412f51c98676472274cce990c452ece5d88bb3064d4c4e010801b011d108e03384228c1b178c3065101809e4402970d2e1107d14ee21f853aa623113422384a4a61f3e046b5902aa61b1a9c396530b88e61baa74cc0371d3134ce4278d32a6130f343965307a6021cba982c84f19014c0e3a18162a2af455c24a5301a5f21a4c2fe52ff909e34e297ec4bb21b14bee2bb911ca5f317f42fd85ab0bb53dae01b8f6aa5d716ec31052a588961114253529d8baa172433d523b829647be26e850c8fbb12340ca87dc8f2f00dc2a58551097605943cb51c58c9a47a28ddc64d0bf9468636885330e5e0f3c0f1518785ea461a888c3dd1f771c343964f718c9a168c1814c1780c203547514bd1906a305a440c25f06fe3eea3d3c22f254a448a36ac58925390e9637b8bd0864705fc2a740978312153a044c189234102060448e0f012e00dc04488810102027c0758e7101461d547d8913710ee0f240c78835090601b46188b0d214617942f18e6f083e13d427792d50382052c1918e6b02ea2ed42c481df1c5a0f3c17886f106b605f41d2432389ae167c28641ad81ea0c8a040c0971ee222040448081222202ce4278de48103220404b8f71011232bc72c803701461d4c781874f0fc61d5c3e48f49085201540468737231a01ec119822d0b6216e42d984bb04d21e9c7168081035a0ba48f881a50d4612b4092817307ae46ec1c2837d0daa0ec405951bb82e60f5c8dd8f86811b10a404647db808e1f6a8cbc43b1cf945f60b39197091922067b8917d0292025c01b80a30ea63b343a78e9d0eae3ad403080891102471420184bb1bca00f4821822903fe3a5c174800f0236123407b8db2a38b16ec6f251bb8c320e128bec09701123dc40a4803701461d4c7668061110239bc6f290bf0976166428650ed8b3241be279850a9ee302247384ebd8b0a14126edc52302c512360b3906e81130224216848d1916025c24683eb1d7a386c7b891a710a2) (ReplayFast.packedGroup 6 0x280617182e113e227dc1b88a0096eb0c5c18a830b06324d025b9cb6716db08bc5e44b0196aa08bc5de4ab186de02ac55849cf85c60b8458080ab13c90c164f281f513e109ee21f854083872f941828b7517320c5418c827b029e06f40e18167032611cc052874f10a23a7c74e887b0ff202dc85e88790012054428789cf16da124c63a858516e62fdc6638c0496e74e3c6698c1496db070c13d8167014a273c23981930e9e3a7c05b804d0eaa3ec418a8319029e06f401e82e505ce2db416682c7012604e40ee848f11fa00aa5b6c8951ea9273e13d81930386059c3a784731d3e02dc02690bd10f649845aa90a116c116ce017842b0b6509ee13d805b038611cc5b9874f1d3e02dc0e1827b00b60fb40c7819d139e27364e68bb0968f109c63a49cd88e6026c17182e702aa0594052874f0eaa214474f8ebf0ff202dc81d818f139a058c5d18b4684f70c5c18a830b06322ecc13d81c308e6026c18a831902aa05945bb874f0eaa214474f8ebf0ff22e0c5ce8b5516da01340068bab214207125d5c2e305ce27340b18b5d1747143c2c68bd524592db617182e716d92e7617182e7009e498481d818f02c614a46224b8396c6013c930903b031e273a13dc1c304f61d3c5b9cb7302aa2dde0b280a496e7448c5ce8275258e2e8a4e6c2e305ce376a13dce9f08e60b8c17389cd016e40ec0c7939904f5273e17182e7175a3ebc62149cd809a411213dcba71f5e30620e1cb87038609ec0aa8bb084f705ec5d841c383862e1c18a8319029e06f413d489380763eda13dcb83032611cc33b866d05ca0b8c17082e716e6036401d88951126273c4e6802b009a02dc3ae8e9f0fee110413d86fd16ee2fba220cfab08e6026c2c6816b0a2e48b422086150a7d2dce0c9847300862eac5ae858d02d6145c5b9877d102e077429e813909764bc25d5cc3f174b11cc0c98ec51d3e1fdc3ae8fab009e026c2c6816b0a2e3f1c916853f002218542204b83832630e45c180d916c643ec21690c3180d2e0e33b866d05c60b844e789cd04f62fc437e8b7786e2276a0e1cb870086070a5bac26717c92dce74f8e9d10f1055618a831905c60b9c0ad90dd02a92dc6870874e96db40ec05b939116c12d1e17182e717563ebc61b41c3830e070a3eec5d726e5146617282e7101d0c165f28519060a0fcc17282e70fba01b4407c04900551f763ee939d0856308a3eed39d07e601247aa804d170e1dbe02482e105ce00bc26d811b023a04e40b28ff48d7f1afc5a8842b17ed1afe216876e860b14641828be518160b8c3ee8b450d7e2e1c0698531168e099c4074b47a6fa1dbc02e480f98362d8c5d6842702ce41ec88946bf970e1afc851826718851f765c380d30fba2d446028c030b1a441c42887f921462fdc237842b09251f7661f92cb184601b48508c448d7f034c9be8b668a3309945f2430597ca2dcc3ee8305019e3b2c61f4305968e4e745c380f18a3206542c58471005e45f40b3801101e203bc77a874f0eaa214474e87f3060a3ec43fc82fd1eb615a435f81df25160ea4381842b110a203c2744b47862e0c54185831917651f7623880d305ca0b9c1328b770fba0fd4036802b00922dc45b68b47259e2e925b8c3f505ca0b9c036802b0092034c0b5819516ce2e0c5ba842d16e12e0e1fa858b08e23f3a5bbc26501a62d9c238842b22122e1a3eec58b08e20b845aa8b77174e44240ba8ef5085a1d3c3aa8bf71d3a3ec402484db0fb92dce5f2939b187e4d1c95087f901a62dcc5c1826716c52e0e7d580d323f2098c5a74b7397ca4e6c61f934725421fe47d584710aae44245c1939f23f23b5c1318b729daf033c76b827b17d14e7e5c380cf02f63b5c8af8c0697072f949cd8c3f268e11c488492a10ff21f641708f97097636b45c34b71a5421fe43ec82e505ce0fd4036802b0092011c0218b7116ea3aec1338b82a68f0b94173939d085610b49a383f500da00ac0248c0aa68f0b841738bf70092136c8038dad023a306c5bb816502fa3bd45f593470ea94e760698b669f9f0b9417391c100da138c0158f91005a3f3c411539b85c62d127dbc2e505ce0fd47db538983024e229ccc3f505ca0b9c01e8fb698af14a462b539780c24d3a9cac32b27270da43d987d4a723063c7d7538f80ce4d3a9c6c68b1e414e2e34587b2936f0b8c17089b9136e0da44dd53898a4605529c3c08300554e162e885fca707173432c4da582ce36929c0c70d1d854dfe26d8bec97033ef4223915096e72e045bf91f916e54df6216805ca5c716c425d840886bb03dc1ae92e2a6ab05dc9aa461b88c2134c846861b23654dee34d867aa6f307747c887f30ef903fe27780fea6ef10ec193829b01953dae31b8f6a9d6f110475b4cb384da32ca99fc46d267e46662e69198a6eb109c02e46f9890a1be29b9c04909b610229b8c1671b394dbe0ec80788f0311342a946f98a3a16447bd851d08ce135c08f908d0df21e029b6c4d7267e167c28f851d239d134601984290146214488940ff81fe1342875c529036a43aa88cc43522314dae2eb85fca6d3015421387f90fee1fec3ec87e31e06100495b807d0b624d9e2ee9019845217d2236c59f0de6119c23690190c69186e2d8861aa6cb191c2e785fca6c721ac8a653618c1640327f2c54320223f92843c485210d4d7e378872ea6bb12ec823535b836a)) (q (ReplayFast.packedGroup 6 0xd8c440501995320a9c57150138d0a3bce77990a8a0134a2c87c903a9ffb40ec87c83009d6300c41178eb09feb01047f5c06701253f761b8938c9fab0b9485642f9808e0be212dc02304b5301e0688c069f9f03dc84f452b876627f207fc52b01fd3f362929078826f4e5c8b1406380c604da7e1c33b24d53ede09491469857001c61540b988ee02e27bcc5b91ef13ebe06f92fe8947168c2514fad8b3a3d2a7b8c47d10b53d0e09c850a9e2b08bc01791231d2e1d4c005924c9e2342cc90b874f22413b5e4168d329d9303dc0bd8529031e05726edc4d525f1369e239804f21fa46fa006c47901363a7c3b3800d2075344e0338f1086bf1fcc91341b7836e0d7c8074cdba3ba1d5c25d8f3d22f1315e121925c9887109c7b84c39806e109c5f04c3780ce09242eb8f670a8e3c742218fac9837019c7514b5d8ff22d743fb45c58b8a4e0a60cc045102930562e885f489a327942684c07819e0202602c49501e640aa601c5dd045217ea5fbd37d01012dde1178b7697eb11bc215910297e313f48e04bef8c92168c86b4beb89c6142a5f4c5b116192f5623d885a908f01244234bbd88fe47b25ddc59d08b6135c5b94bb988f647b25d9c4fb0a152eb600c8fc2975705e49a64ba79e2a46e25d1c6ff0ac52e7600c801f01212dfe1e482a096eb0f2496a479f806e3f5420145ad8f3e3aba0c0c3f50302148c2ce80ff08ae096c85285ad0841211e26d884696e7148c0bf854c96df18a40ba9099103e0004296cf8522090d76296835c8a7b06742c385110a7a205c40f8ebf1d3e1e0c3fe80bb03be0aa49034b6d8b62408a5b1c26501012d8625d901281cb0204072415f9096057a5aec7731d3e21e22c9c59319b52d560c28ed4819309540644b51a142005c8474b49836a15fa5a2c58d0c7248b43fc8fab1e5a344a30bc5a90c2e1adc7ee4b2d80c24b62592c19321792c3605287570eaa3cf475f8b019e861882558c1e921c51eb60698c7484730bac3d682389403031c1e480c493fb1af41a949f782de029a4f8c3c720112796215846f2211278e22f927e93bf167c92d49cd809e4a02449c9e913ca0aa44ef486d800e2ff23b7d11f256d1d8e25d85808c3f01b4586461b88e63a1a2a2c893011914661178ec885cb0b9417383f52465070e23385b11fd505660698080815317fc98a404b8b9e17da003c48903860a8c0ac80070102012c60383f30a320564025800703860a8c2448081180e4e5c5b18545009a01b460d842b0edd012e0e182a302b2122400380810ec6070c2a282a302b21224003808105c20b9c02587f910a202947c080a302ca2d4401684db0239012e05481c30546122407585450c72056400380810c360fd403691371eaa0a1c01680a30eae3d241578b730096302a30dc0a903860a8c24480eb0c36151431c800705c6273430f8bbd0602306462b87590bae2e9c60a858102ce163428b92c08c3f186c0e1863908de44a424b8b490b1a1d645ae461b838618e42a2800701520a8c24491230eae214479e87f90c3e21b40759137139a278c2379129092e16341808b5d16c2147430d84850bfe45024f1c61f000e02a40e182a3091221b40759137061607c418b82510a8a448c42887f90ea63c0c3ab8f49006a18e45808b5506020acc60c84850b32031c4f3804d26dd27360e182a302b2122400380810d7e462c5fb486d83860a8c0ac8489000e02043b1461f83860a8c0ac8489000e020430f8763a72e302a30fc1c30a8a18e41438ec903e22dca003c0a9170e2e643b1828702b2070c6268639262a17fc22484550c3e028c8b78001000e273230fc47301320b9c3ab88511e7a1fe430e861f232248b424b86d1187e16142a8854b02ca134c60580a1085a16ec6118b6710da2f223b1c159189a070c31c8545173211cc3b18da701761d5c4288f490ff20ac40e884968ec71d743b18e9f10a23d243fb80a50562075c24b415984e205624f0c70f0e49273e74685fa936f00dc81480a302ca45c2319c03326d10dbe23185cf0c6905665fa80a9062e0c54185831905c605640b9816902ee2dbc5a28b7e82b30dbc0e183d705ca182c171825f05460c5418583e7015212240ac8a0101d6039c05e934f170e029442887f918164b2c2138c3f25164cec622415982b2070c1eb82e50c160b8c12f82870cf20c5c318862d0bd2151405287571e924064156454581522e1a1b7cc2302b3070c1eb860b05460c5418583e7015212244e78159273203aa0acc48307ea0b8c1708a0113e227dc43b863306de115c4db854502b206324e7c2e50c160b8c12f8315062e0a82449cffd256d02a613990c30152302a182c427172102a633c866d2186070c0548893060a07c42ed82a3062a0c2c13783e7139e109c5c88b74939f0b8c1708c1b17d616ec1eb8b25165a2ac44fe430584d62f22054c26f0386430c13580a9060a0a8c18a830b07ce0c5c1288273173a2db417182e113c2278c1b489ce973b2fa45f88bb9169f10b45c8430585460c5418583e7062e094433c866d05c22d245a783d7060a28044fe8b838c62176a054d0c303860a8c24480e901522e0c5a840a984e6070c24490c304d60a8c07480ab01522e7411791a305c20b9c0408c070c723f3408a921309fe47045fb4b9d85462eec5c1c27301012dde31c9212955f2ddc0e781c7155d2dde52681cb1455) (q (ReplayFast.packedGroup 6 0x42d42358687024e2b845518a6d15c6068c53f8205218a022c4e141a38d720b6c0d1412786860e9c85a846b024e1a8455441278d0e0e9c16d86a115ce29cc34f88871506085419d927510ce1d040938501159d221e10290c501162722350c6191e0e2214443886b10ae18ec31e8489054e45344e28a81011603aa235caa715d22b7457286bd08d61c0a260d11f0c7911ae9b1888485231a0c3448ae4840721fc356410f82160a44039810f02224dbc1d38fff159a167c2a78a9f15b22dd435e86a0821f0a44234853100e64dbc1df83a726d23ffc2578acd02220d0c2c2854f0a9a4d3c76592650a3e42d45ba820303e20a0438f810f1426020c2358a7714f6282c540446b88d6130452f8aa515ce1af411b4a5f867646ba260c86910e23c1441484c10b1e301c24480e888d72a345658ac715860cec340924c852301cc9b783bf074e4da47ff8acd02220d0c2358697021649940f882810dfa1c8438f86b316ea1a844ee829114ca2a345658ac7158a29ec92b821506760a9c92788848d432b645608ad514fa1a0c7149274852311ac34b810b0686499414086fd0d6619d438f872126de07c403983bf074e4da47ff84af159a1a844ee8b751426282c11bca6f15ce2a5c5708a8124ae0854153888522420a443c98489016208dc03a80e894171a0c5054a138aae286c27d81491cfa03a422f909c94171ab4433886f1e4e1e548ef8a991506406410a935693bb297c5548aa50abe1c1c442886b229a49c4550820914ed1a860858b75138a1a0c4da89c9136244ec4d9446b829211aa0d1c2150d420cec93a88670f7a3c9c3a083570346498a235c343095e11ac102825088d74dbc03983bf074e4da47ff84af159a3e344ee846b0afa13c41bf934c93ab38b4646842b1c3926f6442888910d620a4356858f0a662b1a235c3430222042c2358a0b237626f450a8a7115962b6450989d494e31a845388ad5153e29a45688a9114fa453419d82db042a2ade43381990e8129c62af8a6514c629ac1fe89d58a66275250acad714e2157c57449bd9c6226f450a8ae5154e2ba456e855d229926f66588e471cce020421680e91379285655b86d9196e39442168e6c94272b2c55f83fd15bd277639185fc936327044d8855f139127562c58e3e938f2b5454f8ad90f031ab42aec87f23bd01ce25780730e4615741a190b500e61c8c10285fc8abb0d0c85a85fd0292094220dc4430f0101ce0b2936f077e4da45668111068649f40398ccf0a9e443c5094073959a4dbc1df84af26d24a644ea80731cfa05240b2927d0222153c1a1846b13ba03a44e3915f216a3b5420d8d9d1429106e1a190b507ea04442dd855d04060814282810f083617e276ace3302d236d26cec1cb13ad15766be81691b9111ae85a902280e7052403942fb811617e2039c9d502ca044494c854f159a4dbc1df927d1ffe12bc1a18d9d088a11ac23289d313ba02040748073138e043c10182fb0cd613ec2ae8de7268e38447338b911ce536760b2854f1daa03a485a902313ba0204505c6430e4927764ee817702d236724eece1f02d636424ead2991ffe193439249c782ca282c4e349d38886111c2bf455d93aa15744ee855b13a5284e7b192648abb15742af8a12a6df12bc1a183e6a6d312bc1a19315877a0f9a961c3bf038112be130834305f619941708ed307be4b5c5668e7f095e4acc11092c326294d3e22284510a99471e10a935706761a0c8e3534d8bd217e21a7c34f1c5928762b091da93ab2874508856113a92af63538724956f2adc55e853315714d1e6588e5b0852391a7ffc6a707823ffa959c3bd0d5208947ff415ba566056a98ac22126292b361dd8343159a0f9a987c5390a6e25d2566c3bb06862b3417d86651ffe4b5c9875315844e043a987c23f1a654bc6017930e941714e429b8a0a9def4d5c33f8ef70d5944ee19d924c959b0d0c1dd826107cd299e36c8b0c9437286c5338acd0ac22b62533c55f0aba2b3a50dca6914ce156c5394a0f8d8e44ea4e3c9c7141e14d450d52d99bfe18e472252a3884213ea087c10f25452dfe10d80bf16fd4b3e1a688808a5b14b440f52c1a526185436a4fb38b363eca940c47f10b549fe0279216a4d7117c42d47658eca4a7a80dc037203640ea80ec47d23d93e2e019901d1f01110688381751f15004623981931f8e02dc008875d1d3e1fdc2204b75840a2dd292dc3670db949361db86af10fe1c12919c6430bf9484e26d91d0a34716ec3cf519184360a828c7c6f30a9d462e2c8851d09e2428466391d500de3bc2887c449221d426e34290a903ff426c43441f9806201e2002c1ff000a07e2580cfab1e5a2c028b8c65313c5458e33386730bb5451e09485710381429685286aea2530cdc3429392a2431c0c31f911f90ae221a4f1c59b13c5431618d830d04a141861f990c520c1440e2398b5d2505068624a81a1224d43063c2902910a243048815113a17a43e48a151038ff2450a85bc7d9216d3f560668fd49e2311e40ba8f10a1fb059c43d874f238543ee0ca81671dde470a871c7bd0a5518363068fdaa1c311648de4bf580aa2fd286ec47d09414306656874ea15b111c85650b384be00940b150ad87e643047e050a5a31e18fa84fc6730cea13ec19085e896eb0d0493246e384362dd2370c6e10caa1b8a83dc3cb1fc141e623f84a0a08b) (ReplayFast.packedGroup 6 0x2a424eec67f0d6a2772380c0bf16da155c38050d3866e4b2477ecefd2031433e1de82c11b45404e19e9012a16f0f3c31b82ab11251bf636386fc96930cf477d91ae958714a42428b4885770aec561507585560f6a770cee110cd12ae31884aaa0cb1a742865061866e1ac21c9c157078a0e4a5bac3a116e9408e1a282c507cd40661d583daa0030cfc1ca83e69fff368c1b3885c9ff30ef41cd82b707cd3e367c68fb4884b40f421243098d4a0c2440984ea9fbb0cf49644fcd8916460a7e0d06501953ed6197926884731a3c0fa82389f5f21ac8544f8d9dc21ea27acc6a9044a0c9a794cf29179d3c8e84a8fb49e33118c2024effa48a15a2775c47316ba125a773c12925853b5622d8eea9d9f190c37286349d430f5c0b992469ccf1aac28541718a2e05c47ac853e9b4b428c8c54a9184362a426cec5210d86154a044c4d70b3e02226b5c473265132de221844d13bd32368ae9122983f028c797917e94ef12ec53b4c178d56141220ec6ab0d521072602c64508f6435a5f2c82d1da116be230851f0a4220b47d184df089a115421a85e30b5e00842104b6d86220c340e2462f8a663f72312c6250c5e115a08bd2ab022d2ba6229802915cf0eec1de825e95cb27244af46ed8dca1bb41294ae38066434a56fc46f085643ca56dc215054e4d5a56cc4cf23652b5e09592a295ab0efc0e24ad1842a0a9411a44e99e4e202c381865d09d12b3e23980b721f24a0a12dd18b2142120412d4acd90a2307a565c17f0a461e2c7e781c4959310ac7fc4ac7809e11cc019842d25192b163fc87fb01ee05ec02190b695870d1410d8250958311f424e8456957f210c8da4ab78492497230bc6870c2d2ac650081c0955300cc7679188901b203450d4aa7982e0202552c0e123892a8e10385f2954311745ea4a9f88be2f5254ed0750235176612680d924390b6e231804905b63f342ec49bb8db23f4a4d9c9b313860aac4dd4a99808e2ac235dcf270d761c0a549c53706f61eba041c08301d52a461e491b0951f149c2bc48898ac20ee450e926310262222546c3951b452a1e0ab8135817e06fa097c135025d2a0e09284ad09d22026773813e87270e4c86747af8d120bb43d7873d101221f4261865d0dbd2a0625d8b6c85eb045c08d82f5031929ee2398cca94ef16c44de4a65885231d218cc42923e10b9e1738be5062e0c54185831904ce4d02173cbe514e619e4336861105ce09842ed42e797ca0b9c16391bb14250b9e5098a5d23d1037e06f8be514ba3ebc50940df988a037c5328be481bf001c6188be514e6302c06f831901a60c540e28a5d05c60b9c9888163173243f45d84a73908e284a538c4bb23c929be23e8f1894d714442c38fd2939b3a844e64a6584ca2e1a4e2c04f1389298e2f5861e94bf16247c84a1b805e286c0514a5d8c9a284a50dcd6b0119285621692149427001c6184a0b90d61ac24eec5370dbd27261989012938f05649cb8bfc938b3a7c8d245d98bb24182257c42d095d26fe02791aa80e70e54039460f8892183c7e049bd806e3c8c20149b98d9e094a4dac52926b126c67e1833b1dfd221e34186ac910736946834733a6e233f236dcedd1a1e10b467e46a181d60564073465588520172257c473180911ae0408dfc88174d641ae9000868717f474985f28107039c04180ca85b7118c2054237885a1cca106c8ad11320a9c44b4073895e0d0c03981a386360f9a093c55f0772498a087c3731e41040e46c802a80e7042c039936f077e0e9c9b48fff095e2b340888343020649940f88721021e19540d1871f041a277409382db14de2b9c56d855f041208da16dc111041a19544ee81a30d0629945658ac324ae08244428a7b10d649c2106cac10d062b52093c9bf0d062712087c4af02061c8434b810f021601cc9b783bf26d23ffc5668111024e1c7c106846b0aae286c0a480eb01c239f423f933121ae0b6a235c6970222052407580e1091239f423f86ad138e21c4414858f0a621414148912505b713ec33a86fc8523274c86e420d9362221c4dc412780e6042c56a807326de0efc0858fff159a4da408183a7095e2a945378ae70abe1af41a1926503e22dd44da871f046d040e0888acd1ffe4dbc1df807302160d0c85a812702062a845358adf15862b6c568855f05221e02081c11100e6042c08181a38d021a34563410382222b342578fff26de0e9c1df8073021e042c0939369068642d423586a102061c940d182050c860a120d1c9c905b6068c5058a6e834704441068a9d03462b22106c1111416238c5528ae50d72495c2998883137a209424486db0c220a144e281e9041a4e1c0754a0b8d5a1e044338aa71e4e498a16dcae715522ba45398a830d3e1ab419d82db0d72085443387bd0e8206441ab49c9942a272410a8a0b0abe2b9c554869f0d5a0cec16d8ab6941704445328a6f14c61ab41fe88691e0a47624e4ca830abe296a4dac9c5110f1e044e446a195822b5456b8ad90d1a1ab44338f271e6d068e56381a314f511ae5468a5d150e2a645498a910d1a157c3c08a96824f0d0c85a810f021601cc9b783bf074e4da47ff84af159a0444391846b024e2a3452e8a99152e2a4c34686a114ea49d44338f2724c615842808a8e8d430814862808b1369049e1a18111074e42d4235812715be2b0c56d8f070522080a093c343074e)))) (q (q (ReplayFast.packedGroup 6 0xbfe5468367066a0bfc458863b04aa227c44e86b90c821f0443e938b0db92a365468e33066a22c431d834104aa2a42546d22518562a32548d37921f12a36011863b04360ad417f8251040a0cd4343801d0e4e0f2c9a542c5858a227a19ac63b056a0bfc1a282bb077a22c400e8023115e023c546889b262a0d9c1c3909b0d72227217fc207116218ec10283f907ea2a4417f83351d1a1c9a343c6a70e4d0cd60f8888f113e22a445583350d0e3a144108869259222ba7eec0811ca10bfe31d83bd068a2a440f888b1056a0fe41fa888f11521a1c17f8e8d115e22cc35a8fdd10d20f9c412925a952348942298205088a18d431d821b056a008c22592a31522031489742ff8d0e22ac74288af1782208417f88690d612a466158c5115214a8e9128453040a111431a8c2b0c76008c22587270d4e2a4406282050e4e0ad4951863aa44b08149b1510d9152186445650f381024b646fe483b9c5242a231dc2050c76495c15a88b1116622644558f07110a20ec435927711521c9c45790a911360b8434d89b9200118ee102863b07821c34458910d113d18ee10288b1244a1c6c95286a7004600a400e8027113222b492588af0cfe495c31d88ab0aae1c24356886710e220dc4149277115243cc24788a0a1e70fe41fb8c310b1e19ec29990f28c7719fc1fc83f30e1e199c92b88ab0d5a219c437883710ae49dc45482070bb61844450848f0c75495e1fc83f5224148964588205113e4894886c899115a0aa41d588af066e19fc7ef889d06da4432912c599040a1cba8c8c4530052491a89ec3312279453e1fb83f5026613ea7d4c68b0cfe24ea770c38911211b8e10d912e857f00a400e8023004e227c92581d9111d081610282bf0e3222ca15fc20511620afc1dd85f10bde0ad435a86e323223b82780cea305093b8645588a9113249dc7d491448dc70afc011844b04aa031a15fc205068a17c42f78a5d0e461c6445982bf133626844c9894f131e453443388371e4e49dc8ef92571256156c48086e313090afe2f88205068a1c8c38c82bf116535261f983f51a92109c6a542bf8d6a17bc52e8029003a008c01388ab115e22a444e924b0766453443388371e4e49dc38381271132156c44a86e31149081610286430046112c44f82bf018e0954458938b0589190635c83a906da0d4a162c8af113a0cdc35783a906da3b8215fc89f040a190c2f885ef056a22c445588af11524e2c19b86af10ce20dc3de864104360afc15083c311660b1444e4e23862248926edcdf70b763832320d277113114ae1f983f51bea16ec70342d59a76109c69f42c987ee0fd409984fb0b32388a162c36d0a550816102889f1162226c0f892f5115d0ad616a82a307f20fcc45882c9048a22bc33f86ad10de21cc42b87d30c82376c30885db0d360b1415a889b113e226419583772031376e16a82a311620b24457867f0d5a21bc42b863d1159190645688a90c3218f2252c3071bb63cdc45942d59162225c32788af1f86219c79384a505aa1c9c4598f07056e226216ac64f07f20fd438d89cf05a91296458864f115e19fc39284a5111e19044504ddb87f20fd410a821711323a344554641915e225c151914b2556085444c44a59162193c39286a70e5e0f8c0148027003a008c9258897115a22bc151844508961294173914f11424aac2478899042a3f0c4378857054619043088871105219fc78091c903e2376c1f983f51c5a190430c86d91aca38fc729858f033a3c7a9c5c3f907e619f4343867f0bb626426edc64f08a211141f98ddb20d14e1e4b7894312620dc44e4538382522b52969c67f24ea1ad41dc856125a6219a9bcc37706da24b29b8c94d272a24ea83ac33307520db483a536f87520db41ed5369920a0ddc48453638b464a92050c099014126e61e089b89e47059c79151cd80664732767c6091d9d4d5e34882ec954f034c5534ad186662b425fbc48917ed164e28e85929f6711f47d9534f806e10020f5c5c903d53a462eb8e90a69b11ec21048658b2221928cac04323292dfe15e8b7e857f0afc95149f18d4e27c205cc02f01714d1e1b8938aa68316249bc533f8c864cfa998d32119e9028623780a097ef18445fb459388b6164a785d3891e154ca604080e8a29f008c2258347229d4aae1fc83f5139d3896955897491070fcc1fa8e2511060a0c13f9162a623086444c49b988a6114418f83bb13714b0e4bc83fd132525ee4b9899507fa25ea493c92707fa2482960c8f907fa23ca8a3c3cd228d4aae1fe8988a5470f2c8c84997881e265a94cc69b0bb5447e014801d0d26447a946c445003a0b2c0575251803a009c08a85030239493e229845107ee0c7c1e083bb0d9e3c3a923c3bb04bd491635386c104a5485629988dca3630fcc64b918b87e60fd471f842b1c6d457e0ce902ea2bb05d496050f38d32228a82cc01d004641622c1c4510896160a47bd0f311ee0764477513b80b6406a892c1772091448610e85e8a23f1a5c10850f9925e0dc44a05085a10a2552879c1cf039a255a775c58d1dd5437644d83691139435e44f88b106ee226a860c4272182454a7e4c0371f92028a1b9c8d712820dcc4b04f23801e002c74e8e9f21ad107e033841e899f14741f984df099e3c8a824c47500b6067405b90491ab9435e0c9925096db005c00c84ef0972113420f4a918692) (ReplayFast.packedGroup 6 0x25c44b7896d097649cc437886910ae1eac89a89310bea1af64b4861912da0fe41fa85f31d1a247c154863c8beb00740138209022e4b5a19dc96f066a17f4485833b12a61c8438d897112e619fc7e186b510ce21a479388251e0e247c2d185f48d0f0ee42b092628beb0ef405782c112e20cd4014801d0046009c2fa86dd0c221a84055863b02061a6489c89628c770fcc13592f88beb25c40578029003a008c01383671b460f9c049833f01d624c41bd80ab02050cee485833b066a25b41fc83f705560b9c2fa89710d261c4c4b983af0d6221cc3e983db26421bb433d86e70c764a8c498463b86ce1a4c1b489430c621bf22fac3cf067625b41fc83f70da23f0c343872710d221cc3d587d320ea250c3668ee50f821a64498896306ee4d5a19ac96f0e461c7438b895312e225cc19b867f0d6a0ebc71486ae862718ac95142bb92ee0ade4b783fd1321081610385da8283081c5c140af856e05041fc83f70e3a1c4c15d863b0bba22bc19b833505c21a5c05788b3075e08141ed836706261bb433d86b30e06221443592c90edd0c4e1898be724ca091410785f4840b1f4443582bb20c222ba057c33502820adc38e80af04090cd615b81410e2622cc45782bb056e050438e83af112a0cd435e883b1135225645788951136225c7d78884912f0aec1d788af0c76227438190a90cb6219c41b85df04aa4c4244ac2bb075e22bc44d8891866e0da4936463b8c7622ba447c2e10d2e19ea31dc63b02820adc38e88ac8c7722ac354888f24ae0aec15b81410e260fe41fb88b31136225c1d790a924de21bc86e879505c61b1c12a867b11321a4c31d8ada840b2dd4102488f856e050438982bb0d521a5c1fc83f705c219ec36382ff0d66223c4338f270e0622ca447d06105751f364a8914512351dbe95188a88abb1c0c49f439d8f9a1f5219ac89d115a0954154889885ff0ebc1d48950857f095449242b7915e0adc05782bf021a042c453889f02820cdc0e888a3113646bc44a868310d20e4c3d5889d06d20bb2162c92f227a07c414242bb815e227a15bc0af005200740118027113e22440eb924a815f050416288a30d2a0adc44882bb088a0074057839b07f20fdc19a82ff0cf60ad618582b485ff0c4c18f83e68577111400e82b7015e0b140a0845107f200a41fb80230896009c15187150e420f8c17388a3249622cc448869505760cd417f867a866b114401386c70dce058466742b7856e050439088a6856f0b1415b810d11450ade3b782c5066a0adc451888f057622bc44c8113067a4934342889a866b05041ce855d11421dbc1fc83f715d20f9c800831306161bb4142911f0cf61b1c19a48a1873a0d148118ff923211dbe0a08715116515760a0839d088a48bc3b781130e2a283c459833591360aec44e855d06691dbe16288a28a571a5492244a5885232aa19ad0a9115d0b1616281410052007401180270e2a1c84459924b115e0cec34182bb249a1e0492d889885ff3dec62442bb8a560aea162c4bb0282225c1a29257058a22b439092a5115e1a0c356886f10ae05040148027003a008c390924b0e2a0fe41fb844b1142123c61a8c310c7e141428686f105462b5c5e78582858b1c7c0a042b5862a0f9a106c33b042e3be20a0c141112e0ad410688b105fe226419a8255115e19fc1624335915e22c433f8141112e0cec35788671e4e0834014801d0046009c38c87231166492c09388950a56477c92d42ff805200740118027054a227c38c87231166492c45783b7067619fc35788671e4e049c931852b11290ad6106864d1162050444b820d0052007401180270c8622bc19d86b110ce21bc4348873106e3c9c3ca88250fa6129411d8ef705fe492c19a87191166049c44a82b5113a477c295c5570ab6453c45242b59162083438c88b3056a14ac6f989dd1dc114ae0f88141056a0fcc1b3852b0c762a348b1912c8a570efc3b543358052009c00e8023249607c40a08897115e0cec45882b5113e1ca40e8889526de2274295833521ad14ae80c825511310cd6222801d0d9a0e2c89680af05090bfe0f888b1041a18dc15a83f30e461c5c44f88b3075e0f6c86b836d066a22744548ddb0a56095444c92770edd08360a083f907ee452c1069067112e22c4456889f06661c9c45786b110de21cc42b87d320ea2274772869b05fe18f2951c20f0669419e8a5839522960cfc1708141056a0fe41fa83e7063626e434d9066841b452c0a08205056a08341de9000a29722bc44d914b13914a66308909aa297452c0a0820d113622c41b8925b84aa22728a5c2b5116222bc44d8fa92296223c92d836721ae0dc46d183bb1139496e45789c91135452e0a0889711623f0c4338f27094a452c45052258102351a886c685227943e63f191f0951b22c444d837b112124de9b489148ccb264c49b837712b118ee44b889b03ea22a217fd10d11610aee2af8894840b225c45682ab113d050610288b105fe0504103910c82830bfc30888b1040a0fe41f981410cda176c8864141951a18ec15d83bd05fe18441fc83f3003a008c87c85db0cca023c0a0848aa1f322c4102910d05fd2a3654688b105fe18449c582c4951b095431d433587f20fcc94c42ff840a114c22282ff0c6a2a3419a8e85868242d219ac63b04aa22c47d4833505892a3613882fe8f830fe41fb82e126f5)) (q (ReplayFast.packedGroup 6 0x250435c892f15224a64497894107f20fcc548862f24ce25540f88fc482af04a4081895f12b20ff44aa914d10d2209416683fd12aa453443488250f56055a166ca5d0a5625844af868112ae02bc1fc83f70d3a3b944a082cd057e3c846f98537073e235a15fc11306e5055e52e852b12c2255c0578451089624bc166823b0d9a0f1c7ef82bf06ce0dec62088d702ae23bc2bd81cf09fe22ea15fd2671be616ec1c786e10a6e235a11dc92f12822a4435c92670b76426a094c10307f20fdc3888129131a263c19b867f0476262435783fd10e625d43e9936f128e3b9434e893506ee406415f423b931a1c444c7867f066e1a9c357886910e61eac3e9936f128e1b343e0893506ee49a2094c1030e221a9c05783f907ea07440ec823b11fe232c1e682c90252260c18385eb1332103c32786430c9a02043508e01037a3c2c2c68e02860f08ec0ec88cb03ae238c086833a847707640e881d714ba1c4435380af066e1ac443788730f2a1f4c183858f0bc20f3432786430c9a020435080e900ea02bc285903f0116084c11d80ab11a118b6094850a8bc30cdc3888451089624042bd936f1fbe23b22c7c2c909fe22da183c103066e1ac443987d310e220a4434882510ce20dc0e8871107ee0fd419d85eb0c5a1a6c28282c910be240447988fb11d6155c29983770b1e0f6c74a8427060e196c2f0462d94ba1a9c1fc83f707ea19ec38491ce8677040c38881d105c31a1c96042b58d264912081c33b056a0b842a6895312ce1c44316869500520074011802702051a564a9896703a223c4343c2c90a0918b64b3868712a515364a9896712de1ca42a6862d0d0f076445e462d92ce25cc014801d0046009c3168963020704340eb81028c5b0cdc014801d0046009c8d781d710ce040c0e888f10726438c4a1454d92e625bc19b8a5d08a20fdc22583f50d0e1a544b191af10ce202c2a6810b12620da44a183930afe23c442f8a1d12c915361b38451088a00a400e8023004e040c2a6837506d624c44a186970c5a1bf234ac029003a008c013810d0222040c1ba89308d0f0fe4014801d07ee008c013850d0d2a399c33d86c712860da41b589310226040a31ec8f1229e2592170c2b506761cb417082b506761cba1c4c8530c790b8617082b512a60cec4b3896d12de4c34225844509420fe4014801d07ee008c01392450dda1bc4349869712d224c41c4894304aa247c15490d303a20dd4478839302050e2685488730fa60da43ea8e331c5a2e4442e42e1856a254c4b6896f07f20fcc1fa82e105c619b4173893112860aa41b4891f1d1a21740f88b830be50ad61c4871507121c7c380838907360ad41c4897312da25bc34386bd123e0a9c485925716ea25ac49882192152219c41b8f270bbe196c8a246bd87121c041cd86bd068a4c5235ec3890676112c22284a10e0202bc1fc801d07ee008c99086ed0de20204867809301d11a1e1c4833b08961114250870107f20fcc1fb8be70dda1bc40408d470b9a08a492b85f30b621a4c55485db0492322a2e6c3f52662068e18781a287131c0419d83890896111438c84a10b9a247c34383f507f23a3435e876f843617ea35ed12f04e20202343c71907ea0fe474683c107ce0d142fd45cd87121c641e085cd0beb0f9c1a285fb07f20fd418785e88b9b0e244b783c10b9a1af445e45cd8b9a25c41c4896f0e3225b4225833b088a12841e0896708a20fd409c84ff02561a1c4b1854b00e6242c2998931054e08547018e0b1ffe07d44d88055235517364b8838912de1c644b6844b0676111425083c1015e0fe41fa85cd12d63a3448f850b0d0e242c1538215136201d42fa8701859602ba2e6c38906761c64225844509420f042e686870a151af61b39001202624c2343c0af059e022c2facda301d203ac14180808b9b17741c487190bf50e264b8833b12ce02bc4b986b5071225942ad896f0e4a19fc16986ad10ce3c9c8a2868724c6477c48f88f1074e250c380838707cd0e264b889730d6a259c0578029003a008c013896f0e4a19fc16986ad10ce21a47938825228a049c48f88f116ae453c38083e70aae0d9c8ef89dd12860e24081433b866a0cec4b785cd12e6152419b833d0662254c45e89310e42140c039897112c604ac0948965111223c22a4c96f12e602bc2a48953059e1c841a289710cfe1abc4338f271e0e247c1de83e720020e1c9c3454992de25b44b983cf0e4e1ac44338873106e1ef43e985f506ce1af44a182e30d8e15243b789308a931af44a186c706ce00a400e8023004e0dd4081854904aa12ac48f896924ae49dc4b5476f87f20fdc34b834124ca19ec1048325063e0d0a35ec36916ea24c22fac3af07b60aa448f825513fa250a2e6c33b12de1c4c38d897112a619fc19b86af10d21eac2fa85cd06820d2449888bd06ee3ed22fac2c7015d173619d80af0bea022c4b7833512da1c6c4a983370e2625c433f83f907ee1abc43987d30d7a1dbc2e885cd04a23b9410d8943123e0aa49b7476f866a25bc38989710e36254c33f83370d5e21a43d586bd254644cc49846bd92de19fc19b86af10de215c35e896c8beb25bc19a896d06761c6c4a983370e2625c433f85f512c61abc43788570d7a25bc38989710cfe1c6c4a983370d5e21a441283f907ee1a6477289430d720db436e861125464e1a2fac8bd12a6) (q (ReplayFast.packedGroup 6 0x16649a381cd041a4d6447f81351251055e0ff836702ad0a3e0ff8367021e020c38d8ae50222043c0ff869106ce0cac1478ef313390a3e087808303fe0a3c1b382bf13920cac3488367059a232c3d980af041a0f6c49483ad11fe15c47db42cd86561a4417480af226a1eac3d793710f9e14e40e6820d11c623fc4948571150d0afe08780830e3607fc05782a305520aac15b89291226086c10382bf0593022c91542bf8976232c0e688ff0592142215bc36713910a3e1b389c913410836154901883ff0444081810f01061c6c1fc83f703fe267c4d08961139242a41b4837510ce253c472879910161b347728255225a1a64495890112f20aa41d581cd119a08348ed8501130908360ce828e83ff1c6c17481ff12be0ddc2d183f50b6202bc00e80271c5a109c2168c8f041a25dc4de85031a6233ca106c01d004e12ec78441ff8d160ba40578023089627241bb837b1522235c3668255225a02ac065891d0b46039c07182a3058e01d43d8893682af27240874083821e0444222844b09421cbc04189a10d0a0cc485488690f56055c1e082e9015e007401382cb1b460454094c0af0596368c00e802303fd020e088872f0782112c22284a1021e02bc00e80230106263419890a910d21eac09482cb1b4649a41bd81ff11b904a685488690f560cc434581568107043c34581110106267419886b110d21eac0ab81110e5e04441e080af059617d2041c1110e5e0f0422584450942043c08180af003a008c2478129041a38b41bd837111c6253405586cd04aa0b2c81180eb225a020c049420d891e1cbc228844507ea0e642a888e30a6e394c21481d5195205244654129821e1a2c08190a910d21eac198848f0252055e1b382ec8253044439783c108961114250810f015e00740118e2d06f60dc41658da3025207fc46a412987f20fdc77286990a19043e08884450896083409483c10e3612840ab8fa9126a24ec3568869104a043c057801d00460b2c6d188b903aa234c0ffc0ab2046024c075410f87320e1c469892d0a6e043a0abc129072a0cfc85a41298222055c0ff8129125d07fe0ab82b71276055c0ff82b7822204a211dc30f06824cc20ffc20d066e19fc0ab81110d4e040c05783f907ee24e40ff83791522234c17186cd1dca095478785d512323a0c1548905042a0ada0ffc939066e19fc35788670f7a02bc11d82c71be60aa448c8255057d055e1068157125e044449d8fa9066e1abc43488251e0a219c3de836707f20fdc11d81ff0d7224b4772869912660b343708539071e234a166c9330cba1b4c26141ff86ce0fe41f981ff0c22081c2ed8699126644e4469838f057f1904496423b927624e41fc83f5120a17ec1558e8d047624620ffc67f066e07fc35742b7936210b4852423b8cfe0cdc77e86ae841b044449e812902af09c49514129825242d41a085fa82530fe41fa85e9061e42d2088c7190e2e055c08883d702510446106815702223ea411d82bf066e0adc7798934856f055c088823b056e075c46942b782ae0834088823b057e0cdc35888690f563ea4176423b8252190c15180af0c9a02ac3504111841a040c0ab823b0222044c71282b712ee0cdc33f86af10ce1ef432082c50d9a0b3215bc103056e1a0c19b86af10ce21a43de88250c823a5416286b3059b0e3489681d125810b164a283fd129104460ab82bf02ae1c4411d820d0222419452e86a707f20fdc33d86b3058904460818111059a072417042cd91b60ff446f423b841a040c0ab87110d4e114422283f70046112c2f587c10d661c24366823b0aa20afc19b867f058a2b5c16686b110d2209474a86df0a6e044446d42cd8cfe0cdc013845102c21acc4c5894711ba25f41d4840f0d5e219c3de8f2b11050b1616288c303a62372162c67f066e1ac443488250dbe14dc0ec88b4857f26340eb88e28477055c1068129054608ec085898d03b2232a11dc6a70f821acc34d80af07f20fcc00e8023066e19fc08586af10d2209436e86110bb608243268093265108360ab871102521a9c4d0898f066e1ac443387bd041a0afc162894f03a224041e689c9127a1f04359870904750b1638886a70d9a1f044e4893c857f1c4415186a7015e0d9c15f894f0d9a1f0449e837511ca18ac12a80ab12560a14152820712290afe1b48313127908360818a5d0e2226844c783370d62219c3de86a707f20fdc4c983fd12f2083449e869d1dca19ec4a786b30e121c2c11d836b0226239211dc3a906aa053c0e881d912024cf4466420d8e22272441b8369129e095449582a5122a17bc93b899a82af2974081815712c214ac15a908482af255c081895f02521b4433f815712b20ff48a6895510ce21a43d58825041a250411d82bf060d083641b895907fa25541fc83f71dca1a744978255123a083493381f5121217bc93b895a841b24bc33f836706f6190c05788d701560a8c162415792ae19fc36882a30d4e02bc1fc83f70d5a21a43d58825059a1b3477287c10d3224bc4aa83310a662a4c46b815706ce0cea0abc2a3015e499c37081f10c220e3c740412994ba040c228844507f20fdc1fa812912ae257c0ab85eb12b60ad44b0867f0d5a21a43d58825059a3b9434c89550a9614cc2f8864f1212380c214820c867718ac055919a859b258418982cc860f1ae474a8f2112aa14dc08988d6859b) (ReplayFast.packedGroup 6 0x55e222844b02ae128419d808307e6391219dc4450896055c250833b01060c4c1aa825307ea0fcc285833f0dce46c4295872d07ee0fe437889d50d8e1bb4057842b08de326c1b482cf168a320a1b4c5fb08a60fe401483f51d16097a19fc313088a112c250835504a60fd439787250e12044484f833f0bf50d5604183f307ea1afc5fe433f815e0b3c1a283f707ea13ec1908e9a8677111422581570942020c1f9811110da0c4c26e8253003a008c04983f907e63b8c42c824d0bb61b9439789b9003a009c1f39001073204520abc0830b460fcc722808307e610ac0ab8c9c86630cf477d86b082af020c1f985a310da0c4c26e825309fa008c82192570856055c4c188c1067a1ac443388711e4e1cec09f8121024623d435980af16fe248c8a289870e16122a0abc42b081e2664463833d02ae1ac2196c99713010cae5a9842b17fd0c4e04183f3181d0bfe04183f310d90bee237914321de1052170c46f0c66124a169c033095d0b4619b86af10fe4962166c05b242d07d60fa910c858b1c2478742bf83e2443215ac2b512f2239429a898e856b4c3c90a88da84ef0074013811b04ee1daa147c27301d509de00e8027072d08e61fc83f31f350846228844b0e1215e2102c205084e10b46514205894a3952101c99f12c20aac48a41278ba23b3a041c0830c9e1114225885b0106190c0579329040a020c2f881268347234446b82ab11c1040e7cf87268107049c2d88083020602bc1fc83f307ee008c1fa82110da21a4c31892a30bb607c410393210bf6068c396858504060a8c15c827705ce19ec2f486b30dce1b1c10982b5097649444de85a32086059476e86db051e01dc11c92de856b049c108869307f20fcc31880830346080c1fa85db040e17ec05782b90bd2084c99083f705460b9c33d86c70d6607c49518274851f244c48389092252241213ac275122e240c4838909120a0edc1ce42758472257c4aa91c7123908e617f8333046a1e3c3c98f270fa21f343ea855c84071114225885b040508364868955054a2482101c12707f2084434983f30c62176c103863b0405068e09383f904221a4c1f986310bb6081c10683f5266202bc16581a284230834041845300521c9c1088ae720450846057820d01061c9c16585cc841b020c10687270e4a0e641f183dd20024942106c12707f20fcc34986f50bb609d4093869307f20fcc37a85db088a112c42d86f5015e09fc35042038d4202ba09ac0372041049e093864d0896049c22292ba824f020c1018135024e1cb4327820c824f049c38e81108407049c10886a90be61c7410180ae8423084409380af07f200741fb8023004e1bb43788859208605247718e83202d084652e811084071aa417d8e6682af21c4092873b027d04d6093871f0221049e147808302ae02bc22883f90052007422583f5026a1c9439482d30c8602041068075056a13fc04585790bf24e0c2f48321042601cc10882bf024e080c4c8897f1326244496988f8824f24f449d8935120a23ac9c5812710fe49d2101c68f04722454489890f11ce080c0934239865a08e215fc9a3132a24fc9a48916856b020c09a8725058a020c09a8729015e1c9416986430102114c01486e3248e020c09a8729015e1c941698643068a007401386a107ce06148008114826b0ad40ab85030206020c0ab87270c9e02bc32186a1051e0b1409a82bb84de38ca09ac7270c9e0834124824f14ba114c22883f907ee0fd415d81350b760afc34e901507161b3c33d8bc3084e2efa15fc027003a045215dc7270c86193c05786a1015602ba147c08302ae040c057828f05761c9c15f82c505a2083432182490b0a12ec1fa859f0b32095c17083130b760b32189c08107ea0c4c7348d671c1a395c8928e6c86270fd42138e071cba39846b0830782ee14f2170c665022604d2166cde5084e377a162c01d0046024c699820c857f0a3c281815685770a3c15ac72302210a3e0418725015e1ca4169820d06ce114c014828f219e491c6d1428f88a21c94057872905a600741fb802308960fd4049834507ce0c741df857f1765083605780eb01d2190c60341ff84d609420abc1110c9a0444321808302ae0aec08192c30cfe04444bd864f0d5a020405780e910ce1ef479381ff040b008c82141ff8d6a09048a28927054244bc1e190850c820b120abc2bb0206044438f90850e3a020c4bd83f707ea141442f8557075e0cdc3828a0b110904460ff85fc8107020c088815703ff495c2f94157810604442fe4141891617f209ac959118a074c46f410f87f20fdc44740838222020c09a810f0e2a2572087c083056a0b8c088813512961a9c36087c11272043c222844b06d2001c0ab8713094104d6088810f01060ad417386a70d821f04349844507f20fcc225813505561c4c250800703fe050448241ff82060fd4608842916b2055c7b683670955055e34983f907e6217471681f10dea176a09ac1350206044404182b5088a112c1fa87130942255c2478c1108522d6434983f907e6008c7718b82826b1c54041410f81060ad4173811102060ad4171894d0d4e1b043e0893b133a1a4c22283f907e6112c3898715094226344af848f05560da471689130dea0812041c111015e11441fc83f7021e020c38d81ff06ce0a3c0ab899d12be26844bb832b0d323b944a685031196)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x193472240278106049c2cc83f31c9e043c1b48083024e16642cf807309c6112c8a78023004e032c089850101c6044443787ed020604a4433869f07ee0fd427d8121015e0fcc0ab8c01192e354c82c819d01b222dc4748df9067a0a24145874082af043c1b48083024e16642cf807309c6044c28080e3022221bc3f6844b229e008c01380cb020604a4218846f0b0a02bc1f9801d059a318c82c809301b208a416a815704e6355a0abc63922fe232447e87ff039a4392094c08307e60fd48c5842b1c7249fc6a7410381060fcc71f8e41086649fc6a84027824e01cc1fb83f50b3213ec190831106d202bc08182bd004e01d40ff80ea8223221c358833d117d009e089812700e614042cc80e3015e453c2cf8111117e22dc44388671e4e04a445d81c9116a009c055845104aa212a013c027003a045a094c7210e36233446786b507721c0a088c12700e60fdc1fa859909f6048419880e282070fdc1fa81270b3201cc27d83212661038e1fb83f5024e166403984fb0642453c280811311fe038c99888cb063a02bc15e81cd04ee257a071c12700e6140446580830b32453c47f899d07ee0fd427d831d06d202bc1f980230896032c07181cd12be1c8438d82cf0206039c14192d91ca1038e093810f00e6140446580830b32453c47f83f3003a008c049891300ee32640ce8c6280e7049c04180730e361c4c089850906d2167c2cc810f015e114c01480230896055c8d8812903ea17f408881610156038c0659083228d0586057845107f20fdc011844b004e099407180cb228e0584772869b24a1044605780eb022202ac101820d0a72068a0fac0af08a2008c2258027058e03ac07480ab0196451c7ef8160825301cc0898509015e0fe41fa8e8d03ea0ae42fd85f3040e0b22088c08307e60fd46418df7085637d2039c1130a12052403981130a120da417f8127021e0fe41fb8111041e1bc4349820f04a61acc376823902961c842cf85990dfa04a485a9250825307c40a1814b015e008c225810b0252081c0558fb701c603ac0c682a326ee084c13a420f81060fcc1fa832b17f504a605784510156212a039c1130a120da40938599015e1c9c0ab8129059e03ac07480af003a008c2258027028601cc08e8dad041e3b9c86780ca82530fd41b4815702261424393801d004e4cc4190831b00e60474094820f815e0f8c0c280ea82af044c972412b82ea457a093c083022611442228c170896128417f815720d2043c05783f700460fd4282850d0e5e1c9442f812b068e1c342bb8327024e46c415a81f5019602ac07141f587f20fd4746876e824f044c222844b0942305c17f81570e4a0fdc1fa850510be1c34286872f015e0fe404589cf068e114c0148127070e097a093c127015d055e08983f707ea055c12986930a0a143442f812b27021144225872d0afe0d1c1df834282af0fdc1fc86f10d82044c05783f707ea1414286872d10be160c1a383bf024f0b2c1f3410f822611141fb844b07ea258c189810f12de1a0c09384a105fe094c282815710be4914363855712e61e044a141278226258c4b78683021e0c4c1b486ad05fe219c1298f270d66049c92286c712e6250c1d98702824f044c4b1896f0d0625b404186ad10de20cc2cf859906d22234229844507e60fa41fa8971024e18d44b486190b7e38ec7218e4d1c9216a423785111d6d049e4b8810f07f20fcc09385db03e2044c4b1896f0d06083c89e8930824f043c189836905fe094c359811312c625bc34180830d5a21a44128f050b32111400e83f7004e0fd430881270dba0d9c26284ad12ca140427d811b06224b5a0abc9670226258c228844512e241a4299833a821f25bc33e86ad10d23c14437883312da19f4189811312c6020c00e8027098a197c2568965021e25c48ec89670a02046c34d89690c3216fa087c96f0cce19f43368083015e0fe400e83f7004e1a4c37686f1021e25a408e89310b8607d40f88e831215044e26e815706d20bfc189808307e60074011832d04a608442c285990a0625bc45e833d0226152416080931c82326423784930bf61fdc2ee90f882270cf41fc83f70d821c6c772897112a6250c33f836d0d5e074c43488d90f56044c93489308583055c1088503117a25bc19e84fd12ca0c4c1b482ff04a61acc057801d004625cc2a485610126242c478927110ce3c9c8a2891f017e1c0c07483af0582254a108c31302ae0da417f825301060fcc4b3836b0a561b1c4b98943067e0844720855b0abe18f2108c5570422477c27f888512de22f44358372867f055c4b3858d067d0dce19e86b086d7055c4b3833f0b1a0c4c0ab836905fe094c1b583f3067e259c04185891c810dae384872486d3111422592ba86ab167c725433f89ae0cee04183f31c950cb604183f30659055e1f9815701060cb61fa8e3c82af111422581570a06128404183f3065a21b42fe86990bf61114225850309420fd427f831307f2094c10893311d160c6c7f1814909fe094c108802907ee008c225810d0676032c8228ee6867702bc074928d01c50cb6222844b02ae140c2508313015e114c0458355065a1bb4163872f0c6a493c6d1828301d50cb6222844b02ae140c25080af01160cec27f808307f20fcc26e81110bb617b412292d906590cee04183f30675055e0ab869902210cee64d842b1c85) (ReplayFast.packedGroup 6 0x864351842b08de06943fd8f030ff23eac87b81970336016c804809b0b1a0fb401891892056083c11881c70f750fa66c0910b1bd904266cf910b1c9903ce1f4810901e6430c64e43f58db23e521f9c6a30d4a1042079c3f301e6430c1328dfe87e7430c6ea43e98212430c725432b884e01540198bf5256e01f440284008213099408442e19e3e073c4df4109884e11bc170858d22b61fe43fb87fb0fb23a7c3f18f0302120cac04d805b2012440c5678ea500ae15548dc818f0336086435183e318fa442c63743e387da00cc5fa8f97041e413c8ed432b8fb21224040842708de0fb46968c5f1a6e2e3c5c6805500662fd47cb92b700fa100409c84bb097a08b47bc9195013a348a084d15b0fee1f8c74f87f90fb21224040842708de10ec01c92a70b6e0ffc195805b20123a9402b85552372042410c8811107a177a195cc6b01e63512170cdeb084e0b8402d900908de0fa48a18cb50656073c1f991ab0b7639ca195c0391e3e46b42dd822f1c250b8624480811ada0c146a0404b87c60cac025427d8032437a025c3e3086209f417083f90c8e10ac02a8adf0fee1fec3f18f03256e0fd42ee803100fa08a40258d0285c310c41f1827d18ba109c323858d05c110ee213915b00724afa218c3e304fa346a20ac033084e11bc3fc87f70ff61f643f18f031f2e10040d292b90b7a44fa207c7611f62483a1fbd04b2132138c94340f395be03cc08843e387c60fdc139905b1a050fde1f182731a360fdc56f8c5c87ef0fdc8038ce487f3401c62a43f78ff63c0c1fa811118b90fd68038cdc87d3109c02d9009007211bc3fc87f70fb23a7c3f1840107fe015c8dc85bd20b90f8e1f1803904e6338a1f1c3e307d20fd4213915b0ff21f6420083ff097a12ec2db85bd0b62456c3fb87e30ffe3d243fc84270c2211bc1398cef007a052416e8ccb00c2410c11483f70c6e2f642f943f797122e142c6846f07da47f467b83f725a233621fbcfab02d6145c04e8ff10a7d0b768ad87f70fc63a7c213805b20122b3c752855505ba46e21fac3e31a36109c0a4923d1ade016c8048e7507e642f4889875f0b0a1f9c5f591b887e7063c0c9910b1b6d0fa6213846f07da37ac2c6915b0ff21f6420083ff097612f47d58ce3178e2f2c0a48283232a37346c181770a2e027430b853e84eb109c02a92b704ea01f21f1c3c307c609cc62e43e3a2b6190c319409d813a439a1e1c2731a350ee604c8a6b2526185490343b39eee14221d6c04126e6136c0a485b115390e8612683138c9e0c4a161d04510590a5612682c3052a33d21cec56d0aea1cb219fc46f067d007600e8624873700746ce4397803a2b02098c01d0261088e00e8222825f0074097438f803a421a1c6c01d15310de600e85c486e7007432c436d803a3d521b5c01d0d850da600e909486ab00747a0420b803a082a1a3c01d08ad040600e810080570074015433f806a307c2c29212867b08a4120824f055e10ec7a6433b850e2cb219ac2492256039c90e43318c721baa195c64706550cb621382c086570934189d02d20850b062378f31187218dc16042ff90863fca16fc4970b0a3db216ed1db05123ba478942d5807605ec07b814910b2405a168c14923290b3e3218fec80e701cc6019002858316140e142bda1023f0215cc125042e445a15ad3291d9509de1148637194909d610b8bc084a705e43a842398dca3fba113c50d0346142a110c01d01ee203a108c60b04bd083e16e82df0e6108361d0926484070e8485a41c38de6119c3cb89b708aa070a0ffc1a708f205bc81741f5955e07440e681c91459068e34c8fa082e31b640b8418b8066100a0b0c4bb1e3905766fd80811a85055e00e80f7008605747e781c51dbe04c2093c05b08ee3f1c001903082433e640734113803a0884113802a822310ac758410f82ce3fa459240af86b6097a055c38b04bd020e1cd83e680e74adc28d8f80804f034c6fa402385961cba00ec073003a009c05784890046193c0754023803a020c011858b021e009a011c01d015e114422280830046259c088858d067602ac2a8408381060fcc1fa81031c79044601387110e3e1532011c111004d007604183f3003a393c1fa808307e638f4013864d0106044c1f98e4501060fcc0138637015e0c043fc87f710a23a7c99380231ab203349218d028047009c090863701060fcc18087f910a2055c0938f6d19fa448c0114127810602bc228844507e6027c06681271aa6062c4ef4157804e048431b80af01060fcc18088010f061fe4428858b0c9e0fe49638157019a34ec5ca8d53215e3c2c693415781060fcc7b68cfc824318dc18087f910a20482093c083015e0fcc67880cd1a9104860ab8121024d055e04180af07e603346ac412781060fcc6814121a246490c2cf802381060fcc0118ee31b9d044e013864d003a020c1f981130242049c094d0cd1c8d049e04183f30b160d544b341118e3a1c5c39181108243044c04183f3219a38fa089c01d004e020c1f981131c8216240874113804e1634087c33512cd00a62cc8f6c803b008c8218451089616647bd802714ba02bc2298029003a022c127850b09e6043c7e6857f078a0f2412f411192e625c44b789530cfe0b42087c599004e1c6438885770a1a23dc2c788c303a222ea081c42b1939038e2379177233d01ce013808307e6)) (q (ReplayFast.packedGroup 6 0x15762c6817525b5156e2ad90071be1156e237863919a64ab46f5427b8db209ec7af45518c160b3a2a6c38d1a05115695e84548a9316c40a0453f8c724ab229dc4e3174514de11482ab243e024a29ac46f085600bc198451b881a012a0b0c5b102c10dbe23185cf06de2d847d144a59fb6411a247cc9f107d11ae2358d4487c70a9c8c442ff80b60bfa1c6c26b081a027c02541119a8a31ac0888d3686c331840408c8285f7109c2158c9685031b6429d884480231034008419b84e632ea067cf970b7232b43a380ce82130794015401180960424140826b000e1f746658d1b00b600442c6809b170a2e2c5c48d0319b2109c8ad911305f640243fc87f7031e065c0cd8d1f008e03dc7d587d91d3e1f8c80785291d4a46e476c821909c60f8c67b8c5d26aa0fd412484bb0a2a12e46bd81490fb6169417c918306c219ea1c1c27f1a990a06025810907063e4c1c68281091e35d2225c17b1a550e361408e7687073484136804a80d301a41c641c78912071c040432b80660e0a084c44b0212012c13587dd0c2216340f884891a06456c0408aa70ff21fdc3fd82a318ba1f643f18f030655112e025826b1a35042608487dd00950426025826b1a360424225826d1a01112e025848904da0b12084c58d03e20424681427581a632d2084d1430ff63c0c3fb87e30ff21f64213803302123e5c20084bf04e90cf633584d5239d071e151832a819f162c213902b039e04ec85e905d174d012e067804b067a071c6698d02838f071c2258ce2838f109c308853108de12246718ccb0b764a9c0ac87d7038e31743f1859100aa46ac0d2813909c63d2a06cc64301b110562918354867b033c19e8d20882716c41fc433d8096033c003833c87f3167c32183f8867b2e2c99f41c798ba347c2c581c6860b03cc69040d988da466432b40cf860a012c19e80cf00b6104c8488c9d09123b2c7c780d91c9e4b647fe441380b610ac80490911f1e393a067c4131d9612940678e27090e10548488c9c894b334c6ac448799a637fa20ac03116ed104e8488dd4867b0c14025833d0896109c02d90091f1e37ba19ec4270c220cf401c85bb07063b2c7c78c071ae50cf6308848916c634e2182c04b04e60cf4182842700b6402497943799baa416c640429389121bcc2cf80f30c862af4243872f07f21c941e0829306f10fe63798abd08d90c161398305067b4244728430589122d8c6ba42c582b232ea161c5cf1c9d088e1878222852b109c237914317ea1fe43fb81390fb21f8c7cb81a509761e8a0e3c03100aa10ac23782fb22861fe43fb87fb082a1f643f18f0307063e5c0d2807d0b7a2eda084c055085611bc019914305f61fe43fb87d90fc63e5c20084130d1a201a079c5910de643c43218abd0e4a1324162846c81831b640bb8b00809703040848305009603cc00382c3067a12940e38d1f07f2098c67b41c7838e016c008800718ba2e2c14a8cd8894b071c23783f7245a1fdc74f90bd1d4a063c143805b07ee3ff4008846f1a3e31745c58cd919de01042948b450c1e33dc1ad90b287ef18e467742c3809603cc6714295849a48749b99043023e0a542e9802105850b361fb82cc8877052407b817d1ec10fa60c782dda6e6047c80783631059030602580f319960fa402580f30182034c67740c187d20c14084804b01e60b742c6846f22fe1ffc7a48b450c72001c5c580c119ed0b76182810907d20b7402580f319b2129468f84318b32484a16ec3050212012c07982dd197a10ec66042dd8912012c07983e902b2340a060c0612452410c0be80c105b90fa61828109009603cc2c6846f07d231742188ce28987136c284443188562b7c01887f717ea1f8c09c81a509b641fa1f4cce3067b10ec6814305809603cc68d42dd80c20cf2084c04b1a4203ce1f48109086203cc18284c30a360b741378e2108de14ac132848925b114ae36c858d245a1fe47d58f2d1799146e6ea805b0022163421391132012063c28d82652216370a28dc5d91aed130e2378b4509860b7425644c38b1a11bc8bf87f71d3e42f40c7805b0c723ff45a280111b0609bc8858e30860b0c14261843b0a3610ec6ac451b81a637fa21dc5bb0875130e244840f02b21764696440f9a5e034c6de4305881e0c1423784af968a12b61378e20894b11bc2c6917f0ff214443fb87f30ee62d140b5819511160bf2207c489081d115669181591af1103e6ea81591a71042608483e9a1b603ca084c43108aa0fa4079810905ba17646fe42dd80b61634213843b0072456c88982fb20121fe43fb81970fb23a7c3f183ff1d4a46e4970927682130fa416e858d094a0aec0bb90490212063c20790bc894b016c2c6803b08de2c940c98fc70eba1d840768fab1f62052478b920f0976490471942dd884e10ec01c915b0ff20b7486c448f80b61634728842722264024881818f1cf2442c6dd43e980b616346e9842722264024881818f07d11156861845488af0d74416445581e6114e24484459aea0564728443181e61114218444b860a112a222d0db088911461378e30888b39dc2228deb1c96112e02d846f084e4a9c80487d71d3e1f8c85e8ea500ae15548dc819b04323a2488a879a888b37ac1828e4a87bf0f7c7dd443181e6430c725848902b235ba1fcd327212e47e2199c3331d4e2b420e3cadf0fee3a7c75287e3256e) (q (ReplayFast.packedGroup 6 0x174400383f8867f172c7d142df98ba034c665425da6b6097459642dd8b3e463a166c6f71a090a4e6e4843b1af909de6c28c83257a37e2039c38d1995012e28d804b054601cc9ba827705260b168d382b9884e11bc3a787530fc63c0c76691f1011a4ae48fb934f042e0ce42d3868d0f210a4e13b804b00e6109c3d68c8084ef01cc268912300961224039842718ea4b2c9ba87ad10a21fe49458cb505460b9c16280f3197105860178055085611bc3a7875310a21f8c78187f923e2069403d8f73092a4a2c15c407380e63e0402a842b08de1d3c3a988510fc63c0c3fc91f11ee609dc24a4073809601cc6ea8cd305be0cfc0b0800720b637a45e28127059a360414984db0292484c284856f05b90cfe039804b1baa0b7c19f837918fd0cfe069905b1a6d0b7e66983b305be001c19f81750b1a049c2088b4b18de4dcc08f85b10ba6171c33d835d14ce31e2208c40d07410cfe02d8c7b067e4b1c1318dc8867f0934237874f0fc6193c19f43b399a60b7c1d98c7d1bce05d42c681271afe4dcc21d85b10773299c71843b399a64c9c3af87e700b63ff431b846f059a31ec126833e859b05d4166433f8bf6136c0a483b285bf32040698d38859b016c166429398fa416c6f6416184ce31fa081c6a50831022e0ba86d926aa0584586407380e616cc045804b00e6040c149826700960b7c01a80a30e9e3a7c9939031217a063c65c8a7316d60b7463b42df88de4ab431b824d006a028c3a78e9f264e42f40c787e314e6016c16f85fb1eee4c842fe85990b8e15f428287091fb50b7e23792ad0c6e09342c681751cf2098c71885fd0db22fa2149c03501461d3c74f9327206242f40c78a7305262d7c63982dd19610a4e149824d006a028c3a78e9f206242f40c78a730c9e4c8416e8db6852700d4051874f1d3e4c9c73a408b80e6012c151808b08560b7a045c04b00e6040c133808a84eb14a476c408b852609d402d803508de326c0ba9105205e1d3c0ce87e301163932149c05b0c22448c3a78e9f0fc64c9c2378c9d0116393a13acc9704ea099c724427580b611bc30891230e9e3a7c3f193271c8e022e2cc841080e709d4045863700e5022e215808a80e70154215807284eb0a4c081833f200e012c13a803502ea163488288510ff21d3c01a846f25b618dc0698a73081a2dac65d8297077232e4242859907be0af469993310b620c841878b0d1f7218540c781b51e4a31da15ec485047e092c15e427584ea012a1dac0f91f7a111c25c433f8526401c02581031ade31b40ba858d049a35d469985b1161a098c36c8d4c826304c40e2429382060a4c02542c385e2046a149c33f13ca392a081c3b521fe00d405188510ff2001c206804b0526040c94583f901e60b0a149c0d305250ed6669803501461d3c3f1804b08de0ed402d85b3193a167c208c24d0c9e17f42fd92f90bba1a647bf8418876b00d405188510ff21d4c781874f0fc6012c23783b525160cfc02a81a500f6138c09c8e4f09ae43221dac42b067f32740698d5885bf016c01a809907da028c97890030e9e08c41158e9f0fc6083c75290bd0aaa0ed409186a30519022e01a8be08097012c045838d19dd04468d387531d9a4d3c2d8874f0fc6286c9b391f081170b7c61c8637084e11bc798918d234e161425d874f0ea614143f18ecd09c64d3c20885b11e71012e206804b05be022c0888c810583469c3a98f030e9e1f8c213918d0e6e1a34237803706621512088c2df01162b2408892cb1969044616f8c43022211bc16f8427006e0cc424482c1010234da088c08b08de0b7c21380370662448c3a98f310dd6310c78185850c6e070c088408b85be0cfc2378427006e001c798918d234e1bac621873709761d5c42886370b623d243fc928b0b1a161460b8d6f1cea022c2fe433f88de0b7c213803706623cc43758c430b0a18dc0e183fb08a50446244808102210b7e206804b067e0b7c2438e150862279464544319b8a416c70d912310a21fe43a78e15006a05d41dc84311c31121e16f848687770f3c39743ad8ab21d9a19fcdff05bf0eb419f840d05be18e49b68e5085bf0cfc28d855b159232741d6912310a21fe423782de875b0cfc28d855b2246392c3ab8ac9193a0eb47288643181e302c7a485610776356403084e51c9e410c045c59900c208a4127824121022cb4904828701160ab487683cf1f76122a272c33f1c96146c2ad8ac9193a11bc891874f0eae0eb47288561077635642c6817500c21d5475f8fb10fe63ad431484bb09ca16c40a4803d0a1214dc27180051eb60ba46d080f70235139628d855b006a0cfc725840d1592327423791230e9e0eb472887e302ea29ac04c92930d6e1d5475f86290d12190c6048c0d0bfa17cc11482410bba17a42d286050f6a20bc3dc85bf09ca3a5c005841887772b2464e846f2246392c6078c0b0eaa3ec43a78e9f071a1224058805b1d5e0a1c15480e702ea163499381e31c9e04e42cc90ed262602544fd848b077608422b0c46f2559157e3728726875b11bc29f8e4a867f146c2ad8cd322461d3c3f98e9f0eae3ad401a846f0abe010482d833f1cee163426d8149242614242cc84e31cf23d6c9938dbb1aea03dc03081090759157e89187551d7e2b242378b67196a2dac95681750b1a18dc31c8cbb208e118c2e784bb1fc9156e6ea855b0a35) (ReplayFast.packedGroup 6 0x1bc439783dd07c2109a265c639010233fc7238f47255904ce7378007026611840088e63060b167c76884d3211e171c2e98305182e2db433d43a79e9e4502099ce6f0c72001c2b880eb002204cc51083510afa37bc2eb8e910b024dac50f85f30886132c26c823d048e453435485e30cf60fcc43386b30e160e9c7938707144915f631c8d730afa146c68f457d8b1a39d21a8c6391cb6342413c92ac826739bc2b8801101d618e4003857d106a120c03691c10c3e44dc43b8a010bca04cc0e092d5029e0d446f785d70ae617f21a8ca21065207c4142825506ce0f844fc89ff07520d4495486b08afb18e43e58e5b255a34222b8ce6f008215c42be80e70b0705247e5457d9cde01042b8861f0bca470441a8c3700ce001c2bcc4f502c20a142bac4ef0c3e178c41a86f116f20f7427e872708121c2c41645718c72004472d8d090b1a05d492192ad0eae10dc21c8f3d230247722b7c26f05a915b601d817b01ee405c80f824f25f115862eb8860894b181c30484a48abf377c6468d0c8ab737ac0ba8ce28ab310746134555806610b4962454d806e478a2a2c835184d14e66a6929f192514de9818025096514d60738a168a5f00446fa45258f860df2290c42d1961146e01a8d6a89f727347c044f985be377a272c5391385134601780371929124644984d1216e1242268c9ff054a27ba267c835232d0cae216832a896719d4259444f8032113a1dac4db07690c162908304898f051487641a38d56068a25cc52520ed09e6237827881fb149407e409789ae025a171c2e313e112de35287f085eb011c17a418188f6060225ac461099d096e851825a896719bc822437186e23e32197c32f1505124e13c8e5508f2356a248c2a713d903f607e84f888a71a9c365867b096a12cc284444f896e04be09784fa88570674694442780ce0eb61d683f2882310741f943f78b164bba1f9d03d21760c9a1f6c3ed156629fc1528a9487db0fb415482a714f10fb653a82ab15110ece26e8118875b1aac330438d8abe3fbc3934379904e441a1b7c04f20110056018801486c31664392422b9f02400c375874f054e27120f9d00d0a1e0dba0d5c22900f106a6027812a8063069c2c38da6802b10b41f58031009e026c2c392a11b4e1fe43fd81a903561f647818f970802462425e8231045607cc00a432d959a45a217dcab101890b86239819d0b16159216fc06724910b3601e807a858b131c8c942c1809a492215cc3d7169909e623884731abd04462148110846b119c31a8a770a95083e1249384834b018482181b90915058624592ae81f312ec83f8a5e8173162482440a181f203dc297407b81ee00aa039c03321961002008c3b30021012e2cf82cc802300440398f81002201cc0508535005e01542158099009607c423783ed0e9e1d4c42887e31e061fe40d291f11ee601ec2498339042e049411a878f106e202c2ef865f0c020eb427340a180e6028413c8011005e01542158099009607c423783ed0e9e1d4c4288e9f0fc6083c78187f91d4a0fcc7b98495054e02e2050c0a1002201cc13c82b905c20a8c0b042b984f201cc215846f0e9e1f8c00888510ff2125431b91f100aa1d4c7818f7304521774160427980e63e0400840a180e61344008407385be327416f801108de109c01b80a1016201cc5a38cbb0662322a050c011084e0b7c23780730142017465d40a1806e12241b083f680e709e405082b900e6392a15cc01113ca028405882df00220ae464b82fb18ea004401b82df009611bc643833119650ae605082df193a02c40088b47002243042138179006e012c237826d04d237cc1988e328143114c0508e4b002205d4050801109120ae43b892d900220ae4215846f1dea01543a98f031ee608a43a787e323e217743b8863701423944160cc1500950ae61bc80a1865a00442378427006e028415c82c106622fdc6f981791a810b0615c8011009607c41628011009607c416042b9802200dc21382df08de122415c861106c30cc41b042b985be012c244826d07ed02860088037084e0b7c2378489014218dc15c8611066204441b042b98022454c16f804b03e20e3415c8cb487ef0204635438da59600421bcc2df19390cb6134804a85c312247ee8d5685730b0415c42df88a60b7a045d2c70eaa3afc2c6808a85bf012c1c68489066908260b2814904120b7c70f92bd1b210b7e0a48491230e1cca104c4db1ec2038c78e820904f90b6608985e8852b40b47714279865a0042071c4db02920462067c17502e638ba039cc4300230b7c1c68d03084e01cc008853105b2317401980e309ae0a5425c82e10fb2033a071c38d1a06038c02582791a410b66008838d00e6016c21390090052347a071c011071a038c1bc8d2081c70e34677801100e6016c21390091a3e164428e804b07ee0b6489380e309ae1fe41438443089e30a42a582691ec61f140b286d119ee0d341eb8380860b1b9c834407380e60b7e2088010838f07a4015407380e60c14272854d0c22012c0f8838d0912109c0408d1f05be162c0e3928a89cb0e34690837900210c161c68ccb060a0e3468186110912114c04044b9884e11bc25c43058022001c1c6830489731d243f289ae838f1fe43fb87fb0fb21f8c78181c6890f16c4776445384c2012a218c5171b8d10463ac804a87671f7402543798096)))) (q (q (ReplayFast.packedGroup 6 0x485c00491fa85e71dfc90782ba84a71a8416f801108e2342c01b8252829b39c4072c04b05e6392c099814d05e6012c0728471095d12de1378b451c3912c66d084311c410f0691b8dd4872b004471e403b9c7a00ec6ac438b8022397a179c0e504d60e2c040814d026637ac31c84710b76162c8bf87f90fee35bc61e8f2d0fb21fcc1798623217e10fc30186010d1212dc170438b8102053409980e5071609bc31c92070fee11c42958e9f0a710e2e0a681330102012c072838b00ce09bc2388b450c72353477582d51b2d0e2e31c8471168a00441378d4b1dd605242b68d92829b012c0a68e4482231434088850a829b39ac1a98133029a03921a9c0811ad10536105826f1c5904be39783c10e490446258812e81cb03940a6804b026604441a9801119f10d4e31c847100224ab471b411181ca04cc0a6812108e200dc0088c1f0b0e397a072cd151cd614d48d38f850e9e026404083eb01ca0534099854908721a8401b80810222356c129c2c102550446040913b1ad1039668a853501ca02041f5814d026602648d3874f0eaa3e1475f81110a221524301858904a6080c30a854c840738b451082031392219c4fa87bd07160e544fc89ff07520d4a088cca91aca394c23c81108a93144494984930fe914d60258e44829b053429a843380ce10ca0a6c04b1a060534099804b0af2392a29ac14d0c7204cc29a80e50a92281c2168c5c8a9318e42388037046e307c2c38cb48a6b012c6818133029a012c72584710b0e307c268c02f193905360a6806700963914219c6a1249105360258133029a345426880a30e9e32bc6b483799d3e4a7a0a6c0811c89024e0088e5c80970534025809305270044732414da18605340258c2b060905360a682819f7a110c9b9925d0bda3d920a6c04b1a4203ac049804b029a04cc73b828108e235d465d81a9805e06a2140c51108e2489c1bc8cba84131444883835f0e9d0536049858b0265012e861804a826f3bb454082808097024c104804b02430044686404b8096024c31c81330526012c020908f009610cc1048093026611c48e084e30b1604dc8bf87f70fe63d6c66b87ff1e92120c41a80070c7213d40a68121031e06cc2b2843f0a920bca219c04b012618e409984330527039c1498fca886704cc04985870096001c31c8471240e1ffc3fb8f490fe6132c0a6d1c109ea0a1c41a82af045205347fa429381ce01042c584330a6908260258041211e012c0998093041215e42b08851224602940b381730525158631c87f906010826049804b0c7204cc238858b06024ab460f87f9000621443b9848d014a4b1c104452181ee36aa104c3fb0411012e0498133009600440758d0d18ba001c290830588c20c12290c4710b1645fc3fb8e9f0fe64a7c66592270a22346a025c093026618e42be82850ac216042cf852100951606238858b191a4ab463d457d88e21d642b0858b22fe1fe442880a5259a4dfc64845798c7215c623892ac8ac311c401784e58b16307a265d1c11e8a39f2227c72f20f61cb2049c0931ce110ce281913108864a3a210c61f00ce410c26d85ed1e3908160bc820486a305e49058252844f120c8e0861f09fa13fc2d58351044d082e0ce8bb4840314440ba858923b9045e82181490416080422785088127430c3ee8117012604cc68a8cd3195e3e043aa8ebf0e9e3a7c3ab8eb501d639ac6f29373045e4a7c8fc85b1000a35a44e4861f0bda27aa20fc5f3224217f208bc7dd09b604cc0498cd3083e108408b8d14884303ac5068a21050a0d9c4e489f505e208341cf84e51445107e6878e531bc232a47c08055045e1d5c3a98eb51e0607e409c804926e6136c2d88509000a4a6c3e34093a1b6158404941179cd610cc9214093822e04cc0498de51a2a00d46698e6b0a2230c461a8067008216240ba910523ba3f4c3a784bb0c2a1b64947800d1c5a110c6b4841f08423d92261c5750bca0582049c0931a29114e0078e968127052404944338eaa3afc3a780991cb2457473540938126039c09984db0865114623c812a88670104047804d19a614242718d69242e39aa049c04100c2024c261824100c2010494d802b086645242f9443383ca08a42d88e971bc9045e2b08116884f109c30f427b8e161cb208bc04100ea0fec13d8433140e0a1407389c700c2045c30f8835084f4704210c5e509ea15d40b0427b8fde21c413d8421138e187c2f28067106a01042bc91c08843039c5108203a29a1ac435690a90cfe287c19489f50406288a13dc285022f010426d81490a124a6c08b42059dda09ec2d887628347064c5f941339c3208140d18133219a0dae0748eca840b39e47378133034635cc73a8473168a11420d1c0810346393a01dc03b1fa9068e7378133000e0814232848323a63a3c03684210bc647040d184ff0ba60d461b584fd0e4a1b242298346840b004473141339c3239e473780070c7204cc1a884cb01ce08142138a071c9e10b465c44279836167c14284270a4232da102c4cb002238e413c8d09006e0cc486682048a431bdc1ccc3990e5d132e31c808119fe004471c90cd01d6326489b8f81050e1d5c7a48f87055e38c411782691ba10d460998e6f0c72132c073801106a2281c2be8def183614842b88cff085a316a2b8c6391ae611cc95645218a42391a213c41d083e3d9427785e50bc6) (ReplayFast.packedGroup 6 0x11cc006802f035205d4817818f076a3ef46dc844720e10ed682b8fbd26e6111c2d88ed9077100365d28cd917162e2426d937308ae347c93f800d09c60ed467b445789e2166428243b5876a115a2a4d0c319961634883817500921d5475f82631a9a1b649aa92e3161914f68038d748a7720546dd4539890601b427a84f105f514d627890b888a7099422944fb8c9e13ea28fc7270a764702229cd0308a6327227dc5991e7e0f7c261d0a109e201c4828850a89630a5c265445384c612c413384528963441c3a787f3002238f4059818f2146393c7a391c109c6297a229d1070eaa3afc0ba858d0022356471e8e5108e606a493084b11c9e10ce0c790568857191c80241c5838a3b6218dc64324664cc4318830f06360f9c39744278db216ec85f84270fbe10fc8534427a2c242fa12ec061036a0974166433b80c2410c0d2822903760cec156415f8a52057a210c48106d1106e2f785f11eca110c2a343b78a2e05bc8b99154876742ac6fd43a5a616351a1afc47106bd0e6e0088e3686df00448558e0885ef0bdc1d9435f88e635ca104cec7055904ce09789e082632dc405240bb809602ec70d412d8266012c05d8e0d19da04c40968c8901e236340c4859f09a60e941a841899c1a162c23582091bf904b67068cd3025a37f2098c04b0176383467680111c0e04cc2c584711c2614440988c8901d6441c0d4874f06be3512098c04b017638340088e07026237f416f842101cd04c6706812d802203962198e0681770394861804b1bfe04cc02580e5017604c42c58081031203a41b7859f025a28121b7c58b1a8208246434189809602ec87441319c1604c46fb40bb809602ec0408dfe817704cc02580e51c1e02ec1378df2817702ec9128d3a817714448fc88170fe60b843528be3001b11e42c4819d0a2247e40bb8817103e3a7c3f9800d0f0640ec02b80bb0ad2180c0ef8059228a0edc3a2412d885a322a072c04b01ca33ba08bc36f197d0396099818901ca012c08b812c841306746d3412d81d60b0c04483f7041204b40368483238213d45c082fa841311c40968081190608246fc412d9c2a11c464581a91a8d045e0c4813301ca012c173839b0102018408b812d0082470427a861f106a0184261412d810243cc2b880891bf1045e0088df519a6380c26d843b20863c746c382290b62065409681171b7d0e6e07382df0587004470442259e5e448a0d6c4db0a190626072804b026633a42138c85035a1bdc1128df708c22f5c1738ed109c206242a9841b0736147c4164225810234fc101c04f203506b6099804b01ca109c0758ce91c16114c6fb8e0b19d2321488387551d7e18a425d874f1d3e4a7c69f80eb17ae0b9c02482031c0221dc89b91c10c3e0f2411284f51eb206b482882c2840732146748e0b220e1d3c288802f0b1205d47e986d301d602641b392930c2a080a213c427011233a470584531bee0b7c7058ce91c0210ac69f812708763622229c58902ea1444040803722d234fc7e9874f21fa00346c4861502fa270a213c6a11bee334c3508df70082039c0308bd705ce109c215c0611c1633a426d843b20863c746c482290b62065409681171b8104b6229920c81cb012c099812d01ca383c6f98cd319ca4b1c42887f925b20c021a8c759050905361738304825b012c09980810d4204b4008814d197e339c2c5819d1b4e0d44629414da34e21443fc814d08563184216928a8857469c3a78e9f253e322a0a6c011029a0d460338f00829b34f480d804d1e0104b604086a119d234fc0ce901b09f601347808c8481cb04b46778df301ca3852096cdf31c1633a4288858906a10396288858706a1012e025812d1ca210ac137804b025a14e409980e50c720c0440087830b1638848578da081cb14e4215814d025a0394025836b0a46004424884690a6a38f229cc13300960394096842b04de38b41eb8b051b3606540b4818725b22acc6628a6c8a6b120c7ba8f0a8857053407281330a6a18e4075842a8a6b012c0968e44892320d45fd412d892204b4295c0811ae904b60a6812d092204cc65d842d06dd13960198a1489230534096863901ca04cc994842b8b3e162c50b4353806e139213fc58b1ad5094e0088cc2830700fc13f4131a19a0ad2096ce7106a605340728133025a09ac09980e5029a04b40409329026206fc21589d907d6060c87e8c590066013c94f826920be1d743b08e2d0c261f647d883d713ae10046ee820700ee272a098c13301ca053409681310f1507167e79297230d04c604081e90a46011c0bf8fcf026104b69948ecb01024ca41f5812d037e10ac4ec82850dee276c30a818321fa417c0278c588307335427d8c70825b020499482851ede07140968182838b071456a90c504a50c1e0268ea285e709242e485fc84ff09247f54253879212420a6d0cd01cb012c0728e5101ca39dc04080e5026605341298d750b0e06746d38cba84a70534072825304fe00440408ab71ac109fe1298133029a039455b801108e20cd41798773029209fc2958e3309760c1a129c0e500961114099814d01ca094c29a806724ba08a41798fab0ee61e1c2b784710a722d746dd4539833a161c9508df1007236ec78b91fb07fa003c0fd4535802214d4179c19d0b0e0bca29ac14908e21dcc29584bb0a7a05dc15d452b833a14248ca84e31b52)) (q (ReplayFast.packedGroup 6 0x1fe43ec83ff09761fec78185b10c9e0fc62cf830287734df468f832b0b760ee21f2c00d07ca00441d38e6487cb428c00942538902358a009c265001a10b463a8ccb00260034027842d2012347a009c00d085a31d425a801d00260fc41294013896a007400683e5002512d6006937d19960034008937d003a12c668683e58b22219427883e4894b11cc019842d2216063c3ad8ec502721d7497e919488a7013c2169103250640245628db8876b10b488190f71d9236ea00ec265003909168048e74803b0074122800d076a099c2298011085a399488490a310c5114e1338e76885700448518d0c876b09141da401d801a10b463a8b97048a00341738ccb1a4200742158ce288674a8468f401d9a3600446868b89002a007468f439d8b32281200ed0a100de13c48128481083a191c2cc84fb1da61cbc1ef9317073a00721f2c50b031e04e43ad4245801a09141d3d37d024109161d3800d07ca4df468d806d006610b412290a11a3e1d2c79943e5801a4df41d38033085a346c66582451a6616c44df8f33027214d468f43a7801a4df4090800d074e4df4019842d1a36338c2dd8f3318750e9e006937d085a346c6658ce31d763b343fd928280330dec0fe400d803200346ff4231846245020a6c41d0b5e0e9a006c00d003200440a68e08801b00640068e1480330f9400c8c9c87cb003400c83e519a6004465043e5803200340a68cb4858f2d4465c40f1a1860e5200cc265001a0b9c00c80f1058d0de61318e3281e3004471e8d031c96120c0368011092200bc851861f1e8e393c2f291c101e2162c27a8da126ee0c347b592db02e6098c710435d879e372a163c019001a340c14cc0111c96356471e829924c205cc0b38e211896368214cc18f033a2194727424b8b22488200cc00d00320de2110c0111a15006600c800d04420b9c24188350b5e45048e082319da213bc2e98f4e84430b9c1ae8835090601b48e0822108a64d9427a82c7053108861308433214639cc0788db51bd2193c30f85e5238200bc03682971d5a02cc26781b304960f942fe8fe30b6214041188f8105d208843ab81e51d6a07f2229c24b26c910ce1338d1886bb0b9c68d90a30ef639d41308deb22461d5c3a788511e7a1fcc3fc91c109ea138c30f85e5106a0a5c059818f0b1603c418085650ad636dc31b843f0dfe133c76987270496365200cc00d05ce0d74219838b0032006e0088d628027004400940198242004461384611f021d3c74f861b050e3b44269908d0ba6101400c801b206622043638be488672ebc1ae4369890210742308481096a0da420291b3003212e441643f1a2b233221aec00d06ba0de6669838a86bb003417383051a3635bc73a833f9f020de43a742278b9e411c2318ecf0be61aa42f18fda83e7162c739412d89c22dca006c00d19160034161812d001a37fa096c00d06ba20d4173861f025a119474791d30ba617ac113412d89120b9c19f90a32382187c2f285e3090601b441a80eb10ee280429c92d5025a05940f9433fa38213bc30f85e3090620d460c9047067e03ac26c900d0e8614e2096c12d07e2481c70c43f18ff2214477a8cee87df1c244e9433f88c61824808833e87b712241ed43e9974a363a1aec00d21860d721edc63701750ebe2ab812d1ff90d761a5835d075e351c01791050e9e3a7c8498d8e875f32fc6668ba5200e33b21aeccef200e351c017834b06ba05d4219926086bb1574096c4890c6e04b21a5c4731a8d0b6e0088ca6801b114c006826504c6401c6498c5d197605e405287551d7e1b642c68b0d26aa16c425d8049081108c616382cb069507ce07b804920163f6c86a40c189020b6a009c2671a15003622982e7001a004c0f98231075e099485193450b1a4dcc2d8835d19ee030441184b086bb4704277883526e620b430f85eb0bda01242f284f509c609948519345075e120c1ae8cd902d606549a081391da615d41ed423183e6441c0ba858d090620d417390a30c3e470427a82310c9e179476985e509de4dcc2d885ed105a2c3436886d90e5e1c9c71885010e160f6e75983f284630a5c2a441f383e608c21d7d0a326a108c613283b483e7441c3aa8ebf0b1a120c41a82e721464704271823103e639e2118d10710a21fe43a787f302ea163401784710a2229ac52f92070ac6067c2608f36802700449a98453001a00442c682e707d239940088175220e193c3aa8fb1184230942a282e704c2377c14b80131cc612142cc83df057a34cc99885b1061e2c347e086d1031e486c3974013805e05d488388510ff21d5475f8fb10e9e1fcc3ab8eb51f0a026423885110ae229ac7eb91f925161b5c36986150c321fd400983f107de07ec41883af00ee08c43e7819f07b611021f4c0110a8a0fa47318485220e1d5475f81f38c8e12940f943e9a20e1d5475f817526ba3f5a1d7c51108e200440ee81df07d215a4262813b075e13a440145498b0e11c43a787f3099514f641693728a7711c42c38511244d0fa623885871f21003600684528773098467143b584ce34820d4cf3b21590036861800d0a7a013c2398011076a00bc0d48175205e063c0c983b9200e39921dcc3b92142415c00b853a8773401c73c43b5a00e3482006d0c305ce15245cb804f08e600445d2800d1a1a36ac613802f035205d473183e9205d00365d2858d009e) (q (ReplayFast.packedGroup 6 0x5b40af40e98912004c15180312652032407e80e9009e10b4229824481d310b402784730022155c0c485a109ca0b4c24a822d04661fdc74f91a51d8a0a2c091830902fe280c07441898c7205fe1da8e7681fb122400982a3006203240b680810022343407e8d1a82db013c2398033085a08aa074c42d08e600cc1988b4f0022377c1358120819300c4244801305464ca40bf80c90912020421680e91ae503260bf801302da12241518031010200446b1801104a6164428e8f7b169e001c69c80c91b4905fe009816d09120a8c0189329010206245a78d6f1a720d7c0bf8b450706332a0c4c489054602042168d6f0b1a0e720bfc639006610b47c0833110a23d4c8c687f90a6612620b6c0310912004c151852a824b0a8c2448637009503ee02681c68193135c06440e98b16167c50240c98a4605fc07b80471f9e079c86a904101f60c9a018c0c905b609cc064803104e2324a018c0e90192317400a8007234e1d547d881251972162c857803118ed049607480f3800e03ca074c4890192317400a82a301d632d48b481750b1a1d3c3aa88511d3e1fcc7d887f901d2077c0ee83d9024a32e4180853b0552464c6364125881a155c27885991422049440484ea81d3005415184890192317465a91690e9e3a7474f80eb031e21dc636847310f2067463b90571971032613980e9019204820afc011096103a6139826d019203a4009842d19c608bc57181178b621542074c0e901920f0c064827301fb10b466590f72206063c0ce8cd920ae347a074c27101d203241e140e98192004c2168273054612240758cf710ee16340bb818f1aba3ec421587fd0865036614791368193004c008842d000e036406480e91ac62b1c209934e81d300442168d63263a397a064c0c901b23e0442887f9085a0044945933b1cc5032600980d9002212242168e5f013e0a8c7c088510ff24a8473180c918ca36ac0b7851701d61634196854d0c6e1b442cc83991381032606c80111cbe10b47c088510ff24a8473187551f62027c71581790b32121400982a3091203ac2c6920f1382063c0c680c902bd036606c842d000e104c7c540d980260364019842d1f021d3c3a98e9f1e0603f46b7842d1f0221443fc92a100661d3c74f87531e0603f46b9918d09763e2c2d8859901d103f698583e30c350366138809f00260a8c216848901d621dc0c790a3019e3bd481487850ea61d5442885b109763c0c7d887f901b21614074c643060503668df84710ef6483c71840b3a14201c400b801f090210744da817d06b23c6c1f9407f88e611c4634401580b2098c00a4059802a099400982db0026324c0098c5d001a004c074801501b201fc0598c6d06be05cc8a9874f0eaa3a7c7d8805716d22d9465c858b033a40ec5a6919300b20f541e8828c816702cc62e818f036605cc8a9875510a23ec43fc8cb90b160c045a6863706b903a603f80d905ce12040bf80f7036e402c125859101fe13c426b86a70a9e1bbc33d8507029641442f3842480ff0054132801305b603a4009800d01fa3174649809d18ee454c03f874e81fb369406c40e98026003407482db18ba31dc65c91c308e2162c3a787f325ee4702074c01321460b6a06cc01504ca004c65a801500260034649826702ee163462e8cbb22d21b643aa8851161a3afc3fc82d6813b05b463b407f98da21ec65c40318a46007637983f90b3e190c3138234802b322c009c0150b3e122400e8013006202ec00683fb02ba10b431b84950ff63c0c04e85550b7600cc8ab868d09760204074850d141204e48d4807f00a64722018c015002600c412d82c28063004c244800d003a020421683fb0062057405d81170c6e08da04ec1891c2d00c60098489001a00740408033085a0d2c677803109763e5c3c28ecd0ff646fc9958d468063005428e8595001a004c00e82c309023dec677848901020d2c21680d901fa059404e803081fb0b9c887854f0dee1bbc373867b03d60a1206cc4810a3a13dc8f080fd23aa3bc42bd4031801a004c6778015085a05948a990290ea616c478183f0803b09cc009803103860054006842d01b2007408bc11719d50076019842d003a18dc1d240d9802600c40e18011001a03646738e050b163fda06cc013091200c40e18015001a00cc21682e7106a120c03680eb14021bcc2cf80d90976132426a81a122ad036641a80d883430dcc31b867313c102768ce91528063122400a8013013a00c41b5409d802a0044009800d085a456499d8ce680630e3c00ac27b00260034244829b26523854244808107f600c41fb815d237e1fe40d0842d00661f6420083fb02ba122404083eb002a027469241a182f648bc2238156806312240408031094a351a04ecfab0b1a122428b910302d6027439f846a8063122491283e91c3500560188d8b173e2e8400a826b1aed00c602783fb02ba10b40188bdb17ba385c1ed81a0853709cc13dc01319de004c13d800d07ee070c7fb427b8912004c075800d1c2a1664216858d14090576244847308e205720e1c4711c31004e13282670025007621681c30b0a3fda009c00d085a0f940088013074e3984685928b0ff221448a9817306f1004e173800d003a004c1f283b90656218c7fb88350b0a135c30f864f0bca470428684f520a23b4c14d827b0e5a447473e432b9a3a0cac21680332516) (ReplayFast.packedGroup 6 0x164009800d0062011400b8639255a162c1638cb480f7005c5b38011194e01648518cb90b0e0c1465a4059802e016403d847120721da203dc07b00b3011400b8c6d08e6004c0068031002e18e404f805904d203f203dc013001a00c4022917f0ff221440528c1f005a18e46468011002e329c640806d03d209a403d809d19250166009800d002e00c48bf87f910a24b1c6494045808a005c16d404580b202a40578045211e005c03f8cb5002e161c65c407f802e01fc1378cb5002e03a464940a9815202be00b8c5c815311942408421000e3a3c8e9841d1f7d016600b90a3015e317200bc0310026003431c80a9002e03c402c8ccb009e048a02cc0a901e2004468680f101921f7407880c90c3e120c00b8013001a0a8c01886110912016405d8a5d0bd646cc56c84df0299016602c858b00b203c400b80a90b1a345a02cc0f10152005c9a28013001a00c431c917f0ffe1fdc7a487f3026e338c68d822f00b104de07880a9002e347a078d0c3002e004c00680310c7203c409b804f1ff904de09b90c30026356209bd0c3026e004c1ca413784d6187c2f190c3026e11a400980110922001c5c94137a186005c0098f4701e2004c00680310c72162c18087ff0fee1fcc09b82870996392a09bcf49002600340188639078103c60098e4e815f3a3c0188013001a0a8c30884890c3e17ac05d4017815203c409b80c9214629ec00b8b51002600340188d1b04d22d1467b40178062004c0068639015204dc07890a314f60324850804d0042005c5a88481083a332c5c38ce31a36183c11785ad174a2d141438cd9015e33da09bc0f104b605fc09b8013001a00c46ac8e4b08e612ba0bfc04501e2119420385c709021074202800708423f6a0b6cb4502ee313a09bd0a301e302a40088d0d002603c2074c0310026003431c917f0ff23eac79681368153004c0068031013e00bc05180a901921d5c4288f3d0ff203a40bf827922fe16140b680310026003431c84611da2134c2d885c70ba6305c31186d10a96001c21a417f80260034018802f01461d5c79e809f019218e40b684611da2134c2d88c2f211905b604f8013001a03a4018802f0152004431c8e5f003616346b540e980260034018802f014621443fc87571e7a027c06480a9002218e407487cb22fe16140b68ed108c2134c2d885c70ba6305c3118c23223105b60188013001a00bc05188510ff203a404f80a90f9645fc00886390b1a0c0472d40e9813e03243ee809f01921214009800d006200bc05187531e0602a40088639054612240758ddf0a3208bc14380c70b32013403c8139035902a60188013001a0324074817f01521d6474890730886112420e81eb1f0221443fc87551d7e1d3c74f87571e7a18e40c4861b09b20a1c0b68e75187e46d47ed81e9096636da0b6c639040a481c86840a99f0221443fc874f1d3e1d5c7a48f3d005e18e41af816d183e14642c282870342118476884d30b62171c2e98c170c3a188c0549118834348e41af818903a23b120c4cd6f240e35ca0bfc013001a03a401880c9090210747c087551d7e1d3c74f87571e7a00bc31c8b51214213c400b800702fe11cc6b58ec50b0a063c0d48cc682ff35bc0ba855d0b1a10dc21c8f3522f103a606487dd214603240188013001a3e0442887f90c720a8c24480e902db18e45e48def240e0c146f540c98026004471e80131a0605b4009800d006218e401780c882db004c6818013001a00c4017816d1e8e307c2c58e4e82db02c400a40c99ab2340c239855d053100c6064801100623992064d0070026004471e8031819200c465d40fd98da317428d8c808193001c01880c901f9057e2398c6c81fb004c64e4059855e0a1c26540318062430c0098e5104e600c6009800d006203f47288d21000e3e0442887f900b20c140928e77240e39e202cc02f1f021d3c74f87531e06186c0278473000e0da402c855d1ced03f600380c904e203f4681833f1c9d03f6681915901fa00bc239855d1c9503f6017804f1c96388491f874f0ea63a7c781861b00b30a9c03c84f10b323d0a018c03104e235d402c803104e234848e08483106a001c851826901fa004c006812510c600bc0af855d1bd1057e009800d024a0a8c24480e98a320a1c075913680b300c413880131ca100c6009800d0062016407440fd8b5e08c2074c2a306a2394202cc03100b2004c87f8d5880b3182c003883509060d548cc82ce8063004c006803100b238cc431812501d233246b68d71005e05e42c392da81d3004c006812510c60a8c24480e91a32347428892070b0e1fdc3f980eb244d03a609288631f0221443fc84970b1a07ca02cc031000e0164064c643044d01660098d031f02004c244800d05461d3c3f98d591c9e392c075853a8063001c01890a31ae900c6240803126c2173c8238527083a1832018c013002b428c6ac4013802a0a8c02c803109120ad400980e91972032400a80fd08e60d4c62e40e980260044653805901d2096c62e40e9802603240088ca700b211cc43290a1031e01347e44059802632d402c80fd01d203242398013168a3d4202cc05904de03a207ec013006232ea074c0c908e6004c0188cbb18ba32d429f8014819300c40098489002a0a8c0408c6c802700c424480130546032499480e91d9605b402780fd024a048e7fe8d1e81fb))))) (q (q (q (ReplayFast.packedGroup 6 0x18c01d91690eaa3ec43a78e9f02ea1634162802680f718dc0008007001a166426389c100f60c6c0db848a80f71bd41cc40638062006c0ba858d003a009c0088013001a37fc71e8dd52156448c727874f0eaa067474f8fb10589006e0588011003a00c40318489013e039c00682df0022397c613801a80c7122404f80e70026003416f8e3c80b3005c686403f89e606c40314027802211cc0588489001a0074013803f00b200c404f80e705be157a02cc58d0b1639d201fc027002211cc006803f013e42ac2af858d1cbd00fe0088001001a42ac1398d0c804f00740588489004e00c404f80e7007e016428d858b1892006a02cc01109f2003201fc0270062004c6ea803f1c9d00ee00682df1c1100c600b801d0162122400680e705be0482013c0f300010076133800080370004003864308da466400e401784e6000600684890002005c0098444802f006c00b80310249005e244800d00360a8c00b8027013e1a840008011006200ec60d8e61060e3ff201dc031004e000401d851b0b1639e201fc58b0a3500c600690ab007d009e013826b0061009e000800d0912004c222802704de00c2013c00d007e019c0008e33215600c401382d51b75009e00d8125000205a40138e78807f0004149403b800237c2018c0011a41009e00d858b060206746eb8d5c8037003424480170002006c04f801101ca006c0069325004e0034244801702b2004401b80011ac211cc1268149208609f40269035012605d4095902f1cc2063c0c982751b51009e00b800d091205640088001004e4c946b04027801a4c942398017000238cc0b991530e9e3a7c0068011006e0934821804d00ca43d46d492bd0126157431b93308037000470d800d0bb2000400693250441005e0098e51000300342448001002e006c0ac80310c72469c42887f90602009c8558d7280630034244801b02b2005c01380591a8d009e008801b001a12240ac80171ac5006e000809f001a122401382a3066a003400080270c72004c00d90ab1e8e4ab401888510ff20c0409440318002005c009800d0912448c8b7924308aa373a013c0170002004c0068075091200c401390ab0076034c87991c11bf605742b8830109c6162c3fb87f31eb609da01dc00d0026315c69d4031802e0004009800d0912103c01390ab0076034c87980311bf500ee00980171ab1009e00b8011002600340138d4e802f000401d803f234e1d3c74f87571e9211cc01b8c1f0162027c1518489001a039c31c9249243a01341148016807f02c4000809f00760a8c244800d01ce0b7c00d403b800202c404f800d091200ec03d803f01ce306a03dc001007e022c01b807b07b609fc70c408b8912003401f803b0002004c6de912310a21fe496c8301076500fe00693250077000400880b1013e0034244803b0116039c01f8e05060e0eba01fc00d049202c404f848901ce004c0088df517a600fc06f8473234e1d3c74f8ea320a62e7402690f5016e361c0c79062811700ec0068243062500ee008803b1c1101fe2cf833c80770004006824d002200ec31b80451bbe448c3a78e9f1d3a0044239800d1cbe21e42fd8521266200f4089403b803600dc00884730aba011472f401b8022004c71e400180fe09ac244800d00fe0004022801b007605646b780af04de353201dc00d0022004c01d401b8002022c244800d00fe006c0ac8d468037004c69d923d001900660098dd480030004137807e80030244239801b01160f6c0068075013a006420680450b1606747fe8497001600043fc87f710023cb43c387d91d3e1fcc3c19193015203246f580af1b9903262dd8e3503fa07ec85f843f054a0b8419781e0815337146f985bb03fa188c1bd837703bd00660458091033a006c1ed84730b16125c40087830ff21e1c7968ffd0002002c008809d1bbe38ac70485bb1aba0064311409d802601146ff8e210416392a048c07f04de006c0458e31008a38640578e74811701fc2ec800c80ff0034244807f02b2332c00d807f0116122400686a11a3e0f6c1608ffc81170034126925d024101fe0098d02803700342448045013a022c04090ab00fe01ec0088091003602a46b140af8b1a18e40b640a9801a00442398b4504d242ac715401b89120204054800d2156006a054c00d2156004431c84731dd62d1491687f90fb230b485f84bb04de0b446c94091801a42ac1c5408b801a001c00990ab012202a40088cf917f64bb40088013011612da054c00d2156004c297409d801a176403f409180260e6a045c01308de11cc6a7407f801a42ac090407b86de0032022d0cd001900c61128300802f0acc0e880b68027334c00b838b001a416c0088017001a00c4069858d1c12399431c8013008a3432009c63900250116066846500c201042a38091011e474c28185f1142d00c600b838b001a416c0188017002238246b18e650c7211cc5a28e2b04de4ab46864031802e00447329353002e0044006808b04c638aa00bc00d20b6005c02c84890062005c244805900f60114073407b8b06003202cc00d00ce0934821800c8027490c42887f90b1a125c21b84390025011605d800d23a63a3c033841b0bd63d9c27f8422806302ec006861f2382019c2f785eb0e71005e855800c80270034020924302ea336a006c013001a005c64e400d802e01ec0af801705b6) (ReplayFast.packedGroup 6 0x29c48d140ef82ea03bc1368e7881df0b4c1468e4f22a61d4c766874f1d3e1d5c79e804701de36e407b8c45005e02c40d09029080610a425d8e630fb611ec0f3841102de188421c85ff1d0e0a1c84441a185a60a3472791530ea63c0c0778db9009e16c443a91530eaa3afc3ab87c901ee02c421483fd1cc611ec0b78541086e143c8bd818f034a058c718834d070207442a1416f8db238c432681a081df0a34169802f009e07fc0b789f70a2e311472787530eaa3b3475f81271cc611ec07784bb076e062c2a085850b621b446028e790b7637bc32691bb025e091c11e841081df0b4c017804f03fe0a3472781271cc611ec0b789f70eaa3ec43a78e9f0eae3cf40a7809f016203bc6f782251d8a3c8c21c81dd1cf247fc13380e083bb16ec8d1884f1d2e188403b853303b903be017804f03fe311c4fb87551f621d3c74e8e9f02de027c16d81f1029e14c421e804f044a4cbc90880b501da03bc1d8821505ea04e419981da85b700bc02789f70ea63c0c14d8078851b0b4c017804f051a0b6c0ff884701390b6e4238cd301250a3605882e105b6211c26d8049051a024a170c84701210b6e017804f108e0b5e228809c85a702644238c9d197243f41698c7705ab2eec65a42d38132211c64e803708f24414095874f00b6329c23d9290846311748de823114dd0b4628985150f6d0b3e5758b0903a22c1a163c65114dd0b1622c8a6e8587027c1224007800e3942157c2af23890b063248657089a47d2081c6a302050ad6300860322350abe92a91ba8543199c33983630a6d0a6e09c91e4853305e44dd429384c60492147c0d30131096e23c819d04b64a7a0bec5910259026e04d84790eca05f2051d29b023501ee28e859100f645dc3a791a680f700dc21480a320621d3c991807a851b41040a18aca84ff11dc02d90268223168c08840f38b46471407081490a15022e74c8621097e12f40794001813e022c000902e84fb02c423b849284f7059425d879e81e7180c30087b910aa03ca13cc4d70b2506868c38bed034a140c0d04205829200f4245918324764be208ec11d21aa081496b8adc84a710a423b80331d8a3c7c8d6875f0b6208a43f382530bed05f61f58f5c828f05240be82f7028d09de2d1872e84eb1f5c53890be84b7162477f41b1836249ea129c5dd0631093603a8244849708a499a424581622a92121c3d70db20e0211bc523068d08d60908091015243f404e422783ea289c1138a608463192c070422b9cc62dbc72f41c39a42346c67b820b1a3d056e68d8db7021e397a0aac15502d605d466c4155a686346a0a3c0f702fa051c0aa835b02b649f433881ef06fe0f240e14227827207640e94225832606746dc4223833a4a443be920e834710c440c81a2844327644e582ab13a1081608e90d524c9074e51c8af303a629a20f9c5770e4907ae6dc8e63197200bc81840a59dde02920f0d03100b1071e04881b70139071607b81b705420c8411141c3909a0b320adc0f702fa0d6c0aa840b064a0c7c0ad41b382d605d4084408b8326022a0d6c1870f1906a61378124809718dc02541a582fa07120abc17b02ad06069c4818080970a8c025412d88c204b20c0c469030105062cd864d05221c340a041a1888e12820c4c5130a2a198c1ab417f87ae0ab2045c19d011505b658d8afd05562c5a000c001069d057e0008c3282bb00045ac414d800239c209bc00116b504a60008ba8824b0004716412380022dea090c0011a2904260008cd481fb000461a40f3800218fa078c001085d03a60008df681cb000470740cd8002382a064c0011a1d02de0008d10815f000472040a98002391204ec0011cdd02660008cae812700047354091800236ca045c0011b5d01ee0008c7080b3000472c40458002304a01dc0011bc500c60008de0804f0004670401b8002379200cc0011785005e0008cfa802b0004674401380022df2008c0011ad100360008c66800f147423e83548003004c01d800d238213bc03090430c3e17bc2f1800100221514003824110b2120c01883f28027003401d8061208608a48958149007a005c009801922d221443fc87551d7e1d5c75a80370022377c00a8e630c524a8425d83fd0a1207ec94d8108802b005c00a8001007600340088013003245a43ab8f490a8a001c0d2833b07ae38ac32185992221006601d80110a8a00340308045000e009c72f4015802e004c01b800107d60044006803b01a6026402286111c2a38248b4858d238242ac3a78f8509c6070c70c87f30aba144452f85630fea067c35d8388802700ec00b80110a8a0034022801b000e004c71e8e4b002a120c30f91c10b1a05d47a38e4f09ea144492e912b1a2617bc00c8035224629ac3a785490da21fcc1de851e8077005c04f804500361224009800d1ab235bc9658d6324ba415416f40178002001c00680170022151402c84830c3e47042f184ef09ea00ec92e40598022016200bc01b002e332a031d0810f3a2cb2013c4830c3e47042f184ef09ea410c42c8d130bde001c3ce80271cf900ee68985ef0063009c73e83cb077a0e32013c001000e0f341df838c803b0f5c70e401b800209b423980b109120034013801d0062027c073801b0b1a05d403191690e9e3a7c74e88790076067416f8011184e36ac03d8e62807702c4008801d0062122404f80e70036)) (q (ReplayFast.packedGroup 6 0x1962cb847d09e23c3498d84c2807f00040458007013e02c401f805f858a4a14870403f800e0004045859700ae00bc8188477009e11f4058805b14ca36845dd80f70a5206c4725910702ea1d3c81787e3031e058c2bf857b09c6194401f841880b7001c00082c280af00040458007013e02c402b82311975015e0008007108e327401b805b194e40c402b8c7702ea0b5202dc0070002022c2cb8b6b16ce027c05884f1098603cc32683de80af00040038847193a454c3a787e31d3e1d5c3e480370116165c23e847700b640c485e8c77031e2eec29481b1201e3b6465a857b0afe0d3464984e3048610643268c8b007f17741714007807e000404580570126164426b8007015202640178059206202445b9844300f5015e00380a90002026421e815f0116155c8b481750e9e1d4c74f87e31e0600fc02c8477085242f48b291cd011a480402b83190f0a476c09e8217209900fe000808b023e03f450984f1090240947d385e30b32141428584dd20a219ec3868a8e800f000404c802f000e0b8401f80931b62078201fc00705c2136c000808b024e115c02c400789b6012400080fd1426022c0be809302ea001c02c80c109e202cc0a68409024a1b642d88ebd161900a6130801a800f0004045932d024a05cc23b811f013203f45098ef50e9e3a7c7438ec5050e063c150853c8003000499283a10003027c058803f01ce0b7c02c809f016200fc07380070002492490e824f08ee013401b8a1301fa024c42690310256071a000c09f016200fc0738007257a0b7c0a4803724922eb40269035005209f4000403f829200f4032803f08ba475c322806700be135c04b8fad021e028a02fc03f00ca019c8eb805f012a12ec115409582924792033c64523ae182c22e8149007a019c0b792791d724c6460288590c6a1b1405084fd041a046a02fc03f04e200fc32291d7081a11740a4803d00ca027c058810f00be025494d80f2812b3e7407d405f800e00fc032845d081a191408780b523ae016c23b860b029200f402f8037029e4af407b80fb023602540b284bb0b62454c81786350eae1d3c3aa86d10f921f8c75f813502060a2c0ce8e311bde39d41eb85bd0b6e15040c48380816b00fc32291d700b611dc206845d029200f40328007006e02c406f9031016a2f7c6c592bd01ee051c708817522d240bc3a7818f1d3e3a9414382a1021e046c26684dd0cf607bc088410f8476499496b873481f7045411d9016816b016c23b819d205e05cc1388df2815b067470c4095822a09ec08d406584da00fe01f8149007a001c01b809f234e1d5c3a787c91d3e019404a80ad016a31247318e791c3231146f79031217a3b8c6dc818f003e4af48c382f91cea033c7188243069a19341799302816b027c003803f015a01948d3874f1d3a3a7c0a4811f0b2e399c07d8c231bbe3b8c00f8021009a0be40878dab02ce064c87a80b5086e0a1c9678152821f019401f800701f6377c0a48ee3003e0be40108e651846382404f80ad0b2e399c08f91a70eae1f2401e80b1257a461c0e28e5f019e38ac967824281f7027c003803f015a469c3a78e9f006e40c485e818f021e37c407d8dba821f001c8d3874f1d3e42f40c780372062027c01f80ad00ca1d5c3e4810f1b8a360c95e8529201e37ac2ad9151069a090c6e6410f800e469c3a78e9f217a063c7528287006e40c40a485971cce047c3ab87c9013e3b8c00f802105f203ec5d88d8f04d222046cb834d103605cc121923102b503ee0a48ee3003e0be42cb847d023e14a4807857f1dca193417940ad866a006a04ad0fd2276406c29080fb1bbd0196003803f0292027c92e82df0d4249e4271847b243242ac0c185ef1bde4c647888dea807f001c03285b10b76053401f8e6524ba4864855847b24f217bc73c84e326323c4473b403f98a231340a68037206244ec6dd8e79007e06dc24591ba80cb052401e800700ca469c4de8e970eae1d3c25d8f231d6a0014174811b01ee4794048406584520524003809f137a12ec04a86a1208601940a4809524ba474424f9330800f068404f80b1000e027407380a92156492401e814919a6136c02c801f012a024c78e811b024e3a1421d82e0800f211c056845d0c22068472790ab237a29bc71e810f000e392a087c1271b42182c2948396815b068405888471c9e37fc72890ab1c7a043c6d092bd0a5203dc0a381311c963884067818f24860f5c36c8163015a1d5a0d0c0b10342027c07380a9029200f42ab8fd109b610242318095034f17c405d41a18aae06820d2c4d70581025e2ce80968343022c423819d026238f492e847b24f248642718f111c9617bc8fa41318162043c0988da102e6051c710416fa4ba17b490c408b851a0b4c045816f1c96080c73a416f85a60a3404f816f013a11e40ce823522f6312c0b9812482df0b4c146816f1776080c04f80b103d611ec8f9928901c105be5dd8e4f1b4211e40d38bbb1b42059c8bd40978df6025a045c2d3005e013c04582d681df09b400d408b85a600bc0278451051a0b4c0588e4f01de37bc0458e791542398c7fd8a651c31022e0b781a11c6205d48a987531e061d5c79e804f188e10f40178139239a01e4731822f154239e42dd91a30db2022a0d0c17522a61d4c781804f005e068409c8079045e098c70c41a182de09c473c416f82ea) (q (ReplayFast.packedGroup 6 0x1b424180c5031e09c409282b90b12428c01d40638a72470202dc057090601b4040809901b20a1c138827304da049400a80eb004e023406287a5031e3ec49078589214602da02bc05704ce053202bc05b00ae1d548a9805f84ca048202dc1770525015e75f805704c604948fc809c80af099404c812100ba10a4027d0a300b10136000828f0019008e1278241098e018a00bc47f01a2117c253400788be4a02001c32700d23f02000c001000e005c0118003012e39d2011c0010181005e0598001802e016c80e80030002347c00bcf8f0006005c04e81ad1971005e00b805f0006424472780231cc6431c045402380062ee404e4017802e000c000805719de347c090845b058d005e00180070002024c70a8d1b012a39d2001c017009e117c2ab80b1009a000c02f80070112005c02788471c9609bc7178023253e1d743c380331b6e09ac03f8deb001e3e92044c4d7002e061c06e804e80ff008c0b48abe809f005c00182a3004601d400380b106d6024a00bc0010242000c151824d0045000e003800100ae036c00180c919a6005a001c05701b6026c011804f0aae017c30880070002211c67e84d71776334494f875f1e0602243298cf1263205a467c82ff0006479403f813904c206ac97c40df8242211c68140db8136015c01180070002048468d819d0ca246dc1298d0c8137015c0008cee80af015c04d80da81bb1674614926a81b709940038e14804700040118c5d219a02ca011c0230132001c86680928047026c01180071969030600380928173193439640ad8c1608da02fc05f04e602b202fc0071cee017c05680c1089a02e2060c0ad24d6017a05cc1871da902b600080ad1a4102d632291f48167001c0008d1a815b017c0008007034a346a050c18108f6107204dc1870c9a4cca03dc0db23d1013642d844d02ad00e632685fa800f00e4003845f009a026c059807b191602b470c80db0f1a11e40b288471bfe05245aa80a1016a37141398e1b04ea109c3f980f8816b09ac00340b3a446025464540a184ca37ca04dc09b014201ec026800700723864288858904b64a7c37f875d0ec23eac7d8826f1be605dc8fc86d503be386c36883cf0b461924395409b8326063c0268007013609948858d8e81370134003826501590136003804d014202e405a822f01360674045409b809a02e405a822d045e02cc214803308ee10f485e827f1e3e44043ae875f0d4621042d3813b0fb21f9c41c883f07fe45944108813097a12fc2e084e7056a026a05cc0a10072211c02680071c9e16240ce929f0ec23ec490784ac816b02cc23b804d009e00cc2148073235a01f490181970e921d1c3ec8e9f0fc60ffc752831922ca12f414485a7091e177a059c039000e117c0598bd50142001c731820b04de38aa059c0a1009a001c0598e631cca16240ce929f0ec20a0c7d8920f1c5502ce01c8a9f000d028601c847d24d6001a026c04d000e028413982ba81430134003803902ee02847c1922304e6399405c8e78814301340cd8006809b0134003826f0072117c649820b1ee232e204bc45f1ee1025606e9170811b08bc0bf408b84d637ba03dc265000d013600380390047036c8e240078072211c00380011a05001e01183fb0002013468f8007215600e42cb807b00022e2c5c380b10c9a131c04582050e1a44440db82911e521cb2045c2490529013604680068047001c01c931f0aae00e4003807b0a6200040588cef0386008c40b8149028e05545388fd68047067423c803900023a7c3f9903b217a297c02690b11a19001e00380970142013c04a80011a3e40ec3ae8fab04c647e467b40078116025c15182e700f600e40118097007219442cb8a6f1efa022c15182e700ce11f422380a31cfe17ec98b85ab25fe01ec05881bd1e1a0a442bd93310e1213b433d85d5000d028e279862d24f5008e328859714de3df4033847d088e06c473f85fb262e16ac97f802301ee4cc416c8047000d02860008c5c80df0c4418e806f075901c603885e52699025e1228038812b01ec0008d2080f7000404a8cef007201ec68f8589033a028485e8d0d08f6088c04b40a1800206742c4809519de1d847d8920f012f09c467b40958002023462e808b1a0600e432591d71a3e06741298aa11a19023698f80388117211c01c407ba3ae00e2033c59900cd00e603d8038808709cc09040398086024402d8039218602a201cc16b0036017c02d80390976109c0d440398036016c13780430122017c09286d9007221243af877525d610e443c4039824a010c048805f00b600e404c81490bb2039483581a28073017c3c486d90086024401c85bb00b6022c3bc87771e7a1d8497584392125022e0c991fb001e07ec11780568087010c03dc26b00b5010e02d826f024a05dc02f801b024a1b6402190c301ee05ec05484270b7612ec08e40678c9e0f7a02fc05f02990196214840080bf09cc02dc0010241015e13280e4807f1944011c065088e29ba003c23f05964c1a000c05b0162027c000808b000e00fc02f82a305ce165c02b847d23ae19442ac91f525fe29bc22380651c7a397c8b487531d9a019c011807b028641ba03dce7f262e06f499885fb0b6203dc0c581130976011c282930103e5008e2ac811f24f615fc73f93170e1217ec2d5867b0d26008a033c0070002022c328859707bd) (ReplayFast.packedGroup 6 0x9ac857808d018e16ec0b8863714dd01a6008807310b5010601680d9007e001c05980110082117c423864d10b6168c058909d00e6039c2148ab8808309bc0bb80dc807f00b406c803f04de037201fc02d01b2004413280c1030e001c1eb803f01ce02842ce8f8f09ae4c6406d80c7037e153c0b481950e3e298201fc273012a424405882650182431c135808c805b00b4003803f018e0304017801100d2010404180b114ca039c32891b708f601c4059806f0a2216240ba8fd30da23b4c13b4083908e004201fc02d0182001c00880690082211c0588a65007e039a016c2a3013e03848e28010800f03cc0038c5d022a32d40ba80f9197203ec04380b7014e1d5464e8fb10e9e3a743ab8eb5014a00b404c847f190216ec04c80b7193a162404181111f1231da088c19520da0bf487d81df001e0ea41b881fc814b00b408a8099022203e465a811717da31dc65c8589032a0a6c0524117822a05d465a40878132116423f885b013100b60438cbb022a026408880f9000e045c64e8459196a32e46498c5d0a22101401685890531045e08a83fb01f2001c65a8cb9192631742888179016e16244dd4115977a0262088c4d7196a12ec07c80071972080462e410f9db63e7c39741098bba105a07cc0f9000e317207cc00d23ce3ecc64e91a70eaa3ec43a787e31d3a1d5c79e847d23da001c07c80e10b3619342508cb502ea3df422380fb00fe428c08380a3021226f45b48b65194e12ec25f84bd23ca141409c90510296138c10991a10c4210e415a841900123ee40c781b522ea31da084c00d0b3611f432684a1088e028c00380f923ce0384083807f1efa3ecc64e80fb0b6216ec8dd85731901041e23e81bb0e1a4812082c30f068a4cc2081c44907ba0f84193879d070e4ce207dc087197503e607993050131038e06b92fe810f026413386450b46021a003c099000e03ca05bc03709a1022e8a685bb10de1fb4078408788ba41e4254827301c1021623f80d122d9020e9218ec10da901fe52e807f14de29740438083062e0c2c04291850071021e15182e6810b01fc52e92ff08be19e418b882b0bd1020e03f859714ba11f418b92ff215612849988087010a3d5a03fc2e705460c542d186770e1e297418580b9010604ca039c07308fe01142c480c680e70114026c58901390116242847d002100ee5258b33039e2bc2011c429004500ae2d180b880470154039401588b202c2006c015015202640088159001a01fa00cc52d0c51005604c84db0049003604c800d002a008c00c4027906a0112011c26d002200940ac84d301510066008802509760064013817309a602a40ac81170f3d0066008827302b242440544015804a0044006801500620064013827301150066008801900c200f41b680250976080401d8023208500560088015015209b40ac4015807a004403081e900560094082810701c50036006801509ae0094026400d802a135c012800d016e135c012813702ba4cfa05bc081012f334c0544015802a024a045c15909b602a200ac099002a009425d820117561d5c7a4801100c203e482140158022009426d80a902b2034c04582730029022e01284db015203ec0458097016d03ee008802509b602a40bb84bb00c216247eb881d103e022c7a48783208608a490790af02fe063c0848287019603dc166844d04b2058a04bc01100c2410c009803d06da06e442c82412102025a07cc2290022018401e836d01a6039404e80fd02fe12140dc848b050e06ec06540018002112a079c00118d903be0008d5681cf00046b140dd8002353206dc0011a5503660008cca818f00046b940c18002351a059c0011add02c60008d58815f00046aa409b800235c204ac0011ae902360008d388113000469a406980022e6a006c001001901060008b98804b00440308069004a026c866818d059a07a412e8125011a022407b803d0292046c17481e500ea024c020816507ae490c3ab87551e923ad43e48fb106fa0e1435c80b1015e00ec01b809481630d341eb818d029e05942c482b903c6063c0cf819910960d5c22687bf01961db4143813f06720ab204dc041018202a2044c0690241009602080a9206e03b40128e7b0022018401e836d25ce023403481590136024c0a4811905d2022400981090366182c059812507ae02c42928fd881670bc4059408981120306008827102b102ce3ce80aa8113026c008809302ea00dc0a4811905d2056481b80251cf6018401e836d25ce023409283d724a60d340598129011102ce03a809b0126049404680370022034c0ba80a70292046481b802501da1d3c74e83d702b245d40c8803705d2494c1a68211053e40045158aad16922ad2058c34d01130224108409b80220b740ac409781122cb204ac2cd0292410c84591ca81170044139815880d348f4008404180d2010420284090886416c00893970082022a046c01101a60392045c01100c203f404480cb1fce004403080d3037602ec2f890428113018414f829d02c101a6020801101a6018478e81451ece3c640d3814525d10046000801080b7034c02bc043200e02a2021c04300ae03bc040404380ae016c021808080b7016c04c80691ff60162034c05701c9016e02b809900b60394040809f01d601b424180c7050e469c3ab87551e923ec4034808d00ff09c4092406984da)))) (q (q (ReplayFast.packedGroup 6 0x116c004c05110b500160028007016e0002002c005045e00d400080510012469c78a87570ea616ec2de8f491d6a3c0c8fa92b5005a07e431b800b00a60acc75081f707a60f6417687a90e8202d460e4009800a00045dd822f006a211c0288d9902ce029c3ab874f0ea63d2474e8f0303f200248fa848d0c6e38e41598279003900161178075006a07c4000884700a201fc002910702ea1d5c3a98755006e1e9c75a8f031d7e16c495a81f9001607dc347801517f22fbc71d85b5011603c48dd864d0fd61fb4069804d06861eac168832902960d1491a83d7149d00561178001000a441c3ab8eb5006a1d4c78181f9001607dc0ba87a7006e16c403f807503e216ec1fe8019001a39842cb80bf23761934069841f06863b0c33981050296003c397836707462724517400d80a22fba002c84700a238dc78a85bb17de3972000c001000a0162000c01b01520204000846700b6135c012800d016202b400a400d8036007c0544001803602a4040800104e60032000c0cb09ea13bc06185e3003602a4040804f00b600140008007004a4e648218d1300d217bc11c812e801b006c0548081001a01d405880b304da0a1c02b809b01921464018401b801a013c02d80050002012406180d10bca0a048619373000e02c42f685eb019a27a4503905100ee26aa006c01b004e003405040278c6e401c06584f10175003600d800d00ea016c04082730162005420a80570135006e509801b04e6006c0028001267e003403a80b101660a1c138826d00ae049401880c922ce08bc763817e8037032c278804a80270f5c1049166800b004c86180050241004e054808104e602a404080050036004c091933e8037003403a801b003f09cc040401b80860322002c00d00ea03a404e8027000a02a47fd804300610016074801b001a0154017809d045e448c3a98f0300f204e43ab8eb5009201d404f80b11f7a136c9b984430b620014174811b003e03d407b806f01b641f4286402781d2027404b8027001903a63ee80a904da0202013cffb003500060138000801f003c0874085810a0002073c10300010396083800081c7003c7b44017802e000202bc0570001010e02180008007000c00040e18a8a000205dc00f01750376267800081b70bec00040d9801e0b2206bcfb9000103567e0800081a7003c86240d185ca0002066ca010001032e8e08000818f2f4400040818002003c04040c5906a0002061c61f000103068518000817f06e400040bd9cfa000205bd2b1000102ce89b80008163003c07540af81960002052c0bd000101ae03580008143003c074409d801e039204dc00f019902660078e14812b003c70c4093801e37fa048c29d0001023606180008113003c1f34087801e0a12041c00f1c1101ee007825080e70354000406180c20002037c0c5000101b60da800080cf06bc0004063817e000202fc00f19dd0176068800080b7120c000405188fe0002027c06d000101360078e22806f1d5c94a875280531e74000401580c60002007c03700ce02441338001002a059c0698007006e0a8c173802f029a029c3a78e9d009a013c054809d032a45f417e800f0052000400a805d01a6001c01780a70eaa3ec43ab8eb5054616ec8d181fd1d2e1a4403b939503b50136669803700a2053407e82a305ce024c026805b031e166408f8fbd07de14f202dc001006e05340288015009a034c0038167005e029c28b874f1d3a054c0a8834d01da01240008599006e03f415182e7052e0dfc16c864f07be0af42fd404d8002034c003801502ce00bc05387551d7e145c3a787f31d3a027412b804d032a0bf48fc888a80a300040698007002a059c0178037014e1d5475f874f0fe603f415182e72146470404e84e309ea187c0ca917d01da136c6698049012610240898a631da6016a027c0012146000400a804f015201ec37c8050809f00040718651000200540548647029a01bc027401580be0054328805e80d32fc40004019805e0062033c26500ce167c01b8069025a02a2034c069006e0482034c267006e019c03486ef0dce0a8c17380fd00e601ee0a6806f00b101ce00080ff1d52187a034c0670b3e135c1914067800200dc0288001006e03f413282a305ce01a424281b50a5216648758ac30e12019c851927b09da048473f814d00b201bc76b80a880df00040698655000d01a601b82650242053401b8093013a000401b817501a6001c01785110b1226ec149405b8a2205d42c486d50ace1b4496e405180b6024a01bc651002b000406b91e8802326ac4d482ab13490006000801500d2036400880510b46474425d803723ae0804063403780de00442d191d109ba12ec0a48e670c9a01a406c8051108e01fc07792f9006e26f400c824f0b62026c2f984c71d26050438683bf017101be008864d108e07c4107806f01dd005600080110c2201a406c85a323a212ec00a925f00df00442d191d109760524733864d263e01a406c8051108e01fc4de85b1055e080404484c7028208141df9308802b004403480d900a2211c00a8201015d01a6008864d00f60002028c001219a02ca020c22703ea074c0ea81d714690056008847d0c9a166c00a403f854a2c2a00ac015094100b609d8050800300fc059802d01b209cc04a801108be010486180b1000209940c280c101ba01a4218881f0f06) (ReplayFast.packedGroup 6 0x1864016808f048e0d3401480e28063016c22480cb09de13d4060806300ce08a4143802d017a3d8c00783c506c60702011c04b0116026a004c081001a008c214840d003e1f8401d800900fe00c439b403b84d601f4028804c8047020423a8051003310a402a803f0632177401c85f3045216c4011400d801a0062000c03b000100460218000801f004494e400b8016003a042c0850001028e00880e681430394000403980720002015c02b0001027e00880dc813b00448284007800e004406b409b89460002026c04d000102668f28000803b007497c40978016031a001c0031d55024e00885728123002c0674029802200a2047c0030701023600181de8117117c00040898016346a041c00b01310206005801d1c9501fe0058d1680fb002c6f3407b802219ea03ac00303b501ce00e8e3c80e3002c72f406f803a393a035c01d1c4101a60058e2e80cf000c158406580060ab2031c003056501860058d0680bf002c6f5405d80163762028c64d0001012e02e8000806b168c0004019809600640288017800200bc50d91a704521d4c8dd8ecd0069002621480010022165c8e28009002e111c7be803b008a039a00cce650016000c000804b018239dc00c8e7880b3000c003813903b6063c05790cf089d014e0008003003300642c484bb05361102023c001002201c402383dd07c2014a028c01d1ca1012e690801b8036000201fc00100661f943f487d90e9a1004125807c8043004400e92b300520d1458892f9057e2c0a00bc001018219348e28009088e00ec08280e50111004603f8000800f01440004003800219342d18007079e016400f83d70006052c396872f0d820044154801700be0d0401081d91642272458a4021948a27245204017800e016400f80110556168c1e780030e5e1cb4360814b07ae4c3400b802103ae0744025803f00d628a201fc341139200fa025ca3d00c626b201fca3300c6269a010c01702960c341eb803f14ae0d044e48a46802f0c341eb81d9039a00fc1a0801700c62bec4e48aee802f28644e489f28023000c0a585a30022005c0ec81cd00c9005e52a89ab03a2018c51d40118b460f3c001872f0e5a1b040a5800700b2007c1eb805f00c20d040ec8a4913922962001c3cf00560f3c008800300d2001c02c801f0b461b0401083cd0096005c005807f074612ac0c68067068501861eb8b4313922dd4594404b96ea0f5c03082a90096272459081d7152d018603089c91652075c54d4021879e004400185a3261a01fc02880af01aa00841e3916b0011018657081d71685012e58a81d71509000e2d1930d000e014410d91c50056012c052806300050046034800700b2007c1e785a3261a01fc39686c100be0f2c01f81d703a20764037806100c60234039801080c3075c0e8806f00fe0f3c1108061014a01ce080821f20a101be1e789b300c629b41558a5a80d7002c035405f8016001c02c801f0b460f3c02f81d707da01ae1d184ab237501860ec81d100c101a62d183ba80c328ec1558a30807f00fc03082ab00cb285c0318af880c32bb403189e6807f01fc1e781cd039200fc828806b043e040453e82ab15a5017e02f82ab05522bfa02fcb1f054a2c3a02cc5a3079e030402bc72d0e5e113c3608056808f032c27785a300fe1934023935e80af447405e400780ae001a01ec0570001001e02c803d000d016e0048000808f178c0614015802a337a01fca4d14aa0aac51f403b80b6126c24e803b167e2ce40e881d903ae2bdc5298abb00c600fc58d83ab16821cbc1c9810b165e2244593403b80ba015c223849d08b6126c02d803b0e5a015c00f80cb093612740238577079a3f84397404780ae007c24d849d088e02f43978cc720f500ee01f8063059e00ec11982ab045e2ccc57881cb1556011c59e825510962cac1b3839f0d722c8c34582eb0e7a21f474a810d1661011e12a83a31095000e023836d0796086c001405b80b6127424d872d261a018c028803b043603641a483cb014a018c023836d000500ee02f803b146e0744528405f827200ec0ec81cd15e9016e24d849d08ba112402e805b0e5e017c0f88b75164e44345a0405f96ea021c1c883a30092097c06c933680b7126c24e872f00b60174224845d08b62cec5ba8b2300be0adc37e80e280bf016c423845d16762c5c0308b37043a19a42f4849d0936017c396406184322dd459190a910ce20dc93b85df166a16941038f9a80b7127422e844900ae017402d80611546030c043836700ca2c4c055823b03da012a032c9c91639018602d8b1d066e087424d849d08ba1cbc5ba8b130d0a17b458c92c910d21eac0308a8b07463a0c0f882ee80c30dd442e901303e20364521405f8d82032c97d80bc80b7126c24e80570552007c06580bd0e5e1cb436092fa807f05b402d803f1671016e15382a9160d012e03a807a800f012c00340598292001a01ec03d000d015e039800680a7016c2084045808a028a026c05d13c5012e030808e8093024499c4043808a216c22380e50c9a0304384836101721ba40828088803f007c01240358b62019200fc0270106000400f8429006a16c440640358e6e007a018c0310452286a018c5b1005b46ec00040278002017402f4025a38a000200fc093003b211c00040158002005400dc45f001100360068000802b0014686400b8002)) (q (ReplayFast.packedGroup 4 0x142c04c91ef003a002c051802b0e5e15dc1d1804080031124001801f0272052c04e8015000e0124214806d06ca0e1c00040038006030404a800900a6000c01380248007008c060800d00061dfc4288f811f560024010801323f2347a001c0030036008c010c0c5001200343088047004214442c4808700621e847d583f519ed00860608d1e8037030400180c5001200347c081750eae3cf47a4806300ce08a414380bd031e02342c48047005a121c71840038012000c0bb8175002718dc0628085008e33da001c00d0c6e031402780090c22021406180cb0026037c01a8025008e030427a803300b233dc68f850d00062ed436c85110b1212ec0c791eb017a01dc26e802100ad004e0068f810eaa3afc06185e50c6e031402780090182006c0378035004a011c02c8e3101321b6425d89bd084e15042d88def0a2e00b46dc8229048e00ec009401b80a6002601280830036022401480370182002404b8047009e00340408f810eaa3ec401a805100be024492f80590976026201bc00d00360204019800900ba018492f9123045e16ec01b803f897604e404c4029801200a4038403b850e027a014c0cb009e014400d80810012025c0068611008e00d402d80c109ea1124044809100d23e043ab87551e921f247d8803100b2026425d89bd0b62) (q (ReplayFast.packedGroup 3 0x1d547d887531e061d5c3e48f49005e001c09c850b013213b426e807b03de002c032828704be0d34121806b01460e44397400b806a04e428584e30002000c03980551f021d3c3f1822900ee042401c4007800601e403a8229031e4cc41878006800b0004004805300dd00060018051010a0014686800500a20214000801908ea347a002c0010006002400b80531cc50006001801f001a000400580171bbe001401f925e8017000401a80bf023e005c02d801101c2111c00780a1012600b2000c03500b6111c7be8011008a02840008093005a047c007400180b6111c0508035008a00447be8051010a009400686110002) (ReplayFast.packedGroup 1 0x12803d00060004028808501bd000e0008003003e00140398055001205d402d8447014200d402280111efa1124028800d1f02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34802 : (runProg 6 (evenMask 217) (s34802,get4 s34802 0) p34802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h38 h55 h74 h85 h86 h100 h108 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u80 := (R u16 Z777 16)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3696,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z913,(R Z4857 u8 8),Z913,Z913⟩,⟨(R Z1735 u38 38),Z6545,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 Z2706 37),Z7652,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z167 u8 8),Z3881,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u86 Z1140 86),(R Z5085 u124 124),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u101 Z1995 101),(R (R Z6804 u55 55) u119 119),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u74 Z486 74),Z4248,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1367 27),Z5341,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2256 108),Z6998,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R (R Z3232 u55 55) u64 64)⟩,⟨⟨Z706,Z4636,Z706,Z706⟩,⟨(R Z1524 u22 22),Z6082,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2433,Z7317,Z2433,Z2433⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3750,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),(R (R Z4898 u8 8) u124 124),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1814 u100 100),(R (R Z6593 u55 55) u119 119),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7695 u55 55) u119 119),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4012 u8 8) u100 100),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1199 u119 119),Z5132,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2058 u100 100),Z6850,(R Z2058 u100 100),(R Z2058 u100 100)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z512,Z4388,Z512,Z512⟩,⟨(R u91 Z1390 91),(R Z5569 u124 124),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2310 101),(R (R Z7034 u55 55) u119 119),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u128 Z3306 128)⟩,⟨⟨Z735,(R Z4724 u124 124),Z735,Z735⟩,⟨(R u86 Z1544 86),Z6247,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u128 Z2475 128),(R (R Z7360 u55 55) u119 119),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1025 116),Z4966,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6667 u55 55) u119 119),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2885 u52 52) u64 64),Z7743,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z335,Z4092,Z335,Z335⟩,⟨Z1235,Z5158,Z1235,Z1235⟩,⟨(R (R Z2139 u10 10) u44 44),Z6891,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z593 74),Z4472,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1422 91),(R (R Z5783 u100 100) u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2354 u38 38),Z7112,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3341⟩,⟨⟨(R Z773 u80 80),(R Z4761 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1586 91),Z6370,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2563 u52 52),Z7504,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3840,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 (R u85 Z1122 85) 86),Z5062,(R u86 (R u85 Z1122 85) 86),(R u86 (R u85 Z1122 85) 86)⟩,⟨(R u101 Z1936 101),Z6736,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2927 57),Z7788,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z400 u80 80),Z4176,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5187 u124 124),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u74 Z2161 74),Z6951,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z669 u69 69),Z4548,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1489,Z6010,Z1489,Z1489⟩,⟨Z2401,Z7142,Z2401,Z2401⟩,Z3386⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4786 u8 8),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u128 Z1645 128),Z6482,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R Z2618 u52 52),Z7540,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3713,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,(R (R (R Z4865 u8 8) u100 100) u124 124),Z924,Z924⟩,⟨(R Z1762 u100 100),(R (R Z6561 u55 55) u119 119),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u101 Z2734 101),(R (R Z7658 u55 55) u119 119),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z181,Z3885,Z181,Z181⟩,⟨Z1154,Z5104,Z1154,Z1154⟩,⟨Z2011,Z6826,Z2011,Z2011⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z496 74),Z4272,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u27 Z1377 27),(R Z5375 u100 100),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),Z7004,(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,(R u128 Z3240 128)⟩,⟨⟨(R u74 Z716 74),Z4652,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1529,(R (R Z6095 u55 55) u119 119),Z1529,Z1529⟩,⟨(R u16 Z2439 16),Z7335,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,Z4905,Z989,Z989⟩,⟨Z1822,Z6617,Z1822,Z1822⟩,⟨(R u86 Z2788 86),Z7702,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4028 u8 8),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1210,Z5137,Z1210,Z1210⟩,⟨(R Z2062 u100 100),Z6857,(R Z2062 u100 100),(R Z2062 u100 100)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z544 91),(R Z4412 u124 124),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1394,Z5634,Z1394,Z1394⟩,⟨(R u101 Z2317 101),Z7060,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z742,(R Z4740 u8 8),Z742,Z742⟩,⟨(R u27 Z1554 27),Z6264,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2493 57),Z7367,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3563⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3813,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u116 Z1031 116),Z4987,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1892 101),(R (R Z6684 u55 55) u119 119),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u128 Z2899 128),Z7756,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z350 u69 69),Z4108,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u86 Z1240 86),Z5163,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u108 Z2144 108),Z6898,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4492,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1428 91),Z5974,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2371,Z7118,Z2371,Z2371⟩,Z3352⟩,⟨⟨(R u16 Z780 16),(R Z4767 u8 8),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1596 91),(R (R Z6394 u55 55) u119 119),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2571 116),Z7516,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 (R u85 Z1126 85) 86),Z5066,(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,⟨(R u101 Z1940 101),Z6743,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2932 121),Z7805,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z404 u80 80),Z4200,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1307,Z5192,Z1307,Z1307⟩,⟨(R Z2194 u44 44),Z6974,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u16 Z674 16),(R Z4568 u100 100),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1501,(R (R Z6023 u55 55) u119 119),Z1501,Z1501⟩,⟨Z2406,(R (R Z7150 u55 55) u119 119),Z2406,Z2406⟩,Z3432⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4795 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1659,Z6494,Z1659,Z1659⟩,⟨(R Z2646 u119 119),Z7554,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3721,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z933,(R Z4876 u8 8),Z933,Z933⟩,⟨Z1786,Z6570,Z1786,Z1786⟩,⟨Z2753,Z7673,Z2753,Z2753⟩⟩,⟨⟨(R Z190 u100 100),(R Z3980 u8 8),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1173 u55 55),Z5108,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z2032 u38 38),Z6833,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u74 Z501 74),Z4292,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1381 91),(R Z5400 u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2278 37),Z7011,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u16 Z725 16),(R Z4684 u124 124),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u86 Z1535 86),Z6121,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u108 Z2462 108),Z7343,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,Z4921,Z1003,Z1003⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6622 u55 55) u119 119),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u86 Z2797 86),(R (R Z7725 u55 55) u119 119),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z300,(R Z4044 u8 8),Z300,Z300⟩,⟨(R (R Z1225 u8 8) u22 22),Z5142,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u121 Z2093 121),Z6869,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u91 Z555 91),(R Z4432 u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1398 27),(R Z5708 u100 100),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2329,Z7086,Z2329,Z2329⟩,Z3317⟩,⟨⟨Z763,(R Z4751 u8 8),Z763,Z763⟩,⟨(R u27 Z1564 27),(R (R Z6286 u55 55) u119 119),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2541,Z7374,Z2541,Z2541⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1036,(R Z5014 u100 100),Z1036,Z1036⟩,⟨(R u101 Z1898 101),(R (R Z6704 u55 55) u119 119),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u116 Z2904 116),(R (R Z7766 u55 55) u119 119),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z383,Z4128,Z383,Z383⟩,⟨Z1246,Z5172,Z1246,Z1246⟩,⟨(R u74 Z2150 74),Z6922,(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z3158⟩,⟨⟨Z640,Z4512,Z640,Z640⟩,⟨(R Z1468 u21 21),Z5990,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2379,Z7129,Z2379,Z2379⟩,Z3373⟩,⟨⟨(R u16 Z787 16),(R Z4773 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1609 16),Z6457,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u116 Z2580 116),Z7526,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 (R u85 Z1130 85) 86),Z5071,(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,⟨(R u37 Z1960 37),Z6771,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2936 121),(R (R Z7815 u55 55) u119 119),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4216 u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u74 Z1345 74),(R Z5258 u100 100),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2201 108),Z6982,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u128 Z3197 128)⟩,⟨⟨Z681,(R Z4584 u100 100),Z681,Z681⟩,⟨Z1507,Z6046,Z1507,Z1507⟩,⟨Z2418,Z7164,Z2418,Z2418⟩,Z3441⟩,⟨⟨Z883,(R Z4827 u8 8),Z883,Z883⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6522,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2686 116),(R (R Z7564 u55 55) u119 119),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3743,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),(R (R Z4886 u8 8) u124 124),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1791,Z6582,Z1791,Z1791⟩,⟨Z2764,(R (R Z7680 u55 55) u119 119),Z2764,Z2764⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z3996 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1180,Z5114,Z1180,Z1180⟩,⟨(R (R Z2037 u8 8) u38 38),Z6843,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u74 Z508 74),Z4372,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1385 91),(R Z5545 u100 100),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2291 37),Z7024,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u16 Z731 16),(R Z4700 u124 124),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u86 Z1540 86),(R (R Z6162 u55 55) u119 119),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u128 (R u108 Z2467 108) 128),Z7353,(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3786,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1013 u52 52),Z4930,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1880 37),Z6662,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2875,Z7736,Z2875,Z2875⟩⟩,⟨⟨(R Z323 u8 8),Z4072,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u86 Z1230 86),(R Z5150 u100 100),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨Z2112,(R (R Z6876 u55 55) u119 119),Z2112,Z2112⟩,(R u57 Z3112 57)⟩,⟨⟨Z565,Z4456,Z565,Z565⟩,⟨(R u27 Z1402 27),(R Z5713 u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2348,(R (R Z7093 u55 55) u119 119),Z2348,Z2348⟩,Z3327⟩,⟨⟨Z768,(R Z4756 u8 8),Z768,Z768⟩,⟨(R u27 Z1572 27),Z6358,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2558,(R (R Z7390 u55 55) u119 119),Z2558,Z2558⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 (R u85 Z1073 85) 86),(R Z5051 u124 124),(R u86 (R u85 Z1073 85) 86),(R u86 (R u85 Z1073 85) 86)⟩,⟨(R u101 Z1932 101),Z6723,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2918 57),(R (R Z7774 u55 55) u119 119),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z391,(R Z4152 u100 100),Z391,Z391⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5177,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2157 108),(R (R Z6930 u55 55) u119 119),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3178⟩,⟨⟨Z648,Z4532,Z648,Z648⟩,⟨Z1476,Z5998,Z1476,Z1476⟩,⟨Z2383,(R (R Z7135 u55 55) u119 119),Z2383,Z2383⟩,Z3380⟩,⟨⟨(R u16 Z796 16),(R Z4780 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1623 16),Z6469,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2584,Z7533,Z2584,Z2584⟩,Z3633⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3874,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u86 Z1134 86),Z5077,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u37 Z1973 37),Z6795,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2943 121),(R (R Z7846 u55 55) u119 119),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4232,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u74 Z1353 74),Z5294,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2209,Z6992,Z2209,Z2209⟩,Z3201⟩,⟨⟨Z691,Z4616,Z691,Z691⟩,⟨Z1516,Z6068,Z1516,Z1516⟩,⟨Z2429,Z7310,Z2429,Z2429⟩,Z3447⟩,⟨⟨(R Z905 u22 22),(R Z4845 u8 8),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6535,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z7646,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z914 86),(R (R Z4860 u8 8) u100 100),(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R Z1737 u38 38),Z6546,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2708 37),Z7654,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z172,Z3882,Z172,Z172⟩,⟨(R u86 Z1141 86),Z5087,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u101 Z1997 101),Z6819,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u74 Z488 74),Z4260,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1368 27),Z5345,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2262 108),(R (R Z6999 u55 55) u119 119),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨Z707,(R Z4640 u124 124),Z707,Z707⟩,⟨(R Z1525 u22 22),Z6090,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2434,(R (R Z7318 u55 55) u119 119),Z2434,Z2434⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3752,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),(R Z4899 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1815 u100 100),(R (R Z6594 u55 55) u119 119),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7697,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z4016 u8 8),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1201,Z5134,Z1201,Z1201⟩,⟨(R Z2059 u100 100),Z6851,(R Z2059 u100 100),(R Z2059 u100 100)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u27 Z518 27),Z4392,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1391 91),(R Z5598 u100 100),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2311 101),Z7054,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u128 Z3310 128)⟩,⟨⟨Z737,(R Z4728 u124 124),Z737,Z737⟩,⟨(R u86 Z1546 86),Z6250,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u128 (R u108 Z2478 108) 128),Z7362,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3547⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3805,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1027,(R Z4969 u100 100),Z1027,Z1027⟩,⟨(R u101 Z1889 101),Z6678,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u128 (R u116 Z2896 116) 128),Z7745,(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨Z343,Z4096,Z343,Z343⟩,⟨Z1237,Z5159,Z1237,Z1237⟩,⟨(R (R Z2140 u10 10) u44 44),Z6892,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4476 u100 100),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1423 91),(R Z5847 u124 124),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2355 u38 38),Z7113,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3343⟩,⟨⟨(R Z774 u80 80),(R Z4764 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1590 91),Z6372,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2565 u52 52),Z7507,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3841,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 (R u85 Z1123 85) 86),(R Z5063 u100 100),(R u86 (R u85 Z1123 85) 86),(R u86 (R u85 Z1123 85) 86)⟩,⟨(R u101 Z1937 101),Z6738,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2929 57),(R (R Z7789 u55 55) u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4180 u124 124),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5189,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2170,(R (R Z6957 u55 55) u119 119),Z2170,Z2170⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z670 u69 69),(R Z4556 u100 100),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1493 85),Z6018,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2403,(R (R Z7143 u55 55) u119 119),Z2403,Z2403⟩,Z3388⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4787 u8 8),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u128 Z1647 128),(R (R Z6485 u55 55) u119 119),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u116 Z2623 116),Z7541,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3716,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z925,(R Z4869 u8 8),Z925,Z925⟩,⟨Z1763,(R (R Z6562 u55 55) u119 119),Z1763,Z1763⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7661,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z184,Z3886,Z184,Z184⟩,⟨Z1156,(R Z5105 u100 100),Z1156,Z1156⟩,⟨Z2016,(R (R Z6827 u55 55) u119 119),Z2016,Z2016⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z497 74),(R Z4276 u100 100),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1378 91),(R Z5378 u100 100),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u124 124),Z7006,(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R u108 (R Z2274 u100 100) 108) u124 124)⟩,(R u128 Z3241 128)⟩,⟨⟨Z717,Z4656,Z717,Z717⟩,⟨(R u86 Z1531 86),(R (R Z6096 u55 55) u119 119),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u16 Z2444 16),Z7338,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3493⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3763,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z992,Z4910,Z992,Z992⟩,⟨Z1825,Z6618,Z1825,Z1825⟩,⟨(R u86 Z2792 86),(R (R Z7703 u55 55) u119 119),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4032 u8 8),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1219,(R Z5138 u100 100),Z1219,Z1219⟩,⟨(R Z2063 u100 100),Z6858,(R Z2063 u100 100),(R Z2063 u100 100)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z548 91),Z4416,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1395 27),(R Z5653 u100 100),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2320 101),(R (R Z7066 u55 55) u119 119),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u128 Z3314 128)⟩,⟨⟨Z744,(R Z4747 u8 8),Z744,Z744⟩,⟨(R u27 Z1558 27),Z6270,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),(R (R Z7368 u55 55) u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3814,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1033 116),(R Z5002 u100 100),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1894 101),(R (R Z6701 u55 55) u119 119),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2901,(R (R Z7757 u55 55) u119 119),Z2901,Z2901⟩⟩,⟨⟨(R Z352 u69 69),(R Z4112 u124 124),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u86 Z1241 86),Z5164,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u108 Z2145 108),(R (R Z6899 u55 55) u119 119),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4500,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R Z1446 u124 124),Z5976,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2376,Z7119,Z2376,Z2376⟩,Z3353⟩,⟨⟨(R u16 Z781 16),(R Z4768 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1597 91),(R (R Z6395 u55 55) u119 119),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2573,Z7519,Z2573,Z2573⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 (R u85 Z1127 85) 86),Z5067,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨(R u101 Z1941 101),Z6745,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2933 121),(R (R Z7806 u55 55) u119 119),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z405 u80 80),Z4204,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1329,(R Z5198 u100 100),Z1329,Z1329⟩,⟨(R Z2195 u44 44),Z6977,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3192⟩,⟨⟨(R u16 Z675 16),(R Z4572 u100 100),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1503,(R (R Z6024 u55 55) u119 119),Z1503,Z1503⟩,⟨Z2407,Z7158,Z2407,Z2407⟩,Z3433⟩,⟨⟨(R u65 Z866 65),(R (R Z4796 u8 8) u124 124),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6498,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2674 116),(R (R Z7555 u55 55) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z936,(R Z4882 u8 8),Z936,Z936⟩,⟨Z1787,Z6572,Z1787,Z1787⟩,⟨Z2754,Z7675,Z2754,Z2754⟩⟩,⟨⟨(R Z191 u100 100),(R Z3983 u8 8),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1174 u21 21) u55 55),Z5109,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6837 u55 55) u119 119),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u74 Z504 74),(R Z4304 u124 124),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1382 91),(R Z5511 u100 100),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2281 37),Z7013,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u16 Z726 16),Z4688,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1536,Z6125,Z1536,Z1536⟩,⟨Z2463,Z7344,Z2463,Z2463⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1006,Z4924,Z1006,Z1006⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6623 u55 55) u119 119),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u86 Z2799 86),(R (R Z7730 u55 55) u119 119),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z320,(R Z4048 u8 8),Z320,Z320⟩,⟨(R (R Z1227 u8 8) u22 22),Z5144,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u121 Z2096 121),Z6871,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3105⟩,⟨⟨(R u91 Z557 91),Z4436,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),(R Z5710 u100 100),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2341,Z7087,Z2341,Z2341⟩,Z3319⟩,⟨⟨Z764,(R Z4752 u8 8),Z764,Z764⟩,⟨(R u27 Z1566 27),(R (R Z6288 u55 55) u119 119),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2547,(R (R Z7375 u55 55) u119 119),Z2547,Z2547⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 (R u85 Z1069 85) 86),(R Z5017 u100 100),(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,⟨(R u101 Z1899 101),Z6719,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u128 Z2905 128),Z7770,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z385,Z4140,Z385,Z385⟩,⟨Z1247,Z5174,Z1247,Z1247⟩,⟨(R u108 Z2154 108),Z6923,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3166⟩,⟨⟨Z642,(R Z4516 u100 100),Z642,Z642⟩,⟨(R Z1469 u21 21),Z5992,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2380,Z7131,Z2380,Z2380⟩,Z3375⟩,⟨⟨(R u16 Z789 16),(R Z4776 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1614 16),Z6460,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u116 Z2581 116),Z7528,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3619⟩⟩,⟨⟨⟨Z139,Z3864,Z139,Z139⟩,⟨(R u86 (R u85 Z1131 85) 86),Z5072,(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,⟨(R u37 Z1962 37),Z6773,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2939 121),Z7834,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z429 u10 10),Z4220,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u74 Z1347 74),Z5261,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2203 108),Z6983,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u16 Z685 16),(R Z4588 u100 100),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1510,Z6058,Z1510,Z1510⟩,⟨Z2420,(R (R Z7165 u55 55) u119 119),Z2420,Z2420⟩,Z3443⟩,⟨⟨Z887,(R Z4831 u8 8),Z887,Z887⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6525 u55 55) u119 119),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R Z7641 u55 55) u119 119),(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),(R Z4887 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1811,Z6590,Z1811,Z1811⟩,⟨(R Z2774 u38 38),(R (R Z7685 u55 55) u119 119),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4000 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1182,Z5123,Z1182,Z1182⟩,⟨Z2052,Z6845,Z2052,Z2052⟩,(R u121 Z2981 121)⟩,⟨⟨(R u74 Z509 74),Z4376,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1387 91),(R Z5547 u100 100),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2296 37),(R (R Z7025 u55 55) u119 119),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u128 Z3300 128)⟩,⟨⟨(R u16 Z732 16),Z4704,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u86 Z1541 86),(R (R Z6164 u55 55) u119 119),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u128 Z2469 128),Z7354,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3787,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1014 u52 52),Z4933,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1881 37),Z6664,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R (R Z2880 u52 52) u55 55) u64 64),Z7738,(R (R (R Z2880 u52 52) u55 55) u64 64),(R (R (R Z2880 u52 52) u55 55) u64 64)⟩⟩,⟨⟨(R Z324 u8 8),Z4080,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1232,(R Z5153 u100 100),Z1232,Z1232⟩,⟨Z2117,(R (R Z6881 u55 55) u119 119),Z2117,Z2117⟩,(R u57 Z3116 57)⟩,⟨⟨(R u16 Z570 16),(R Z4460 u124 124),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1403 27),(R (R Z5714 u100 100) u124 124),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2350 u38 38),Z7108,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3337⟩,⟨⟨Z770,(R Z4757 u8 8),Z770,Z770⟩,⟨(R u91 Z1580 91),Z6362,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2560,(R (R Z7395 u55 55) u119 119),Z2560,Z2560⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3835,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 (R u85 Z1077 85) 86),Z5057,(R u86 (R u85 Z1077 85) 86),(R u86 (R u85 Z1077 85) 86)⟩,⟨(R u101 Z1933 101),Z6726,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u57 Z2923 57),Z7782,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z392,Z4156,Z392,Z392⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5180 u124 124),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6947,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z665 u69 69),Z4536,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1481 85),Z6000,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2388,Z7137,Z2388,Z2388⟩,Z3382⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4782 u8 8),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R Z1628 u64 64),Z6473,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2592,Z7534,Z2592,Z2592⟩,Z3635⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3875,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u86 Z1135 86),Z5079,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u101 Z1985 101),Z6800,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z443 65),Z4236,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1355,(R Z5295 u124 124),Z1355,Z1355⟩,⟨Z2222,Z6993,Z2222,Z2222⟩,Z3204⟩,⟨⟨(R u74 Z702 74),Z4620,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1519,Z6070,Z1519,Z1519⟩,⟨Z2430,Z7311,Z2430,Z2430⟩,Z3463⟩,⟨⟨(R Z906 u22 22),(R Z4852 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1712,Z6536,Z1712,Z1712⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),Z7647,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z920 86),(R (R Z4861 u8 8) u100 100),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R Z1760 u100 100),Z6550,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2722 u21 21) u55 55),Z7655,(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩⟩,⟨⟨Z173,Z3883,Z173,Z173⟩,⟨(R u86 Z1147 86),Z5102,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u101 Z1999 101),Z6821,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u74 Z492 74),Z4264,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1369 27),Z5352,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u124 124),Z7001,(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R u108 (R Z2270 u100 100) 108) u124 124)⟩,(R (R Z3236 u55 55) u64 64)⟩,⟨⟨(R u74 Z714 74),Z4644,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1526 u22 22),(R (R Z6093 u55 55) u119 119),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2435,Z7333,Z2435,Z2435⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),(R Z4900 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1817,(R (R Z6595 u55 55) u119 119),Z1817,Z1817⟩,⟨Z2784,Z7699,Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R Z4020 u8 8),(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1206,(R Z5135 u124 124),Z1206,Z1206⟩,⟨(R Z2060 u100 100),Z6853,(R Z2060 u100 100),(R Z2060 u100 100)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u27 Z522 27),Z4396,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1392 91),Z5602,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2313 101),Z7056,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z738,(R Z4735 u8 8),Z738,Z738⟩,⟨Z1549,Z6254,Z1549,Z1549⟩,⟨Z2488,Z7364,Z2488,Z2488⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1028 116),(R Z4976 u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1890 101),(R (R Z6682 u55 55) u119 119),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u116 Z2897 116),(R (R Z7746 u55 55) u119 119),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R Z348 u69 69),Z4100,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u86 Z1238 86),Z5161,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R (R Z2141 u10 10) u44 44),Z6893,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u108 Z600 108),Z4480,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1425 91),Z5918,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2365,Z7115,Z2365,Z2365⟩,Z3347⟩,⟨⟨(R Z775 u80 80),(R (R Z4765 u8 8) u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1591 91),Z6392,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2568 116),(R (R Z7510 u55 55) u119 119),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 (R u85 Z1124 85) 86),Z5064,(R u86 (R u85 Z1124 85) 86),(R u86 (R u85 Z1124 85) 86)⟩,⟨(R u101 Z1938 101),Z6739,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2930 121),(R (R Z7794 u55 55) u119 119),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z402,Z4184,Z402,Z402⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5190 u124 124),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2181,Z6972,Z2181,Z2181⟩,(R u128 Z3186 128)⟩,⟨⟨Z671,(R Z4560 u100 100),Z671,Z671⟩,⟨Z1496,(R (R Z6021 u55 55) u119 119),Z1496,Z1496⟩,⟨Z2404,Z7146,Z2404,Z2404⟩,Z3390⟩,⟨⟨Z830,(R Z4788 u8 8),Z830,Z830⟩,⟨(R u128 Z1650 128),(R (R Z6486 u55 55) u119 119),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u116 Z2630 116),(R (R Z7544 u55 55) u119 119),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3718,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u86 Z926 86),(R Z4872 u8 8),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1765,(R (R Z6563 u55 55) u119 119),Z1765,Z1765⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7664,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z188,(R Z3934 u100 100),Z188,Z188⟩,⟨(R (R Z1170 u21 21) u55 55),Z5106,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z2017,Z6829,Z2017,Z2017⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z498 74),Z4280,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1379 91),Z5397,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R Z7007 u55 55) u119 119),(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R u108 (R Z2275 u100 100) 108) u124 124)⟩,(R u128 Z3247 128)⟩,⟨⟨(R Z721 u80 80),(R Z4664 u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1532,Z6113,Z1532,Z1532⟩,⟨(R u16 Z2450 16),Z7340,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3495⟩⟩,⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨Z995,Z4914,Z995,Z995⟩,⟨Z1831,Z6619,Z1831,Z1831⟩,⟨(R u86 Z2794 86),(R (R Z7710 u55 55) u119 119),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4036 u8 8),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5139,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u57 Z2067 57),Z6860,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u91 Z550 91),Z4424,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1396 27),Z5657,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2322 101),Z7083,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z750,(R (R Z4748 u8 8) u124 124),Z750,Z750⟩,⟨(R u27 Z1559 27),Z6282,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2525 121),Z7371,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3568⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,⟨(R u116 Z1034 116),Z5005,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1895 101),(R (R Z6702 u55 55) u119 119),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7760,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z380,Z4116,Z380,Z380⟩,⟨(R u86 Z1243 86),Z5165,(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6920,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u108 Z611 108),(R Z4504 u124 124),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1447,Z5985,Z1447,Z1447⟩,⟨Z2377,(R (R Z7126 u55 55) u119 119),Z2377,Z2377⟩,Z3359⟩,⟨⟨(R u16 Z783 16),(R Z4771 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1598 91),(R (R Z6396 u55 55) u119 119),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2578 116),(R (R Z7520 u55 55) u119 119),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 (R u85 Z1128 85) 86),Z5069,(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,⟨Z1958,(R (R Z6746 u55 55) u119 119),Z1958,Z1958⟩,⟨(R u121 Z2934 121),Z7809,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z406,Z4208,Z406,Z406⟩,⟨(R Z1330 u10 10),Z5201,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2197 108),Z6979,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u128 Z3195 128)⟩,⟨⟨Z679,(R Z4576 u100 100),Z679,Z679⟩,⟨Z1504,Z6038,Z1504,Z1504⟩,⟨Z2412,Z7160,Z2412,Z2412⟩,Z3434⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4815 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6509,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2677 116),Z7558,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3724,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z941 27),(R Z4883 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1788,Z6578,Z1788,Z1788⟩,⟨Z2755,(R (R Z7676 u55 55) u119 119),Z2755,Z2755⟩⟩,⟨⟨(R Z192 u100 100),(R Z3984 u8 8),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u85 Z1175 85),Z5111,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6840,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u74 Z506 74),Z4308,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1383 91),Z5514,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2284 37),(R (R Z7014 u55 55) u119 119),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u16 Z728 16),Z4692,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u86 Z1537 86),Z6132,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u128 Z2464 128),Z7347,(R u128 Z2464 128),(R u128 Z2464 128)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1011 u52 52),Z4926,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1878 37),(R (R Z6624 u55 55) u119 119),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2800,Z7733,Z2800,Z2800⟩⟩,⟨⟨(R Z321 u8 8),Z4052,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u86 Z1228 86),(R Z5145 u124 124),(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R u121 Z2102 121),(R (R Z6872 u55 55) u119 119),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z558 91),Z4444,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1400 27),(R Z5711 u100 100),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2342,Z7090,Z2342,Z2342⟩,Z3321⟩,⟨⟨Z765,(R Z4754 u8 8),Z765,Z765⟩,⟨(R u27 Z1570 27),Z6353,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2548,Z7385,Z2548,Z2548⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3828,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 (R u85 Z1070 85) 86),Z5038,(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨(R u101 Z1901 101),Z6721,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2915 57),Z7771,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z386,Z4144,Z386,Z386⟩,⟨Z1252,(R Z5175 u124 124),Z1252,Z1252⟩,⟨(R u108 Z2155 108),Z6924,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3167⟩,⟨⟨Z643,Z4520,Z643,Z643⟩,⟨Z1470,Z5994,Z1470,Z1470⟩,⟨Z2381,Z7132,Z2381,Z2381⟩,Z3376⟩,⟨⟨(R u16 Z790 16),(R Z4777 u8 8),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1618 16),Z6461,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u116 Z2582 116),(R (R Z7529 u55 55) u119 119),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3620⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R u86 Z1132 86),Z5074,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u37 Z1969 37),Z6776,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2940 121),(R (R Z7835 u55 55) u119 119),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4224,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1350 74),(R Z5270 u100 100),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2205 108),Z6986,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u16 Z686 16),Z4596,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1512,Z6062,Z1512,Z1512⟩,⟨Z2424,(R (R Z7170 u55 55) u119 119),Z2424,Z2424⟩,Z3445⟩,⟨⟨Z898,(R Z4834 u8 8),Z898,Z898⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6526 u55 55) u119 119),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R u116 Z2695 116) u124 124),Z7643,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3747,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z971 91),(R Z4888 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1812 u100 100),Z6591,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7688,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4004 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1186 85),Z5129,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2053,(R (R Z6846 u55 55) u119 119),Z2053,Z2053⟩,(R u121 Z2982 121)⟩,⟨⟨(R u74 Z510 74),Z4380,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1388 91),(R (R Z5548 u100 100) u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2304 101),Z7028,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u16 Z733 16),(R Z4712 u124 124),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1542,Z6238,Z1542,Z1542⟩,⟨(R u108 Z2472 108),Z7356,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3540⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3789,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u116 Z1019 116),(R Z4934 u124 124),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1883 37),(R (R Z6665 u55 55) u119 119),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R (R Z2881 u52 52) u55 55) u64 64),(R (R Z7739 u55 55) u119 119),(R (R (R Z2881 u52 52) u55 55) u64 64),(R (R (R Z2881 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z332,(R Z4084 u100 100),Z332,Z332⟩,⟨Z1233,(R Z5155 u100 100),Z1233,Z1233⟩,⟨Z2122,Z6887,Z2122,Z2122⟩,(R u57 Z3118 57)⟩,⟨⟨(R u16 Z582 16),Z4464,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1404 27),(R Z5715 u100 100),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2351 u38 38),Z7109,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3339⟩,⟨⟨(R Z771 u80 80),(R (R Z4758 u8 8) u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1584 91),Z6366,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2561,Z7502,Z2561,Z2561⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3837,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1079 85),Z5059,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1934 101),(R (R Z6729 u55 55) u119 119),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2924 57),Z7784,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z395,Z4164,Z395,Z395⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5181,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6949,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z666 u69 69),Z4540,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1483,Z6006,Z1483,Z1483⟩,⟨Z2389,Z7139,Z2389,Z2389⟩,Z3384⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4783 u8 8),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u128 Z1636 128),Z6475,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2594,Z7536,Z2594,Z2594⟩,Z3637⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3879,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u86 Z1137 86),Z5081,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u101 Z1986 101),Z6801,(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2946⟩,⟨⟨(R u65 Z447 65),Z4240,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1362 27),(R Z5330 u100 100),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2250 108),Z6995,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3209⟩,⟨⟨(R u74 Z703 74),Z4624,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1521 u22 22),Z6072,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2431,Z7314,Z2431,Z2431⟩,Z3469⟩,⟨⟨(R Z908 u22 22),(R Z4853 u8 8),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1726,Z6538,Z1726,Z1726⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),Z7649,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3712,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z922 86),(R (R Z4864 u8 8) u100 100),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R Z1761 u100 100),Z6558,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u101 Z2732 101),Z7657,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z179,Z3884,Z179,Z179⟩,⟨Z1148,Z5103,Z1148,Z1148⟩,⟨(R Z2009 u119 119),Z6823,(R Z2009 u119 119),(R Z2009 u119 119)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u74 Z495 74),Z4268,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1371 27),(R Z5363 u100 100),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R u108 Z2272 108) u124 124),Z7003,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,(R Z3237 u55 55)⟩,⟨⟨(R u74 Z715 74),Z4648,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u86 Z1528 86),(R (R Z6094 u55 55) u119 119),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2437,Z7334,Z2437,Z2437⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z982 91),Z4904,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1819,(R (R Z6596 u55 55) u119 119),Z1819,Z1819⟩,⟨(R u86 Z2786 86),Z7700,(R u86 Z2786 86),(R u86 Z2786 86)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4024 u8 8),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1208,Z5136,Z1208,Z1208⟩,⟨Z2061,(R (R Z6854 u55 55) u119 119),Z2061,Z2061⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u27 Z531 27),Z4400,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1393 91),(R Z5613 u100 100),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2316 101),Z7058,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z739,(R Z4738 u8 8),Z739,Z739⟩,⟨Z1553,Z6258,Z1553,Z1553⟩,⟨(R u57 Z2490 57),Z7365,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3811,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 Z1030 116),Z4984,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1891 101),(R (R Z6683 u55 55) u119 119),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u116 Z2898 116),Z7754,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R Z349 u69 69),Z4104,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u86 Z1239 86),(R Z5162 u124 124),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R (R Z2143 u10 10) u44 44),Z6896,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u74 Z605 74),Z4488,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1426 91),Z5966,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2370,(R (R Z7116 u55 55) u119 119),Z2370,Z2370⟩,Z3351⟩,⟨⟨(R u16 Z778 16),(R Z4766 u8 8),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1592 91),(R (R Z6393 u55 55) u119 119),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2570 116),Z7513,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 (R u85 Z1125 85) 86),Z5065,(R u86 (R u85 Z1125 85) 86),(R u86 (R u85 Z1125 85) 86)⟩,⟨(R u101 Z1939 101),Z6740,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2931 121),Z7803,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z403 u80 80),Z4192,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5191 u124 124),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2193 u44 44),Z6973,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u128 Z3187 128)⟩,⟨⟨(R u16 Z673 16),(R Z4564 u100 100),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1500,(R (R Z6022 u55 55) u119 119),Z1500,Z1500⟩,⟨Z2405,Z7149,Z2405,Z2405⟩,Z3403⟩,⟨⟨(R u65 Z859 65),(R Z4792 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1653 u80 80),(R (R Z6488 u55 55) u119 119),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2636,Z7552,Z2636,Z2636⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z927 86),(R Z4874 u8 8),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1773,(R (R Z6564 u55 55) u119 119),Z1773,Z1773⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7665 u55 55) u119 119),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z189 u100 100),(R Z3976 u8 8),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5107,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z2028,Z6830,Z2028,Z2028⟩,(R u57 Z2955 57)⟩,⟨⟨(R u74 Z499 74),Z4288,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1380 91),Z5399,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2276,Z7010,Z2276,Z2276⟩,(R Z3263 u119 119)⟩,⟨⟨Z724,Z4668,Z724,Z724⟩,⟨(R u86 Z1534 86),Z6115,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7341 u55 55) u119 119),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,(R Z4918 u124 124),Z1001,Z1001⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z6621 u55 55) u119 119),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2796,(R (R Z7721 u55 55) u119 119),Z2796,Z2796⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4040 u8 8) u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5141,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u57 Z2070 57),(R (R Z6861 u55 55) u119 119),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u91 Z554 91),Z4428,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1397 27),(R Z5668 u100 100),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2325,Z7085,Z2325,Z2325⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z761,(R Z4749 u8 8),Z761,Z761⟩,⟨(R u27 Z1560 27),(R (R Z6285 u55 55) u119 119),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2537,Z7372,Z2537,Z2537⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1035 116),(R Z5009 u124 124),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1896 101),(R (R Z6703 u55 55) u119 119),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u128 (R u116 Z2903 116) 128),(R (R Z7761 u55 55) u119 119),(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨Z382,Z4120,Z382,Z382⟩,⟨Z1244,Z5171,Z1244,Z1244⟩,⟨Z2148,Z6921,Z2148,Z2148⟩,Z3155⟩,⟨⟨Z618,Z4508,Z618,Z618⟩,⟨Z1450,Z5986,Z1450,Z1450⟩,⟨Z2378,Z7128,Z2378,Z2378⟩,Z3372⟩,⟨⟨(R u16 Z784 16),(R Z4772 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1606,Z6449,Z1606,Z1606⟩,⟨(R u116 Z2579 116),Z7525,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 (R u85 Z1129 85) 86),(R Z5070 u124 124),(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨(R u37 Z1959 37),Z6765,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2935 121),(R (R Z7810 u55 55) u119 119),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4212,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1331 u10 10),Z5240,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2198 108),(R (R Z6980 u55 55) u119 119),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 Z3196 128)⟩,⟨⟨Z680,(R (R Z4580 u100 100) u124 124),Z680,Z680⟩,⟨Z1506,Z6040,Z1506,Z1506⟩,⟨Z2415,(R (R Z7161 u55 55) u119 119),Z2415,Z2415⟩,Z3437⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4822 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6510,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2680 116),(R (R Z7559 u55 55) u119 119),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),(R Z4885 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1789,Z6580,Z1789,Z1789⟩,⟨Z2758,Z7679,Z2758,Z2758⟩⟩,⟨⟨(R Z193 u100 100),(R Z3988 u8 8),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u85 Z1177 85),(R Z5112 u124 124),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6842,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u74 Z507 74),Z4312,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1384 91),(R Z5532 u100 100),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2285 37),Z7022,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u128 Z3298 128)⟩,⟨⟨(R u16 Z729 16),Z4696,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1538,(R (R Z6161 u55 55) u119 119),Z1538,Z1538⟩,⟨(R u108 Z2466 108),(R (R Z7351 u55 55) u119 119),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1012 u52 52),(R Z4927 u100 100),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u37 Z1879 37),Z6654,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2859,Z7735,Z2859,Z2859⟩⟩,⟨⟨(R Z322 u8 8),Z4056,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u86 Z1229 86),(R Z5148 u100 100),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u121 Z2106 121),Z6875,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z3110 57)⟩,⟨⟨Z560,Z4448,Z560,Z560⟩,⟨(R u27 Z1401 27),(R Z5712 u100 100),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2345,Z7092,Z2345,Z2345⟩,Z3322⟩,⟨⟨Z766,(R Z4755 u8 8),Z766,Z766⟩,⟨(R u27 Z1571 27),Z6357,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2551,(R (R Z7386 u55 55) u119 119),Z2551,Z2551⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3829,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u86 (R u85 Z1072 85) 86),(R Z5039 u124 124),(R u86 (R u85 Z1072 85) 86),(R u86 (R u85 Z1072 85) 86)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6722,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u57 Z2917 57),Z7773,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z389,Z4148,Z389,Z389⟩,⟨Z1254,Z5176,Z1254,Z1254⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6926,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,Z3175⟩,⟨⟨Z647,Z4528,Z647,Z647⟩,⟨(R Z1473 u21 21),Z5996,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2382,Z7134,Z2382,Z2382⟩,Z3378⟩,⟨⟨(R u16 Z793 16),(R Z4778 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1620 16),Z6464,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u116 Z2583 116),Z7531,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3632⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,⟨(R u86 Z1133 86),Z5076,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u37 Z1971 37),(R (R Z6777 u55 55) u119 119),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2941 121),(R (R Z7840 u55 55) u119 119),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4228,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u74 Z1352 74),(R Z5273 u100 100),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2207,(R (R Z6990 u55 55) u119 119),Z2207,Z2207⟩,(R u128 Z3200 128)⟩,⟨⟨(R u16 Z687 16),(R Z4612 u124 124),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1513,Z6066,Z1513,Z1513⟩,⟨Z2427,Z7308,Z2427,Z2427⟩,Z3446⟩,⟨⟨(R Z904 u22 22),(R Z4838 u8 8),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6534,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z7644,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3749,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),(R Z4890 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1813 u100 100),Z6592,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7691,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z247,(R Z4008 u8 8),Z247,Z247⟩,⟨(R u85 Z1188 85),Z5131,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2057,Z6848,Z2057,Z2057⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u74 Z511 74),(R Z4384 u100 100),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1389 91),Z5568,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2307 101),(R (R Z7029 u55 55) u119 119),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u16 Z734 16),Z4716,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u86 Z1543 86),Z6245,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u128 (R u108 Z2473 108) 128),Z7359,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3791,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1022 116),Z4945,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 Z1885 37),(R (R Z6666 u55 55) u119 119),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R (R Z2884 u52 52) u55 55) u64 64),Z7742,(R (R (R Z2884 u52 52) u55 55) u64 64),(R (R (R Z2884 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z334,Z4088,Z334,Z334⟩,⟨Z1234,(R Z5156 u100 100),Z1234,Z1234⟩,⟨Z2134,Z6889,Z2134,Z2134⟩,(R u57 Z3123 57)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4468,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1421 91),(R Z5770 u100 100),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2353 u38 38),Z7110,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3340⟩,⟨⟨(R Z772 u80 80),(R Z4759 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1585 91),Z6368,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2562 u52 52),Z7503,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3593⟩⟩,⟨⟨⟨Z113,Z3839,Z113,Z113⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5061,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1935 101),Z6734,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z2926 57),(R (R Z7785 u55 55) u119 119),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z398,Z4168,Z398,Z398⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5182,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2160,Z6950,Z2160,Z2160⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z668 u69 69),(R Z4544 u124 124),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1487 85),Z6008,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2392,Z7140,Z2392,Z2392⟩,Z3385⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4785 u8 8),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u128 Z1641 128),Z6476,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R (R Z2616 u52 52) u55 55),(R (R Z7537 u55 55) u119 119),(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩,Z3639⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3880,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u86 Z1138 86),Z5084,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u101 Z1988 101),Z6803,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z450 65),(R Z4244 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1364 27),Z5333,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2253 108),Z6996,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3211⟩,⟨⟨(R u74 Z704 74),Z4628,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1522 u22 22),Z6078,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2432,Z7315,Z2432,Z2432⟩,Z3470⟩,⟨⟨(R Z909 u22 22),(R Z4855 u8 8),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R Z1734 u38 38),Z6540,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2700,(R (R Z7650 u55 55) u119 119),Z2700,Z2700⟩,Z3694⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34802 ok34802)
