import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s40344 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114833147) (lf 738675006653104154) (lf 57349)) (node (lf 55528894308389) (lf 878297595318222876) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182341) (lf 1116985074618040360) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930162520133) (lf 891811143516471332) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 113261375897743) (lf 3416479) (lf 999906875724660804) (lf 113261375897743)) (node (lf 1351139265060642828) (lf 900827139937992756) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 6376005711) (lf 1008922871206674476) (lf 6376005711) (lf 6376005711)) (node (lf 57731273269289) (lf 90170288537626) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 101715631349909) (lf 3359035) (lf 101715631349909) (lf 101715631349909)) (node (lf 93091568007182266614972436) (lf 1117018065000661092) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967038163) (lf 8855392028460266979400) (lf 14967038163) (lf 14967038163)) (node (lf 110016382146554406048989228) (lf 130857722298476) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86441664369572614550798358) (lf 3457381) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980123835) (lf 7896107269240841109532) (lf 16980123835) (lf 16980123835)) (node (lf 139103053766869) (lf 10737836064) (lf 139103053766869) (lf 139103053766869)) (node (lf 132507124957360) (lf 8117234003248553295886) (lf 132507124957360) (lf 132507124957360)))) (node (node (node (lf 1204359) (lf 14020088513050675347548) (lf 792721500716531744) (lf 1204359)) (node (lf 1026919682161262724) (lf 107212987269150) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489704943750) (lf 8412616109902717845544) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909316706469) (lf 108863664291910) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10403094675) (lf 3227925) (lf 1062971565098647632) (lf 10403094675)) (node (lf 11745419407) (lf 1135014320964337722) (lf 11745419407) (lf 11745419407)) (node (lf 5436465225) (lf 1135032458745249836) (lf 5436465225) (lf 5436465225)) (node (lf 128108608659657) (lf 122056528871456) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 981871590655615122) (lf 3260741) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515687) (lf 8265042148516679974936) (lf 1515687) (lf 1515687)) (node (lf 15101239497) (lf 9371981927318366765128) (lf 15101239497) (lf 15101239497)) (node (lf 69826572574767) (lf 5903651734897633214476) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7010483411371519295630) (lf 3211631) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592303) (lf 8855446047466539712540) (lf 4362592303) (lf 4362592303)) (node (lf 69825364451415) (lf 1466448) (lf 69825364451415) (lf 69825364451415)) (node (lf 2056371) (lf 8707745986390446866446) (lf 2056371) (lf 2056371)))) (node (node (node (lf 13221601413) (lf 1148555360443678910) (lf 8560280130087163756576) (lf 13221601413)) (node (lf 1384489) (lf 878307491728326696) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 8486529186987256873000) (lf 876635) (lf 876635)) (node (lf 9003074085041038983332) (lf 9395896332) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 99516071190661) (lf 3490077) (lf 99516071190661) (lf 99516071190661)) (node (lf 7583703087) (lf 1035937878545055816) (lf 7583703087) (lf 7583703087)) (node (lf 51132995625029) (lf 9298239972726016966702) (lf 51132995625029) (lf 51132995625029)) (node (lf 132506789159081) (lf 120958090969136) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10478164982626875818004) (lf 3244369) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8120639541) (lf 8412471988117571960860) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 9372026971011221946454) (lf 1794139) (lf 1794139)) (node (lf 9372026984762366017710) (lf 7231862344203410636812) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 53328528777241) (lf 3473785) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819226783) (lf 756691601769955358) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918371161194654) (lf 806234502648332300) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980582645) (lf 8559982885914686996500) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 221195) (lf 8389599297) (lf 8560172052492199690288) (lf 221195)) (node (lf 828759099802173604) (lf 125357412614188) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7315529805) (lf 1116994970222805036) (lf 7315529805) (lf 7315529805)) (node (lf 131407143297191) (lf 127552879132686) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14429659287) (lf 3440941) (lf 14429659287) (lf 14429659287)) (node (lf 105564995961000) (lf 1026938375871692886) (lf 105564995961000) (lf 105564995961000)) (node (lf 16443482325) (lf 8855337980866691924032) (lf 16443482325) (lf 16443482325)) (node (lf 16040943843) (lf 129755660517446) (lf 16040943843) (lf 16040943843))) (node (node (lf 10805813389) (lf 3178845) (lf 10805813389) (lf 10805813389)) (node (lf 16711622809) (lf 7379481341585722294300) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 9372026979807314968678) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7584194665) (lf 8117459182130410602508) (lf 7584194665) (lf 7584194665))) (node (node (lf 1008894837821505688) (lf 107212584615960) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1597507) (lf 9298122870339612098590) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 1112473780288176148) (lf 123710025212065) (lf 123710025212065)) (node (lf 2089207) (lf 8117450179329202356244) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 90119) (lf 17114816747) (lf 8560172040397571784730) (lf 90119)) (node (lf 88255274414894044227608580) (lf 900827138327379996) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412670170696942895236) (lf 7895990182247599030312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930430971941) (lf 1112496871911751728) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 5435940877) (lf 3178765) (lf 8560280149878373056580) (lf 5435940877)) (node (lf 61026184060943) (lf 1026927929504596020) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731143) (lf 1008923970718318636) (lf 7449731143) (lf 7449731143)) (node (lf 66527500738633) (lf 10335420442) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 828750302635278484) (lf 3506491) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12148056213) (lf 1117019164512288870) (lf 12148056213) (lf 12148056213)) (node (lf 14430036119) (lf 9371909869724328706120) (lf 14430036119) (lf 14430036119)) (node (lf 139104127639781) (lf 7305550241306580729868) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 105014166282395) (lf 3457383) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953493661) (lf 9150485866255372320796) (lf 12953493661) (lf 12953493661)) (node (lf 139103322218653) (lf 12013830180) (lf 139103322218653) (lf 139103322218653)) (node (lf 958547) (lf 8781343811501069385742) (lf 958547) (lf 958547)))) (node (node (node (lf 1597587) (lf 139104664527069) (lf 8117450185926272122912) (lf 1597587)) (node (lf 6912548903) (lf 954870333990141982) (lf 6912548903) (lf 6912548903)) (node (lf 57729796874311) (lf 9371846801737359360040) (lf 57729796874311) (lf 57729796874311)) (node (lf 134705812644037) (lf 130853897093200) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14161240211) (lf 3408153) (lf 1071986461069115472) (lf 14161240211)) (node (lf 16040452239) (lf 963877535526600768) (lf 16040452239) (lf 16040452239)) (node (lf 101553901350691461298487368) (lf 1144046255204073516) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132506789404841) (lf 96768029491236) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1286173) (lf 3211591) (lf 1286173) (lf 1286173)) (node (lf 1466535) (lf 7379409283991684235292) (lf 1466535) (lf 1466535)) (node (lf 14295834777) (lf 9372062992111659581512) (lf 14295834777) (lf 14295834777)) (node (lf 110620845065368920025317422) (lf 8117261023746805940236) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8191210140627843072142) (lf 3309935) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341791) (lf 8486529180390187106332) (lf 4228341791) (lf 4228341791)) (node (lf 105785658228184424664121374) (lf 14899634270) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9224480056518695862450) (lf 990869989521752078) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 882795696851353733) (lf 8523849849) (lf 8707655926492527198244) (lf 882795696851353733)) (node (lf 89464347826477860678582308) (lf 1008913530189774888) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794253) (lf 9150620980841263448104) (lf 1794253) (lf 1794253)) (node (lf 61029942616135) (lf 129751768203276) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7822122132367603810436) (lf 3490079) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362477613) (lf 1144024264971190283) (lf 4362477613) (lf 4362477613)) (node (lf 64327672045589) (lf 9372026952319524274228) (lf 64327672045589) (lf 64327672045589)) (node (lf 8855486620552901755048) (lf 130853695766576) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 88521223397517) (lf 3375445) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825541145) (lf 9297915703657241051164) (lf 3825541145) (lf 3825541145)) (node (lf 6107586587) (lf 9150666047623862812768) (lf 6107586587) (lf 6107586587)) (node (lf 9372022478413690945710) (lf 7305703363693911605260) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 53330676293657) (lf 3219847) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362543153) (lf 900806791724892190) (lf 4362543153) (lf 4362543153)) (node (lf 1843297) (lf 98415686582284) (lf 1843297) (lf 1843297)) (node (lf 16980549861) (lf 7305631310497920057364) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 10470137988) (lf 8121098337) (lf 8560181059691454447664) (lf 10470137988)) (node (lf 1044936280432255142) (lf 139651063988268) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5167947789) (lf 1080969471201902636) (lf 5167947789) (lf 5167947789)) (node (lf 9076870068535266164902) (lf 87970862596116) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14429708439) (lf 3375413) (lf 14429708439) (lf 14429708439)) (node (lf 1080969475564880040) (lf 1144031966183538774) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16443416725) (lf 9150593972437638709312) (lf 16443416725) (lf 16443416725)) (node (lf 2056427) (lf 15570108496) (lf 2056427) (lf 2056427))) (node (node (lf 121506572181645) (lf 3293533) (lf 121506572181645) (lf 121506572181645)) (node (lf 1414197357364863026) (lf 9150368772665060474908) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 51133398294557) (lf 9372081032898448162936) (lf 51133398294557) (lf 51133398294557)) (node (lf 7584194609) (lf 999876089399083020) (lf 7584194609) (lf 7584194609))) (node (node (lf 1008911880453062808) (lf 900827138058944536) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1614019) (lf 9298185920734395400222) (lf 1614019) (lf 1614019)) (node (lf 1859683) (lf 990873288056397844) (lf 1859683) (lf 1859683)) (node (lf 13872496543863466164280) (lf 990873288056635412) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 286739) (lf 16846119099) (lf 999883785980477466) (lf 286739)) (node (lf 99517145063557) (lf 1026927927893983260) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821735768226848834) (lf 8264979106917989695528) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 107598678076773038304280644) (lf 107764152664132) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3288604685) (lf 3293453) (lf 999907975236288582) (lf 3288604685)) (node (lf 12819243183) (lf 1144021519816441908) (lf 12819243183) (lf 12819243183)) (node (lf 7449731087) (lf 1026943867054456876) (lf 7449731087) (lf 7449731087)) (node (lf 66528037642281) (lf 129752707727386) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 85232590831888008332066826) (lf 3408193) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 466983) (lf 1135039060579942512) (lf 466983) (lf 466983)) (node (lf 16711868629) (lf 9298167929425630068808) (lf 16711868629) (lf 16711868629)) (node (lf 1135039063399416036) (lf 5903624713299868942348) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 105014166282383) (lf 3309929) (lf 105014166282383) (lf 105014166282383)) (node (lf 105565599989916) (lf 8412670146501176623132) (lf 105565599989916) (lf 105565599989916)) (node (lf 9298167940976811344028) (lf 11812134960) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056437) (lf 738668409583337486) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1409392645) (lf 1139548161054703836) (lf 891800692518862880) (lf 1409392645)) (node (lf 11342766215) (lf 1080971123556745246) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147973) (lf 8265105207707556298792) (lf 128106595147973) (lf 128106595147973)) (node (lf 134706081079461) (lf 78074720927756) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 46731190542357) (lf 3522841) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 1080971125838446656) (lf 1450033) (lf 1450033)) (node (lf 102157552558725185994768402) (lf 9150422825756193669166) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905372803301) (lf 120957285662756) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 15944730714125) (lf 3162443) (lf 15944730714125) (lf 15944730714125)) (node (lf 1368215) (lf 9297870667660967264284) (lf 1368215) (lf 1368215)) (node (lf 16711950489) (lf 9298185950421209350228) (lf 16711950489) (lf 16711950489)) (node (lf 132507192058031) (lf 7305631306099873546252) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214846493) (lf 3424627) (lf 2214846493) (lf 2214846493)) (node (lf 8523341855) (lf 9150620974244193681436) (lf 8523341855) (lf 8523341855)) (node (lf 123710025162911) (lf 15839158380) (lf 123710025162911) (lf 123710025162911)) (node (lf 8121131093) (lf 8707908115977032499214) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 4765048839) (lf 8523817073) (lf 990882084149657636) (lf 4765048839)) (node (lf 10920940896786848227364) (lf 1116999921246863400) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1925327) (lf 9372062974519473537064) (lf 1925327) (lf 1925327)) (node (lf 108203214782563847118569510) (lf 87970459942926) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 7822230220957885309060) (lf 3326245) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446953) (lf 1008922877850550356) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726246480931749908) (lf 8855446063959214129210) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1925227) (lf 122058944790596) (lf 1925227) (lf 1925227))) (node (node (lf 10537361557) (lf 3539285) (lf 10537361557) (lf 10537361557)) (node (lf 12416622761) (lf 900805692213264412) (lf 12416622761) (lf 12416622761)) (node (lf 14832853203) (lf 9372063005305799114848) (lf 14832853203) (lf 14832853203)) (node (lf 62129856946257) (lf 8560081960708442816524) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 106113677910169) (lf 3539325) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575601) (lf 1026907583170314270) (lf 12953575601) (lf 12953575601)) (node (lf 6510338129) (lf 1112518859728715788) (lf 6510338129) (lf 6510338129)) (node (lf 16443547829) (lf 7231862348601457147924) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 112160656171140) (lf 14167666970339759226976) (lf 1062946276331094064) (lf 112160656171140)) (node (lf 15704998062) (lf 963877534318641198) (lf 15704998062) (lf 15704998062)) (node (lf 14832738501) (lf 963880277192015916) (lf 14832738501) (lf 14832738501)) (node (lf 66527500755045) (lf 108861583835156) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1261025489527685140) (lf 3506485) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1482931) (lf 1080987063388209219) (lf 1482931) (lf 1482931)) (node (lf 134704470204565) (lf 8855473088855513284672) (lf 134704470204565) (lf 134704470204565)) (node (lf 59930565189677) (lf 127558113624156) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1302559) (lf 3277151) (lf 1302559) (lf 1302559)) (node (lf 16845889723) (lf 8264979100320919928860) (lf 16845889723) (lf 16845889723)) (node (lf 68725987057693) (lf 16577036300) (lf 68725987057693) (lf 68725987057693)) (node (lf 7583965233) (lf 8191345237617185357836) (lf 7583965233) (lf 7583965233))) (node (node (lf 1351843) (lf 1080971123154092056) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 783718697226567720) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 135800021450778) (lf 15504023779) (lf 15504023779)) (node (lf 1121531563521933496) (lf 1071938082557263892) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1106053) (lf 8389615709) (lf 8707854079378573721626) (lf 1106053)) (node (lf 810740302977712260) (lf 1116999920441557020) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466157489772093634) (lf 8486367057400671240232) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108474425541) (lf 1044942877702815812) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1204243) (lf 3244303) (lf 8707908146763358076998) (lf 1204243)) (node (lf 131403519221927) (lf 1008913531397734458) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040845519) (lf 1135030259721961516) (lf 16040845519) (lf 16040845519)) (node (lf 108807456308923179341512744) (lf 107762877497376) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 120409073885339) (lf 3547567) (lf 120409073885339) (lf 120409073885339)) (node (lf 319511) (lf 1144052856904466556) (lf 319511) (lf 319511)) (node (lf 15101255833) (lf 9150611991234194735176) (lf 15101255833) (lf 15101255833)) (node (lf 1135039063399366860) (lf 666609716033650700) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 105014032031887) (lf 3260781) (lf 105014032031887) (lf 105014032031887)) (node (lf 138550948823196) (lf 8265105201110486532124) (lf 138550948823196) (lf 138550948823196)) (node (lf 1826911) (lf 13288128563) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 7305703364793423233038) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630683653) (lf 8523604031) (lf 999887084515360800) (lf 4630683653)) (node (lf 11745419399) (lf 107213658357800) (lf 11745419399) (lf 11745419399)) (node (lf 630851) (lf 8855446054063609479208) (lf 630851) (lf 630851)) (node (lf 9003074085041039229092) (lf 90169349013516) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 83418980840614172431630340) (lf 3277083) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 62125695688749) (lf 954873085252239432) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698602707) (lf 8855392014166615818286) (lf 14698602707) (lf 14698602707)) (node (lf 136904835899561) (lf 130852890460196) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 51129505521685) (lf 3293515) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515577) (lf 6862945485923151052828) (lf 1515577) (lf 1515577)) (node (lf 1117015867253227672) (lf 9298167937122211463254) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 140203773485231) (lf 8560009903114404757516) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 53328528793625) (lf 3375481) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114341567) (lf 9372026939125384740892) (lf 17114341567) (lf 17114341567)) (node (lf 140202699612319) (lf 1112470481216372748) (lf 140202699612319) (lf 140202699612319)) (node (lf 8389566517) (lf 7305604288900155785236) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 13355901063) (lf 8523751489) (lf 1071946878650286116) (lf 13355901063)) (node (lf 101716705222821) (lf 107215269134380) (lf 101716705222821) (lf 101716705222821)) (node (lf 1053962173398220994) (lf 1144009971319816236) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 131407277777095) (lf 108861181181966) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5838725143) (lf 3457321) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783081) (lf 1117009268907638868) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510330785989) (lf 9298276008120105762874) (lf 121510330785989) (lf 121510330785989)) (node (lf 16040960235) (lf 13288210502) (lf 16040960235) (lf 16040960235))) (node (node (lf 14832345243) (lf 3473751) (lf 14832345243) (lf 14832345243)) (node (lf 12953526425) (lf 1080949679992438812) (lf 12953526425) (lf 12953526425)) (node (lf 16846151899) (lf 9150666049822886068324) (lf 16846151899) (lf 16846151899)) (node (lf 62129856913457) (lf 8191237151226128269324) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 123705863938201) (lf 3309953) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953526433) (lf 9297942726354516951070) (lf 12953526433) (lf 12953526433)) (node (lf 53332555735073) (lf 135799216144398) (lf 53332555735073) (lf 53332555735073)) (node (lf 1040503) (lf 792714903646765076) (lf 1040503) (lf 1040503)))) (node (node (node (lf 81605370723245044522893318) (lf 3227907) (lf 8117459212916736180292) (lf 81605370723245044522893318)) (node (lf 59926672416805) (lf 1116999921649516590) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832738445) (lf 1117002666804314156) (lf 14832738445) (lf 14832738445)) (node (lf 62129454243913) (lf 127553281785876) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1261038684137005076) (lf 3424567) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1482805) (lf 1144037459110920203) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672326) (lf 9298276011418640646208) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727060930605) (lf 129757271130206) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 52229017165839) (lf 3514795) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325083) (lf 7379562406379015110684) (lf 12819325083) (lf 12819325083)) (node (lf 105180088500219139439820828) (lf 16577052686) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 132507057856689) (lf 8781650055176219508748) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1351717) (lf 711654507528044572) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 1008898681950535720) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8634112179769926238370) (lf 1112516662047604768) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8389615675) (lf 8707908119275567382548) (lf 8389615675) (lf 8389615675)))))) (node (node (node (node (node (lf 90117) (lf 16980599019) (lf 792718202181648410) (lf 90117)) (node (lf 55528894341157) (lf 878300893853155356) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 1134999473395957800) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930162520101) (lf 98417297195044) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 927837191354310790) (lf 3514795) (lf 1044942872669454404) (lf 927837191354310790)) (node (lf 1433647) (lf 954870335466537012) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 1117009263874179116) (lf 7449747535) (lf 7449747535)) (node (lf 66528037642341) (lf 96767358402586) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805780629) (lf 3391803) (lf 10805780629) (lf 10805780629)) (node (lf 12416622757) (lf 1135032463510175844) (lf 12416622757) (lf 12416622757)) (node (lf 14430134471) (lf 9150539933640156676168) (lf 14430134471) (lf 14430134471)) (node (lf 110016824881924623630434348) (lf 5903597691702104670220) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 86441664369572614550765582) (lf 3539301) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12550840477) (lf 8265042150715703230492) (lf 12550840477) (lf 12550840477)) (node (lf 139103053766813) (lf 12013797408) (lf 139103053766813) (lf 139103053766813)) (node (lf 132506990739632) (lf 8781316789903305113614) (lf 132506990739632) (lf 132506990739632)))) (node (node (node (lf 1335431) (lf 139105067180253) (lf 8117360113933724549152) (lf 1335431)) (node (lf 1026919682362613892) (lf 878297595452440606) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646665) (lf 8486403086197690269736) (lf 1646665) (lf 1646665)) (node (lf 134706081112293) (lf 135802974240838) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 14161191059) (lf 3277077) (lf 1071978764487606352) (lf 14161191059)) (node (lf 16040452263) (lf 1144021520219095098) (lf 16040452263) (lf 16040452263)) (node (lf 6510223433) (lf 1135033558256893996) (lf 6510223433) (lf 6510223433)) (node (lf 128108608659625) (lf 127554087092256) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 981886983952629915) (lf 3293509) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515671) (lf 9371846792941266337816) (lf 1515671) (lf 1515671)) (node (lf 16711950549) (lf 9150666034429723279432) (lf 16711950549) (lf 16711950549)) (node (lf 69826438324271) (lf 6493947545257412608012) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 8191075032088930599054) (lf 3244399) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592287) (lf 9150593952646429409308) (lf 4362592287) (lf 4362592287)) (node (lf 69825364418591) (lf 974928) (lf 69825364418591) (lf 69825364418591)) (node (lf 1859795) (lf 891790796914212878) (lf 1859795) (lf 1859795)))) (node (node (node (lf 11074183301) (lf 1148555360443547838) (lf 8707854082677108604960) (lf 11074183301)) (node (lf 57727649128485) (lf 900827139132686376) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291233317385855844362) (lf 8855464068462118993960) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 1892455) (lf 120955675049996) (lf 1892455) (lf 1892455))) (node (node (lf 117110136316053) (lf 3359007) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416605737) (lf 1080973874818842696) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995624981) (lf 8486403092794760036404) (lf 51132995624981) (lf 51132995624981)) (node (lf 136904835670185) (lf 122057602613296) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10478164982626875817996) (lf 3260753) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4362543145) (lf 8486258964412544385052) (lf 4362543145) (lf 4362543145)) (node (lf 6376104027) (lf 9298276023513268551766) (lf 6376104027) (lf 6376104027)) (node (lf 8855513644349823500462) (lf 8117306059743079727116) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 4362346525) (lf 3506553) (lf 4362346525) (lf 4362346525)) (node (lf 17114325167) (lf 8264898036627138740254) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161129118) (lf 1112479277309526028) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16712114405) (lf 8707556838504631844884) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1155085) (lf 8389533793) (lf 8707746005082144538672) (lf 1155085)) (node (lf 8560118009301034123428) (lf 131954482479148) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436448781) (lf 1135009369000722476) (lf 5436448781) (lf 5436448781)) (node (lf 9076870068535266394310) (lf 129751902421006) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10671546515) (lf 3440943) (lf 10671546515) (lf 10671546515)) (node (lf 1080969475564880040) (lf 1080981571400237142) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14832803989) (lf 9150485886046581620800) (lf 14832803989) (lf 14832803989)) (node (lf 16846282987) (lf 130855172161606) (lf 16846282987) (lf 16846282987))) (node (node (lf 121506840682637) (lf 3195229) (lf 121506840682637) (lf 121506840682637)) (node (lf 9150449853405299277976) (lf 7822203199355556839452) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1810525) (lf 9298276037806919712880) (lf 1810525) (lf 1810525)) (node (lf 62129722695761) (lf 8191246158425383026700) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 8265006124671624773784) (lf 878297595049787416) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 565315) (lf 8855446048566051340318) (lf 565315) (lf 565315)) (node (lf 15101321377) (lf 882803943187972116) (lf 15101321377) (lf 15101321377)) (node (lf 2023655) (lf 8560172037099036901396) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 155655) (lf 17114816731) (lf 891797393983979546) (lf 155655)) (node (lf 99517145063587) (lf 954870333855924252) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412670172895966150788) (lf 8264925063722461151272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139018789) (lf 1112510066051481648) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288604687) (lf 3195149) (lf 8707908145663846449220) (lf 3288604687)) (node (lf 11142112670088899641358) (lf 1080971125033140276) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5302181903) (lf 1117010363385823276) (lf 5302181903) (lf 5302181903)) (node (lf 66527500738601) (lf 120956614574106) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1269787) (lf 3522875) (lf 1269787) (lf 1269787)) (node (lf 16443154581) (lf 1135033563021803622) (lf 16443154581) (lf 16443154581)) (node (lf 9076798001593970114710) (lf 8486511190180933402696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104396091621) (lf 639588118269378572) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 122606352326811) (lf 3539303) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980123829) (lf 9298059818845317169180) (lf 16980123829) (lf 16980123829)) (node (lf 139103053717661) (lf 16577232932) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007699) (lf 6493974567954688507918) (lf 1007699) (lf 1007699)))) (node (node (node (lf 1597603) (lf 16980549869) (lf 8560172043696106668064) (lf 1597603)) (node (lf 6912598055) (lf 963877533244899358) (lf 6912598055) (lf 6912598055)) (node (lf 57729796874309) (lf 8265096200508301541416) (lf 57729796874309) (lf 57729796874309)) (node (lf 134705812644005) (lf 135805658841168) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7748434236364146507923) (lf 3424537) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 1008913531800387648) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 1135043453861691436) (lf 1728595) (lf 1728595)) (node (lf 136904835915977) (lf 107763145932836) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 18143888236565) (lf 3227975) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564839) (lf 7895918118056491204636) (lf 1564839) (lf 1564839)) (node (lf 16711852185) (lf 9372081006510169096264) (lf 16711852185) (lf 16711852185)) (node (lf 110621361578709332567638062) (lf 8559982881516640485388) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 8191210140077751713934) (lf 3482023) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341883) (lf 9150611967044938924060) (lf 8523341883) (lf 8523341883)) (node (lf 105785658228184424395685918) (lf 16577708126) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2007157) (lf 999877188910710798) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1105927) (lf 8523849841) (lf 8707745998485074772004) (lf 1105927)) (node (lf 10920940892388331929636) (lf 1026927928699289640) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1925325) (lf 9298194933431208296488) (lf 1925325) (lf 1925325)) (node (lf 61029808365639) (lf 130851279847436) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7822230220957885309074) (lf 3195173) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62126769446957) (lf 1144024264971190339) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308438262509879364) (lf 9298059835337991585850) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9150634525732254580904) (lf 108864805060676) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10805813403) (lf 3391829) (lf 10805813403) (lf 10805813403)) (node (lf 8120639529) (lf 9371702679952213475356) (lf 8120639529) (lf 8120639529)) (node (lf 8255135771) (lf 9298240000213807661152) (lf 8255135771) (lf 8255135771)) (node (lf 1974385) (lf 792710505600253964) (lf 1974385) (lf 1974385))) (node (node (lf 88521357631641) (lf 3375485) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362543137) (lf 954849988058644510) (lf 4362543137) (lf 4362543137)) (node (lf 53332690051153) (lf 135799081926668) (lf 53332690051153) (lf 53332690051153)) (node (lf 16980549845) (lf 720657309608706068) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 112160656171140) (lf 8121098305) (lf 990888681219424304) (lf 112160656171140)) (node (lf 1044936280432255140) (lf 878307492130979886) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7315628109) (lf 1116998268757737516) (lf 7315628109) (lf 7315628109)) (node (lf 9076870067985174806694) (lf 90169885884436) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7895918115861830975622) (lf 3391797) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131954281685160) (lf 1026943873429831776) (lf 131954281685160) (lf 131954281685160)) (node (lf 134705007206597) (lf 9298167925027583557696) (lf 134705007206597) (lf 134705007206597)) (node (lf 1941613) (lf 15838576720) (lf 1941613) (lf 1941613))) (node (node (lf 14832345237) (lf 3342685) (lf 14832345237) (lf 14832345237)) (node (lf 11585104751532957909018) (lf 9297942725255005323292) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718605853) (lf 9395658764) (lf 68725718605853) (lf 68725718605853)) (node (lf 62129722499121) (lf 1044912086343876620) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1335331) (lf 954870333587488792) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 9298194927933650157598) (lf 1630403) (lf 1630403)) (node (lf 6913040483) (lf 990873289868673044) (lf 6913040483) (lf 6913040483)) (node (lf 16712114409) (lf 999880487445594132) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 548883) (lf 9372081034554964132026) (lf 1062934181703188506) (lf 548883)) (node (lf 125906229469349) (lf 1035935127148740636) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 9150422822457658785832) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 135802840023108) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5436088333) (lf 3326221) (lf 1062958370958999622) (lf 5436088333)) (node (lf 11879702671) (lf 878307492936286266) (lf 11879702671) (lf 11879702671)) (node (lf 14966972615) (lf 1035951066443415596) (lf 14966972615) (lf 14966972615)) (node (lf 62129453998121) (lf 130852219371546) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 85232590957989897477251082) (lf 3440961) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 466967) (lf 1144046259834699888) (lf 466967) (lf 466967)) (node (lf 14430150809) (lf 9371954905720602493000) (lf 14430150809) (lf 14430150809)) (node (lf 1080994218402152652) (lf 6051198665889813790732) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 122606352326799) (lf 3178861) (lf 122606352326799) (lf 122606352326799)) (node (lf 138551351525556) (lf 8855392004271011168284) (lf 138551351525556) (lf 138551351525556)) (node (lf 9298167940976811278492) (lf 16577331248) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2007267) (lf 8560027918612425900046) (lf 2007267) (lf 2007267)))) (node (node (node (lf 2483134469) (lf 2089087) (lf 8117459193125526880288) (lf 2483134469)) (node (lf 15503532199) (lf 1116999920575774750) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 8855401018067335692328) (lf 15638012103) (lf 15638012103)) (node (lf 130307497435301) (lf 81373255860236) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 46732801155093) (lf 3162395) (lf 46732801155093) (lf 46732801155093)) (node (lf 26941189365801) (lf 1116999922857476160) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 9297996778346138517550) (lf 14430150867) (lf 14430150867)) (node (lf 132506789388489) (lf 122056797306916) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 51129237069845) (lf 3195211) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023591) (lf 9371657643955939688476) (lf 2023591) (lf 2023591)) (node (lf 16711753881) (lf 9298239993616737894484) (lf 16711753881) (lf 16711753881)) (node (lf 140203907735727) (lf 720652911562194956) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 35736342749213) (lf 3506547) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575611) (lf 9371981903129110954012) (lf 12953575611) (lf 12953575611)) (node (lf 140202833862815) (lf 16577822828) (lf 140202833862815) (lf 140202833862815)) (node (lf 8121131061) (lf 8781695092272004923406) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 10134610055) (lf 8523817057) (lf 999889283538616356) (lf 10134610055)) (node (lf 97318121824421) (lf 1135014319756378152) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794243) (lf 1008901980485435436) (lf 1794243) (lf 1794243)) (node (lf 131407277777123) (lf 90169483231246) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1237015) (lf 3375401) (lf 1237015) (lf 1237015)) (node (lf 7583703081) (lf 1026937276360065108) (lf 7583703081) (lf 7583703081)) (node (lf 14832804051) (lf 9298185936127558189114) (lf 14832804051) (lf 14832804051)) (node (lf 7449976939) (lf 127556503011396) (lf 7449976939) (lf 7449976939))) (node (node (lf 121506572230805) (lf 3359063) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416622745) (lf 954848888547016732) (lf 12416622745) (lf 12416622745)) (node (lf 16846135515) (lf 9372081019704308629600) (lf 16846135515) (lf 16846135515)) (node (lf 62129856946225) (lf 8707655913298387664908) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 123705863954585) (lf 3383707) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575585) (lf 1116979577059901470) (lf 12953575585) (lf 12953575585)) (node (lf 53332689952801) (lf 1112519959240359948) (lf 53332689952801) (lf 53332689952801)) (node (lf 16443416757) (lf 738671708118220820) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1171471) (lf 14167666970339222224960) (lf 1071953475720052784) (lf 1171471)) (node (lf 15704998050) (lf 1008913530592428078) (lf 15704998050) (lf 15704998050)) (node (lf 15906480325) (lf 1008916274136809516) (lf 15906480325) (lf 15906480325)) (node (lf 57731273498697) (lf 9932767252) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10330428900450345598996) (lf 3522869) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1532083) (lf 1080987068958376032) (lf 1532083) (lf 1532083)) (node (lf 9003002017000365523092) (lf 9150666030031676768320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68726792478765) (lf 129757136912476) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 18144022454287) (lf 3293535) (lf 18144022454287) (lf 18144022454287)) (node (lf 1532059) (lf 9150422815860589019164) (lf 1532059) (lf 1532059)) (node (lf 68725718556749) (lf 9529876494) (lf 68725718556749) (lf 68725718556749)) (node (lf 132507192107241) (lf 8560280119092047478796) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15235063971) (lf 1116999920173121560) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 837761893560320040) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 1112497970349654048) (lf 15369789603) (lf 15369789603)) (node (lf 2056315) (lf 8191345242015231868948) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204357) (lf 8389566557) (lf 6493992592248802672672) (lf 1204357)) (node (lf 1026919682362613922) (lf 1135014318951071772) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 7896134315035445444742) (lf 8855301938875533361192) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108474425509) (lf 1112516664463523908) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1812111379) (lf 3260687) (lf 999920069864292432) (lf 1812111379)) (node (lf 105015240155279) (lf 1026927929907249210) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966972559) (lf 1144037459110920236) (lf 14966972559) (lf 14966972559)) (node (lf 108807751488355205487591464) (lf 108862389141536) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 102815008776339) (lf 3178821) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730989123072213014) (lf 702645107706527768) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868617) (lf 9371972920119112007752) (lf 16711868617) (lf 16711868617)) (node (lf 1957999) (lf 8117234002149041668108) (lf 1957999) (lf 1957999))) (node (node (lf 122606218076303) (lf 3309933) (lf 122606218076303) (lf 122606218076303)) (node (lf 138551351476380) (lf 9298122869240100470812) (lf 138551351476380) (lf 138551351476380)) (node (lf 69825498701911) (lf 13289021510) (lf 69825498701911) (lf 69825498701911)) (node (lf 2023651) (lf 882783597659455502) (lf 2023651) (lf 2023651)))) (node (node (node (lf 4630814725) (lf 140204578824415) (lf 1044923081460154400) (lf 4630814725)) (node (lf 15503581351) (lf 878297596123529256) (lf 15503581351) (lf 15503581351)) (node (lf 876621) (lf 9150593959243499175976) (lf 876621) (lf 876621)) (node (lf 8707908163813707907236) (lf 96766418878476) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 83418980840616371454885892) (lf 3293467) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737416622121) (lf 963880284506996808) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 9298113871936450363438) (lf 14430134419) (lf 14430134419)) (node (lf 128108474212521) (lf 107763951239216) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 51129505521677) (lf 3342667) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543157) (lf 7379454319987958022172) (lf 4362543157) (lf 4362543157)) (node (lf 1117010369560772760) (lf 9298185951520720978006) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 140203773452463) (lf 8707583855704349605900) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 4362346527) (lf 3408249) (lf 4362346527) (lf 4362346527)) (node (lf 12819325103) (lf 9298275991627431346204) (lf 12819325103) (lf 12819325103)) (node (lf 140202699579551) (lf 806229005090111500) (lf 140202699579551) (lf 140202699579551)) (node (lf 7852564565) (lf 693635711844433940) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 13356032135) (lf 8523620417) (lf 8707854084876131860516) (lf 13356032135)) (node (lf 128104984289445) (lf 109964249595948) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679437) (lf 900822184887795756) (lf 1679437) (lf 1679437)) (node (lf 128108608413863) (lf 9530114062) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10268893331) (lf 3506473) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849705) (lf 1135023667417153620) (lf 132503030849705) (lf 132503030849705)) (node (lf 121510330785941) (lf 9372080998813587701818) (lf 121510330785941) (lf 121510330785941)) (node (lf 15906726115) (lf 120959567364166) (lf 15906726115) (lf 15906726115))) (node (node (lf 88521223348365) (lf 3490135) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 1116978477548273692) (lf 16711688377) (lf 16711688377)) (node (lf 14967070875) (lf 9372026978707803340900) (lf 14967070875) (lf 14967070875)) (node (lf 7584211025) (lf 8560172032700990390284) (lf 7584211025) (lf 7584211025))) (node (node (lf 123708011454621) (lf 136352529055755) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953460897) (lf 9297996769550045495326) (lf 12953460897) (lf 12953460897)) (node (lf 6510321697) (lf 1112511163281424398) (lf 6510321697) (lf 6510321697)) (node (lf 974951) (lf 8117360107336654782484) (lf 974951) (lf 974951)))) (node (node (node (lf 95668115988614) (lf 3260675) (lf 8560181070686570725444) (lf 95668115988614)) (node (lf 59926672416781) (lf 1135014320159031342) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480269) (lf 1135017065582231596) (lf 15906480269) (lf 15906480269)) (node (lf 62129454243881) (lf 129752305074196) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 88520954929301) (lf 3473719) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363446580124630417428) (lf 1144037463741677664) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12618104422856248672278) (lf 9372062987713613070400) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68726792429613) (lf 130856782774366) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 52228882915343) (lf 3228003) (lf 52228882915343) (lf 52228882915343)) (node (lf 16845856923) (lf 8855301932278463594524) (lf 16845856923) (lf 16845856923)) (node (lf 105181121531399715726917660) (lf 16577101844) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 132507124990184) (lf 8781713105571002810380) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 55528894275619) (lf 878288799225069596) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681115943859833552900) (lf 1026913080728453160) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 882803944261713956) (lf 1876069) (lf 1876069)) (node (lf 8523833435) (lf 7305631313796454940698) (lf 8523833435) (lf 8523833435)))))) (node (node (node (node (node (lf 155653) (lf 16980599003) (lf 882790194729222170) (lf 155653)) (node (lf 88255274378863047984037892) (lf 878304192388087836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 1144006672784916520) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 55531981545509) (lf 135800692539428) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 2214715405) (lf 3547567) (lf 1062957271447371844) (lf 2214715405)) (node (lf 26941189316623) (lf 963877534721294388) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465167) (lf 1135023662652096556) (lf 5436465167) (lf 5436465167)) (node (lf 62129454227529) (lf 107762474844186) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12416393365) (lf 3440955) (lf 12416393365) (lf 12416393365)) (node (lf 12416622741) (lf 1144039662764933220) (lf 12416622741) (lf 12416622741)) (node (lf 14967038151) (lf 9371900862525073948744) (lf 14967038151) (lf 14967038151)) (node (lf 110016824868412175078228012) (lf 6493893502061884063756) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 88521357615255) (lf 3359079) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980074677) (lf 8412616103305648078876) (lf 16980074677) (lf 16980074677)) (node (lf 139103322218709) (lf 10738393120) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007733) (lf 7231817309306648477710) (lf 1007733) (lf 1007733)))) (node (node (node (lf 1597575) (lf 16980599021) (lf 8781442900588476366880) (lf 1597575)) (node (lf 1368103) (lf 878307491057238046) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 8855337967672552390696) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307766132933) (lf 135804450734160) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10403111059) (lf 3326229) (lf 1062977062656868432) (lf 10403111059)) (node (lf 12819226767) (lf 900827140743299136) (lf 12819226767) (lf 12819226767)) (node (lf 7583965257) (lf 1117024657037197356) (lf 7583965257) (lf 7583965257)) (node (lf 136905372803303) (lf 129753110380576) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 981886983818403986) (lf 3342661) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023609) (lf 9372026936926361485336) (lf 2023609) (lf 2023609)) (node (lf 15101239449) (lf 9298239987019668127816) (lf 15101239449) (lf 15101239449)) (node (lf 69826438291503) (lf 7231817308207136849932) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8191210140627843104918) (lf 3260783) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523358271) (lf 9298167905236374257692) (lf 8523358271) (lf 8523358271)) (node (lf 105785658228184424664186958) (lf 2023504) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1859763) (lf 8191246159524894654478) (lf 1859763) (lf 1859763)))) (node (node (node (lf 13221666949) (lf 1148553160883421374) (lf 7231916400593078714404) (lf 13221666949)) (node (lf 57728185999397) (lf 954870334661230632) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695949) (lf 9150611973642008690728) (lf 1695949) (lf 1695949)) (node (lf 57731273482311) (lf 122055186694156) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 117110136348821) (lf 3408159) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288703017) (lf 1117002671837872200) (lf 3288703017) (lf 3288703017)) (node (lf 64327672045637) (lf 9371846808334429126708) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150666052579048063176) (lf 127555160834096) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10478164982626875768844) (lf 3293521) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4362543129) (lf 8855193845887406506012) (lf 4362543129) (lf 4362543129)) (node (lf 6241869851) (lf 9298185957018279116896) (lf 6241869851) (lf 6241869851)) (node (lf 9372026984762365821102) (lf 8707601870102859120652) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 4362346521) (lf 3539321) (lf 4362346521) (lf 4362346521)) (node (lf 17114325151) (lf 9150341752166807830558) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918370892693662) (lf 1112485874379390988) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16712114389) (lf 6051252713483388846100) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 3020136461) (lf 8389533761) (lf 8781532981377116962864) (lf 3020136461)) (node (lf 1044931881915957412) (lf 136352529055788) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6241755205) (lf 1144016568389681196) (lf 6241755205) (lf 6241755205)) (node (lf 9076870068535266394278) (lf 130851414065166) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14429642899) (lf 3457327) (lf 14429642899) (lf 14429642899)) (node (lf 131953275027624) (lf 1117010368419266646) (lf 131953275027624) (lf 131953275027624)) (node (lf 16443416773) (lf 9371846814931498893376) (lf 16443416773) (lf 16443416773)) (node (lf 1958123) (lf 14764703824) (lf 1958123) (lf 1958123))) (node (node (lf 14832378013) (lf 3244381) (lf 14832378013) (lf 14832378013)) (node (lf 1531963) (lf 8486285986010308657180) (lf 1531963) (lf 1531963)) (node (lf 53332555816989) (lf 9372063014101892137072) (lf 53332555816989) (lf 53332555816989)) (node (lf 62129722695729) (lf 8560181039900245147660) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1008911880453079196) (lf 878300893584719896) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 581699) (lf 9298167906335885885470) (lf 581699) (lf 581699)) (node (lf 15101304993) (lf 1112496870032703508) (lf 15101304993) (lf 15101304993)) (node (lf 2023639) (lf 8781532965983954173972) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 548871) (lf 17114816699) (lf 8117459189826991996954) (lf 548871)) (node (lf 125905424130211) (lf 963877533110681628) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 8855220874082240544808) (lf 1630279) (lf 1630279)) (node (lf 64328745918533) (lf 891820490371940420) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 5436088335) (lf 3244301) (lf 8781713136357328388164) (lf 5436088335)) (node (lf 91277957943850287122137102) (lf 1116999922052169780) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449862223) (lf 1135024762163740716) (lf 7449862223) (lf 7449862223)) (node (lf 57731139051561) (lf 122056126218266) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 32437673631771) (lf 3350935) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002839869819446395028) (lf 1144040762276560998) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101255893) (lf 8855446071655795523656) (lf 15101255893) (lf 15101255893)) (node (lf 139104127590605) (lf 8707502790911056789516) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 88521357582479) (lf 3178857) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980123805) (lf 9371846795140289593372) (lf 16980123805) (lf 16980123805)) (node (lf 9298167940976811344076) (lf 11811577904) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 111830139851395718072385586) (lf 6493992582353198022670) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 873787397950718084) (lf 16980549853) (lf 8707745996286051516448) (lf 873787397950718084)) (node (lf 11342766243) (lf 1008913529518686238) (lf 11342766243) (lf 11342766243)) (node (lf 1477224663142154308) (lf 8486457129393218813992) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 128108474179749) (lf 1112511168515915868) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1220629) (lf 3473689) (lf 1220629) (lf 1220629)) (node (lf 131404458745999) (lf 1026927930309902400) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 1144050653250650156) (lf 5839167571) (lf 5839167571)) (node (lf 136904835915945) (lf 108862657576996) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 18143888236557) (lf 3293511) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564823) (lf 8264852999531353325596) (lf 1564823) (lf 1564823)) (node (lf 16711950537) (lf 8412724220483030745172) (lf 16711950537) (lf 16711950537)) (node (lf 110621361578709332299202606) (lf 6493974566855176880140) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1318945) (lf 3359091) (lf 1318945) (lf 1318945)) (node (lf 4228243487) (lf 9298185919634883772444) (lf 4228243487) (lf 4228243487)) (node (lf 123710025195735) (lf 15570722920) (lf 123710025195735) (lf 123710025195735)) (node (lf 8389599349) (lf 1071934784022380558) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 4764852231) (lf 8523849825) (lf 891802891542118436) (lf 4764852231)) (node (lf 10920940896786378440740) (lf 1035935127954047016) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1695939) (lf 9150666016837537234984) (lf 1695939) (lf 1695939)) (node (lf 108203214782563847118798886) (lf 81373390077966) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7822230218758660702340) (lf 3227941) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7583703085) (lf 1144024269602144328) (lf 7583703085) (lf 7583703085)) (node (lf 12544308438262509879316) (lf 9371846811632964010042) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9150666052579047833768) (lf 13153992772) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 121506840682651) (lf 3424597) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639513) (lf 783712100156801052) (lf 8120639513) (lf 8120639513)) (node (lf 104576584825608357357961242) (lf 9372026976508780085344) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 62129856946281) (lf 8117360102938608271372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 106113677910173) (lf 3416479) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362477601) (lf 963857187447603230) (lf 4362477601) (lf 4362477601)) (node (lf 6510338141) (lf 1112511163147206668) (lf 6510338141) (lf 6510338141)) (node (lf 16980549813) (lf 8117288049742616723476) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13691363460) (lf 8120967233) (lf 999895880608383024) (lf 13691363460)) (node (lf 12483674274) (lf 900827139535339566) (lf 12483674274) (lf 12483674274)) (node (lf 6241755149) (lf 1135012667535654956) (lf 6241755149) (lf 6241755149)) (node (lf 1908841) (lf 96766955749396) (lf 1908841) (lf 1908841))) (node (node (lf 1253401) (lf 3424565) (lf 1253401) (lf 1253401)) (node (lf 434227) (lf 1035951072684589152) (lf 434227) (lf 434227)) (node (lf 121510330671253) (lf 9371954901322555981888) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727060930667) (lf 15972810832) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14832345229) (lf 3162463) (lf 14832345229) (lf 14832345229)) (node (lf 1564859) (lf 9371729701549977747484) (lf 1564859) (lf 1564859)) (node (lf 68725987057749) (lf 12013633548) (lf 68725987057749) (lf 68725987057749)) (node (lf 7584161873) (lf 1062926485121794060) (lf 7584161873) (lf 7584161873))) (node (node (lf 6644080675) (lf 1008913529116033048) (lf 6644080675) (lf 6644080675)) (node (lf 1728707) (lf 9372026940224896368670) (lf 1728707) (lf 1728707)) (node (lf 7181475939) (lf 1112510064172433428) (lf 7181475939) (lf 7181475939)) (node (lf 16712114361) (lf 1044916484390387732) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 548899) (lf 2072701) (lf 1071941381092147226) (lf 548899)) (node (lf 125905424130181) (lf 1080949679992627228) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217785703672605851654) (lf 9297996775047603634216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678058756990325784612) (lf 1112510067393658948) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 5436219405) (lf 3162383) (lf 1071965570347958342) (lf 5436219405)) (node (lf 16040468655) (lf 900827140340645946) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 1080987063388209196) (lf 16040714439) (lf 16040714439)) (node (lf 66527500509225) (lf 90170691190816) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 85232590957988797898440714) (lf 3506497) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516135) (lf 1135043458626453624) (lf 516135) (lf 516135)) (node (lf 15101255881) (lf 8486529204579442917448) (lf 15101255881) (lf 15101255881)) (node (lf 1135039063399416012) (lf 6493920523659648335884) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 122608365609119) (lf 3195245) (lf 122608365609119) (lf 122608365609119)) (node (lf 1135012671697354908) (lf 9150539909450900865052) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 9298154428528259072156) (lf 13154803780) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2007251) (lf 8707601871202370748430) (lf 2007251) (lf 2007251)))) (node (node (node (lf 4630618117) (lf 8523735135) (lf 8560181050895361425440) (lf 4630618117)) (node (lf 11745419427) (lf 1135014319085289502) (lf 11745419427) (lf 11745419427)) (node (lf 15638012101) (lf 9150548923247225389096) (lf 15638012101) (lf 15638012101)) (node (lf 134705543946405) (lf 84671790792716) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 46732801187861) (lf 3195163) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622125) (lf 1135014321366990912) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 9371846805035894243374) (lf 14698586323) (lf 14698586323)) (node (lf 132506789388457) (lf 127554355527716) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 51129237069837) (lf 3244363) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023575) (lf 756690502258327580) (lf 2023575) (lf 2023575)) (node (lf 1117015867253227720) (lf 9372026969911710318676) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 140203773485287) (lf 8117288045344570212364) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 53328528793629) (lf 3539315) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575599) (lf 9150666010240467468316) (lf 12953575599) (lf 12953575599)) (node (lf 140202699612375) (lf 15973376110) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389566565) (lf 5903651739295679725588) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 11208351879) (lf 8523817025) (lf 1044925280483409956) (lf 11208351879)) (node (lf 128104447402149) (lf 1144021519011135528) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925315) (lf 1116988373152940076) (lf 1925315) (lf 1925315)) (node (lf 128108608643271) (lf 96766553096206) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 2080579607) (lf 3408169) (lf 2080579607) (lf 2080579607)) (node (lf 7583834161) (lf 1035944475614822484) (lf 7583834161) (lf 7583834161)) (node (lf 14295916741) (lf 9298194943326812946490) (lf 14295916741) (lf 14295916741)) (node (lf 7449960547) (lf 129755526299716) (lf 7449960547) (lf 7449960547))) (node (node (lf 10537361549) (lf 3408215) (lf 10537361549) (lf 10537361549)) (node (lf 16711622837) (lf 1008892084880769052) (lf 16711622837) (lf 16711622837)) (node (lf 14832853147) (lf 8855473108646722584676) (lf 14832853147) (lf 14832853147)) (node (lf 7584211049) (lf 882782498147827724) (lf 7584211049) (lf 7584211049))) (node (node (lf 123708011454623) (lf 3178881) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 1134993975837818910) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510338081) (lf 1112477078420455438) (lf 6510338081) (lf 6510338081)) (node (lf 9298276040562678857908) (lf 8117306064141126238228) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 2080497671) (lf 3162371) (lf 8191345257408394657840) (lf 2080497671)) (node (lf 128655344124066) (lf 1026927929101942830) (lf 128655344124066) (lf 128655344124066)) (node (lf 13758931085) (lf 1035937872303685676) (lf 13758931085) (lf 13758931085)) (node (lf 57731273498665) (lf 120956211920916) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1261038683667218452) (lf 3359031) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1466531) (lf 1117015865977405536) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 9298239982621621616704) (lf 1761367) (lf 1761367)) (node (lf 68727060930661) (lf 130856648556636) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 52229017165851) (lf 3318163) (lf 52229017165851) (lf 52229017165851)) (node (lf 2056379) (lf 9297996768450533867548) (lf 2056379) (lf 2056379)) (node (lf 68725718556701) (lf 12013649934) (lf 68725718556701) (lf 68725718556701)) (node (lf 132507192107185) (lf 8707854071681992327180) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1368227) (lf 1135014318682636312) (lf 1368227) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 954855485616783400) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15772475619) (lf 98417028759584) (lf 15772475619) (lf 15772475619)) (node (lf 8523849851) (lf 8560280123490093989908) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1335429) (lf 8389501021) (lf 7231862355198526914592) (lf 1335429)) (node (lf 1026913085091496068) (lf 1144021518205829148) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486430125394151096454) (lf 7822320299542938452008) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497681093) (lf 1062957276212330564) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 5570207763) (lf 3178773) (lf 1044956066809086032) (lf 5570207763)) (node (lf 131404458762415) (lf 1080971125435793466) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714383) (lf 1080989262411497516) (lf 16040714383) (lf 16040714383)) (node (lf 132506789404901) (lf 10738073632) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 120409073901723) (lf 3195205) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515699) (lf 8486204919017992585240) (lf 1515699) (lf 1515699)) (node (lf 14430052505) (lf 8855473093253559795784) (lf 14430052505) (lf 14430052505)) (node (lf 69826572574823) (lf 8559955859918876213260) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 122606218043535) (lf 3342701) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 9371909845535072895004) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 16577511494) (lf 53332690001951) (lf 53332690001951)) (node (lf 2056419) (lf 8117450176030667472910) (lf 2056419) (lf 2056419)))) (node (node (node (lf 10000375941) (lf 140203773386943) (lf 1071944679627030560) (lf 10000375941)) (node (lf 15503515783) (lf 878300894658461736) (lf 15503515783) (lf 15503515783)) (node (lf 876623) (lf 9298167911833444024360) (lf 876623) (lf 876623)) (node (lf 9003056068993060733092) (lf 107761535320076) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 83418980840616371656237060) (lf 3326235) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3288719401) (lf 1008916280780783688) (lf 3288719401) (lf 3288719401)) (node (lf 8043744303020015894674) (lf 8855446057362144362542) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905372803273) (lf 108863462883376) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 51129237020685) (lf 3178833) (lf 51129237020685) (lf 51129237020685)) (node (lf 3825639465) (lf 7822176177757792567324) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867253129368) (lf 9150621006130030886998) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 140203773255855) (lf 8781370831999322030092) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 2214830105) (lf 3424633) (lf 2214830105) (lf 2214830105)) (node (lf 12819325087) (lf 9372062967922403770396) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918371161194702) (lf 1112473779751305228) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 7852564533) (lf 8117261028144852451348) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 106507) (lf 8389599345) (lf 882802289357127728) (lf 106507)) (node (lf 128105521160357) (lf 116561319460908) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436448837) (lf 954865381221548076) (lf 5436448837) (lf 5436448837)) (node (lf 131407143526599) (lf 120955809267726) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10671562903) (lf 3522857) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607919) (lf 1144030866671910996) (lf 132504104607919) (lf 132504104607919)) (node (lf 117112149942421) (lf 8265042170506912530496) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846266603) (lf 122059079008326) (lf 16846266603) (lf 16846266603))) (node (node (lf 10805813397) (lf 3539287) (lf 10805813397) (lf 10805813397)) (node (lf 12416524441) (lf 1134992876326191132) (lf 12416524441) (lf 12416524441)) (node (lf 14698569883) (lf 9150666050922397696102) (lf 14698569883) (lf 14698569883)) (node (lf 7584210993) (lf 8707745985290935238668) (lf 7584210993) (lf 7584210993))) (node (node (lf 123708011454617) (lf 878287699444989976) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288670369) (lf 9298059819944828796958) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510223393) (lf 1044933529370951694) (lf 6510223393) (lf 6510223393)) (node (lf 974935) (lf 7305793440084505690132) (lf 974935) (lf 974935)))) (node (node (node (lf 113260302033030) (lf 3318163) (lf 8707755023276515573828) (lf 113260302033030)) (node (lf 59926403915789) (lf 1144021519413788718) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 1144024264971190316) (lf 1695823) (lf 1695823)) (node (lf 66527500755017) (lf 130851816718356) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10268893333) (lf 3506487) (lf 10268893333) (lf 10268893333)) (node (lf 11363716797751741530148) (lf 1035953271707844708) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12618104419007622332438) (lf 9372081002112122585152) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 110016824881924623630630988) (lf 129757942218856) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 52231030431771) (lf 3375461) (lf 52231030431771) (lf 52231030431771)) (node (lf 12953542837) (lf 9371810766343270563868) (lf 12953542837) (lf 12953542837)) (node (lf 105181121517887267174711324) (lf 12013748250) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1085498367919587504) (lf 7231790287708884205582) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 29140078370853) (lf 878294296783290396) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342661) (lf 1035920280117411880) (lf 112713432342661) (lf 112713432342661)) (node (lf 59930430972003) (lf 882795694904606756) (lf 59930430972003) (lf 59930430972003)) (node (lf 8523833403) (lf 8117288053041151606810) (lf 8523833403) (lf 8523833403)))))) (node (node (node (node (node (lf 548869) (lf 16980598971) (lf 8117450182627737239578) (lf 548869)) (node (lf 88255274414894044026257412) (lf 878307490923020316) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 7084333443002902364200) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930430971973) (lf 882803945067020336) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 3288457229) (lf 3383707) (lf 1071964470836330564) (lf 3288457229)) (node (lf 61026184060967) (lf 1008913530995081268) (lf 61026184060967) (lf 61026184060967)) (node (lf 6375989319) (lf 1144030862041055276) (lf 6375989319) (lf 6375989319)) (node (lf 62129454227497) (lf 108861986488346) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12416458905) (lf 3473723) (lf 12416458905) (lf 12416458905)) (node (lf 101716973625493) (lf 1080990367493259366) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038103) (lf 9298122893429356281928) (lf 14967038103) (lf 14967038103)) (node (lf 110016824881924623227781164) (lf 7231763265011608305676) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 88521357615247) (lf 3408231) (lf 88521357615247) (lf 88521357615247)) (node (lf 16980074653) (lf 8855337961075482624028) (lf 16980074653) (lf 16980074653)) (node (lf 123709890928797) (lf 16577200160) (lf 123709890928797) (lf 123709890928797)) (node (lf 958563) (lf 693632413309550606) (lf 958563) (lf 958563)))) (node (node (node (lf 1335443) (lf 16980599005) (lf 882793493264105504) (lf 1335443)) (node (lf 3154452519) (lf 900827138461597726) (lf 3154452519) (lf 3154452519)) (node (lf 57729259987013) (lf 9150485872852442087464) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307766132901) (lf 135805256138832) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14161207443) (lf 3375385) (lf 1071984262045827152) (lf 14161207443)) (node (lf 16040583343) (lf 954870336271843392) (lf 16040583343) (lf 16040583343)) (node (lf 7584096337) (lf 1135039055815114796) (lf 7584096337) (lf 7584096337)) (node (lf 132506789404873) (lf 130852622024736) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 981886983952621714) (lf 3162439) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564851) (lf 6198817663272125448220) (lf 1564851) (lf 1564851)) (node (lf 16711852233) (lf 9372026963314640552008) (lf 16711852233) (lf 16711852233)) (node (lf 110621361578709332567834702) (lf 693631313797922828) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 8191210140627843104910) (lf 3285391) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341807) (lf 9371954881531346681884) (lf 4228341807) (lf 4228341807)) (node (lf 105784551419033653416149022) (lf 16577691740) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1728691) (lf 8781541969884674048014) (lf 1728691) (lf 1728691)))) (node (node (node (lf 13221798021) (lf 9408965512754617893054) (lf 8117360116132747804708) (lf 13221798021)) (node (lf 10920724719606218145828) (lf 963877533915988008) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1679555) (lf 8855473075661373751336) (lf 1679555) (lf 1679555)) (node (lf 57731273482279) (lf 127552744914956) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 6641530511650192507012) (lf 3440927) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695672361) (lf 1135017070347386952) (lf 62125695672361) (lf 62125695672361)) (node (lf 51132995510293) (lf 8855446060660679245876) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150666052579048063144) (lf 129754184122416) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 88521223397525) (lf 3342675) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120705081) (lf 9150341751067296202780) (lf 8120705081) (lf 8120705081)) (node (lf 6376087579) (lf 8855473106447699329120) (lf 6376087579) (lf 6376087579)) (node (lf 9372026984762097385646) (lf 7231916387398939181068) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6509830169) (lf 3187075) (lf 6509830169) (lf 6509830169)) (node (lf 1581121) (lf 9297915704756752678942) (lf 1581121) (lf 1581121)) (node (lf 9371950412022486253726) (lf 1112496869495832588) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16712114357) (lf 7231844334202947633172) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 81000834017453136196747268) (lf 8389402689) (lf 891809488611885104) (lf 81000834017453136196747268)) (node (lf 1044936279962468516) (lf 138551552344108) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7315497029) (lf 1026926274868150316) (lf 7315497029) (lf 7315497029)) (node (lf 9076843046387410583718) (lf 84672327663636) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10671546503) (lf 3309873) (lf 10671546503) (lf 10671546503)) (node (lf 131954281685166) (lf 1135024766928781398) (lf 131954281685166) (lf 131954281685166)) (node (lf 14295802005) (lf 8855446067257749012544) (lf 14295802005) (lf 14295802005)) (node (lf 1925347) (lf 14898937936) (lf 1925347) (lf 1925347))) (node (node (lf 10537312397) (lf 3277149) (lf 10537312397) (lf 10537312397)) (node (lf 1414164371814629402) (lf 8855220867485170778140) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 68725718605909) (lf 9372081028500401651824) (lf 68725718605909) (lf 68725718605909)) (node (lf 7584194641) (lf 990868890010124300) (lf 7584194641) (lf 7584194641))) (node (node (lf 1008911880453079192) (lf 878307490654584856) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 811075) (lf 9371954882630858309662) (lf 811075) (lf 811075)) (node (lf 123709958095008) (lf 135799618797588) (lf 123709958095008) (lf 123709958095008)) (node (lf 2039929) (lf 8117459186528457113620) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 155659) (lf 16846250171) (lf 990876586591518746) (lf 155659)) (node (lf 125906229436579) (lf 1008913529384468508) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 9297942731852075089960) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930162274341) (lf 1112497972765573188) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 5436219407) (lf 3260685) (lf 990900775847329862) (lf 5436219407)) (node (lf 11879702695) (lf 1135014320561684532) (lf 11879702695) (lf 11879702695)) (node (lf 6375989263) (lf 1144031961552699436) (lf 6375989263) (lf 6375989263)) (node (lf 66528037642313) (lf 127553684439066) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 85231410240267290920763402) (lf 3375425) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516153) (lf 1117024662070427760) (lf 516153) (lf 516153)) (node (lf 14430150857) (lf 9150593976835685220424) (lf 14430150857) (lf 14430150857)) (node (lf 9298240007368016167116) (lf 5682263784414951669772) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 122606352326807) (lf 3228009) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980025501) (lf 8265096193911231774748) (lf 16980025501) (lf 16980025501)) (node (lf 8265136760400524181660) (lf 12013928496) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2023669) (lf 7231862345302922264590) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1089541) (lf 16980484317) (lf 8781532972581023940640) (lf 1089541)) (node (lf 11745435815) (lf 1026927928028200990) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 9298113868637915480104) (lf 13490512069) (lf 13490512069)) (node (lf 134706081079493) (lf 1112518865097424988) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 29139004497941) (lf 3490073) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 1035935129564659776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107619411) (lf 1144052852273938476) (lf 6107619411) (lf 6107619411)) (node (lf 128108608430249) (lf 11006509092) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 51129505521691) (lf 3457353) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023615) (lf 9150296715071022415900) (lf 2023615) (lf 2023615)) (node (lf 15101141145) (lf 9298167936022699835476) (lf 15101141145) (lf 15101141145)) (node (lf 140203907735783) (lf 7231844329804901122060) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 18144022470681) (lf 3391859) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341871) (lf 8855473069064303984668) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862871) (lf 16577790056) (lf 140202833862871) (lf 140202833862871)) (node (lf 8121131109) (lf 8707854072781503954958) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 4764917767) (lf 8523849793) (lf 8560181053094384680996) (lf 4764917767)) (node (lf 10920940896786848227366) (lf 1080971124227833896) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1794255) (lf 9372026945722454507560) (lf 1794255) (lf 1794255)) (node (lf 108203214755541699262988326) (lf 84671925010446) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7822230220957683957892) (lf 3309861) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362477609) (lf 963886881576763476) (lf 4362477609) (lf 4362477609)) (node (lf 12544308434414017740820) (lf 9298122885732774887482) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9150666052578913616040) (lf 120959433146436) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 86322065875085) (lf 3490133) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526453) (lf 864776894657429532) (lf 12953526453) (lf 12953526453)) (node (lf 14967087323) (lf 9298276029010826690656) (lf 14967087323) (lf 14967087323)) (node (lf 7584211053) (lf 8191147079233580695564) (lf 7584211053) (lf 7584211053))) (node (node (lf 123705863954589) (lf 3441021) (lf 123705863954589) (lf 123705863954589)) (node (lf 11806208975238511067168) (lf 1008893184392396830) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 53332690051105) (lf 1112516660705427468) (lf 53332690051105) (lf 53332690051105)) (node (lf 16443547861) (lf 6493992585651732906004) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13691486349) (lf 7584096321) (lf 1044931877553176624) (lf 13691486349)) (node (lf 15704899746) (lf 954870335063883822) (lf 15704899746) (lf 15704899746)) (node (lf 7315496973) (lf 1144019866924613676) (lf 7315496973) (lf 7315496973)) (node (lf 62129454243941) (lf 107762072190996) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10330428900450345598996) (lf 3473717) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 483379) (lf 1080987063388209163) (lf 483379) (lf 483379)) (node (lf 134705007206549) (lf 9371972915721065496640) (lf 134705007206549) (lf 134705007206549)) (node (lf 68726792478821) (lf 122060555403356) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 8117288054694580748428) (lf 3211615) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819325083) (lf 7379535384781250838556) (lf 12819325083) (lf 12819325083)) (node (lf 53332555767837) (lf 9396215820) (lf 53332555767837) (lf 53332555767837)) (node (lf 7584161841) (lf 1071933684510752780) (lf 7584161841) (lf 7584161841))) (node (node (lf 11208532131) (lf 1026927927625547800) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 9298275992726942973982) (lf 1859779) (lf 1859779)) (node (lf 106993846205060452603936802) (lf 882803943590625306) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 16712016057) (lf 1062930883168305172) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389615725) (lf 8560280126788628873242) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 1080971123422527516) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 7379562412976084877352) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307766132963) (lf 1112511166905303108) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 5436219425) (lf 3211535) (lf 8781650087062056714310) (lf 5436219425)) (node (lf 97318524477583) (lf 954870335869190202) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893165199) (lf 1117015860944044076) (lf 13893165199) (lf 13893165199)) (node (lf 108807751488355205487820872) (lf 96767761055776) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 85232590957989897410068490) (lf 3522881) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 516119) (lf 1144050657881211000) (lf 516119) (lf 516119)) (node (lf 16711950551) (lf 8855464086054305038408) (lf 16711950551) (lf 16711950551)) (node (lf 1135037413930598604) (lf 7231790286609372577804) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 87421577519247) (lf 3244397) (lf 87421577519247) (lf 87421577519247)) (node (lf 138551351525532) (lf 9298113862040845713436) (lf 138551351525532) (lf 138551351525532)) (node (lf 9298167940976408625308) (lf 16577495108) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2007219) (lf 7231916388498450808846) (lf 2007219) (lf 2007219)))) (node (node (node (lf 2483200005) (lf 8523735103) (lf 990879885126402080) (lf 2483200005)) (node (lf 15503515811) (lf 1144021518340046878) (lf 15503515811) (lf 15503515811)) (node (lf 127556839325892) (lf 9298122875837170237480) (lf 127556839325892) (lf 127556839325892)) (node (lf 9003074085041039229124) (lf 87970325725196) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 83418980732527781374738436) (lf 3244315) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719405) (lf 1144021520621748288) (lf 3288719405) (lf 3288719405)) (node (lf 14295916691) (lf 8265096203806836424750) (lf 14295916691) (lf 14295916691)) (node (lf 136904835899593) (lf 129753378816036) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 18143888187405) (lf 3260747) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361316282518) (lf 6420223628153316507676) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1008923978503880856) (lf 8855446079352376918102) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 131407411994799) (lf 8191075021639542636556) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 35736342749209) (lf 3252619) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 9298239962830412316700) (lf 12953575583) (lf 12953575583)) (node (lf 122610245099679) (lf 16577839214) (lf 122610245099679) (lf 122610245099679)) (node (lf 8389566549) (lf 7231817312605183361044) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 13355835527) (lf 8523751521) (lf 1062939679261327396) (lf 13355835527)) (node (lf 128104984289447) (lf 107214463729708) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925339) (lf 1135002771930857516) (lf 1925339) (lf 1925339)) (node (lf 128108608643239) (lf 107761669537806) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 5838675991) (lf 3424553) (lf 5838675991) (lf 5838675991)) (node (lf 91882494649641645491191848) (lf 1080980471888609364) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14295916693) (lf 9372026955618059157562) (lf 14295916693) (lf 14295916693)) (node (lf 8255299691) (lf 130855037943876) (lf 8255299691) (lf 8255299691))) (node (node (lf 121506572230797) (lf 3424599) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526441) (lf 1026906483658686492) (lf 12953526441) (lf 12953526441)) (node (lf 14967070931) (lf 9150621013826612281444) (lf 14967070931) (lf 14967070931)) (node (lf 62129856913489) (lf 8117450174931155845132) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 106113677893785) (lf 3277185) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953526449) (lf 1144001175226777630) (lf 12953526449) (lf 12953526449)) (node (lf 6510321745) (lf 98415820800014) (lf 6510321745) (lf 6510321745)) (node (lf 991351) (lf 8707601874500905631764) (lf 991351) (lf 991351)))) (node (node (node (lf 3154370575) (lf 3195139) (lf 8707854091473201627184) (lf 3154370575)) (node (lf 26941055082509) (lf 1080971124630487086) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906611405) (lf 1080973869248479276) (lf 15906611405) (lf 15906611405)) (node (lf 66528037642343) (lf 122055723565076) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1261038684137005078) (lf 3408183) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1466515) (lf 1135030264486920288) (lf 1466515) (lf 1466515)) (node (lf 52232641470535) (lf 9372026958916594040896) (lf 52232641470535) (lf 52232641470535)) (node (lf 62129722662957) (lf 127558247841886) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 52229017165847) (lf 3342687) (lf 52229017165847) (lf 52229017165847)) (node (lf 16845856923) (lf 9371783744745506291740) (lf 16845856923) (lf 16845856923)) (node (lf 105181121531399715726983244) (lf 9530433550) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 132507192074417) (lf 8560289126291302236172) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1859747) (lf 1144021517937393688) (lf 1859747) (lf 1859747)) (node (lf 97926090784102505085681668) (lf 963862685005742120) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 1112511164489383968) (lf 15504007331) (lf 15504007331)) (node (lf 8389615723) (lf 8707854076080038838292) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 1597573) (lf 68727329366109) (lf 738678305187987488) (lf 1597573)) (node (lf 8412526037914533249156) (lf 878294296917508126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 8265042157312772997160) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307497681061) (lf 1112519962998456388) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10134659219) (lf 3195157) (lf 1071977664975962192) (lf 10134659219)) (node (lf 131403519221903) (lf 1116999922454822970) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978770998018190) (lf 1117018059967332396) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136904835916005) (lf 120957017227296) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 837756402579759250) (lf 3227973) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564857) (lf 9371648634557661675544) (lf 1564857) (lf 1564857)) (node (lf 16711868569) (lf 9150620998433449492552) (lf 16711868569) (lf 16711868569)) (node (lf 62129856897071) (lf 8707529812508821061644) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 122608365592719) (lf 3162479) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592315) (lf 8412724189696705167388) (lf 4362592315) (lf 4362592315)) (node (lf 69825498701855) (lf 655411) (lf 69825498701855) (lf 69825498701855)) (node (lf 2056403) (lf 8560172033800502018062) (lf 2056403) (lf 2056403)))) (node (node (node (lf 11074117765) (lf 1148555360443678942) (lf 8191345248612301635616) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 878304193193394216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876611) (lf 9371954888128416448552) (lf 876611) (lf 876611)) (node (lf 9003074083391570215076) (lf 108861046964236) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 99516071190675) (lf 3391773) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362477615) (lf 1026930679290298440) (lf 4362477615) (lf 4362477615)) (node (lf 1744981) (lf 9298167915131978907694) (lf 1744981) (lf 1744981)) (node (lf 136905372803241) (lf 11811815472) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10477894764999764770828) (lf 3211601) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 3825639449) (lf 8264898035527627112476) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867118911640) (lf 9150666042126304673878) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 9372026984762366017742) (lf 6493992581253686394892) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 35736342732825) (lf 3449251) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325179) (lf 9372080982320913285148) (lf 17114325179) (lf 17114325179)) (node (lf 8265145767599913156766) (lf 1112477078286237708) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 7852433461) (lf 8191048004439824875540) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 122891) (lf 8389599329) (lf 8117450194722365145136) (lf 122891)) (node (lf 128105521225897) (lf 123158389325868) (lf 128105521225897) (lf 128105521225897)) (node (lf 6241787981) (lf 1008908577555300396) (lf 6241787981) (lf 6241787981)) (node (lf 131407143526567) (lf 122055320911886) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10268893319) (lf 3391789) (lf 10268893319) (lf 10268893319)) (node (lf 132504104607913) (lf 1008923977362178134) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832804037) (lf 8486403099391829803072) (lf 14832804037) (lf 14832804037)) (node (lf 1941739) (lf 127556637229126) (lf 1941739) (lf 1941739))) (node (node (lf 121506840682645) (lf 3539291) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622825) (lf 6862972507520915324956) (lf 16711622825) (lf 16711622825)) (node (lf 16846119067) (lf 9298240003512342544486) (lf 16846119067) (lf 16846119067)) (node (lf 62129856716849) (lf 891789697402585100) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 864779649745649816) (lf 878288798956634136) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 869299194036617376) (lf 9371846796239801221150) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101321437) (lf 1112516660839645198) (lf 15101321437) (lf 15101321437)) (node (lf 2040055) (lf 882786896194338836) (lf 2040055) (lf 2040055)))) (node (node (node (lf 113261375774854) (lf 3326211) (lf 990899676335702084) (lf 113261375774854)) (node (lf 1351139265060642852) (lf 878307492533633076) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 5436465223) (lf 963886874261880876) (lf 5436465223) (lf 5436465223)) (node (lf 66527500754985) (lf 87971265249306) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10805780631) (lf 3522871) (lf 10805780631) (lf 10805780631)) (node (lf 11363716797751741530132) (lf 1080989267981631588) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12618104422856248573974) (lf 8486457146985404858440) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 110016824881924623630630956) (lf 130857453863016) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 86440483642843358226989070) (lf 3391845) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12953542813) (lf 7822320292945868685340) (lf 12953542813) (lf 12953542813)) (node (lf 105181121531399715324264476) (lf 16577151002) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 132507124990128) (lf 666610815545278478) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 55528357437477) (lf 107212853051420) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377215173) (lf 1080956277062205480) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139264581) (lf 1112496871106445348) (lf 57731139264581) (lf 57731139264581)) (node (lf 8255266875) (lf 8560009910810986151962) (lf 8255266875) (lf 8255266875)))))))
set_option maxRecDepth 524288 in
private def p40344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x425615486e5212923264bc88c8a48748dc3d4524181223dba91fc579247b258c49f52058336481244fc9c9113d48ee0b88080914326dc45052399166271c48d4957937e255a91bc3ef0dce116291ac6e924671b9c3d451cf8a9e473a918c459212f1b8c37087a8a12b09d40118082a12326b484a848d212126b62418481212d252e4d6894aa407062c9014fa39ebe021c7d1522f80521162916c55b024548ae0fb8274a22711c48895229807e01c2913c3ef0f5148963728458a43f052490f806aa44717342bd420985f20822910c3070199487e2248120a43b00fc90dc1f10431224e4868892a433137c2c75217804601fa90ac2a900fd484e271858e92c727244b15211a402006403e520f8a9e170a906c2a924171b9488e52098142445a903c6e504e9481605092038ab60482900c47902c601aa8ffc7e50fc2171a8fec449088a47ee3f287e10b7947e622582a103ea09ba8fbc7770e8526464c883f8a3eb05940f451f3853e01fa45cc9a7117147c6271816b0b2147be0f8821ca3db040c8f5c4e7019147a64cd8968a3cf0bdc17a802ca19b433438151e58cb210c420e48e792ea239a8f1c1930b7d478623d8070a3bf011423884ed0809477623b86df08b1476e0c68191066d476611490aaa3af11bc0188067219a1c024cdc9751335171602384088b83171422785c0a3ab114422b85bea2bf1f841df915e90871f8442151d38bca164a8e8c323063e06aa8e7c5e10b2524ee49d8442a39b247449f4995939226528e5c7c523931afc8e151c787720f7a1b5c2ef021a0daa8e2c2ef06d5470e3ef835f0fe147062a3817b022146fe19683de923b272448e51bd822246ee8688888a373224c4868924a36f25b44e3893c91db26fc47651b581660bfa480c9d3120146ce71e80891cad3ede09a8fb6a3631aa48d6506f826a39fa834d06f20d2109483051af86a209a28d6c2330ccd46ae48883cea353040c06451a78b8e179a8d2cfc71e2e04b47db51a38c2e1ea28d0c0d9095a13f28a7c7df06be453a8cfc7e10b5e210c196850aa33b02bc8b4d16905fd466e3ef86b90fe142a63b887690eba42a28ccc7df229d465e26987a8a32b1f243858830a2eb1f5c1a09174a3271f7c1af87c10d7e1fc28c8c6bf22d5463e1e18742a31b1ad411051838fae1ec486387e912a7460c4a950d58636435446948f38f9a0c32442c88511e50bfe17682fea3171f84400883ea31327344a54f319e623cbc2128f32a30f089c8bd5185a2fa03d247ac31b0fd223d48c1c9d313712206440890306d145ee1a587d722f523664d588d8a303244c4dec9bf137945fe03b828ca2fb220c4e1517b849e1fa48bcc8d9135627028bbc34b0fae0bb43d981fd22eb1fa417e88eb137545ce0fe8fc4a28f024c8a35171878a06820d3c4e3019d068e0d1832d034d3c860998f20922f221448b5041811239ca80bd0171ee604b48205151879e454407b48ab937e22aa8b7c959131326ac4c4516d8fbe1f0c8b183210fe145ae3ef87c706aa1fc28b4d16501e526b64e688a8910f221c4d6878ca2cf44b4453516591d622a28b1c5f10ccd4586340840f1dbd23ae4e688eaa2bf2034421515d910e23d418d48d7937e235a4c2c9d31309456e73c8e6f22b3109c738515781e6455618d90d5114d454e1e79151915626fc489514f8f821fc27dac13b1f6945361a4824f01ee23644d588aca29720043d451498fa20c328a3c0891ca1243e48783cea28b1f841e18843108a1e8414c8336a28710946cd51419d7e3af42128ebaa27f03ac19b4fcd826a04b47e648af8fba1c7c20786509107220c457513d9d5e1094755513b85e61f8440687a8a2471f6c2f59122861b0bc41865139874e44de3fc8368a26b022471d5133881e3b2a898ce41010e3afa897c1ff049144b64e98952a257200442051299db2449e0448e58a24b390471e84251c7d448e207864ea2431b7c88e511f8bca040c0af81e8a23b07c41375119a23202da88dc1ef047d446649088a3934e228a88bc555024119063f182370bee199231dc63b0f26190288acced1a9a21ac6a84d6399e6358c4278d64a227057c276858ea2230284090510f82c64436020806aa2170ee4421510986ba09a2883c15b220b00f403551038a0a106a4c8c9230d3221f643e8990a20311ec87fc03f00d943f64cb891f936e247a27fc7dd09fd43ee23c803d02d201aa85fc041217d0a3614688e38636238c4df88f8883b0fac20e50f9808211d403650f786ae0d740f348e593562392135c2330cd10996132832104d543d611d85f10cc943ce3b290eea1e30a543a150ef88ce181c38050ed8af643ae44790e9934e259a873c3e308ce183c01d83f8a1cb1b6422c50e39246233e4ba88cea1c3155c3d450df8ab6116286ec5670e09436e4e689ae924f271c49350d98ea61c0286bc31b11d243564e988f4a1a70f1440090c4912b271c44a50d1938e22ca867c8b51392225a866c99b12ea2242865c205111a23364db88cca1931824380436985de0da2863c4ad09f543163f085b31085430e3f18233066d430624e8082841b083410a802ca17f11d420350bd8fc21cec85dc23b0cd542e633786731a4542de1198664a16b142c070853ea16719bc2f58612a1630cec857c2ed04060bf2856c25f04ae0cda69ec7db0fba34f2658c39f074232c2855c5eb0c99) (ReplayFast.packedGroup 6 0x47b2983c6df25994bf623292fca60b25bc2d35303892e01fa980c42725fd485624e9214a5ff182c1fc52fd898e0fda97dc0470c66102a97cc3bf101a211a8d1c62323454bde2f88664a5eb11142288712a5e7476c03e808100a60a6c19b52f180fa014c19b52ef89ce102a976c6d90eea1c4a975c7790c794ba645c8442a5cf17ec38952e58db21dcc38952e38936170a970c29322414b7e2a3893b117a044296ec6dd0db6139626a84e50f514b6e2a28114a5b3150c2bc52d785220cda96ac60b084e0fe4324891b124e1052969c7790c4e1c4a968c1eb04e54b3e239862f0e2e1f2c205469b8d3607fc34b52cd88e61de43128712a57b4af496452a980724aa2965c25d06c54b2604d813302214b1e07180e700594b1604d8110a58711ac40e87690e0d4b06934801d00d14afe263803908d622dc868891f12c212c4377c6ef0af91bc6263803908d61bcc378857d12ce12c295ed23909614aee32c8418a573246c95bc54511f5437e24c90dea56b433c03c52b388d620743b48702a563141420c487984de09c40f5836510f222dc08a52af83d60d9413a52ad807e01a2955c9610af149c62359270a5531c0487e84b0a21b11d488652a788661072952c14722214a8e1498080a54307bc016529f8a8a044a94ec4dd0f514a6e09e803100cd4a66022840aa52f11042bd5095828e425231ac01d04dd13de31086350f5112c626383fa813b130c27b809d096149c64ca89310ad61c0a92dc9a90e5147968688545022a004c47d51d98a8a475e04d8114a383192420a51bd88e20114276840aa34342b41745175892a440e32c87428203151c4db40fb81f6040419b50c7853e127404041fb83f621d285cc45104dd42d624b8057010542ae0118274a12b028406450918aa2154c31087a89f9b009c06349d98da60a2439549d78cb210724e9c49700ae01f24e6c3651393127484a499187c626424e3c05d23ad26fe3f290b4936f00c48de49b58f6645d2457c679115d26ce3ee91a0936301848e049af8fb647624d6c1311f9926ae2499102934f1f6c855464f8fb6193a328c7db0ca119363ed864c87ef0f8c1fb43fb87c60fea1fac3e307e90fe61f183f886cf0bbc1b344f98fba13e227dc7dd09f5267e3ee90c68fd31f5c3f444fd8fba13f208bc061022d043e030810e822b018408a411380c2044a208c3e5082110561f28414931f19c485c411180c2044217dc2ed05f50bf617682fc86030bb4180407980be01e2209c3e50825019e02e8066929b253484849798936496a4a6c47f1359246624a91e49217246448548dd92322372458c919116124d64df893491ef26fc47b490d937e253243fc90d10fd234648688d0917b243445e48a5921a2292498c9c9126121de4e4887691972724465495b92f2256a4a7c979129d23064bc88c0930326ac4c0492f935624ba4bfc9cd135d25ee4e6897e9207273448148df939a237a45fc9cd117d230e4e988c292eb25d44ec496d934e275a2f7c9b70bdd21e64db887892bf26dc4c7492b936e24aa47dc9c711f521d64e38874928f271c4cf4939938e25b23c6c9b50f1924de4d9878c926b26c43c645ef92f617ba2a6c95f0a9912c64a384b0888724dc2214933926a110a498c933088523f649c844291f724c4221431b91fa0c6a47cc8fb063523de47c831a90f723dc18d401790f6005a43bc877002d21fe43f801690f321e400b487590ea005a8d8c46724e146b63f191aca3371f8c8d8512b8fc244aa1afc35f233517161f485c4a2db1a7c8b651638fc6458a885c7e1221543d63f190f484d71f8c135442187d6108220cc3eb083120fe3f0883e908f1f8442348418fc2210225ec3ed09791fc63ef87f0880b0fa420248458fc22112055c2f70155199e3f18666a1771f8c85d466b8fc619aa331c7e30cc542c63de90b0a16f1f8c85b46658fc61992334c7e30cd1107e1f5841e88370fac20d45f987de17e2201c3e90805102e1f4840a88130fa4204440787d2101a285c7e50a154a261f492888557127415551df87d2477a69ec7d71a7942fe1f490bea52b015c24b9293852601fa948c72b251f16a4946c9a512e3269c4b851bd80ba04c404d91bd00cd4a2e12d821ca513011c23884eb0c6a102a943c5e524314a1624a8458a147154c851528387d610bc8ef521988e24862940c5e5223e040c27183dd03c2476c02a829700fe49fe222844f0b1d446e14b911aa4fb061c88b81e5004202941ea83dd00f649ee14b8336935325d44d452798c3218a43d4527788e20fa426f840aa4eb20d439551e38936153c2f091e2a3e712748f952738da61caa938c3f924df43f4380526d88f2058c037510f88e2443a935c3e908e2137c0238404a4d31b94933c29504dd436e18d878d21b623da111c25d066d086e111801d04350aae02a82ab00fd49960cb8336a14715443d45091a122121c24490a291ff0c6c48c88fe916b272445a522b8dce48aa931c6c70a361b2292dc55b0336496a445c9c9111549861f68458a4bf0fa40238406a4bb2aac55b88531565259e4b389a71241496e9228120a4b30d9490352579016210a7fccff9098e422a92ac2a5066d494e2ed857aa4a30aa4372826e916722cc05b89c71139493e0ad810303c149360f88272a427177c90949af935e1e32925c6e50e894926011821ca48f049c922c02100f9)) (q (ReplayFast.packedGroup 6 0x3086a438c20a93319fc5d754978d2219ec68f54958cf21a3c3498c48a927115c22794918fc61f8439f548f803a09caa46c0590839522e02180c6a9131a848b15487a90e5224349868518895226a438c4d0d1a3562a43c68f0d2a1a246214c219842521c68b868b1a45521e34386911a3130866128c270d063082a42c01b003203aa20bc50b082e14faa41c6d3090623ea376c6ed11f552060a59452a8ff05c427a85aaa8fb09ec3a98702a8f7015c4d55479826a15140885477a1d615e22cbc543090224c22c8c5910892165aa3ad0e90afd51ce41a85a8a8e305b4037546f803601aaa36c35d04cd433623790cd00cd51ae149946987b60b9aa33c14d222d51962ad818b0b7d518e16d826ea8c3058499f52c98a8a4b22a2fc6df04e551764b3857c92d722f44b5545b9112019aa2cc3f712ce15e2882c47b2209515e22e83f6a8ab0c14063545388961124a28c373024a513e01382728ddf1bbc1fd544d8142512e1b98124a89315149f55447845219d412654458432087438cc6b122d51c46388844b0e31510e398944184761992a1fc69522f550f606b833f01e6229c454912d11d613ec3c482fea3cf00b48f38235066d50ee06a81b901ed200e401880508b14d76022842f26b950e633889a6a86f38c472a80951cb550d61568191010150ce1f4847108b150c623c81630b1d50be4008830a85b1ecc3f4542b8ffa4712981c057260550a606c859d09fd509e3db8345236950961e187332255508e3978844a84302cc079541fa83e309c61186711841507ea0f868b0cfe3452a0fcd1f0cea3462a0ec481095246dc2d2541b8db21c52a0cc8011085488e2a19222a82f153ca0ac49908b14a2e02381f10c5a4a2a9edc04727b5504e3ba849d0e854eae1f293aaa823172c254540f906a3532a06c5d70eb612a2a05c8150b19502636888150e29501e2c4806ea80b12f499854038b1e165c2a0881511f6264c3815401a3aa16f41e28840a7ff236447753f584924fd430953fd8326079a988c77726214a060af9280a4fb053493e53fb88ae1c4a9fcc14d27ef15542c753f592f623529f9c4570b1d4fc626984e126614a7636e86db09e24a72888c14f22214fbe08380ff066d4fb609a85450af14fae22193e9a1d215da9f3c147031644429f2c7df0d8d4cbe38c871310064cba9f1c62525c94f8624d819300f94f7e0c981e4a7bb23ec49e48d191a226729d5d2650da64eaa9edc63324ed4f6696e8712a7af157425e53d5895224ac4a0531b8db21dd414f849d05564c6c38953d3a47a15fa9e8c54512614b7e04d92dea79f064c86352e383264b8a918c3eb24614f362ad81a8a64b1b9499248fda4b623f29e5c8150e2d4f1e13c93c6a793139c21a8404a78f1b4c9d99386a1c7438c10253c5807a4f0e23d806ca783259c1fb53bfa4f64ef60ce807ca7770a4c036807f08964ee6011826ea76f15643748458a76b15642ab9390a767266c47e53b1893601f29d7c55908b14eb601d860f07f54eae4958932a753142420d52138a9e05a4909538d89ce4e32918c49524614e9e23c815700d54e9623284c725fa259c96c53a3903a176c2bf51b18c0e46c29d0c50527361994210539f88ce0fda951c49b03364a8a9cec43313ad1cd62a785050bbe108439a85bca7370fac21989aaa733026c9b55397901a0efc42052fd80724bf29cac55f0aba4e429c9c8a512754e4630e862f0f514c1645a9304a71f137c9c6c42f08094e2e316821ea713123439453878c1e43629c2c5df0b194e0e4498066a1b31b4c86c53818a8a4dac2e790d125554dfe3e48638a6fb123447d527b80fa49ec03f537b914a25aa9bcc4db266149561509254a6ef06740cf8336a4f70f0493d52d98b9e4b629bac15301420492103c405080e186427240118132004406782f9040d4dce3f786cea6e3083c016536f92161e329b6c105066d4dae0ba93698a8e0442910c10524414d9e0298055066d4d2e239934aa6cb011c224855f0aba13dc2055265891247022a5c19924c915262a4854b099a24de4a78936a6c74cc422c5361895a13ec266918912a94d7e022935d88e6139c202535ba2ba234c12753598e8a1a743a45357820a4d5607e8336a6830fac9a0535380b60cda9a8c09b016d4d3e28084bca1bf1b6486f534d83ee17e29a5c63325d94d261dd82ae93af12544eb53478b9a15da85fc625217d4d16137801d00e14d0e23d9228a6831b64942533f88f601ba99ec65b083d07ee0fd80ba936f05ec4db533ba3b6079299cc28f04dd4cde06387d301914cd627180caa66712243248410a6631b74997c6db0f514cb604d813113614cae0fb863c841312fc1f9820901954ca685187a90dba1162993c689168d4c961548274a64717ec1fc5321926225ba98fc3e908e6116298ec5e526294b5624492d4a637458c3a153198abe0dec09251eb808a47aa068c47301a1440e36c84950ee6440a92fc02704390346319925e8197034400d80caa62f1b7c137531580ae125c4e9807f052e476c1ee810703d14c2623b86310c3e4c221ffc4730c3a18bc1ff90a30b2a1c2422c53138aba1ea2988d0c7053e0aac0c8818d23b642b41ee82e8a61f0aa48905261930e25ec309482988ee1c3c4148823214649843d4530d830e4a92985c4770c46185c984d0a30b26163c4119196a58b04c496251ed808a) (q (ReplayFast.packedGroup 6 0x50b2a15c3ab285550d624e9434a69f155c9a7521388f2484a9c6c04527194a6e236929aa3b304cc8ec49af8cea26ba937c46724de0fe20cfc49b033e0f0c041555388f2554aaf7c6df2499539602094e4a9bb11d4a6e534d8dce4d32146c35305190d7e3e1835eabdb114438a555f88ee557aaf5c42724c957a68e683f8abcf15540a68592abcb1d4c39455e38dbe1c52af0c18503bd577e2a185a6abbb0dcca27811eabb746dc2d455d9814257141ed8147289a0dcc22b958b04e60e4413881850046007418291e6abaf1734a3952a180864a82aeac3732b1504160829454aba70a5417349ab87d626aaae8c2952a09463e8c7873e802f005c05d50b78be21a8c85b55cf8a9e17842c7552180865482950c309254203eca4552098c5a171200bc8a3002d054e0a99208ab9b154c9c8538784f24e1a9c2c54f2709572e2aa81590b29572622e84830eae4c04ae3d1cd09514e9609c93a4ab8b052c1b78189023d570e1c0838703bd56fe0c595beab830db4148826cab7f156c0a58120ab7b1b7c1b68270ab770a0c03c55b98c4e0872adbc91d134156d64de8904ab67109487355b18242113c03e55af891a23f2ad6c4770b1d56ae05f802cab5342b417555a78a0a10cc95d55a580ae4e72ad1c0572735489e1f69226a73304ac9cc5205829e4812ad0c6e504e14d460959350ab3f015ca75559d8dca1ddc878559b87ca150c24388faab331d0c3a083c50dc64312977c04525dd4f9e2ad93e6ab2f1894a7f55958aaa053494355938c4a101aac8c5430af94bee23992faa71f11c49c753f788f24fda871d0e307f1563e2828536a6fb150c9be51b187c646c2ac6c42924c91d1e24984990cc51d063a384510e81562e050811ea5430fac02d92a0ab1318f42398638ab0f141c2df473d908a457c1dc83968e731ce439e8458ab0b0a5490555838f7a0bfaac0c7bd215d55fe09881331ee903e62ce80f8aafb02d42b794d2aaf708ac38f89a6aaf303a40d555778a56031aabac0d701e555ce9f791f4aae3089c124556f8f720bfaab6c7b305f955ae80781311fd155a63fc91c4aacf0f0c42247898f1213eaab2c7752835558e1a887d104260c32ab0c09b0175454e8a980f0aabf20bc38a555d88de019a8c0d181079d556e48f8932a43f061c0a4921f00d60084222807caab308ec157528d8e5a4a342d250cf82f626c4867949eaaaf05b42c955558612522aaa9c16d245155462aa944aaa9f20b43d455458aaa0564aa2554d866e49541b6826caa97061c0a58373023d51360a8944caa93015c01655478606097410c554586e6048aaa1c15528a601baa3dc3eb28f5550624b805713a6106c0b884f50b4d484624d9210aa7f0f6492a521183264842a8bc057128a545c4d484410e4d4ac624992b0a9bf1414a6f553d86f209b22cbc45f0b2d54ee0269264aa73112c139553788aa00b2a9ac29f26054f769ee84a899c7216c671524980324922a99c0230c821072a98c5f10cc53e860428fa0aa5f09b4a96c027024954ae07685c903cd54a6093802704d947d61ed91f4aa4f002c0885525814a0614090552382c201a2a90c3090431547e02b89d6aa3b0544902551b8dbe53f2a8cc6310c3e1ea2948c07d00fe05c41419290aa2f125c4a2893d135224e42d485a502e213d404184210506190c3965515839e274aa89c3db0f014fee22493faaa230a4c040845104e1543e241845d25fa4734a06550d811a398aa85c2ef075223faa84c2292a0f17ac32751f7893a0a7c8fb550586e609c2917c55f06ee48baa81c62708f64b929ddc293277601b400c801d217201fa9ddc293088a112c31a93baaa0311a401a83f6a9ff10d426f94c4a9fb07c41b98272a9f707c413654f987ee53de4b38576a9eb189c38854f3a1ae509aa78c69d21e953be0c389d2a8ef51dc03354ed8326274aa75c3eb085e26aa8d7c21d044208cc8d754e987ae096417554e78a9e4772a10c33f284103e606c899e81e303e418980f0a67b016c99e535380b24d4aa72c4750809538e1e28126a7ef055c9fb54e1938a1fa2a6fc54f092616f2a6ec041081526fe4df8534a9b7009c00e80cca9b309248bc87e8a9af07c411054d58d121fa2a69c4ad099953469ff8300a99f1a2c8bd528587d64a1286dc5eb21b5533602b849708354aee24a92baa9971fa44bd89baa45f48bc09254c988e2102aa63c6c104c9531623884029f6305ac0654f9f8b0a1f2c4184f958b660f144224f8f9f3e3e3c7c986071f293e7e7cf860b0c1e3ec27cfcfa10c123e7aa61c47902da01c2a60c7d7069a035447b549789ee309e023840a9847525c61386771845069e17882f7034d46ee04d8031022a46ec0334c7798ee32542528c7298ef128c2538c76a97f05941cb54a98b3a4d82383c0dd03550a3606194a881bf08ac14640db81be036c01646ff8dfe10ec38354bda93a3b32a5dc2a3054e0cdaa5bc8b9128550dea5b82b11c82023ca1b54b988ce181c21583f8a96f0ac40439436a96b1fe41d489b912020da2a59cf55011e3c1aa58c7e50fbe14e2a57d437226344d489854ad85ea07dc85154ab8cba1082a54c7d30619529e72b808f1d755296a528f6b08ba3d6aa52c46908c6420aa51c4e121455286442878ca93f01342458078a93b10ac2148ecaa26b023c89a4f9b810e3e6aa4dd08102f63e6aa43c03928ad) (ReplayFast.packedGroup 6 0x9567208169884a59dcb48400f801e36846c780fd812e360a007c765077a5a547208eeb001e3afc1f88ed91d3a03f489e93ad097e05a474482551dca04bc77284c71ce60fc489e82790c1e059c5ab881d16ba1f2431f879d106105a625f819b0ab6444473984c71dca177c9fb40fd9db23bacaa98ee502d23a249a28e7301fa059c91481f123f2548412e954ca68b04bc2a28061007e119c1f180390136131c25885fb03e248341108eed05f21b4c2449393017505a6233819b0ab6444473993a71dca12c42fd855b02aa48b4090836f014a088c92f400f9d7e0fc400795431db244f474e8ee71d1200ec9d6860f04f2121cb4684bf1dda12749a282a921f63b942e7812f0dca00f42a3817502ce05a45ab896f2c4a4d629a2cee71d12151c030846707c658ec73988b9098e110c77286d10552232e23c816d268905a645a88cb00224daa007c46707c648344a6800f1d3a3b9c7448eed00c205d42a386d311f624ec4b088bd2c7605a477285cf025e58cc94f881506ca5a761848167073105a623c81692451003e76c8e9d1dce3bb4007814f1ce5003e369803f08ce00e49d38ee50a86173c95584c7096204e400785790bf625940f888a104420be405d53a7807e4e9a0a7c14f25595a6e030854725d15a660308547278f0f8c9e3569783e2400a955d59b0a86173c09c84c725555a561de84252d215a4ea41893c84ab177c23c854f02da163a111c25504455a460ce951f812e3af20abc47902ae15542ca500386e609b21dec76500ae59dc720939b1dd6125c2118057083613d4a8f83e308ce0ef4810906d20e61b4c2469543200601840ba8547088625c42ea85a6877b0ef4773568980c25a221dec4970846015c20e86550836547c2848503077a3bb4aa1968cad1f01842a392e927315a3624686d308ce0f8c7578e890bde58e44c9568b920621eab44c54711f94b6609c92d8ad0f02840a8948aa5b3131c96c56858aaa048ab1cc0612c7159de3b284970846015c20d90352736142498182a513a6550c0d243bd80ae0fac01f81f1077a00b492a825d043a086431583070f5202ac3749676acfb0dcc1cb43bd80ae0fac01f81f1077a00b2b3bc03f03e2493412e837b043a18ac3d450698c1e09e438050359c76025c71b4c43acfa17ba3b2c765092e5a041f8842b206a025c834476588460fc4b3f8057083a59dc72091af0c76099477493751d7e3abc30387650486310cb41877ca35f00fc0f8920d235e17c485b86370fa20862b41c2a9260559de2159676877b42d4136811b877a046c0d2567facfe5a0677484271db159fe21584251dbd59deb3b80971d8959f6394967b928e264ab3cd4a30b1e20b485154a38b26528c2c856779d3a10ac75153759dd610ac77e4ffd8aaa4dd27dac29b01020edc17349ad935a3ed409b813d1ff93ed64d68fb51f794dc610b9370aceb086c1c582eaa4bf006c92f45b78b6e1082b39c469006a04d4b379671a1d6019a9dec053277959be2a281350af559b6184966b82ba59a61ed839aaccf112422b8714a5e74bcc198966580aa49eab31c05713a6063493d56618fc61f9402b8420acbf061c09156538ef2189c12d93e504360bc4b29565d8536064403d565b8a8a150c7465659a5fa48e49645657890611fc7715653a5ea594c14b829b25e259561ee825f05d5594e03f808105ca014c0c890acaca311fc2408edc81cf0a7cb0894350db212743ba874501ce593e3d08842ac9b20bc388564b9cd23a7c8dcd2fd23724a6ab24c5d71d3d591e3ad8ea6ac8b1b7c389419d884a3a6a07ec053033a141c04f80fd01d5590e4178590ac831f8c21050358856109481a532988ee4ca2b1fceef28f63b6aaf6c4452bd958f62418757095158ee7398e8927323b9ab1cc54711f558de73996211d1158d63bc94f4ac0f0964b0356338af640462a28543202158c62a38175022558be36f829304e158b636f82932a0958ae17882f3073158a617b82f30249589e03e819724f5589641985a8a48b05340c39245222d588605081512c41588e050962180860c24067561f8abe4c4ab0ec221070a1c5aaeec6df2bb9586e013811eac33010c18494d6ac2f1124b0ac4570e2d4de69bc8594ac27140c3d456118936064c040560f803e00ac10c560da7de077ab05c49b0105582641a8d20ac0f0c0c10d5605888a114438b53878f221e7431e52f1a3b64bc2073c29f093a1b649c391f30e8a0b94173808101ce0f141ab90c2ac071f940748336a7cb1f8c9f25601906a326aaffc2e505ce0d5c133532b8dbe09ccaf7932aabfb0e0413955fb928a12a28e7c477105e05948e755f98262043a93ac48d24e957de21595c8abeb571c1fc55f38c921d5441a8d60abe317ecabec8150e215356184821aa1c700ec8714207886a081a95ec03925794aa623592a8a3cb01848f2473da3161cf2a4ac7bf2af951f6237947c936f151c4db51bb826246eaa41c46129055036241940ca5ab00ec96a5381825e4e029d0c49327411cd62498734a57f110495f46f188821bc204ec3e5013927663a989d8a15f1ed485754138f5e5352611d49518454e1e14f9412a60300ec98045ef88ce4e1a1f3c3e70bdd12c601c84b0936b0bb44da48af845622baabdc66f2af555b61a0956caa1319d4a8454ab892a52aaa38c47928e14f2602293c8a75b119c9d6542d8682)))) (q (q (ReplayFast.packedGroup 6 0x178ca07c15d03c14ade3598436a3f31dac9f08e450a7e24f490a8e4b2d5e38d40c3814b2ba943de22e92fd123e250429f8e4529da38fc23f85d7095114fe2409410877b000c29f8103077914fe724876b1ada35c422e800307c638cc01c90f71c8a120429f802100aa496471a80610a8e47e49f794351c96520c49e92138ba212a28fcc53f00aa014c0018e491c6600e487b8e450bca1dac6b68d7123f2476c19b81e7286a0ee4725877f0ba2503a8fcc0031c9238cc01c90f71c8a14fc01092591c6a151c03080571c7e12043b583e323f2392cb5994831c8e246c9095259830e519a909c25d007211741fc85fb249147e602b8e3f0096008c722848108ba12749228e350a8e026c8fc891b123e43444938941082612a42ce8117055249628fcc023003200e4724845d29720fe472385fb04ba0c0c10f453f80063924719803921ee39142f28d6d1ae2485472586d3242614fc08380ff24a914fe00185e51c66392401c90f71c8a485472586d3242614fc8fc816503c147e66b68d71031a495229fc0030bca38cc724803921ee391490a8e4b0da6484c14191f91c8e1dac191832104ba1fbcaab9487256e12fc219853eaaaf248c4d49274a56f39240018e45242a00e48fc8e470bca1174a4383f9097e17ec29c850b0f4619ac3bf86c6a427120422e83e300fe01ec0b881871c6a01842a3809b2c72110c48d88b9290e044425f812924fd47e6240845d07c652e448d92151c961b4cb5996391c7e53bc71a50f78bca35b46b8845d0936064c8f1854f2b0e170c27a85051c7e11fc9f096110032008c02580550786104c19b93ef125243dc0f3891d069e5ae20a7c15d07b20c140f485210195003e2e584812b8d000e007814f0006555a8d7c15512f1232e23383f921fa1c123b2c3750f5104561b2811488fb1b4c24488fa87eb1b4c244893080073afc74e8eeb07e20fd448d876500763abc4658eed0da6000c23e91ae800700ec01c8e730006119c1f1921311f63b9c2a190fb1dc9232e01d96d88ecb0fd4491899b1d7e3bac1f891f908fa232c77691af0ec9232e4658eeaa3f30fd4491891b1dd6119c75f83e32c6e3bb436992b723f23b9a95bc99b0eca3bb423383e32d3a3ba4ad192b6ad3b126cb5996b12da63b62b1bc3f512463bac75f88cba41a232a1facebf1dd60fc48738eaf07ea11f4b6c8eed235f12342448ee7235e3b621faceeb08ce3a741fa83f9273e17ecb6243f5a1ce3abc01f846707c6000c00280391ce6484c773920d03e23bb487d86d30ea63b94184854326fa088449d89930bf622f41fa86fd097e15d49b59636a42700e4739800500063abc01f846707c6484c9028ee51d121514097920d03e23bb4369875311f624ec1848993117a088408a85fb06ca1bf440a969cad373b9c744969b2c755b1625f8eeb21ce3abcaa98ee525fa5b1473956d9a41a3abaaabc14f1c814d661dc8844a06b135cb7343bd89c60ef20a7c00f206a5b64b7696ef08ba0f8c74b8ec90ea2120c36995571d864d6449e96391d0611749ac893f123a439c75496f11d824e940a78e6cade3439cb7955578da6120c3a896f11d82153caab96f3aaa63aa2aabc47908ba439c3078923123e266c4a086fd095220542e49556ade3120c3a8845d07c61764254893f127a2474b5792fd1d06481473656efad065b6474b96ed08ba3af423f920d1d52439c48f89412dde3b0c3b39358ad4300f4b5056efa1ce247c4a0845d2dde3b042ec876709515bbe24e84790a9e0aa4912802500fd51d6a3a8920addb5b6476356eba69a1ea2b74c66108415b9e051934eadcb05c42d456e3a4aa09ba8d7c0570a0a4e6c8d784208a9337ac6f485491f795b86219841a8e6b0fac39a56df909233dab6cc0971d4a1dacb6c8e952d4a1b443698ea72dbb0aa4b6dc49d27734ee403f56d99d4a11741f195531d3e483475396d925fa5b5c73456d98da6120c3b589231236247c4d48941095217242e58ea109365abc73f855b03360204395c72b0b855abe03096aeadaf00fcb5056d58b963a82b69c6432da3015cb67c505084124de256893729a55b3636987028e5720cc141872aad9700fc8f756c5807e5b12b64c12f02295b1e2fd83f48e6b1cd4a0b56c582ce0c24b61c0cf004e0882b60c04b00fd49862f592610c995afe228807ead7b09741819547043600bc99156bb92fe261c4d756b9a646087ab5bc49d0fc21f8c15486e50e915ad60cd89d2ad671924b58c6070ea61b4c23383f924de264449182b324b55abe2a29482ad5b05c4b2c5693ad2612a2b55c6d32d495aa6491899b0dfd4b7e03092dea1c7183c87156a78c1e5892b52c03b0c1e09e493756a380764bfab50c16700d15a7e04f948aad2b054409256918da658e2b3bc1f12a4159863248d1cac6700b404f92548a97345c32495311a39046e03f844d08a2126c016827500f6038c08d41538a96054ab12c6d324dd4e9e25f83f4a6b312042e984a8a68b05c41b28116877b0c247d8400f801e05a46d28255884a36720b4c4972cc1003e0b48da104aa05a4007891b1246266c1de8ebf1dd64d143b288cb93363abc307827926b20aa437288caa727066c0405359a5863b929a2ceeb08ce0f8c90692b79db23bb436984892a863a24aa98061256e3b92923c49b0336491a8fcd6392a863a22888c3f30af91d9675785ef1dd9) (q (ReplayFast.packedGroup 6 0x141ca424417800611a41f18417084610ac212940f1d7a3b1c7628057092e10744d595a50c863b0c76487510da6152cb734995aa9a0c0c1ec81070fde4b2a2b3c7c90c7d14e624196c4882f503c76387670006503cb768ec708d200d41f18d931b1e105c29c8ec90da6159c13e8ea903e25a2474194ed13a64c0c761818d24aa5a6448d94b92d7a3b122b3c5391d921b4c02b8469006a0f8c8d88ec52b4643dc76186430a97274c9818187050656bc7414539ab4a3b1490680352972247c4a08925112611a48d8843d2de212a220bd40f1b1e364c00196ed1d8e11a41f18ebd0a963b1429c8ec90da6159c13e8ea92d123a0c20b891b2d5e5a647608ec30bca059424d81932c224ef4a9f81e4882f000ca0796ed1d8e3af42a58ec50a723b242b3827d1d52019423480352a020fe425f85fb2c3239b42638ec10bca05943bf8ba124fe2e1c2e88ec30326105a2b3c6d308fe11a401a805d07c649bc3078ea90ace5404491891b124a247c4cd847d11262504381854100ce12a440a85710252172476085910b26138c2228e6d248a04c474145678da611fc02e84bf132a019c86688891116205423e893f0ace12a476085c92db1265625f805d0252265449f84a90b9215bc760927f248a3a0c0988e6d02064a9a4cac129132a49c43818ec1102a1df62f285908a734834a1a8d8f093a364c15592f127de11fc23480350efa540487384bf0a723aa23bec925123e224c4a0806709521df42eb8ec08a7350d46c98d8f093a0aac97887ef27de11fc23480352c46019c444888b124e24fc25485c90a7213d4209804b27c21744761562382521df476091b9026a39b4b118e828efb04a42f296ee8a97503c75e847f00065bb47638469006a0fc43368607297210dc492891f1126250425496f11d921df42a556f19b1e364c24e943505564fbc97896f1241b09f49068ea8ade3172403381292ddf0f640f456eda81e000cb73c0931d2d5b660b28590ada71ba41375689830e4802b2fc34f066d46c63b191b0a81f0254001521189ea14d2007c7ef0a79000e0078ebf2422000ca07800f2cbe5a2295ec545257956be03085472b5d597e90f81612a464ab400c93e12cbd5a3601f9522acbf3bb4b468ee6a4234844b2f56b3860a032aad8c4450b25487ead8921ead331234b1c5689801e3baab2fc0032a46503aaa0c49b0326020aa07c00f1c814dd6081940ea40353f41b9814b08ae048a621c3732cbd105e2f191e30a9e059428e850f0b86078c2c883d322550ef63f786cc801f000c1f1845d077a003c211842b084a105c90080192b624f847628ebd1d8e3a0c76190f72b4a4c0c03084810a8e190c76482831885480690f92011d063b1475e8ec71d82018402b84972b4a53b4981841d2cb63b24b5982830c86310e3a885ef8da623f220bd6b1084a108c22e83e32a46006400f803f007a56c49f096b3082e1dac9ba8497260610741418643188649b4b44965b0b9655044b789952d323a4c2f78e80ad33258c1f1806112e624c43698e7c98873bec75986d318854dd676e8ee31d0e5a647564417ad625acc9f08425084611741f18f011d224dd47708db11b6639ec77c875f00c2151c87b865b0caa125c4e993030836190c8ed8171031a0a0c28181070fde23f436884171de6172c2c0c97312d64b2220bc4790bca058ca5184590b02105ab62c6d30e515a2677a8e8b0da65a228f4d1e90dfd27360b889ccad4f1d44b5354878da6521ab5cd2fd12ce25cab55c17113a556c600c801b030e0524ad8525b80fa0084063834f03bd25ce2a284c7026615e2007c003077a11741f1800f12e63b1cb598ec90da6496c00c803f27c23aa476190e7123658e4b1bd5431d05496e3a8845d07c6487c9008e831d825abc48d893d25fa12a429f8e6d0b923b0c081815b032607824b9c49d24b63b04a918019007a01f47368171030e5964741400f88ba25cc00796370ed65aaab59c4830902595ca768efaac6f3b844e98171030e49b47488ef32cb258da007c97308ba5acc3b5920d05524854b08930300323b74756920121ce003c76d56b3ad063b824b9c45d12e61dacb5896abaa46006401f803d27c25aac93696b30a7e24fc48e90e725fa39aab55ceb32d563beab59cef52d563ac2b58d2150032548ab4ec7e50fc21702a2bc2ab286a1274178834f25e125ce23f845d12e6515c780875f24da3bcc29f893f123a4bf4b1bce7b2bab00f4a9154579b6636c422e943505564fbc92d8ef30b96515c49f87710951515e48e92fd1cf600f40ad920d242a3adc010803b019212fca2b525ba402484600c921492e736c46d98ef9032648442f196111de625cc780849b277a555c0f0815b2a1e39ea4b9c2a92c210ef600183f1077a3924b1b84811c761dacaea842307e258dcb4e8057092e107432196b11c86392c2e585430da64c0caa0828324b625cab58c49700ae1074321876b08ba0f8c72586d32606491414196891c695a761f89124ac6f108c892805713563912aeac3f12d064492aabc10724a90ef61de8e3aaa97192434c5545830e5512a43d55b21cd519e081941182ba4a9e18480caa3f3260430950f7892e4a9a1dece490ed60ef471c96a50da21b4cb6e8e4a877b39243b5845d00060f8c1de8e4321ee38cc8fc80212822391429f893d241a392cb57954b1c69504600181030326) (ReplayFast.packedGroup 6 0x362c7d98ead1d023e3c7c48eb12dda5abc4c94f8982060574ad784e31f123ec40fb86e71f230e141394f8f84fa362c6c4842308d201741f185fb07e61bec7bf8f891d62175ca244f89820605742f295af09c620b441396130a6d3dfe32a934c9bbb3dfc6ee8f929eff394c378c25b2ced045601a84691efe181c1fc892313361bc47c7811501123e0eb7c876121dd1bc67bf81152e0a3e3c7c881f12b82561401a84690c0e0fe4044892313363e0c0b28eed0e9a39cc3788ee49f071bac3bd803508d2181c1fc892313363e243a68f832d3d3e260448eec9f070f6c40a96692dbe0e5a7bfcf912ba604526efd2b925f936b66d78dad066d1bc6234881d027a1bc208acddf2e1a1d8401a84690c0e0fe448d90d11246266cb828f8f1f221bac08a881d1efe05947d44f7f902a56141ed9669072e45ac1b9877b1efe2dec4308bb4822b56140f886fd2d3e11043688f891f0609cc098809b0229377eb868761006a11a430383f91246266c7c78f9107b61bac0f895852b82377c3bd8815103a39740b294bf2cd25b7e1ba916b1082358c43096deae23094cb87c28f05c15c367c88e60ae0b3e3c184815d2cd20f6c1c888070dd60f6cb0c87c9223e20c2b7ac6d30e9e1bf2b4fc6d30e9a1bf26efc7672e0a1bf26eecddd1bbe07c4b3b815d0612570412c825301f65a7c19b4c67902a319cb869668addb3ae475886d3103a1bf2871c7e10e813e3e7c890e31f1d574e0448ee8a1c75bb423495d301120f6c757829524d20b840f590e2addb574caec8089006a1bac1f8863b2c4a429c3b0877b193959ae2a18576abb3183c3038eb49f67513422995d89f1f3e4437583f1006a11a47c783f9124624944cd88932dda0f6cb3596f500ce5c3c3a586eb07e23e3c7d9570f82520f6c37f8815072e0dcc7bfcf8702623dfab7ad6ed2de91bc637886fcacd75bb437583f11f223e3c31d96f507b600d423483f91246266c7c8966b0e963ece17382950ec258947d9566b87b6319c37f88152cd65c368b58861193d5bb67c8803508d21bac1f88f8f07f2247c4a08923133618ec1ed87672dda319c37f88670e0210f42545701804e0074067556183e24474136844b070a16527e6c5e52db13e467e68f912ac2574e13e9702aac33e447e695d32e0e1ddc3a5825b01123bb4369803508d201741f180652d0a3b94263881d25fa248c48d892113364df445186fd1dce17ecab056f385e20bcc1c84fcd9f9a3e4401a80892e125c02871c24121c53f3612d8f912ba63f340448faaaba7022412d85e507b605948fa82e103ca0f046d08da5051e4fba7d5ce7323723b927c8cfab2dda3e427d6c7772ba53e467d580352de63e4430796251f5a5c263bb96ff852a51a2b79cfab006a1d9cb7987772e0a49bc3078e52ade73eac3b380351ca6183c93783db05ce0a54b8256a98c1e5aa48734fab806a11a412d97092e0e1d2c3bb970d1bae3764b7f8fad03e20f6cae082e105060a3c9f796f30bf60fe4491899b13521bf493a881d1f563ea42f191f4ade759dc7bf83db05c200d4234805d07c6581cb798fa900ca4bf4263891b12424df445195611f555bce14783db0bca5bcab86c25b2cee0f6c1708e651aea35e4726828f0522543c9f78e5d0bca47d2b84d7092e0e1d2c3bb825b006a11a4b82926f0bf60f6cb0382e124be086c14182f11cca35e472691b91cba05942f281e903ca5bc41e0833704765c2c40a96d90a5614a4365570ba19a1c0c09889931c9e251cadf92751cbd5c2612d97070e961ddc01a970524de17eca6a570784b65bf2b82c6d31cc95b363a796ccae0702247575561a4be086cadf82f92ac23a22b80ceaf1dda183cb12c74f2c495bfe36995851f595bf61ed82eaadf7062c0a5837324595bc6b7881e8adf31b4cac28eecadef4d4c4d556f584fa3e42b79cdd71bb20a448fa8165066e5bc606e81e49f131b4436994fd1f114a860f895c12cee040c0ae92a104b2094c0f180e3066d5bb613e8e52adb710ac730456b80ba248c48d8925133623ec44987050ad6019ab62c2f3240d5af636987510e055a2636987510e01587eb0f8126ad0f062c9004fcd808654840ae830902063f32b42d6771ce558e60b8949eac47141424985beab6318ac3e6821aa553125432c959c8ddf00d409e84c725521bbc94d519789c2465a377c441111e43a4446891f08ce1bba929c81d24a5555e2aa81590b2551f61849686a39b4734b1e52b38ea25892906c1312d32516a87bc6590e8143ce1b98ffc932b07c424b805721ee10cc32d841b0a12265220bc6d30e9a43ba001c4171d7e105c001846900ba0f8c906927129da274c9818eeb1dce061c141827b1d12151c95986d30ea61234b4c8931132626848795389829a5a12879d0f300ae3ba487b95a30c864e2477352b380ae4854776520d882e000c234803500ba0f8c906827b290a49c476c8eed0da61d4caa68993111251f403388150252555c73995af25663b92ad7c5e509c61642aabc129253604c47728e890bca49142aa95b0aa9b12243698da11b4a251c23e85410e563b9c9be96991dca3a242f2818724b202940a6802103c2555c03d472b8936064c2f1872b2c2154fe0af8590a90b0aa437296daa81f04f4965c81d219948860219220a54f121cb1c527181223a72906c4171dd546c617880cc970f183c30390548a97))) (q (ReplayFast.packedGroup 6 0x36842b4d6110536178c0c9969d27c2015424d894c87bb1d3c3698115006a11a421283dd082e15a44c988892d12019c30781291d5a362c6c4931d1d6115a621283e3128e5a6493a82832606095476d8d9b12ea3a1a1eec483084a1d3c3698423022a00d4234805d07c60f74b1f881d2d9a43344c98997128e520c48f85410ad21cac9d68eb287bb109408a85e507ba36a46d58edd02ca4c521eec42527c2568c24d9611277a015412a8d9b05360cdc9f783dc9c53232c08a827d1c524ceca2984171d6538a621292951d59232e08a88cb1c0b096c6334cef869653624bac5e524f925369f792f107bb0f749fe48cb822a00d423488cb103a25348dc92a112ea439cb5489250ece224c85b80671fe238ac09a8fb3202925d608a88cb129a4a847c98eb8929b232c40e811508d201741f1827d2c021b4ca298eb30b9a150c9be92e9127a2584263940d2cde3f4c7028fb32001232e08a86eb006a0fc44ba95472c02253414f849d0eee50d47d886d10dc21b8c42187410fc64c443cb863f1c52183c465926f10ca212c1ed8cee9c5325347c98114929b25d4b0095472892045401a8469129a3ae48738925123e224c4a080671df638a43b392129c53427c7148e2b0bca4a0493e8ff102624052b00c11504fa3e2475c4975a892045401a846907c61c6c369874f2a8e25344ba96250c1e3acc8c092131b163ac46c4893d0bca49f4b4c8e80a30341447018e050bca4a0493e8fd3241a40024bad4490e36551c4a6874f0da619b408a81ad056200d4234827d1d6620d499d92130ba224fc4a2891d135225d41fc92750c1a1bec439887107420d1c8c087e8a67741447018e0518ce17941ed816504ae097c99d5547822a514e1499610a8934a5408a52e9806a11a4a7b939ea543207401a846900ba0f8c36996250e9e5b3430790cd1326266c094813526fa2514759940d12f240028d5c293223944a61ed82e09f630a7cb08943529223ec43a250b7a3e6008c14f96b72d8a4c427d8d64f26213e4e6c58d8926213e268f98c9d804649a2633c3db170f0a4c17048f38316588a466c8eb23551d961cb88f307211bbe24788fa882f12347d84209903a5b3208ac4172b0a3e4c64e8ee90ec23abc5c386eb07e218ec20b8765022a00d423483db04124eb449189251336224c37f80670252319a104cee90ec236846d29681084600d423484bf216e1bfc4cb899d119a224c0338129041239cc3778ee50bca3f347c4865d2699082625f8103019608248b58695193d43be0f59268a16f205440e8fcd1dc93e4eb848416993b327404496db022932760448115084a105c649d2a91cb1105e8778eed022a43bc649874f0dd61dec369876508463ba4b408607082e0f6c64e89932dfa0b9c4a390b7050649d49588ee69927045464990ef1cb61b4c3b28423006a11a412d874f07b63e4c2fd87012dfa0b844c9899d0d3a0a0c44a8947112649d40338ee70252178c95881e52c723b627c9cc9321de096ca6a8e7321de00d43b286d30e9e503c7728f93192543be8538115084a324c3b28423006a11a402e83e322525a244c98997133a520c48f889307f6019c04484bf0ad204a472c8d791aea5b6c72e90ef0bca186c7c48590a25304542128c930eca00d423485fb22520224b6d5129811243be12d87511cb243bc36983db29aa0b8492f8e4d05065c2a877cd751af2207472e85e521de059472f873d0ba2580205ec921114602f2853c0891cc9324e3b281150dd60fc4649877b0c7644a45c38c9d0e9e1d84853512988561d9c37583f10c7632743078eb499271d9401a846900ba0f8c6498eaf1dda396c30786d30e9e12443808993132e267447d891f11264eb403384bf025215a477285e5280604a41ed9453223e3a240988e72992719b43b2811508460ac401a846900ba0f8c25180891ca6399430796891326265c4ce9483123e224c9d680670ad239742f28c7719221ad4358869d17f2325c64982290f6245ea6eec63f0d951d9608a8765085609f46ee95851d5d377608a876508560f6c303866d04fa108c375877b1d5e5a047768da51b4207c43a695c129d25c449a98337135614247738845083e20d497b8d5a8ecb09f43b297092b0a3ad23b2cddd0eca3e3e77480891cc11d967c7811508d201741f187651cb63bb4b7c8e7309223e4c77284c7103a04f47d88ee72d0e3a242a2844321d215f27c9cda11b4a07c4ae083db02ca1794b8893ef03d11d967c78115084a44a40f895c104b60454211846907c63e4c95092e90eca02247328e5f1cba120c7d8476587b60594b798764a5d31f943f18d791b6e35ec6d58419090a1b4c95c845129fa35fa95cc05d0a8e4ba499650ef8bca4e6c24985050a9e008c87785bf832a16fa950d39b2562006402c805b0fc60864aa382f1066d43be00c954726a53ec640e86d308d201741f185cd0a864df49f5899307e65bd27c9c61b1efd3e3e13e97031ca51d962f2816507b63e24b348fcd072e1f4c26987649f13209c41690a30f52134c281927f097a008420d4ddd822a09f46ee815d07b6108c3758f8f1d6a0c24b36839105e6201c7c984251dbe36bcb0c8f890f9220c27c9c30902ba0f6cb408e2702064a847cf80ca9f1f05747c7825b06125484013810329153e3e08a827d1d5e3ae4242874f0da609f4211846907e20f8c757913d1b12) (q (ReplayFast.packedGroup 6 0x381449295d29f5712fc93f4e059cc224968b7892524de38149258faa9c0b02249258e04a4df45bc3bc892508d24a849378089010a01946d08da51d3a59541ed924b05d60b9c772825705224bf426383371236248486890e92566185c3119563265659a41c9814b26f30d948ec8e88a65736946d08815104a15f43d485450a86029c74495bf1dcd4ace3bc911b27f61c4440a857d0afe488c2a285c91dce4acc744526fa4de396a959c18b2b0d4a963bc825b0c4e59d4b1a526fa28e11a492583db1cba4bf448f8fad128249ba950c92520822494726523386e654ba7d4c55502ca0dcca5f8125104e20b401380a9246609ca5a7c6df2565249649295d3169d3e3e0428ea2924b2d3c4ba932b22de1de47c78469006a3ea46d08da51dca4a842fd892507f14a863bc87111dca040c40a8da51b421de40ae83db254a512417382eb0b920f04b3992a11d114a960ae83db27f6078c95285c92ce63a2299dc433273d4cbe2eb85d11ddd4cae5a7932b12eb02244ba532ba64645ba7d4c089169d3e1e0448da49bb30fe42fd96449baf1c44415932e969f398499d8f8f22de4de49958fa91bae3764081877902ba0f6ca2481df05d60b9c2e483c125423e1c09a967316b221945a7532b82063e3c8b793790ef211a401a8e5d2656019c446888f123e43a41fc83f70bf612fc9fe8e5f27ce393c38888150bae59baa24c15d07b607a2995cd751af21de499553fd8a86172c8b78f8f08d200d42fd93fd00ce223c874957d0af54ff609481350196393c05093fb0e220e14b4a53c1916203ca9cfc5e32b1d4de6991933ba28e396a991c4e302be1794b214925924a224c0338129026a4c8c744532b825204d4727932387b6028417595c525414c7622b8594a5d3010c12d862723dd45be08791b122dd4ace1b9871510564caa950c257215a03ecaf0527d870a033a8e0c2912b793e3e7c780850126396a8c0d3fb0aba468a7c7d1811f1d46e641784770e2d46068c0927d237247040448e9ca3831de401a846907f2246c868889502ba0f6cb7982eb05ce095c1418065011236948e08ee51f5a3ecc1488eed1d1203ec248854503be05c4a938078a4fb00d423483f9123e250449090e9123643448b780651ca21de41ed82eb04ae0b9c0ae96f31f5a0a44925927d1bb23ea47d980fb1d12077c0f4854502e2172494f857b06ca20541cb527d9cba49bea068e64a4971de4903c6df2abd47063bc815d07b65bcc85b955f105e11dc311845726f1460623480350bf6460403291b90ef21c449fd90b7102a02246d08e9d1dca36940ae83db289a0bac1738e8904ae0a442a290ad01f65bc487885c9097e4f042bd51b9821e46c60448eeaa0df41bc74f51818bf611a48b787790e224fec85b88151cb6397472885d7289a0f6c7278fad2cde39948748943281945be0878e62a2371de497a50f18dbe032c1c28273004e43c288bc4910a8e05eca3950f1803a032285bc7792c99423e8b780f89f070a647c1501585ee46c2805c13700cd40063f187df0d993ec617882f504313e4e37290f09f070a7419b4e2982b25542702ce5d237239326cdd0ad05c91bc61b9950504da115ca9646ab85e2597a0ccc295240d043e08a803508d2043c0cc8e9d1dd2181c1fc89231236266c49380851cb6105c7d88f831d5d105e13e8eaf2b0a0a4c94a911d1dda3b6422896c124c906660878199022a00d430684170126451c7c48ea68333045401a81990c1a52e448d89270112024c72882932b0a4474753845109064c0c03f8e9b00964702306c0931d45066613e811501263a520cbc2952495043e08a803508d20f8c6cd8e051d3a043c7148ee71f623abc12d96f91f26065c85a8ed9090e1bc47d58e732d3604dc033888d123e0fe42fd815924be445a0cbcf931c0a045474e810f1f623abc7148da11b4a366c01a84690de23eac739813700ce222444690d1123e58ec1fc8197033217ec306825b0cda0ac4b03815924922d445a68b35066e089c8bd911b0d562d6a378ce05022a3a740878fb10de23aba7d8c03508d2439c492889300ce04b409d81371d123b948798e729c53366c24d8f9301023e4c7028d9b022a3a740878e291d5e096c01a846903363a240968067111a247c1fc939f0bf612fc88e81f104da47bc10d84570706010cab08faa9f270a4c6cd4e29806a11a487389251126019c094812d12f23a22087ce05022a3a746cd827d1d5e096cb42829303e209b409b836504b65a1414996971d12026c88e8451247600d4234810f116e247c1fc85fb1c51388ea2684572a0938160498d9b1c0a045474d8e2308fe561424e81151d2a439c48d91f3124e012c20a86432b39388e08a8ea71b3600d471192b30bf6183c74a8e2b84b638a6149911d24925afa711c09304fa045474a825b052644740f8845104da01fc170801906fa0862702d2951b3536a648e93229b37366c08a91469b3704546c4ce5b12eb021474e494d8112394a465c14b03bd1cae17982f504e9105e36986070e9a49ba12ac29305cd045612a81150dd63e241eec77b28d5095608a83dd04aa3bb46d08da5262109561ee88cb022a4a542128ee304aa366c98843dd87ba381408a43dd8e9e1b4c4658115006a11a402e83e31c520f743958ee7082e460430787011326251cb4c927505064c0caa68e231c42402c4ba908e8e57) (ReplayFast.packedGroup 6 0x309c310829303e24474b4b95c102361144010805301021c8c0d2504f8852118c02e8489052607c45b2811b1cfe012c82749919b0639a46c3846325f603442398633097e108c9528ea309be4b7474f96490e2e04f40b7d63d102a4f4a05cd0dd02de0fc405c856b9b4a15aa05cc16f0172264490b84250076391c2ee95c8a42f264405c816f084a117424492171c921d44873923b923e25042ee84a8a42f1094719950f2496390a4c8ce370173024c0b78425021e117401d83f1081a3a947349217086e3a8c30592d50c921d5cae496a31322002c2e489231236248443e892711461a5c99987e709ea14f429a80ed097e02e405b81fd0262592c73f923788ee553290bce69084a043c75287792c5e1b7cb1683652abe39fc74f92fd247247620b7c16f21bb3abc74a80931c71400e22f940c9e6f1544ae646358806102422586348c1b0a4c801443b82ea4e642a395a282df43740b7860d08763cdc6c38e691b0638dc74f846327b23a8c21496492c7a24fc45a962f2c5a0d948ec8e7ea14b1b7c98f4f378c1a024c6b88e331ada390c2ec845f27b2391c214963d127e22d4b17962d06ca476471a4dbd9c8a20cc71a849b0336171a5d9c01b269d10ee86e816f0c1a11cc2448bb31c6e38cc26f92a31c8e19243ab8429105e572c9c28e351c8a04ac0ba8547214a24f479b843b251d2ece86e816f0c1a11cc2448463012639a426f92a31d4610a441795cb270a39fc75081310a8e563c49f88b5138f475c1b2962e8c1b12241f2860d138e38dc7198e491c861b4c230829316ca38d403085452d1e24ec72288bd093648ec9644b6586e654141368451242d271e4e380330da61d4413e80931cd2503c74f460d89120f9438d84710c1a35c471b8e331c9235b4369846109be2d9441396252d1e391424d854f0bbe50cc91b94010a0254f25b2d3852b963914b478e348e474e149a7953c8c1b271c26f846300ba11c424483e50da61d4413e860d0252500c2ef872307ca1b4c238805d08c612243a881292806172409b81311d4239fc41a95cb102a5af44c9899b1272251c4a292750e4e12a4141840f084616ac2028171003201ea306c463006609f4033889113365a242fd860929fe18324e3c0931d491c8e0498e6882df437424483e50e3636946d08e9d1c8239cc02e8137138e3bac6de8ee508da4f647748649052658bcae986df2c5a4de41ba8027003a07dc3208e8902de22e496784e50f522d942a2934f08864be43918bb2a6f358bcb169378a7b311cc312877927b24a8e239843520ab18942014dbd9dd611cc74e8da11b4a36f426f882f20aa572c77493852c7622dc495933309ea58bcae986df06ea009c00e81f723724e4496790a30979415631290b69b7b11cc21184df1b7a10124e3ce9d1c8239cc09b805d07ca11bc13e900b111211f495189c720aa10d477452a39ce6390474e846f04fa402c44486d300ba3b949be85451dce4a8c74449c79ce63a7413e86d3026e137ca6285fb138d43767668e9912db024c71e456ba7763b342b5896d21b9330e3bc82932c5e574c0118cc300fd4db60ba85a8a1bb3a747758e411dca11a409d82932c5e574cb16836500463a2463a88b7123e01fc66193010ef23ba2661c2e7070257b263ad631253e3b9c0b8960a92db3b342b58eeb1c8211a401d840d0e36574c36f81f503ee46e4aaf866b0bf61d2c3bc84372d023ba431e86490fa2264463a81fd198515ae2b58eae90e70284b4a456b9d9a58fc74e93bb0c1e00ec23386d309120f94720805d04fa21cc772813b0ad6019c9d688911112266c86e847c90e73684271887302d60a4c03f80210032008c02a8053019257049b64873888a113c24d8ee704fa183c01d84670da605ac2ca858f102a172438289990e9e20d44b690cd038621ca9c1d383133908262358208ac7f3b34b1f8e9cac872074b7a563f9d5e4eec739860f0da6390413e8137138f1d3c4e3563986960922b12ce352c270a4c919c55502b248cab00d3312371402e018900aabf320d4aed554b88c601741f2827d0c1211f44c9968891a3234438053058a8e4c1496254e78936539a9b5c3e52a9658f2852d0d1124e42949b5554ba54e24f2947c5d3106a4a3a4bbc8bd12ed551e41a95a2a14b002c93250998852552a52bca570402298282ac6092a8d413e2a293aaa09b413c82a84272099413e212842b209d424e84c90a5084e424a84cc425085642629dec49b2779578601d96a69b7b0074ae94dbb9b7a36ec19b55d385264c5aad1c8b512de16a2947d28f0e4d567622e84651ecd3de624184811ef13cde25485dd24263cdaac7c76d2425232e0c388caaafb20d43ad85d12ac317946a65557905e11dcae585212a99554604d95f89c4f0e141c380c69bf337e40498e26aa9f1d5cb30554d905e555aaa3c27d0da61d344e3553d904e553a6eec7df0fc61e3c3cd8ddcaa5f176c84d4fc99f9204dc0968fb89ff704ec7f44fc99ff604c47e4552d82ba0c241c8552b89b6028c06452a186124a82837d06f027604b47454c259846348c68e867f18494a8602192a0a9b34ff492f53cda79a0492894d3fd2251520626984bca7fb09641298336a65706241b79388a5670a44a9e52a187f20fdc2fd84bf2d852d3ea408b4f0e2549be0a5967c9c0b4bf449090e91146131cb2c809b12e605c4a9580b6924b))))) (q (q (q (ReplayFast.packedGroup 6 0x3ba4324935f09ce3bac20284090e9a111422585fb00a209f48d58eae80a31b4c236805d09120f943808993128e11f4acd87290a8a3b9c14193931d11013e022804f1dd611ccac9404f809e09f49478eae809f1b4c8ef8ee5027611b402e83e526f218b475780330a01002600080b9009e01440498d711ada391c324875702a6390c2ec845f2c7a24fc4a2893d116a26a449392652666002400584f502de3924239962f2ba64bbc1b2802703de38d42a296c883df0dec0f784dd272107be1bd93d7272105be22f848907ca1b4c1fa96af0e4e165c2a08dbc82a735b46b8816f1c8e46f423884ed1ada35c4375815302d60a4c90b84570dce1654416863882a7118436991bd09da35b46b8804507d20a4c0f8911d0dd213dc0519035005a488472280550ba64dac0a98e3482df0ffc7244051812601449838e4880a312249198e4308be17641f28751095224f4b5793991c69013e00080b91c8236946d0816f1dd2013c772813b00a23bac23992ef0c3a18bc149962f2ba658b41b28375004e008c74487a918ea137445b892b266613d425e844f00fd014609d846d0c9202b424486d30ad61d3475796852c320a4c0f882410bf6388c13686991d120d948f2898c809f3ba46cf8da11b4636942b191bd0bf607bc757804f07fe3baa027c0330c92017424483e50da611bc13e874d0e02264c4cb899d124e251c23e895f1126499499987270e521a5c34c806700a2013c25783af0ff616841a5812d11fe15320f7cda11b4a49da0b7ce41000202e40b78ee5027607bc757856b260e3baa2b5c03308da01741f286d304fa1406033888908fa566c2a28ee72a3a3a220f7c62d26f105be91d80018ad6000430d816e800315ac0f78501012638f47238e4308ba1764b1e893f127a247449393012bd638e400094b925c239222b5c40d0c1a4494049856b04b602e405696848c1b14044b68501012607bc28080b90c1a38e472185d9007635b46b8845d0526388c71a80610a8a04bca2c84bf1bb239243bc962f0dbe0b9c1bf92169bb312241f294868c1b25b424483e50126117412d8e430bb24b847248751095224fc49e891d2d5e38d4a6a96210bf64e9a280ce410ad6140476641ef817218340f7861b1bb225b430d840d086e024c22e8e391c8e4c0401d86490eae182cae489231236172443e89270d2e4ccc27187e72421376605c81ef0c1a024c021840d086e1c6c72386490eae4efc68e92e10ef507be306840d27a61834049871b081a02e430691f103de11dc3bc84891c7a38e422e803b0bba1d6c254893f123a37620f7c4770ef2010c12d92d30c4e4f94b1a8fb108a2115422b86db043a497cad8932903de136c25e866b24c547c68f880931c9147c624483e5081a4a949e993f723e2043c13e8eaaa3e311843a886d31c7a38e4873860f1246246c48f96251336250403086fd0952520c40a85c90a8247c29fbc0931c7a578471c53d381264492306c0b9081a39042b58ecd254a18329dfc26b2a62190410e52a589c605ac95253998526388a9bcc04509ce10d420452a58086096c18492a49baf11cc02286250ef2102c26e8dd687ff11cc1f4816b105e477c27691bd07fe4d562278594a55718cc23992eea54b033c0139520a51f096c31694d4a4ef0c240b591df09da46f423880cb0c4214bcb3c523b817248ce21a91dea42f09bc1388027003a07d41b680cf01920c149aa50dd88d2567205cd3bb017142de22f8597127e14fa613c155267d18ae25f93f68c3710942148ed28ad715ac757416f881a5a0476640b982de02e472044178152520205cc16f0172103430d8e9d082e3b34306d6810a03043c9708eea882f39cc6d08da509120f9438d84171dca4a249ed862b1dd61884369846f21460a4c0f8826d223a18341ba969b0a0213da20bc0471dd236846d292e11dd6105c2118c270c420a4c0f8826d223a0dd422584e50809309e0238407089646aa20bc46d00ba309c8058417052607c4136969712520d9474488b523b1309e36983e51112309c9be8e2b89363b9a613c74d0da6192424483e5112222244d4892708fa4df439492650a8a3b9c141804b1d12066c041462b808e49da30dc16f017212241f2871b21ba11a46d28da11d3a309c85b8eeb0da638ac30d862b21460a4c88e86e90f521404919969a8a0311442ef8501280142de31390b6984f39cc234803500ba3b9426392a51dd61b4c9558ee7184e17ec1fd89231336590a613cda11b4a096c61350dd817205bc9458ecc984f581c924904e82df02e4244816f08ba109461390dd1c66391c01c86490eae4b8472486d30c0e52e4491899b135221f4b4f872710921a5a8e6c45d0bb2473497e50dd984e05bc212845d0172122471b8e3300724a9472487511c5617ec91d83f8a09f126c9df4c2782de02e40498425021e1c8e9708ea482df02e43918c27209e38f47198e47085205bc724846108521d5c71990dd0bba58f286ec6d30c9212241f2893f128a24f445a89a9124e1c9c93293331066002427a83f50a821684722849b0b7a171c2ef81710336390c9648e3482df391c6b68d710c664bec23984bf09be4b7472187170272176422f816ea09f1c8c05c928b1c79309e3918e36932311c49448047299217ec31086fd2146502a391c09301723a644c88ea525163a8c023904f1d3e11c46c18d8709be) (ReplayFast.packedGroup 6 0x24043fe488188c25a4a43dc88110f5593e27a8976ac67150c2e59632ac9722e495f8442a74711ac9d156438dc61162b1fc81d244516d62da873eac6704f42318031084a131ca2c562988d20fe2b12c4651c09588600e9268801f4fbc007560ba2be1d02ad0c2952b4108b6116802cabd7202441f55df845e0aba373c04703e24474b69844b0dce13dca4b87a90fa60882471c8e30515439624e90e49c0b04cc702517180b245c29f9c44b27e5038e8af83c5034606a492b80e30249574636f8270ab9b3b5476986091d5556c63d1879d0ac155d61a69574ab5f1e443ce863eab4703742d981a4ab3b1a34ac9c2011d694fee195831f04c14d8e0b3910ca6770fa49da9362a1834ed49fd45bf8a0a124c08185e3206a10cc9cd933b256214f427486550fde1ea49a985590b7d3ed636c8499263d23ce2f1855b11e525de96489772bbd11d60208fb508ea1264860554d813600e409891192a014ebe22490c187d24ebc1034fb588963ed2156c2ad2181552e25b84b5024955260b0910ca25f089c159912eaa3b089c15e824e84d71aa4135551785e20d4419b54f1876e07540d45343875244da64dc44f08a2204a647cbd3195a168c6454bcd979a32245e785a319352f366478bcd0b362f5a647c59d0b3e323a6b1ccf51ac64d0c67b54e1897e15da2c0c4650b0133d64198cf4a66b215499a4001835a0002953c3e5254d25ce2328972a9b71194b5c5271812a49c2a6ac0952dcd14fe22f853e897705a425d52bd88ca4af204ec5430139276624889d8a8631784a18521786b6485a4c6c161131947c63df91f08ffb0eac3fe40518aba01422b2c4630ac9521e37295d0896311942584df581fa37d2948c48d252121e6030887883f700dc0fd528d891a4a329d5c48d2a2d004624493aa800b00140085483901211622e3c5190b8d4256022810309ce4252a18c54f2861520624e82ab286a4bc229cc7510a7111f61f2847c8a9b185c2a6545f87f2259c2bd545b8082265a7dac6e3040d366e8f98053053e1ddc7da8d9aa63747cc02b931aa81b052488653b3923200644cb50d98da64ecc86c540b898e15faa00c73f231e495a9fbc4510e1d188631084e4a7cb01dc96453d78e6253c29bfc70b26fd381601c8e04a7a72074b3950ed827a43b494d5061a0c2422c3b79062a0c31da43b09060a773021c7be53a786fe09ca9ccc733078621021e0c3c10e0d416e13b827b20b54e2e9948ed4a6d70eec1394d69a686358c67cd3431ad133d667c8d63268633d267cc85110b2212c67c4d6990ca35a29a1c86b10aa4d0a67ac851109233d29a1c8611acd4cd6424885319d51d9618f83d307761d92994c27d04f64112980ced51e8e09e47a052d988ca4b62952d53304e5496e03e8081003208e407d925b25e11cde39b823b03dd105e2af8416a48f491cae54dd7a23e057c6eb838b2b5d4a3e2f8841ca4fb12643c18742a4ef1b7c3738638a4cb00649c7526386ca476292fc46d2cdd17de11b85f70ccd491e0b580a124fa3ff291dc1f12c65488606a950b29c1485e35887f0a4230bf49ff824ca3e30cfc0598300a3cb1f6c2f596baa3572ee45da8853174135468d591e519d221646a851e590ae21bc67d51ab90d621a44288ceca287010c18482209837306c5fc82b71815306e15e82c518a51b6e36d85f8981b01fc1e0807c8ffb1ff41b444bb892e598a072c4bb01ca02aa603cc0d05aa0b046034c0d981a0afc60d4e1181fa384285fc4bf0b89415617a82f304d91a5e023825b0d2d40360448d749bb3015c24b841c9baf057c08193349b631a646d84dbd82c24d0a661c4331985360e41796d89987196436642f785ea0bdc1f595488ad705342b54c758db211dca0b498d85e60bc44c6499788e618942188406931b0f6c1c8495f85ea0bcc99248b788e6189438740fd81fa22dc6ba808d1b0522de6c793bb1b06024c6b64723807e1c8a459c42522dd066617a82f303311fee21a90be8e47096c7d8469985ea0bcca2f469785ea0bc49c5461b88e610c482a460da28636522e9c4350c71168614f849d0db21dd43a145978ab6491a2b5c5552c511596236846920fd153631193288a0304b480644af9da210ac77b441781420ddcb4a43ff852642d21d7c047271d0dee45992c883df17d4332415382a6013c94a819d812638fa0b7c1391ead054e02792951db102e69ff82fc80a3140c20b404fa776000405c8e9d1c6e361c6c180511d46013c0a98e9502de3a9423992ef052658bcae986df2b7a0dd40fa939109ba485c1c1935729b505be01984290eae118c244827d2a9618242a09689133a266c449894500ce12a409485c90aca486474f4153809e000405c8153000202e46c18d87009e49dc74f80511d3a3a8c3ab83e505265864b3b96970bf6090473f90992d5e26320a9d2ab1d49013e0008e9d00a23a8c21487570c9238dc23180b9081a3a6421b8035009e3a54ae493010c161724491891b10fa249c34b93330fce13d4b2484e30a69013e000840d1d3a38dc74c804f0e4501460008e371d3a118c6c18d8701720f9420680511d324a3c6eb8e951d4a00cc13e92331d3e0a4c7118e7f20de5abca2d4051833a043c6618ea4809f0674087400988e64f22000d3bb01720004004804f085201440498e4680a34f24222844b05264ee2027c42323be01147208ee5009e)) (q (ReplayFast.packedGroup 6 0x14bc61282c5167a08c46e791091bbb08bca7d4cb7996e32fc2b78cba996f15d42b88cb69b9f10d411194af0006384c04a8dc68463098411782312cdd08b6615852f04160e241c583531a6601a408480bf0612310461282cd056e0b1459e8261045e531c1164c419d3e02447214c2b8a5e082c1c4838b188234cc0348dcf172230ac1a9810906123aa2615c38907163094699837d06a607e40ff8b3d293230aa6e7d6bd204534ce1a98d2d81820422620c52f041601541c4838b06a60bc47608c2517223b1c40e86f71a5a310421a87831a962edc2b78d329a5b000c30794af2d1a3aa2620ce0920ba175ca538d4b29021dfa617d07704fa47bc8234b919a5a2e4211ccc4103ea08e41364c2b84c208c4620422d94ee08b2612d6611856309464c4c2b8aea15c46404b3d985e30ac2b8856d167930be6178c3d0ade2d22607cd57056e0b1460d8b370ae2303a6abd05b1eea09e47a14d3190e6105c9894c4183ea54dc1394c2b98562cfa612c56f19092e76229802c8d9f1b3c86186c48caf40ac09b8fe284170e2c1c4820b03ba149469891ab00aa0df41a982f1021214bc05f830906163ff487d85310a32177cb448f2b0cae0f7c19783b9076a02046128c410f0630845ce4c418d9e1b2c329877e984b428c6ab465785e20d4c10581dd07160e242928d310a5e042405f8309237a43ec29885190bbe0df47fe96891e560c2c8d5805507a2309436786cb1bba508c35582370cae114c6ab4c2587160e2410581dd0a4a34c41a9852f02120df47fe90fb0a62177cb4482f1017e0c2428c8f2b07a20c2c8d58dcf066652cc5ce8c41184208dca11844708a630926e7c6ab0fc631046e74f2b97560f4416f82d921861b1433c808117392eae9fd83de84170e241be838b06a60bc42c8828d0186554c08484d30a2607441e9938901563cac105821121862eac68e86ab1bf317046fc4bab86662eac7c785f929453cae92483db2aa60e241c58fff0b2611147954fffaaa6113c795c07d295d170e80b85c31e5604ec7ff4f3982f61602595c48f2571170e79c9016896f039405584b70a69015602a8d1d07160e2459581dd03a20f4ca3085c30d561f946fccdab0b3e2ea65e680651ae12d061da95bc96570d4c084838b278a581459583df076e0ed45d445c78b8e179a595c3530212030c060840b278a015468e838b2c2e1c44b02838907a21de416f86ab22d61f943f18dcf18822d04297843723f605a40d48b2b179a019498e4dcf9bf2373a02ac38b00aa1c441be82dd2ba1599619996649ff73fec7e54f39825e04d479c405587165b04b02838906fa0d4c99f96c9018202fcb62968100aa5afab62d6052d895b2699f960502120744b62d615295d5b0e78d8fe9012a3f6ab5fc32b06665afab60c44708aa1c5ab5fd1e700fd3e2e049809501123e2ab5ecf4d2d77024c835440b88e6102ab0ac05500f9170eb0296932c2a170a5d6c1dd07bd2e465d68b910ada2e7a7c7c44704592eae22a822c86d70ea41b54ba9810252ba508ca1100592826504802c96832d047c78baa96832ea45a0867116852ea633f868b17515ae671b927129aa4082b5bcb8f10be2e52b53c7af0f762e52b4fc47325315a763d887b7177545e68bc93558696089c1264d2f90be21345de4b3b9a5e2cea993cb2f00ee2da2697cd2f0d1a4c9a697cbab0d2a2d025c2c4c71a5d2cee59d8b84931f2e8c5cf868b167d19e64c786789a6311149aa4d2d9a5a15bc2b88d309a5b34b42ba8d44ad373b04b4ace5d011e3b92615cc2b0aea30f2b49c4450892170ab44c1d12d0f0edc0d25685876a08e4355568183a2345aa0fcbbb16ba2dac0ff941eacfb016c24a96e89bef37dc42e88491771526605f8108a83f089c6775405809e3a6a98ece3123bf39040468e369847562c09281d11846345a5c4cb831712217c5c551ab88964c728c3cb5b169a461c59a51a7889609c27d0cb8d10922e2279dc76717c537de5db8bbb10a22efa626d1ab189a218c4258ba6989b2eec4348ba496ff2dfc5c5856d1705309622c83ef1aad308e2279664976331346128c230cfa1a546234b45976237dc5a18677168937de348949897632d1c5da867b1761376e38a96672809345e1db8d169ab310148ef84450892469a6abc4bd10261ea26aac3e91a3f1c2c31b4d1d8fc20ee43554d19876a1f8c11d86aa989b30946118d5d0d02313268bc23d0341263e4c793cd1a3e1a0c68e4d158bf637dc6ed4c499f4240b2622cf3b1eda02347864b3b96761a2c5c44c41a83e3104339868d0d123122620cc410cfa1a046224c4198821a546ab46799a2a19e46aa868f1aad19e633e86791ab1345668c8d150cee345a9e6c6850d1235727c7cbb10cea2d1a11ed3cd023d08de11b823c9bef1a2c3418a4e9bb7294458786871601374e2ba857115a1373673080891c8d08f611e95aa823707d402a811a9b7f59fc7694b9d9c8e3e3c7304b339b7e054c6e94b2b9bee37340428dda8b3f2cac2cf8b990b462e9a2cfc59f0b3a2e72595cb2d1656166c59954b380aa0a5c03d4f979f2e3e6ea5980951f353e5e7a3905d01123e5a832d67d20ca1d4482e567d8ed61d4c843567780aa01eab3ac46b08de3d5ab39c055295d59be03d94aea4c31c7c9305663898e2e5ab30cb5516ba15b45a9565f86a60422ad5c0c12b5508b6118822c8ffb) (q (ReplayFast.packedGroup 6 0x34bc5a38b69045e34721b3cbbb16922dac429822f1a3a2efa199d1d524990c4e1c492ad0b32167c39e8d1d055652ba187cb5516ba217c5ad4223835a4ab41118571061e08941898bcf18be322464b810d07520bbc3fc87dd01b20dac482890911ee23241a5817f17f201dc1178c52862715c40328315058a0b341894315903a3d4a189c333295e515cb3b877f045e30e2187cd1d0d5617045d48daa84474ab4178830f193235146888be51a72353c03287af0d12088c68e86ab0b82354c2d18daa844707e4199822506263d44677822318790c4e16282b7187a08bc65f430f861e0c4c09a81330bae3c62187c30f062a0ea41d883ad199633646678cd319b632cca098d1d1a3226e41178cd5130a30542079508862b0c541878be917de2f745ed8be128261a241d389b917b2261468c912317d50c4e17888c517d22fbc5ee8bdb17c20c4c4828366862726f44ab941306260d2c2e68bc709fe430c2078bea918b0bc44628ccb19b2333c66980d90b3a060446389bd12ae504ca14834b081e30548618cd4918b13ec6a18d3b1a0e0d9c4828909137a2324a0983130b9a060227dc0d90b3a13ea2e3c59d021a0ea406c84fb8302231c4628957120613ec3c5836a8417171c105898e8b8f0e24024828d255a082c721422d876e0ee42e342119b7e59fca5e404996fe2d9c10880c1071201a41168409009201545ca8b911e8e025c7aa4b91a63a2e540014b7f96ce0844060838900d2012471b4b67820608461a9821102112d8e5b18f211e212d8e09c812f1e1d08465b1804907120df41c5835303ba0f6c0e883d316fe30945c886fb16ce08445e68279058a0adc59e8c1b1b8e3d046ee86aa98370f4c1788607183636e478e82231e25306e1e983890716131c5cb8cbb026608bc3558dbb2402370a5e6cf471e2a183c2638f3f172e48040998f2296ff07441ed804904160e24721806900de0064222807d2d352d8e024820b00aa0e241c5965f03ba0f6c5bf8b63184a3bca5bfc22d29ca08425b1c3d307b60e241be838b16c62d9e034806f003a54e25b1cdd11eea3d7478f8f530d56131c16282b7167a08bc65b8b6296af1ff44dc423d847a3f8409b9028847b04ec09e8fc6809301240ee835302122dfc024822d018210240ee85c9181e0c2405f805507120df41e88b57047a2f340428e531cae398c5b38e4e979b3a5474c8ea51cfe2d9e13e93d296af0f4418480bf00aa0e241be835305e22d9c3558d870276362c6cb8db304fa183c5ab4b7f80920774105838906fa0d4c1788b7f017e306c6d38b8f07a22d9c3554b8f80c63104b5d902296ff012459dc1dd2cbd046e4dd87e880930e2c0248bcd0236328464f885f1921046e1c58049179a08b408d8c7318f6217c63c411b87120e2c0248c25179a08b4105835316760fcc08d83db185640a4049907e8237018c105821102352cee6408c8510be320a108c22d06a6102420180190182111408494af03a201f208dd05f012a41fa024cbcd045a01541c4837d07160d4c178811b172201945bf8049081230bc1f9821107a22e3c59d867305be430c9e64b8f856201945c88ed50df61bdc65c8bb68423019461783f308122e3c1084cb9ad4e0b7c16e941f167930beb5b8b96971f2e3c13d8e09249a53ec65c91ee971f418c04a9084842308440328b8f07e64ca48254b8f971e2e5c25186fb20ad0846032827704fa418c1f98b8f094641c2024c063045a0df400e80c1042207e402495390805084606083890716046c1168bcd00aa0df41a98231003a00640328b7f00c60bc4108830d04da09cc3c783b51a324954228844b0d5610742018f97209a08bc3654211972217141088b3d058a3b1c7368ebb0df6598a08dc20b06a6046c060898f04630f6c084411b84160154118827704fa38bc83b83db07a2410c3558085051e046c7d7423180c6082c02a837d06a60bc41188c4d185e09ec7794c2f9c1630bc92694fb19731b941da822f24aa0aba626cd57208d30ae696840898473fdcabf9018979b2f348b54c0fa9aa49c475f4bcd8a3e14c43ef8063041601541c4838b18460c240818c2b076e0ee41da83d127f61704a6a8bcd00ca303c2cf906c979b17046128bcd188241d2615c0bf07120df41a982f107be1aac5b38cc0984708b43e385310fbe082c02a838907160d4c1788109061a0f6c1e982230b8a263c6128b91167a01941628b7f1d8e3aec37d83f3172d263e65c8ec0845b14cc1c4822d07b634cc034898f172b0f6c1a98109017e0f441c4837d05e24c745b38d710d55263e11683db06a6042418480bf07160e242978c2b172230941e8837d05e201946608b671a3a1aac4c78b95167a07fc6c54b958d8231324c7c267131d2d9e1998c2316ce52ca4c7cb91167a07fc75a868b131e2e542b68bba9b1307fc75a4cc1a28e3622615c22d07b634cc1c4806907a20f6c105837d06a60bc408480bf1b4e1aac6118b672966390c60dce9f010a39725b3d681034a126cb32423187b60d4c084830904163ac2116cc2b0a5e082c02a838906fa0e2c1a982f1045a07441e9823116ce306c6d396851972390c037844500fa5a5265cc0951dc9306e60d96952cee58443558e2d0ba238925b3cb67045e59dcb4a4b6784d20984b468dce846314bc61282cd056e0b1459e82312d1a0984a63822f198232e42ba8b668463) (ReplayFast.packedGroup 6 0x95c202863a846f0d4c11a82f10092084c0ee8bab07a2430c16c956301820e24034851906fa14bc1458237045a14943e88d1d0d561d043cd863f1ab206841d88b32846f3ff411b85e6845b0e2c1c481dd0a4a0d4c024823504260a2c1d596672bda558c05f80c1278a0d9c7c7822d0d560f7c5ca83b19b0e024c6d24367871607741a98049046a084caf1828b85be1ad41ef832b04c508de2ad8872846b0d4c0ee88af021214bc18480c1046a0774292805500921f441c4837d07160d4c1b3823707be0edc1dc83b5051617c41d8863f0a3235621d8c04906a607741c5837d07121f4402a8525046a0c241b3823716820f7a1b3c7e30f3640045d889ad09a218e211bc0bf05e20d4c1c580490fa2149418483d10a3203043558367076208dc14548af915e14bc59d80c1017e0df411c83d101820d4c0ee85250bd20c2402487d106fa1aac3cd88c5234e1012462d2eb0c7d22be0ee83530a3214bc59d80c10a4a17a418480490fa20df41ef91c7076e3564ade88c68b870fa422387150c7d0a2e11a81dd0a4a0154024838906fa0e2c1a986cd176204243e8830905161344915863889a3599c43985c3075746acaaf428ba21a4f1431d423583ba0154024838906fa0e2c1a982f105160ed42f483df07562eec50c8bb510962ef43f08d1d17224514b428f83046a48b442095ab0f3e4524055937087570a2c1c5838900aa07741a983b507be17a46fb828f1a390a2e1c4828b166e0eac2978b6087570e2c1c48b6b06fa2d7c3fc805516d21eb40ee835316c626e448083ab05620f7c1ce836887570e2402a8b6907162dac3d6869522f60e2c1c48b6b044a34744248b6c85170eac0ee805507120df41c58353056e13445dd8b73168e0e9c89c8227120e23941458073264e5264b4044d187160df41c480550a4a22bc462852f09a12316457838b07122d244248b4a915f0e2c1c480550a4a23141d5835306fa0adc68e85191722089429788af16922ce459383a7227201dc48388e5051522be3eb82b7069650fc45748c5ad3a1eb45cb48af856e2dbc5948b8105de0e9c03b80d911c513462688b75172e2e2c5df969d16ae2d8a268cfa10f5a21245bb8b632b6a44e21d5c05507120eac5ad838b16ba134442e8b5889a30e241d58b3503ba14945a9805506a617a45a682bd09a214bc5a844d196b61ec42688b348bd30ed416e83de89a31a548c343ab83ba149402a838b06a613441d58ca7180632ac64287b10bd20edc29783df18f60ac416e869522f6089c62b45e9871601546558525190a0df463182ef0f621f5c1a58bd5075214bc28c8c7b191a1a545b180d91372460c8ae85a3044a347465743ab89a2015445788c5194a30041d5851919150eae02a835306fa31843fc89bd195a1f64177857503ba01241d583b707be0ac416e8c55044e17a4a15810b2d1204242ef96a120de2e522f4c4ad0f6e1f44482890b11ae243449a89d129a6132c2f48821015a0fc437591490c6e07e4336824a875713d465683ab191e2f4c086836b01b2242446481b1030126f60ee85191722471c6458bd305ba036408683a906d626f462a48c5915e1edc0ee837d06a623145f9884918ca34748e38225056250fc2978c5a918b22bc26883530ff223145ff8b67109230125b3c1dd0a322e448e38bf717820b7406c810d07520dac5f889bd921206c403b88c902fd23163fc82ef0fae1edc1a588c507520dac48289bd10922d8c5b38d1d0a32089447b80d90a5e31c25b3c52f18f92d8e1a586950fd123163fc87b70aea0d4c5b18b6716fe21244624b7f83ba0edc1ef834b120a235c4248ca905ba31642978c7d0d2a54725b3c84917ad2d8e0ee8353077234745c883df044a0ac4a1f852f179123160ee8ca917ae0edc1ef82dd18b20e9c8e2810b2d1204242ef96a1118922be292805506fa2fd46418c5d06961fe44578849190d22be292837d18ba0bbc02a8c830fae0d4c68e85191722089463f8bcb07520dac06c968a89a3149402a88af16c60d4c02a81dd0a4a22bc5b38b7f0a322e4442e87b700aa01241be835318c2322c17787f90fba12b45e9836b120a242c486893513a217a441086eb02121f44056830909a20fc431f4b91877207742d988432d12105c0844b7f80aa21744258cac915f01541c58c03195622bc4288cae915f0e2c0ee8525190a015465587b10d220d2c53383530fc2347428c8c8d0fd226e4084852f130a030405f823718f60ec465188af18ad2d9e2ba8b6390ba320a5aac63d2b12101211eccb7047926b69e2910d0c7d140681985011ec123168378e4280ab0124299805501820c24061851f06fa02fc46291a707161f4490b87df06fa0bc46ed8405118f48ac31f48c585e20e2c02487d10fbe485c02a80c3017e0c2428f836701820d4c1d8480b99824c721d8c3b52d0a479a1b3c3e907de111c6ed863e80ab0d4c02a8108817b00e425884c7017908f65c98ba10ada2eda0b7c23d1e5e05bc78b4333935a2d8c7948f1b02563cd202ac04906a645243ef81d107a65a3402a86aa8627202c870423180ca4492111cf251eae04cc78b420b800652ba02ac3db295e0a84b3b4049809214ac02480c306a608c4024828d018601541c4837d07160d4c10581090a4a14a428981d107a6088c187831306ce2e7c5d286fb06663be21b3c5d71d7e0b1415b836710be)))) (q (q (ReplayFast.packedGroup 6 0x38ea1e8c309008a5c0406791432a42028c04f84f727fa0f441b883908b8b18b421a85c4966709bc13881f706ea1392598d1d9247212c2597c6e906ea493226dc0a309b52cb66ea81691be5136e021816b0612136c0674b2986e609cc0fb8d30964f2c9c5de885b17452c9e42a886d174d26f636f84732bde07c431980472c3926b660681a49333016c330841c931f117c91f84a8931b150c23592c3103a17349f4899892ff12746cd495f884649aa052c0a529b124be02286df259e11cc312840708161c4c38b84dd0d4e2094b7546ef80be1bba485c0432475241e17683a321ae231a472d1652369238e1ad87f091af1ec4256897e918f1ee417e478ba3e24594a1047858ab216f2255c7850f161332216c8a7115a44b449784fd085a12ac1f884f2915f035c07b47a58f8e0d5418647a18f5e1fa23cdc98111dd1c8e06a81b9284103d606b80f48d2f035c25680b309fa459c07a46218f7a0804a68824c8b8f57ac8c587148b7705b499f459f8dbe501c38a451d84c20bdc6ca426184c236c227dc6d3092224ea25bc25b043509866d08d8f04c24eec6c785c701f9098613080fd131a363a17bcd8f05ea0bda18ac6430a710bde17b900d1b410bde87c8d6c85eb0a4c82a42f399ea35a467e426d83aa01f20ccc3150d3236c417b819904da188407e8e0304fa3722136c7a10f2e0bd417982f104da0b741c9947110610bde17b87230d2e36c46d08d6d1b2a045407e42f78d321e943cb82f505e60bc417b86370a3a086a17bc2f505e6167a0cccdb1062a06643cd80fc8333066418a84fb096e22bc02785bb1c42010417b48af862a1e6e375862187b61e843cb82f305e20e4c1c881651061183624d85e10326483a0ccc199062a13ec25b86210c1a3654027879b084a36823cdcda1022a57849dd8dc08c1b38847068e010c1a5782310c315252a13ea2e9c49700ae5334353842083330c540cc87230d2e12dc27d85bb1b2a171e08a8d6c8b77054c6fa41998dd606643bd459f808e167a2d3c6752b25167e7d8851d85b609b227dcda1062a09844c680fc89a30134ac644b7833236d21a9c51308090c560cc86990efd0c3e3048bfa84c335d40448d6c833309846d886eb03321e0a130c7771b1e3684047895f1ae908f68db85a68473363c11bcda1012a35b2116c4252d49083e2dd83c501d2210c3cf850a82ff246400c84312576112c3718405080e12cc93c40c1875a03548ae40bf8c5e4cea02ac743108101261a980bd0212083c1c480c100d22e541078353017a042418480bf01860304116805500921f441be817f0fca1e6c29a82370dd6174c31f42379b0e36cc042962f1af1083e1c48353017a04240608069061202fc061820f045a01241c58237184a08e46c9817e84730b1415b82cd167a0984132822f0d6a08f211bcb8f18823d320bfc7d106fa0bc411c86ab076a56f49158271046e18fc22586e9040d02f6024838906a602f4b4680690182452205ec3d303a20f6c107822d00aa01241c4837d07160d4c08191492ac605fc3f285130a3a1aac18a80bd1c862cf427d830e817b0124ab18353229207441ed820f045a17ec1c4837d071603b417c82f10c42263c6128b3d058a3a0c7368123017a4d9475d431580920d4c0819149042e08b402a837d021612dc11c430f861e390c59e82c51c7509feada87e882ff05fc02481032ac60d4c8a481d107b6083c116805507120df41c580ed09a209fc59f8b4710be2d2213fc1f905f20c542e3859f058a22bcb5b898f103a15b45cc8ba316e21f7406c834b10920bbc1d48ba71a3a089447b88e104fd22be5d28bbb16ea2e5c5cd88530fae0d2c06c80f9177e257468e82252a150c562fd830f058a3c547a680bd1e8e4bec3168ec7062a3d2c3c18767176d1346ab1914907b606b41c4837d0716134427d862187b60e241c580650b8f30944c744fb85e213ec1628c251c8513ee6e28f151e9a04cc791811f245a048c0548f4f0abe4d942e695191e8e0c545c244d1967a22bc2e380651c8505fe024835302064524ab183d303a20f6c0d6820f045a01543e8838906fa0e2c178852909a2235c31084fb021a05fa27dcbc3178e217c5e2417f875213ec6188c3d01b21fe41b58909119244c40bf44fb875213ec61b885f1869171e5fc8bf70b8e2f02310c8e3069618844728695120e2f5408688c6920f1fe442f87ad179e1fa4ada836a91cb2f2463985c718e1188616280651b8a3c547a681331e46552c09184f30abe1882471c8e3058a17c2471cc971916171c5e948c7993232344638bd491af17c445782c518c6318442f8c5e915f3044609885f182917c67608e3b027a39b2268cb890b3e17c42688b7110be2dca2cfcb31165e217c59644d185de2e241d485f109a22d6c5a3859f174517c65d28b5d1692167e25182c51d7d1346268859f10be2e62268c85f09a1167e06c87ad0b3e217c59f459f8fae0d2c3f489b922ba089468e86ab0b82167c6d5420f845a015402487d107120df41c583530b220a34061820f042e554c08485290a260f6c0e883d3271212dc2f88b9d06ce4dc22f8c8af0be1231e1d484fa915f1f846fc45f1ace61aaa268cba3167e1a545c143b1811a3c121b3c3ed07d2111c2c984f2846f49dc13842359026489a116c22d009208d4ab180bf01820d4c297821303ba14945d582371f1e) (q (ReplayFast.packedGroup 6 0x349a391d0af18f917b63e28d0503961f1c66287c31a3642c463e41cb81ba147c68487c11a5614c4689856d0fda1f1c66287ab11e2253ca4a94d3171a02b40e5810889570dfc5e440c18fd61a1c65a87c7198a0bb43e18d1b1a561edc59180b3067e0bfc47488f1110a44b4441894f13a203042b985171a2615b425588210df631f22b9cb230f6e12fc5648acb1a1214dc3ee84ad01ae267c27e94d30b9217b424385430b5215cc99040c1a25a1f1c662833f0fd60bb43c98ba90e46348468985171a121f744d980c1081a08943334789a2d633145e983a3036e2f5468287c50a4614448e18d131a1230a42ce833f18fa07f416183cf122623b44ab878905f92f568b58cc5067e1efc472942097a7035406c8b230a3e3422343d16b198a1f7c1da835b11c61e5c3c987c50f8634143438c2905b208bc1ef833704c64fbc0d680d303f21e2c59146879a36331412082010d0e086c75a46878d0e19d469394431a410d861b085312332344c4338d2a979f34a4689886d19c922062418880979b035c3c54bcb8f7a0bf25e4d13919992f1e0e6943b17bd2d2e1af87108e0709440fe8c7c85670accab8464f8f86485a244c3430bd608a410087bd05fa23a44778985130223644d7864f0c2a184c1248b4b0da6122423382c324e659ec381424d84521a041264141aad205044608908978b103c76d4bc3a6a610825e0c7dd0636256c27f4bbf9f7a04dc7944143828204dc0a14181821a06025ded36701052eee19f956e976f02d405889e48257469409b812b1e5d2eae3de8201242104ae0958f2497531f6c11580c0974b1ecc8ce4ba381aa542a5d0d42d22fa03ca5cec7e304760cda5cdc73f04761d125cacd0d183e19ec6854b93a76e490a5bac47308092dce2fb866707de00b25b8c3a1044e0d0c9ad46ff96e62dc22f9c537239614f2278cb6d21c9095612a8e8889bb46f488992892121136e8de84db09ed0f462a988030b29095612a80931cfd09565cd83d117263a2c09b8e6702521bfc26e84f10be61e543d18b9507b659b446282548be704a409b8e6717263a2c1e88b9b09e2137437f8d7f1afa17cc30b86230f52025474183db0ef20e5cb2a95ed05d60dc412b92f08be717cc5ba830b2cd22e525bacb9d0c7917ce2f980952ba63a0a278c4dd1d0a00d437f85fb08c635fc6be882b104a13c43d486171d1e10ac1fc891f012a2504741900301ce3a4a278cd7f1afa2d6441587a3014613c4743849700ae2dd425c841b08421a8431e81032aa913c62eb882b1d0a17ec6bf8d7d08fe10941fc891f128212a480184f10ee23a4c31e93111d05137637f8d7f1afa01145d08825272213745d14ba18dfe01142738ba11747028c8d44ba18c4a18bc2398d7f1afa4e449988ba10e2a1274a898375072d2e866bf862f1afa4cc49c8931f10220e5c1ed8b948dff35fc6be86ff2c0a585c5d08e85263e4a74b4f4ba18dfe00d45ca87111afa59b407396690ef23a0474983051d1e175c25d842b2b923a1a37fcd7f1afa0a8404a8e832c5e1bfc1b680fa8dff574cb178027003a389a278c76d0ee23a3c9748e8287a3025474183d1026e399c74881151d0a0f6c0948d7f1afa0224727810309ce4f240ef91eb019611140c68021060a49ea1e8c129026e399c5c98e9117463a3c5d086ff1d022e547488d7f1afa0f6c08a966d1d0a54b41e8880709e220c237fc76308c6182437f899b128a022404a8e4f1d064a541498e872c2211fc21492131d192e8e6bf8d7d04f609f47418e81022a58645978e8509ee13741e84ba1972620747454b9dacda2e525c9cd7f1afa04dc7338089012a393c9408e82826f04a409b81311cfe2e447448b93172a35fc6be8b9d105e3a4408a8e8517360f6c5c3829304ae097c17391db0d821ad40f2858529892e7e2a09286973b492c7488115172e3a125cdc0891c9d2e666a48d4b10c2339a5cbc4df1f992e4e0988b91026e39fc0948b9308ee20bc8e78e8d172e0f6c1cd94bf2aca45ac8af8e93106a01945b84b979d122e5604a8e8297273a3c7448e910ec6118c6bf8d7d0bca025474181151d0a11c494384df0a9e15442a98fcd1d1a525c40a84811d0209f430486ff13362514044958f1c9e10a498a8e86972304f40988e8a971f4bc49f796ee89a7528cb3c84d32a7910663f287e308312e2e79b961697131b7c8ee8b6d23712e1693c94fe970711c42a8855324f2100c275844f08ae428c32a8b830bf11b6e23b882f2616528c2c98655089e1b6c5c1c02308392e06191831f03512dfe05a82fe96ef03741e290c296eb1c24386845896e72dcc636884918d52dce42a884f19552dc66578c6f10c232b21d5c82f07552dbe022847109da491a5b6c551089e15325b5d3b51f692da620686492a6235722aec55d2a312d9e1a78357043d2d865ac871496bf111c00f806c96bb2d64b604b5b8a5a2a925acc8251056489a5abc543103a4d1a150c1f505424c5a5a9c32b063e09a25a8c4650e2a1c4c40a85fb28bd1c961158725134d2d363d794ce83030ea48e28181119323244844b4b844e0aec1244b49a4b2061c010807a968f052caee4b418a8612349f545ed8f6a1fdc2f6878c967f131c1f1857912c2259447d891f0da24b9c2584b3d92c624c4a04857a8ddf150c3774b3b88d620748f4963e96731b7c23d8458966f1fe41b54b35981e) (ReplayFast.packedGroup 6 0x1c342f69285100a5462060c0c1105e3b92060c0c1096b010c73942b989321cfa060c82f0086085401f801f003218cc31387090e1a1f24385870309e612d422c80c10572126477342b99c560ae44d58ee685731f24a9888a91761030606087c9033e0854313870b0b9a0ae2259c46528ba12c215ccc1f1a1a344c3488d0f11c6216466e40c18e1a010c3e48633105e1c0c27987a70966067c10b8215007e006430f86270e161fb43918211081a17b4a6694411dce030439086930d1e2fe461d8c3f0572302a390c8a90ae503062e78721117e1a54466859b1aca3324295833d01822c92466c8a91a7d22fe627859b18651c86349868f0e423144454c8e30c411c862cd8c3517ee302415cc8e30e420ae417190728fdb107c10847458e8a349c3c4c85b19c11d163a2867b10de337a3a2c86f182d1c0e10a803f003218cc313870b102a17ec3a284c70962248487487ed0d32307468087030cf633fc8b687df042a00fc00f86270e1a1f24385879b2a32200c47187888fdb131c232821113563904773813d2b211e6e00c801b0a0612f4227841a8f13125c31047458c663b32391c7e3003e187c31387090e1a1d1c22c88030aae5462381cc1d1a021a4468146878ba21db4686461383aa188229ac7df0a690c4e24b8436855b4a1421b419f8dd636c4386819f042a187c38487c90e160ab20cfc8010c3e1c2438687c90dd6067c41e8db10625067e10a803f00321c2c89583b90786067c309462185d652ba156d18b007e200400c831322160f141e182ad0c270b8ca5745f58656199c8c745ed8032125420d84b926810c4ea0c801f0fc2210418994148b3b2dac23984068b17199c33485f5107a12643a2457398721a546a444cf85262d22216c0b317750d861ab82df238d0c665bf81b311990c0653d886114f10bee1a6918503990b1e350953081df0cfc3de82010d1a0c0431088f10632220c07741cd8f621fa20dac0d5074645720a2c4ad01ea252c26740c181ae10b407b40bd91b2093a024c0c111c619b405e804916460d6c63e814523920d7c3568d271a3634842558cb52af606d44c38d2b11d60e2c662833f2b0106d63da86f7045655ec93089870406240c6629139039905161ad80bd18fa0304471866d00922c8c6148349028a349c90b85e90d4a346c65a8d2103fe44bc17d85eb11aa34ac4bd87b50df6184a0a2c74b185202f463e80c111c619b40248b23058e34ac1c6838b171a33140de814503690b1e16383490df20d841c48cc50f7207f405c870286c32e340de80651d4a4cfc71b42b38f7207f415982fc85f70d241c6838b171a331405781fd05f60ace9ff82b2839b0df466641b59a26349c2538e9c81c30cfc05787b922d102f605e80c107b603845c681db039a0e346898bdf1a5631f42b68d050a2234242e0859d036a472461482c51d8506d669382cd094e41b2070c0e1198a02f40d68049164602bc0a28d130ade34142888d090b9a50f20a2c33f0a46145c6828d090f7e072c8b28b7e81c302f41c58d2b07122e342b885751a26148c68240bd835a012459180c111c619b405e8d2723921a9490b8c291a42346c1a480e101e222b446c944703fe31f2070c2290bd601245918349015a03845c680af198a1e941c581f91a5631f43da82c50df64fd2070c34903b60e246898cc5178e080445688d9288d02f60248b2301c2076c0e68d1317be129c0a28389198a02cc68285111a1217042ce909b0b1602f20a2c0e103b6344c253814502ba3fa20a2c16501c30f6c07084a71a26148c68285171a122e340248b230162051469585e50716032c63e82cd1fb503865c680491646038468985230a2e17946828d0901623fa40658145071634aa0a2c1ad00922c8c3db94d301f3254445880f081c3012459180e1017a2e341c58cc5015e0f6c7ec82cd18f903860248b8d035a2c8c05680bd07163314065833f0a22342406b80f3115222fc0a2806518f902f64318d2a809301240e88bdf03ae2e342988d130a3e14ac07f8d091a0a02f407c8cc512aa4624a4a40498a62344c1b08cc5071201245c680dd01c22f7c2e08d090b3a06d42958d05071615bc2c8903e86c315cc614833d06c214c4689852b0a3e341468487bf05fe23c44a7949529a62e342b6838d1a5515ce06091c91a4e14c4689835b11c614ac1af86ad0a3e341468d8d211a1215cc1ef82d904b632d43a08c7d0e3e129c10190588ae70ed41db8cb517be423cabd43618a56341405a8b8d071a341405a8b8d0f7e14c46958361067a30a46958d051a2615b41ad837f18fa33343fc835f1a361bec41089cb120244e465a84ab876a0b641ef436186c2346c06092171a4e14c44318d1286c3341406088e30f7e0d8461486bf0d5a349c69086f50956080c63e44ab85fa1e6c8594361815a08043df835b0a3e04242988d0901ba344c5ef80f905fa22144ae41cb81ae5082060c7c51a0a1f040e58361018233921b0c7c7198a072c59187c51a0a02cc3f582ed0f86346c3e08d2b0f12509c47488f1110a44b44a785730a2e219c68941cb8fd6072c1b08ce483971f1468287c7198a072c5ef87c11a561fac2988d130ada147c68487ab17a652a405a8b8d01f225544818687095632d20e5c5311a261fb43e18d1b0f8e33143e28d050f8234ac0e585ed19ca0edc0e883df0e460cf461482df10c6))) (q (ReplayFast.packedGroup 6 0x1f7c19a87e308a61134014864916122c344248855106a2c2c5578e1707b60e041c691ff009e345a509ca0d08aa00ac5098acb28c62bc2591cb2316152bc61f483eb042211542238a1303322d6438b83e907de18f43e187d107d61dd4331843714b6290c5628a81158219fc0fe8eb4959711542238a0d142606645ac87170eea00ac00f8acb288a0fac1f7866315e12d16520886114a12c8e5848861155d2bc61f483eb086e08445218ac5158219fc7694acb87d20fac1af82df086e0844564caa5158a21845634a138562284a506c2b10ef22834509c51d09d5283622a84470e2a1f7c3f089cb0e8e2c4c58788551561272e1c087ec930f114c223852b0a6216323a2c74516222c3c4308ab092970fa476748cd919a2bd457b885d15e5240e50d8a1710ba2862466c8cd162221a458a48cd90c6217c58748bf957a2b1c4318ac291531d1c5898855161d1fb622a802b04e51d1e3a3885910d62c5a3d3c7a710b2219458c47a79626213c5884747956e214455947458e8a2ad442e8ab28e8b21ac4328b148e4721ac57a47219f2a01f2384c35709551a1e22383ef07da54f4ae5461392e64d440dc92c88bdb284c2078a0c8b5b19dc33d8a508aff14bc4f845778f9a087a2b9c3652c61157657f8a4b0d222c022a0c62716b913ae22a844716c10ca624d85592c8502fe23980be86270c8c8df423b9e4e3c640998f66842f11c426f842f080508562a783e909d613645c9419f831648b2060c6271c8d00fe01f80c1084620bc021802f0c66189c40a8ef11da639e4263819f06523bda0cfc4650a861734a7c403f847608543198ecd065218cc01f80c108461a64417821700861c3438588150eda0c4c2b2819f127e3b44156c4812425067e40a870b0e1a18cc01f8043042e20bc06084230626067c4b18ed10ba2353476780c1105e010c31986270e121c3440a9223106a12d409e85731fca0ab4412855c86273c5c7ac8f570902150c2e8845f0a7e331c5778af1127e258c59e80b50aed085619480c1084620bc021803f005e20542fd90dd07f2247c4a082150a820c4c3b6853f1c89150686e8f691ece3c642a185cd098e53e2189cf7105731204ac742158182108c2fd802f105e00fc86e83f9124243a41948043102a08549978ee5057204f4263857d0a863b9a15cc5cd1fd5085606084230bf600bc417803f21ba0fe448f8941124243a419486330476010c10a801f0032189c384870d0e1620541898089012a58f415c83639dea39748f98ec0862710dc2118ee506262d442bf85410a86131c22c84931fd50c4e032813d192a3fec3b796fd1fb108ee060882f042e085401f86330c4e1c2c1948699062610dc2f3852f0a5a5bf43f194af2606274c11d91db03aa0d8a25acb911f6e3f82189c0c1105e010c01f8019003618cc31384370a421454210844f062612f425a85ad104a54646b88b911bda04d46f045ad8252006c41783290bce085401f870b0c2604822b9ce15027a379225ac0c10c4e18cc28a8019086e1084189852d105e0ca42f382150e162d140ed870b007e085431043298182006431986270d321c8c21b84932d9d030610a801f0032187c31387090e1a1c2c0608573096a17b418e832923322ec43a3916308b216b420d45ed904a1c2c10a80c10ae612d4390801b2a321c8c5d88523269d12d625a8687105e00fc31988150bf63b9c7208ecd0bda3b9225ac68709691a3e5cd91630e7d1a1e2b980c10086085401780190c3e18cc313870d0f921c2c2fd86870e8a172440a82b90112025472b868f1d750ae622f842b2c52248448f90e9128258f415c8e77027a502a15cc4810572022404a8e7d1cda47cc72647458d0e117c2b980c10b92010c01f802f0c6620547228e331c7a150c263842b29f11a3e172829f05d651044718bb08d0f20bc01f8e430ae620bc01786330bf6118c7778ecf090210acb14891f1282563a2b9c0c10b9220bc021803f0c66189c386870b102a17ec34785730d0e3bc47698e791dee120415c45738d1e00fc00c86270ae51a3e0608043007e18cc31388150bf61a3c7b585c908da3fb4841813d098e51d4258468f905e189c84e46879ee63c747ad8f770a86119426394f709610ae62a1846d00ba04f459f40c18c4e030415c8ee88bdb04f4263854309650ae6060882f008600fc00c86330c4e1c3438582b90ae7391c04980891d464f8473042b9a94a31dc7788e471da639e477b805d00ca150c2e58481167d03060218215007e00bc31987090e1a1c2c40a86eb018236c43478573057217b4a4e8c770e8a1a1c768474588be1d147198e45098e150c2e594f88e8b019404480950e8a150c2e58b508e8b3b0c72f829f05c91c863f187df176117b6384870d0e164a14a4985ec8573067c384870b0e460ae22b9c68f0182085400c86330c4e1f243858721042210ac4d58ed71da21d5c2e58c950ae630e447182c505d63aea390c68f0182067c10a803f0c3e189c3e4870b0e4254c42eb8b948e431d14a20930305ca52ba347c0c1105e067c10a803f0c3e18cc31387c90e161a3c3908e431d9e10ac3a2808928824c0c72e474597622e5447187448e435274a988edb2a9e3bd2347c6eb018236c4417819f042a00fc30f86270e121f24385868f0fc617b43338b9b093a1c0e72180891cb91a3e5d8873f11c6127431045ed8e12) (q (ReplayFast.packedGroup 6 0xe341c0838b0e9e11541f4802b14c609bc13982d906fa0dfc5278b5f18a22a2c50b81fd00ca3d022bbc02b003e1f242bb4c53840626d2628c25b2c1d1d3e18883e90e9e0e2c01592689893111c00f802523e601b4405474f98921d9c3a79086989342143ad908c94c31bd45304c41888e007c035438b88aa00ac1c583df076a09ba1c5c38d06b60d641a789cb16be11541f4802b003e00a4139837f06e60e2a61fca671857299442e8a62871b2d7c1c64af1821a06bc73f438d8c9e2fc42f4834f06b20c941888381185630fc0cc8af114ca0e34533884914d21ccc3bf438d87de0fa400f83ed00520e34a9e89ff018e05ba61fc025089a0b7461ec07f101530ae3278025089a0d6c2f48bf780fe2d7c405464f87b62d7c1f4864f1d752bc61f484550056007c5fb924d06fa463410c4acb81aa1e2a454c73304e90f5e22a802b274d0e0618883810f06115401588a88703115401595fd08aa00ac9d38af1119a2b2c5af8453005258ac4818c2b024a04840ea838107ae2c445878849162630ee2d9915e87af2d7c18883e9004a113483083d72c4e1d846248f5c87030fa41c04c2b95e2240c4668b5f0fda0df4605438187023d6a605c3e917d604ae11185e502552fae00f8029018e14940674af191c61f0c1ad919922d62d7c188845507d200ac00f822115e22fac13782dd17ef4e2c9804beb96be0fa432b8b1115fe00ac00f822108aa0fa437d8f5d2096295c13b820320c628f45b5c2d904dd2bc68b588e30f8600ac00f822114c20c441f495cc91530b74137468787de0fac5f546578cae1d843b390828caf422c3b690848c23294c5638b032b3a2a3a2aecaff0df62c42277cd150ab912d61f783eb06420d5c3338af0844712d4111438187d240ac70c8e1b0cae04b409d90092112105c34384ef244d0c465fb831118562d7c605431191521844188819916d60e041f783ed0fda0eccb608623227630e413683df064a0dd48d14c39987230ec57d884915ed30ee429885f163130e658a8b17109a2bd2136c025089a09b261bc455005630d61be827298170fa47cd464f9c7a02547664611862206643ef8b5906222dac32796c08623115422383110e290e2e063812b12050c46308824106222dac1c58c2b0c220fa41698a63151607f46fd8c0a98671f2c2794b6b98562dac30882c514b10c46015801f2b7109461f783eb0e6242ea125c2510622092a52bca5703fa07fc5444c31956a0fac3a28ab122da218c5578c2f9556103c28b8aa898570e046144c13954a304c35b874496d70e045b58c2987d23aea612cc130e8a1adc5614c138d661ac45644c0597fe2c6442d8af697ff219c4278afa978f2ffc58a886d15ed2dae167861093fb11540158f9091530fa46ca8d9716b118465e38c05178e2fc422a844711521844a12871292fb148456b4611915225f45e38bf117ee2dac37583ef07d627f40cc8773217618445288b090d822b145ac83e907d61f94707840f15c918461a38855160a2c343d785eb299618424fec455088e1c4a454c97d178e27f438588a9178e2fdc37583ed0fc220046d891a292fb2f1c5f889fd17ee2dac22a844707da2904609897d0fc2509440087130d32468a4becab30dd60fbc1f58747156e2ac4429870b0d82466c5558aad154a2abc3d785eb0c2225f44bd8985137630923d0c34d0f4130963d787e906220d34a8389e7081e14645544c15881e2aa25e3cbf7182a2f1a60fcb17109e2c525e3cbf113fa2fdc5b586eb07de0fac5208a53168a2f1c4328867217a293c5248a4d0ee61af43588f952ace290c5258a1f0b3216bc3da85eb148e184420780d912fa44b427f4c1d97fe21844278f95162d306e55a8ab31092217c55b8f951555305e53582d514ed27f65fb89fd1396305622a84470e2a1ad4b604c1388aa111c35f86b90e253046223801f181301b4a5749fd87d200ac00f89fd181206643858a39149608741c58a3d0406302e6ff8b589813302452a89fd149e21445288c058fbe3012604c9fd0fc2301634c8b58947f178ca0c49fd97ee2dac1c08a53141a1dcc6028a511092217c52a8a49077221044228f950fe620342cc85af143e28fc52380d913fa0d3c51e94b5285927f68e381ad03b606044fe4c0597ee283422a84470d621c5a5f7cc0317de294a601ca4f06ae2ac2600c85f15552ffe430886715e92fe64f9886113cd2fde5b583e91da52fd61088aa497e7204ca8c8b5c97e31154015826e97df21745284beb8e5e198a5f2c3ef07d62abc8d68a4097c310dc5634bc794a6213c52a468396121a0c57e45f588aa0fbc22683eb0be92dae3368bc715961bac5068db116b12b2e22a844d29222daa2d6c5ad15962c3a5efc7e11002489a5eec3e907d610da5edcab30ce22ab2463c33b118d2f665818673158d2f5e55c867315a52f565448ad313de2b845e9c33f016605125e3c381178e0fa422a802b003e09bc15493c31f2d2f265628ac710922b325e3c66d07021e02180c30114d52d165a28a52972b0fbc1f4802b003e51145c9c7c30c792e4621b8a4296d70fac1f7866307d2383c70d8e1f0c921d545834b618056007c8b58b5186be0862578cb0f160e2b2e33f8a4e942729dc53c885d14f5283622a84470e290c7618e87970fe10e06506845507d211345098e1b0702387c3ba949087030fa41f58e0f0fc2) (ReplayFast.packedGroup 6 0x9241c18bc70b0e1f541c083ef07da218442a8b1922760e4a523c16d070609243fe8589148e1c8e5ea872315e52f56437886d161d291e1c1816d0ffa09242c489870fc20fbc1f68c5c930f261c57d885515e9261e436885b162d17f6524886d14a105b62fe816c9293292442d8a548c072c4c42d8af28bfb1f7c12487fd07de0fa41f6816518ad159e1f783ed2a7905b616585fb07060e040b68a8f06761ef42b38ac70bfa294c30882010d1a180c3528b0b0bd618544c18657910a0bf2301c3e907d6294c10085fb07de1e9c58886c905a242f417490448bfb1ef41c1833b0492158c3fe85fd0b0e2b6c28b8ae7095a132c4a88885130e46d44fa45fd88a6111c57b858d10de1f148e48b108acf092422984470a4e14b42c6416d85960e0c12487fd0622114c22388670ace17f40b68bff0b1a2a1c301866d0cea1a343438527158105b61f482cb0a5a05b454082011d5505b61658383109e09243fe868d0c0605b4548460387d20804463816511de407446c86028bfb1ed4433886507d22a2c579851705da08042c38ae3209637f44638ad7095a205c0b288e911de221c80e88d90bfa180e1e6824a8acf0b2c3da838310ce219412485630ffa159c5458af30a2e161c5718ad7095a132c4a88885284e14c44f8456785961ed41c188670492158c3fe831107d23b5440b8567147a292417685870a2e291452387dd095a132c4a48951110e221430188c68acf0c4422984470d7e47243e2858d0bca1e0c624877a85970e0c12487fd07020c441f783e9003e00a41f585670cae1ab41618b031512292c432886715fe2bac8cd85870a5a145c57e853115a62afc57089ef019a0b2a356c3e90e8a2d143568b0310c22c02356c6b50c75159e1f783e90b121ab42b38aeb10da2c02356c3ef07da1f7c1618aeb10de317457f4657870609243fe865716062a2443088670f722c0457585870a2e14c45ea4657870609243fe83810622114c22383ef07d218fc16187cf0e8a163432b8c1f02db28040b2816d1015195e1f483110c760e0c3368861151e45dc533438387020c441f783e90706195c31f95af0c760b0c3e487d10cda2acc55a874514fe212435a8341285a2adc52089c127322364a8e8a6a8caf09243fe838107de0fb4556865703321ab455a85891556316c52091931566214c55b87e12a79316e1c08aad0d5a2ad418883e90cae3b540cc838304921ff41f783ed18d654f452b8dfe985f214c55b46ad86220fa476a838118b5195e1c182490ffa0e0418883e907d62ac46378ab50e8a1bd483e904b185e0e04558831107d21ab432b4c6f88aa0fbc01583ed0b122aac42b8869156e2acc3e08c6da27609ca1c1c7fd00560e0c00f8381155a0c441f48ed5044231ae1c78ab518b71bec52c4981955a07e41f7802b003e0fac53f821f2ada466c4778aaf130219c44a5c5eb0c290e0e3fe838108aa252c62d83832499316e55a84550056007c10c835f15661d144248ab7140a44724a5c455070e4932124c7fd049211541c0894b18b62ad2617ca4103fe2962356c6bf0d5a1b0c5588aaf154a218c6174c658056007c35886bf043909264a5824898c70fa41f5907d103a41e2630c40f0a2e2b824a5c3e906223b5440e894a8493115412487fd18b700ac62ac38704e509261248a1097b33e5451a4a11962a215458c83810e8a11540158a0504dd282e1f783e903fa07fc5478b030fa218fa502c45500564e64406827294030094226807d00fe1ccc7ca42cb8166103c7ee42c387de0fa4502424993f60c441f4802b003e299c50082491606088410e916b0d7e096c58882cb0dee418a124c1f914ce0fbc1f683eb16c20d7c8b687c30cda1ac45298b0b0f4e2c441a182c304521f6c89d886f04922a8457b88d305de0e7c298851722ba27d406b8ae694031ff418883ef07d2280c5008a058f8618fa501c45500560e0c1394a0193f62c0c5338381062211541f4802b151e1ef4858820311de412c4c086f707262c44137837504a24e645858b190bd6216c30a8af70a5a2f624fdc31108aa00ac3e0883113bb201c13946b987de0fa431b863f0d72583a3fec3810622281c62a89fb14321ff4433885b143628743e0942e8ffb1ff450189fb1432283c2988029003e148c06487df05e21f1c9138b2f0f491ff650789fb143231541c08a0706220fa400f83ed00520be419d8a0113ba031c5088a1b0f8213cc418942f1416201c50e87bf236a28143fe88e894230be44fd8a1918aa0e04503831107de0fa41f68815109e28741ca8ed5227620743e28fe10166282a500c9fb0a6228624fdcc550702281c188845307d200ac00f8025089a00a41a3886110da21544358a1b141e287450b942f284a434c4008ed5232a1f2c3e68083140204844fd8a11019e280c62d8c5f837601dc7284c5b8742111c1f4801f035a01acb3a82bf00ee0f3c7838f851f3a3df4489854511da42c48764c558702281c1f783ed18aa316c50c885510d6287450b87e118b9316e1c08a0718aa0fbc1f687df18b6283c4378a1718bb0664a9e4c5b8702281c62a8c598fbe0fbc1f483ed0bca315e708953c98ab114c2238593143616544308523143131465878b1310922c425d0c0d50e9f02cc5d0436788a61f141b3464f90c6283a1c0c64f07010e366f1953c8717007c01480c7019e077429588cc8703)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b65db8a83015e27aa09fc52306cd04ae1f48311070205b4094816f034e04ac124832707360e3476a813f163220747f085230ff904fe188816f034e0c9c28f87a7148e0fa40b6812904920e6c09584530052213c1d28a8f16060cec30a89f5037e02bc7e3958311e223ac460891113060f3c0858121030e4ee409f461582de069c19383810a620e3228fc16d025205bc1938249073604ac1c0831107d22ad453f8ed5103a3f8405780b513ce14ac553438d980a2adc55a884d15550c9e0d3816f0fbe0e0418883ef07da0c9c1c6851f2a7915be3018ab710ae2ac228fc1990c0627721c6c32718b205ba193c9fb02dd0926095816f02da04a400f8029064d04ae22a802b1f2204ac0d3824902de1e9c8b586a50d7a0fa41f58b19158e2c2c42d8af70a2e44cc573412b834e092422a845302de1f7c17887c7244e204c5ff8377025509260b787df05e21f1c91381a702da04a41c08455088e113455b8ab5109a2aac917812a834f05bc0b6812907020c44229844707de0fa41f6802907d6069c1c68ab504921f1c8b5913b024a2a4c0958aab0b26218c2b88c63200e2ac408686bd0d4a28945528aaf041e3052124c16f02da04a400f802904920c9eabb80ce84930e040d3838d14fe2ad40b7816d02520fbc1f483ed07360e5489d87c5154e15d412441a782de05b4094831108a6111c1f4801f0f8220045ef883105e20c9c0cc8e1d2832069c2ef851d1bc6163c3b4852b151602bc4f8439b88a6111c2c985230b290e360b6838d02520e041cd438d82de05b4094831108a6111c1f783e9003e0fb401483eb0f8e45ac89d81250256164c40b86a50d7a147c1c682230192144430a8ae7158e44cc585451f82da04a422984470b2605bc18883e907d614ac28f861515ce2b6c5638af71616103c2b79078902f205c588886f15ed205e432886715e518564338c6315be2af42078aec8b1348a43d2412b82de05b40948447003e00a4298852301921e94914812a877f1f345ef438d942205b21c1d1f3034505be3f6816d02520e04188801f005205bc3a382cb077e27f440383851f3e033c1c18ad9151a2c3c05a838d0c290efe1c0816f05961d1c0b6812906220fa400f802915662ac455b8849156a201c1c28f9f14fe033c55387b312f602d48ca8981155a162452c42cb930e49720b7c38107de0fb489d915f059605bc5e38ab318022ad20b7c16d0252114c22383e9003e00a41c287cb019e163c03882232b7e05ba165c3ed07de44ec406816d02520c4422383e9003e00a450182cb070a3e7c41688c685971154015880d077e210493382cb07020c443c1874485970e0422a802b05961d145ea8ab3156a212455b8817115320349cc826e902f05b4094838117aa0b2c55a8ab310be2aac4248ab714060c441f487451daa207440b84550056302c51288a91835302e549812908a6111c1f4810d06d6401c48485951182050c0d78beb8a4a279a5eac16d0252111c00f806b02da04a41658bc713fa280c605816d02520b2c5e389fd14060e04095839716ff0fbc1f6830b2275280e2298029024a30ec09049fd983e218442a8b18859719b416589fd140528460948c4082570fa40954a0382da04a400f80291406033c271816d0252007c01480cf0f960e04188883117d620044c38c2f1555280e0b6838107d20fb41c18a7f06821ecc4bd942d137623ac5bf8c33154d25ee188838102da27744bd8ab710a62aac2c28aa7016a0e324eec3e90332387455887690a3925ee3f0856687070fbc1f483ed10da215443583830f9613cc2c2898715e61f844008199232d0e0e4bd816d0252111c1f4801f070605b409484530052512a4c1c3e90252111c00f838292f705b422984470252163c1f783e907da00a4416838d0ffa1f84869913b2a7a04840cc8def1462043454e47fd95ba02d4548438d87de0fa41f6838c859705b4094838107de0fa400f83ed00522acc16587fd0b0a2b644fe8a8d019e02d41c6cde507191ff60b6838115660b2c188845500561ff44ee8f9e8ffb0c440b6838115660b2c0948453088e0fa400f80290ffa2c3c3a3942f21a61f3409088c7819e0e0a3fec4550056277430acad9062205b409483e90056007c0148831232a1f345808a8d019e02d41108a650b13080c7e8438380d6088a165c12908a6111c1f4801f0052261c57a87e110022f540cc92270f961f342c780cf15b22a342b78249816a3f820b6c38107de0fb43fe8249070605b450182cb142218542c489870fc2231c57a8c5d17a9231e1c087fd04920e0c0b68a030596284430a8589130e1f841f783ed10da21ac62e8af28c2b19b40fc802b003e1d145e385870c2a2d1410f83430d3a2c8c11488c710c2252e4da8a8e918f2a3456c8b150f6e484230ac7450cda0fbc1f586b523362c8c30a898312f622144dd894b151a231c58a494b90c250b454746159296218456d8b030bd61ec430a494b96022c543da894a9423280c0b6838307020c4422a83ef07d2312431b87910f921d145088c1f27324472508c31107d2280c62483ef0c6e1f241c1886114213126165816d16a300ac00f8220948f0fbc1f487c30d6218da301c60310de216457d4a0382da0b2c3eac02b003e2d44110416d82da0b2e50187fc82db0c441f482cb02da291c76a87d5162a1bec53247d582da0b2c2fd8a470ffa) (ReplayFast.packedGroup 6 0xf821cdca4314da0e6c56043e194de291456a839b856a0d0c11381ff0bd64fd20dbc0c306d206fc06e83810a5a04ac1f5853122d6148c0db967f159a290c5368a810d0e0d0c1598675158106de5698a2f13de292c54481b701aa07f43c5438186be1ac45ca436981ba21941f783ed0f4e29dc51885230a2e0e8456b8ae30fba0da457f835f0f86293c298913b0686089c15d89f1153a06dc17781b5121d0da6432812b07e60a162968ac2837f030c4ff80c301ba14b40df812b06220da4298828486d30094226808302560d7c291832718be29d41f98a6e864f28bc1f98a2886230094226808314da317c5134285804a113404183eb050a278c51181b7055f3a6c2128e9c850b0fac62f82bf13be287c28b81c5145636146c08e9b01ae109c5b841bf818603742968025089a020c1e3812b07d607641428a2114b606fc15f807705c23952142c52d035a04ac1f58a6d13c6288c28b81bf068a0e8c53888af1476220c1678915079d06fe35f967e8353109472d40dd90c20f1c50c874513fa037454f816d901a4e645f840dd81ba0f1c430816d17f206a44fe83c7140a1d120d4cbc703b228cc1e38025089a0c040418c5e82db1fe417783c710c22f1c4fe81a901ba28cc1d18745068a06dc06a816d11ee06ce0c1872f0e662c8c1158300830708943a283ef07d619ac591822b04520c045a283c32ace0b6c2cc82af00e6060c464836883531d141f783eb0fb61f745918ae50e5e19ac2d7832b108905b643080dd14660e8c482913681bb27f45e383c70e8a21841f583c5039e307461d85b3041e508c3998a9f15ca2c8c69e830119620bbc11580dd13e60d1406b88f7120a55a4085813f9402068a06ec3c70e8a2f1c4fe85b3078a037450081a88187219c43083c7003e00a4094813f015a05b41938745178e27f406180c713e603245bf8345037e2a7c177839f036628cc1e28c1d0a1a16cca11873315ca2c8c69e830101ae08ac8ab41b381aa2cdc48288ab01e5030e094886702da0c9c5e389fd14060f1c3a280ad10c2092451981b307020e8c0618513151a0c4457282ed067655bc54f87dd01b223a4475880d22be45744618911273216640c183cf050a0c021c0c1b3015a04a400f8029019e2b645bf8575153e0e7c0868140864f0c9c29585310a6621bc55e4327815a04a41f7801f07da00a499b80c90a46149c2888c05102e27b42f98adf22761a941a281bf14921f7406b8a9915da08a407982ef073e45520b6c129003e00a40b6832722d655da193c16d015a21841e383ef07da1d145e389fd0d0e2c8c3ed84e90a4a143489d89f315ca2a7c1a281bf01ae0bbc1cf80f3114e24048ae8b37045628cc180873318390c460568129003e00a454680c7067655bc4748901166e28cc124c3c503a6568a0b7c3c5218905b60948861078e114c223801f0052165406780c922d61d145e389fd15b2280c3438575164604a4223801f07d614bc28c810315922b94207806b0a0104fe094886710c221941e3812b08a6111c1f083eb02da04fc3a28bc713fa276c501816f0b2a2b6418885750f6e1a1c6f48fe71bd63fd45918c41084e191478d8ac908d23fa428a847f0a922b949ee87f7126d05be0948bc713fa280c43083c702560fac124816f0bca14942908fc913e62b240df84251f950926124850d151a149457289f3037e035c070431182522f1c4fe8a030fc20f1c3a2819910c204ac22984470b2a2b642ba8c411e360ccc1888fd50a823fdc08a8fdb010e28047c043119e360f1c3a2886106223fdc3bc96c2862307e44fe83c70e8a04ac1f486eb022a183c7ed8b010d5a0aecad79399060104fe0b68327070219b41888129073604fc43288c70d4a1afc358897b103a206c2ba8a8315aa2914569833b2ade17ac10091f911dd25ee223801f00d63c6a463cad70aea39d2437c12b102e2b4435887fd87e62baa30ac12b06be1afc28fcaff07e62b5a1c0c32702da0c44094839b027e04ac00f83eb070214b428f91591fea3c7440e91e121250e0618e831102520e6c09f8867078e374c7fa861507290c9e0b6831102520e6c09f8867078e04ac1f58327063a0e047f38ff5072a109c28f852d0c2b1f7c09583ef07da301489d87c315d6181c5ae8ff68a3f219c55e8a81157214c419d956f0a2e27a44788abb037e220c0e54381825204ac1f58dd30aea04d456e852d14062ae47dc84271f810c9e0b68129027e21941f583271ba615d409a8ad715ba1a9435e8a030a2e2b5455c8fb9081e2b3a193c129073639d2188c129073604fc3ef886508aa111c22682f10f8e45ac913922f062239d43ef881d0aea04d456b8fc30d622d72188c447025216243ef82f122d619b43d28f1b103a3c7c0608b5c82db04a422a8447089a05b417883110fbe0e6c09f87c70b12489c9178137064e374c7214327888e04a42c48455089a1f7c17887c7244e48bc09b83e907d614c429683270162449455c432787d20fac89289e8862304a443083c702562f1c4fe8a03026e05bc1248ad901622fe418887d116020fcc2978ac8862327f409483c707de0fb489d839684930fa41f681a78fa613ca0b7c129178e0f1c229844707d2007c1f585950bca149429089f3159206fc0358f3082db04a4433816f027e05b429880b5950e02d4568416f90c20f1c5e38a8d015e02d45fc852515b1)) (q (ReplayFast.packedGroup 6 0x2bb41a4840f045254246cc8edd131620e447f43e18332084c419839b0a462a0c1f0820314b90f862918517159e007c1c083ef00560fac1f08a450d7e466c56a867304423ad21f0ca830056007c1f58241043e3ab4ace840f0d4a2b521c6cabd0a462ae21aac7f5109a066410988330fb204ac1f98abd06aa1a9435f8ac114860e6c540838d0a2e2aea1c6c201067a04ac1f987b50fea12b432b838c87371f7c22a84530f8e489c1be8812871b17ac3ec878d05da0bbc540837d15290d5609583f3097e1ed41c081990fbe0fa400f80290a6245ac28b89e91502033455d82ed016612b415d835512a21e34a69860116ba3fe21aac88508590aee176860b0bfe52848f842139066020c0958ab5071a212c2918ab1154e03761c0852d155a02f61f98aa4810704ac1e380831066213c1c689fd0f4e14b42918381158e2b6c1f98b0281070f1c05e8b1901ba1d1458a80831606084c33686710d0e2c8a109c0bd163203741e38b15068e020c58187af042606a44c289b90fd1084e05e8b1901ba2f1c1e38b15068e020c58182131592145457387af0fae3e549cb8a3515420e8c17780d911ea1d141f783eb044a0ad43358b4516461b04115878105b60c02109cb1502561a241f98adb282626e44e28985225a06a47ca8a35272e2a84109850d15cd084e3eb80d92a1607261f783eb044a19ac591822b081e0c0427f85992acd06a63a2871b0e661cbc1808b230456269a041c083078e037405e8b190e8a0b445918bc7162a0d1c0e48213168a0ad456483c30e664e644228f95101a16642d78a3515422b9c1d182ef081e03645e04083878e037405e8b190e8a0b445918bc7162a0d1c0e48213168a0ad45648695004a113418082bb049e0d5438d8f95146a020c0d4435591ba271446989850c9a1e1c3f441a982560fac03b81a91cb10b4634e8686856b1d1411482271646094418042138e8a0fbc1f5919b1646084c1158a050601084e58a8ac90e8a0fbc1f5919b164619f415a82d104262b6a168c67d0f621fa44dc8985225a1464573840f0ca226cc38d8bd8856b2c54564874507de0fac8cd8b230cfa1f5c4fa821315b607344e2853b07d616bc107915f146a2e8c55042138d6a0fbc1f487cf0c7a07e4109894a839303741e3874507d20fac95b40dd817a2c641f783ed07d603741af87c322da0e04529913b1616205c588834305a208a455087db0cf6145c29882ef073e2b9c4fa80d726b5037605e812b160603740e4881681bb02f4581812b01ba2bdc0e4c52d158e0fcc2918ada81bb02f458c81b716162c0c09583ef07da0ad435f86bd14a62b1c1f98adb0a561f144fa913b0392037455042b5817a2c640db8b0b0fb645ac54782ed067606fc563852715b60ad48e4851b0a661e4457389f52732035c0e48a7b28420e841159154856b2a3c581802b003e294c10f85a6837f45ac581812b0056007c21183f315b61f148e4821f0c2106de352868681bb08a43ed839f05de14ac4fa83450a222b9c06b9155115d030e3e282b522d502f61f783eb10ce030c06e80bd036e283c6028817217a4e641c08aed0f222bac8e48a49037e0d0c11486750d7a2af44378bab150e0ad61aa80c518ca0c320dbc0bd018603740958523036e0ad4296825106d2145c1e1873327323e5442287910fe620342cc853123920e6c19383a30a02291456a89eb159e0f8454b450187e6292c57e89ef15c22a6c1f0c3430452035c20782ef17810e6e5218ab9157e27a455d8a9515820d0c11487b701ae1f7425682ef073e436a15ac1b710ca04ac142c51f050906de43283c707de0fb41f5835f0f8645b429883810f4e2b5c52789f1160e145c89d87b706861f6c1148ae3153a12b406b82ef073e457418d88e912b646d427e8a8b081e30948b540bd81860374432812b017a06dc291839b056a1e9c296838106d10ad6432812b08aa11341f5851718763e540b787f30a6214b415a916d07021d0a15ac71b056a2b0c5218ab9157e2aec54a872f0f6e12b417791e515810ad628f872f07c20fcc53a8a4b15fa27bc5708a9b05761f6c34082b487c329bc5228ad513d62f5c5678a9705761f6c15ac0d705690e6e095835f0a5a0da40b787912392470c30a8ac286d32b3458283f315b906de433812b07de0fac602881714e6083c1d08adf0fba06dc1af91910d7e470c8cd8aeb150e1f1457682ed06762b4411583f3157a14cc4f680d729e506de40b8c05149206fc1a18227057619b435286b10d7a2bb45758abd081e541c4c588dd049d02f606180dd10ce02f4602881714e628b40db8a4906d206fe0df838115d50da615d8817180a0fbc1f6866d0d4a1af45768abd0fb621bc29587c513da44ec06a8a99056b0bbc5b841bf8bf62924015801f22d61a1c10f8a870b4e2bb20dbc3a110ce04ac1f783eb06be464435f91c323362bac54387c515da0bb419d8ad10fb608ac1f98abd0a6606dc4f640bd8186037409583ef07d60da429681bf07025b0429180bd23221afc8cd8531056a1bec8498a6d144e2b0454089e90fb608ac19d820301aa241a15acad314ea28bc57e8a8913de0e843ed822b05da0cec0dbd42701aa435a05ec0c301ba148c1b481bf070214b409581b70cda1a941cd8ad314ea28bc55f8a4b15fa145c15a8343044e2b8406c84ad081e13f405e895887371ed437d839b07e6) (q (ReplayFast.packedGroup 6 0xb0c1b395bf016a218c5318a1715fe374c37d8c22816b2bcc50780b515d6374c37a8ff6824f114c2268121831e561a070cb1310c62bea06fc12107b60484070885f0fae060404183ef07d200943a28ab71556049c4f3834d02822a4c17780df1836073c1e285b302de1c6c399872f0eee1dd48f98a0303561e441808b230c6e034c1d3822b155a23e44c4943881bf020c070885f1556049c4f3814115261fe4177834d03022adc09082b10fae06b451280d50752037c0c183a901aa0bbc1a687d70636220c1a680f681bf1d1438d87330e5e0c04591807701bd05060c0808302822ada093c0e110be020c5558181156e04840d684550056074c0ec810d24ce4e5a090c0e110be06040418121156e2aac09381418bc6457a093c0e110be020c0908aab03022adc3a287d7035a0fac54982ef024e306c10781d30e661cbc55489e706022c8c06b834d074e08ac18d888301ed049e04181211526038442f8aab035a289408681d913ce03541a687f90fae049c45380f6824f03541d482ef0302020c55b874522ba060c399872f06022ea4591410d8052114c0938083144a2a4c3fc885f1556281c1b5810d120a242446081430aea2a9c5f583a905de06040418ab70e8a03540d994c08243038442f84550056048413981810282076c50e816d120505061bf8a0e82431fb40908c3902da2332090c129003e111c035826d295d0386041845500562acc61a808315662a3407081bf024227cc5dd80af07ae2862090c8cd15ea020c5598181162e06b42298447003e00a40e881d71466048450c859300d615c40b68a9f075204345df80ad028106fe0418ab303022c5c54680e1119a115401588e9120206fc4f981d103ae28cc50c8b3711522a7a0dfc181162e0fac0df80d501ae28cc1078ae4837f23c44418a8d067e06b407b4181810620cc0df8c3904263144112884915660604546824701c306b40ea81dd03b628cc4f98a1901aa0382123c849151a091c3fa82ff0fd9091e3dc82b105ba0b7c5328a7914a2089c19e81fd05fa23bc46c824685ff0ecc54687b9088e00ac00f802907be0dfc1ab835914ca01c450c8a51043227cc06382ff03fa02bc4428fcf1f8a3c4c4e8813b04f6208217fc33906ae0bf40fe8a50830306fc041822510922acc419821318a230e422a802b069e06042f4837d04e906064248453005206b40ea81dd03b628cc09089f3143203540c0837d153d06063fa836b021a060448485a311822b940a185750a1a2b6211ac45508a60cbc1d98234844b020c55a8c37037e2c540418ab51066084c6288c3907de0fac54783410f6614041ab82df23362c2c112866d0d6a1b045818bc9282626e44dd898511d61c9453d83b509562eb40ed89f505fe02bc50d4225837e2c54419821318a20fbc1f5850123362c2c61c835515b614845e4867d01062ad416f8357151e1ecc1a082ed07c20894134450186aa2b6c0df8b15151e1ecc1a088330426314461c83eb14a614042908bc90d2a14343f48ae71382458446c8b0b04a2547453d450194a60d5456d81bf151e20cc1098c51187214042908a53160619b458a834117921b2ca098251138229ec2a4c8d92a391406336835515b606fc58a8a8f0f660d0417688330426314461c869d0d662c2c5e4822907c31f64292850d0fd227d457389b901ae103c4c2915d106e19421aac1bf151e20cc1098c511872140458583550a92294c2cd86b307c1166e5298b1506821ecc33687e9137623ac58186cb040214bc8f889f48a9306fc419821318a204ac35a86c116060fcc5e443558a022a3c0418ab5037e20cc1098c5118720d542a4859a86ab14045858a8f037e2c54529867f06aa583c75a459b81062ad40df8833042631440cc8c3908aa114c1f6835705be098c0fc859b0f060f7c19783b317e5166e0d681d503ba28d456589f48a931154226854905be08bc3a487808a930c840158025047e0b742f4851184da3042280c1bf162a2a3c3d988330426314409583ef07d20fac8cd82510a02294c53d869d044e0af4a1f8be08a030fbc1f5919b14a62a3c015801f1606087c1f9868b04022b1c3538eb487c32f240df8b150f662d8c4e088d9068209341aac1fd14cd084e428884b162906fe4198213037e0d5429183e107361404547812b07d6145c296853115ce2b1c4fa83f3067e2c0c8b6854116150e6e178839a8a03212c0df83550a460f8409583eb1516145c296853115c62b0c4f8851f067e45b42a08b0687c32b6c4258ad686ab0d54425884d15e50d56588885715ed06fe4198453088e007c226802906aa06fc299852d0d7a149c4fa851b15ee45ac56d858d15ce16f454780cd0b36035c059833f133e3fcc4ae85db278106fe1c08355160620cc0958453089a0fac56383f3037e2b6c1f086a50a222bdc5858ae70b7a166c2078edc86ab0e040cc8213106621341aa8aeb073614c41c08a890a5a2afc2918ad3003e00a41f589ef019a02cc28086a515fa318473845018a462b4c4f780b30a022afa2a0c40f0d2d14061f483eb22b50d563fa884d07021f64095845508a6111c1f4801f00521ed41aa85330a5a1af429389ed0a3645ac568858d15be2a1c06684ad01660aec7fa881d0e2e3fe21aac84d042620cc3ec8453089a0fac1aa838d07c22b4429587c50a2227b447191c915be16f43528a4901ae) (ReplayFast.packedGroup 6 0x37e1ad80dd804a11342558bf6819303740c080e101920fb41f787c522761fb2064c0dd019222fc05a80bd06b6060407091c70fbe04ac158826109d6114c223802b0b1a037c161835f2a421f543e1845307de0fb4014913b0712049462083330c9e285a06fc12b0a3e218c3fe8ad0819314cc05e852701ba00ac00f802901be03bc8b583890d861adc064821d0f4903be54388631515037e17c80b5017a0d6c0c080dd01c2471c3ef812b056209842758453088e007c014858d019a037c56889ed15e602cc077881d02821f541618fd704062baa077cff70dea1d8457586b71fe9037e3dc886315ae27c42b6842d016623c44a7851b29a62b8a06ec0bd06b602d42f48447003e009422680c380da30f205ec181010604ac55b80bd14fe030c06e8aab10c62ac41c081b702862ab455789e7067e037c1f98673154e1f148e48a4104522eaa06fc0830186037455588631562050c4f380bd08a6111c55285270b1a071c07740dd8186020c05e8a7f16b6020c06285171552148c553812b07e62ab41af8c31148214c419e869713cd03162918aa701ba04aa061c083017a29fc3dc82ed03022adc1f683eb0e8a2acc42f83411556030c0628aa9041e142c28c8a250a1a0cb44f38aa7108a508c8da8733164623a45d48300818b020c05a8181156e02f453f87b90e8a2acc1a0885f1556030c8af8a93018a2b243fc80df021a306c12487330e5e042c1808b23074e19f413f91c4821b037c0418ab3016a060455b80bd14fe1ee43a2834110be2aac06180c5159204ac5128525154e0fcc55682d11646103c33e89b312a61fa206fc083016a060455b80bd14fe1ee4559834110be2aac061915f018a037c553810d0bcd046e0bd8e7e821b161c1ca40df89ea12fc29d40c58a2a179c55485630a5e14844f38aa7016646d4a69894f11e1030e0418ab310be2aac05e8a7f06821ee41768181156e16642d785b31552289406c80c515261fe406189e701be2b2408d899f0219046e0418ab30682255447591b5021b148455340df81062acc1768341018a2a4c06c87d701be25744ad950b13860ad4a16866d0cfa2f9206fc083156603643eb874503022adc09584ff081e109c55792210e5e0722062c0d901062acc3eb874503022adc1f783ed101a44ec9cb93990e361cbc1808b23075a08ac47c831b1312256ca1c899f155a1f3c55340c38106060455b8ab310be2aac2d78aa90b66289406c8599017a29fc1a087d70e8a0bb42928aa7133e460c4aa895d0cda235ca8586870c8e2c8a05ec18101062adc3f083ef07da0bc405e8ab30f5a217c55580c3140e0314913913b0fe62a4c06f8aa9023616642d98a25021a0dac06c81af120a279c4ab8525133e2a9a08dc08303022adc05a80bd15661eb442f8aab0186280c3a2811b027e289208dc3ed07de06040418ab7018a44ec05e8ab30f5a217c55580c3140e05c40d8810c81bf0fb41f7818101062adc062913b017a2acc3d6885f1556030c50383eb041e1464512810d035e279a062c083016a02f455987ad10be2aac0618a0703022adc0958453088e1e443e987d102de2a9c2ca8aad144a15d41f98ac90a2a179c55485990a5e03649b080b113cd030e0418ab30e8a060455b80c5154e030c56485151552037c3c887d102de2ab451280d903061a1c591852f17b6279c1a6811b0399060e0418ab30e8a060455b866d0d822d141a587e90237460c4dc8599130a06a441f40df95662b2428a8aa90fae1d1417887e107de0fb4913913b0fe62a4c1778bdd0cda304c36086a7155a2d1459185eb0696235c08d40c3810603140618aa6818b0fa41f680c50b0e069a061c08303022adc095845507de00ac1f683f3155a1f4463640bd810604ac1f5916b0cda037c05e8ab110c62aac29185170a6214b45538aa913ce2a941f984ad01ae2ab41af916d1862290455784fd069208a44ac898911b219443ae824e817b45ac09583810d7a030c05e8aac81bf0fb41f7818101062adc3e3913b22d602d42298029140e049407c8aab10c62ac435e80df154903e62298447003e00a42918531019216542c4833281bf020c50380b50256114c223838102862ab44f383f3154e148c55585930ae2070474f40b58302020c229844707d606b406f80b5156e03e45558863156206dc55781430306281c0f185930ae2083c0778aa922d61af45e28aa48307020c05a80df01f22aac4318ab107022ab4095818322d6030c35e80bd817a2a9a0c1c08301be02d407c8aab10c62ac40a181ad02ca03ba0a1c381155a04ac2958aa707e614cc55240ef94fe218c5588381155a04ac00f802913ce03bc55380cd0ada0fcc0598aa50d7a146c7fa8aa90c162f32077c381155a0fa41f687c50a4e13cc8e48aa5015a03bc52040f9810602d406f8517155203e40ae8523154e07644f387b7035a050c53f833f11ca072a0a1c025089a073c03e916b0f4a058463294af04b6188207cc0b50106037c2918aa70f6e145c55481ad140e15d42988a07154e12b44f380b101f2133205ac0b507b6144205ac0b501be0f6c5af83812d82060422a8453088e00ac139837d06fe05b43ea8593143a2bec5348a91160a15c41018c4c816b11542298447005609cc1bf85930169050652f886314c502d622a802b186a1154223871516be060407080df00520e643ea838b22be)))) (q (q (ReplayFast.packedGroup 6 0x74e0e98a5306961f9c15883ef07da00941f5812b010606041308ab516321f840eb82dd217a23345888a0d14ce2c2c348822903c658e446988dd12022714107960f0fa20e243d4913b1436280c3f98aa106d628d40ea85b307063e52107c45507de170c3d587e883c707e450541d781062ad40c08b1907721f840e98a5306961f5c15883ef07d200ac0128a7b015e089c9cb884115421e4417783a703ae231416881f92c1e08fc58586ab0cfe034c86a963883af29ec0c08b19015e4e5c55083a705de020c55a83b9108a294c113834b0fae1f9c4668b111f2a16bc3488a3515ce03642a488f883a7294c1588b0303a629ec1138b4c83a7294c581868b0fce2c0c52983ef0056007c1f5808303022ad458c82dd217a1b1c533821d1b11074601d95f6839b17242b741c98dbe51420e3c69916b907061ae8b76837f1ec4a6941bd88d62d5a0dbc33f236906ce235963e81f3216407c41278bc6049a0d8c6890f4106be1dc884083531ec45b141a788e64f8a0d0c4951331066e1308e06809320540244183803a4f0a0b7c169132905b62328dde82a700c4906414f88ca51620a0c56b1f5104fe018940e821b119c9e340f98e9633e2077c7572131038e21591cc81bb06b40a940c988d6494a063c46720d1030e1f283f4817b040c0a740af80920a5405782e4816b202c08a8e40815f0fa41f5877704222f82024c0bd016a012405788cd004a113407180bd08aa00ac9d38049015e02f446680b51872471c1a7816d073102be061852f01ba02f405a81810056007c01480ef019227dc07c8a690fda0ecc1be837f07be2a4450e80c706ae02bc0d78a55043245ca077c0dd016a03bc09f80c301ba012405e80b5030204ac58b89f7146e03e41db83df06ae0d3c52a8a9102822e042d88ae901ae04343c1866d0d6626d41008b04821b060405e80b507be0d3c5488049162e0d340868a1d037a2e920a0c0030336555c2f3413f81ba02f405a81810256007c01480c9146e0edc07c831307be06840d28003021a0d3c8f08a1d018e177c199410d830202f405a83df06ae2954190832500922c5c06e81990186115422984470056007c1f683eb07122a441bf8a690432204c0fe87172346522475a867f161903e6012844d01c70b745fb40c9819203760618049017a02d40c08025021a037442e80f9027e2a2c1be8389153a240c501852f13e22bc45188f950b6647cc071413f81ba030c42e857f01ba030c0c08049021a145442e8ae301f21f8409582b104c202f427587ad0fae0fbc1f480d7027e23a447888eb225a253c4dd942d0cda148456b84ad0166267c26685991032442c15d87910c6e2bfa09fc42d12f903e642e80bd0302012408683b9016a020c1ef834f18062a2c09f866d0969037605e8181009204341dc80b501ba284c07c83df06420d5c0b783ef07d619b42d68667161103e622a84470e2a111c00f806d0186108c095802501ba113403f916f0092284c5878181021a02f422a83ef07d603e433687610eaa3c347bd80770e8628cc33385b3066253c207cc0c3084604ac01280dd089a01fc0248b0f016a03e437c8c3e81bb01245878181021a030c21180bd016a04ac22383ef003e009422683eb217a2c2406e82d9141a16b4615806d0df203e48f9872081f3249462240dd809202f40c0810d077202d41ef834f151a1ee41f583ef217a2c24041835717de08a42d68339242207f461f40c3809202f405a818101060fbc1f483eb01f204341dc80dd158a2c3c06183df06ae2fbc349816f028229e20b7c049017a060408683b9016a0f7c1a78a8d01060d5c5f78339056630fa061c04901ba02f405a8447003e0094226816f14a20d5c25580c282df03e406e804903020434562824105ca0fbc1f483eb028342f4366821081bb060402480f9021a04ac1f783eb0f5a217456180dd149e0d2c34a87e913822364a8e8a13217a1b34b3f40dd817a02d40c08049021a020c3d6885d1586050415880dd07de0fac601943f044e08a450990bd160d050642e80bd0302012408683b9016a020c1ef834f18062a2c34a813fa2ee30fa086cb1710ba2c4a07cc049017a02d40c0812b07de0fac0cc80f906ae0b7c1b0919b09560f7c58b8bc9161a29f41db83b3046a1f5c3d6867d045628dc551810d06d21f4c5488341244204fa086c2df06ae0a2c35a86310f0503e605a80ef01f201240c08b171792295434a810d152245dc534410d8302012458b87ad033202f405a834f0fa217a411a8a7d07be089c0a040f98332012405e80b5030204ac0648b1706d22c145e48a550f5a03e42f48a7d044e043454887d3046a0f7c0a0c2b1287d0436100810d027f14944fb410d8d1245e43d040f9960a2c5c3448a550056007c1ac834f16ce27dc54887a12b3a08044e086cb11b209449aa8a7c819302d40774049816a060409580c90a4601241c0852d06d203be5af8a0110150386296836880930324296804881bf295c5258a3d040628e2024c0c90a4602f40c0812b07d6037c1cd804906d22b74548835f22da145c2988a55161a2ba44fb833d0a81037e5af80b5017a0d6c8e387df02560ac413084eb01be0fbc01283eb01c242f407786c911c6202c3c8904f221503be0648517017a02d4015801f004a00a41f587c30d720e2450180f91412285c2f684a51db10386012844d1879) (q (ReplayFast.packedGroup 6 0x159a0a1c447003e01b40a141c395b22b543388ad2828708e4024828b03fe050c3e08241016a0124165942505c1050e0ff824103860a2c0cc874b016a0124015801f17be0b2c1c08235058219b435286bd058a0e3c118821d10b6050c3d2423187d20fac5668a1d046229a20a1c049051606641f783ed016a08e40ff82b50f52201c22981c317be0b2c1c082c110e61d2c11a866d0d4a1af4162838f07d20fac0a18aa5140e51248379124858b02d4162885b155e29fc114833d17550b1605a8049102a2adc586848915210b0605a83e907d6020c21b821110b62b3211acaad10b62c120ffc28b033208e405a804903fe2f7c11a8949148107fe14580b500920fbc1f587c90f821f340ff8ab3155a290453f919b14b22abc1018bdb136907fe02487c10bfa1154015828b28c608e20e1c0b5009211540158aab03fe070c62a8a0e83ff02d4555828b047201240ff8a87058a1eac3e487c115d60b041688a4885830b6c52f8a7307420b02168caf50d1645dc52f42c5816a2aac19d8199056201245ef8afb074a0f3c48988ed0596464c1c08a4915d608045e541ff8516066402487cd17be02d4015801f05960e3c38c9193141e297c5758a49043a01940ff8e3885830cec15883ef07d20f3c48988ed21620bf457581f90f922312145c239056214740e6c0b50092073414582c085870fbc1f4870b0c7d0b063918aab156621a455841cd839a180c55542bb85920b545314239816a012409582b504722d6410542b58fbe1f8416542b3901638e408a8eb685171f045ef42198112393206fc2410056007c10c83ef07d2037c3e4863f0e162a2c0fe8a6284ff47c49ff824a84c70fbc1f6827f09de1f8c0ee87c9229507761f783eb03ba198a05ac9cb009102be09583810a5a292c1f98a4281070fa41f5843717e9015604b8e9880930154057804914a60b145334055816a020c02a8455088e0fa41f5826d00922b1c21b86b30e2d02d602a8447003e30a40018c08810702d4041424f849e3a5a10fc9eb038a2a9a05acc37016a012414540b5815e02d410f8a51149e2174529421f856a02d410f8a8d03fa299210fc2b3043e098c3368049151e2b1c3d986a1161608a48bd42b5843e098c33680b5015e01245298a8f162a0acc56386a1161608a4b1c88d511d655b2159c05504db0fa41f59140844b3af42128ebe843f0154057802b003e087c22a84470e1e0892131c263015e02d4277802b003e087c06f8eb484c702bc131826d00aa02d405782b304fe3b12159c3ef07d6199c33182ab00aa52ba13fc5ad149a2c1c3488b0884db0fa400f826d278618ea136c0af2439098e1f483eb17ba074c10882d31585089611280df2091091e77581e3811e398a05ac0af2c1e02d20eec455003e0094226802907d62e6c5b9873e817302e452782cf156102e616982d5148102d6057805508aa111c05c870f016a1adc0248a5316222b1c16982b2817302bc02a83e907d60b0c05c84370422074c30881dd158502e616180490171077655f8a8105a6080437a9048817302bc5298b11151e2c0c169833d0f7a080405c81e2833746b40cd40af809202ba093c127161e066e0938b070ce22bfa093c6830cde19dc58040af815e2c4413f826d015e2c445f8822f00aa115422681270e7e091c0cd412780aa02bc588812703370acc563412797e201541f4819b015e113422a826d2922049c36183c3119a14540ee412797e20f0c02a83e9033602bc226845504da524411780830e120d5c19b8263024e2cbc885424787de0fac12341dd845e009401480830e120d5c0ee81d5227d09b60578b1117e2015422a844707de0fa41f590bb161609b438e8b190786577c15a870f0576000c832906285772c4402a83e90ebe1d4c0019084856b02bc588827f00aa0fac0578b1107d20acc56386bb086d0ace2528ebe851709fc588426d815e2c44136827f859a299a136c0551d91093e0468e54849308cc123c6af0ccd060660b82bf05822ac2057c18100922b1c1f580af07d2084211fc323066209a20e3c34d068a2aca0c0cbdd015f015409580af0ee62d7c10540af8d6a015402481810efe2c643f081c680ab0154057823588aa00aca3140838106012455a421387d659fa02ac3eb07de02bc02a866d235a115422383e917ba08445618ac10cee19bc5628abf0f861c5431b405580aa0894057845500562dac22a844700aa1c3c11a8083042508d605782350d861d12109cab104262a9211ac05508aa111c3878efd044b08945338a6114c508962ae86f90dee2c0a02ac0af08aa111c1f783e9089a0fac041804903022ad458c82d907721c5402a91ad0c6e1d0c3c8884080ab11541f4844d04b61a8cad780548427129477540af809202ba107c1c501ae45320ebc0d7038a03da0e9c3e907d608445c840b587de0fa45c940af87de0fac52980b51606075c0e9820f1d6a19d458580af0cc5083e05a8b03041e294a0e9c0b51606294c0e9820f83fe299a0e9c1d703a62c5410786bd0a5a2c4457b84a71d5d083e0eb83e907d62b1c89e8eac83c719b412541d7816a00ac00f821c816b074c58a81d716c2111c0eb90ff03a62c543ef82b108aa0fa4012844d07d61adc969869f0d622b1c5858b110a3a129476c8ecd1dd6103c05a8ae70fde01f4074927a83af074c58a87c308aa0fbc1f488c50b85) (ReplayFast.packedGroup 6 0x2c40418143015e145c07980b301a603164f9885513ed02ce25f8083025602cc062836907e6215456240f3828601241f683eb1002467a069c0830172066402487c917be034c070cac510aa2b32069c0490fca02e40cc83ef07da1f243d48807019a1a7435a866d058607e4041834502860fac06f87d910aa29445848a9f038a0b3c126822905de234c8a681b501a628cc2d8850a81bf02e402487c9019a1a7435a819917be020c58b8a55161a1ec41678229287d03160418345097e02e40cc812b028601241f483eb16022afc0e2885504220da433690d317be28bc5d080c4815f02c425f808301720664095814300920fbc1f483ed07d614ec3ef87c123260e043d48bdf015e1fcc403836906860b3c3ec80b3038a037c55f8ae1042219b4352820f04522bf206fc3f30f762a5455d82ef095a22bc45388ad110e23642ff8605049502ce4f483f313dd02c604181430a5a145429780b1068a0d1c4f940b1810602e40a18049016202cc3e480c5160227bc57082ed038a215406b81cb160a1d3c45390d3284a19b45178a750d0e2ea457e40b3810602e402483ef07d202cc42a8b010e161acc31b40b3817206640248bdf01661acc58240c58f921f3454440b3817206640248bdf019a2c12058c3e907d602c4336843681631eec04180c5016202cc4f987e913c226ec47590b0816303143dd804901be2a344f980b1071e286206fc0830172066402488550fd2270c44180df01c22ba41df8a8481c3075c04140df8172066402489e5077e27da062c7bb010602e40cc8049018a037c3f489c3110603cc5ef87cd150a03844f240f38106215457489f701c30714aba40df810602e40cc8049151a2b944f987cd038a035c5ef80f3162e220c1d2891514ca0b241e740c58106031457289f3038a035c118878a818b1eec3f489bb11d6560a041c0b90256050c05a8049018a2acc06f80830f561f2c3e487cd154e2ab453f83f306822a9428a852f0fd22aa44f389bb01ae02cc8c491830e9e06fc2cc81ad0ac6179a041c0b50172050c0628ab3010603843598aad0f5e1b04520834b0d4e2abc0cc804917be2adc06f85210a2a14bc3f48aa71552279c4dc80d7130a460c41a89ae81c3020c05a80b902860314559812b00920fa41f68aa501c2290435a8aad07e62a9c2c284f30a1a14940568aa913ce035c0e391850361038605a8083154a038455780b902860314559804907d20fb4120834b0d960b0c0fc824d11b6237444189c503522a9c2c284f30a1a14940568aa901ea279a070c0b50172050c0628ab307de0fac128919b0d3a29ac5208aad057a089c3d7943e810702d404140df817202d40a180c500920fbc1f4866d01be1f2468f40df8cda2acc5ed8aad0d162f92066c0b900920fbc6aa40b9816a037c55880490172033406f8b0f01c204ac42a8b1317be0aec13040e18cda0fbc1f587970f92066c13140df819a02e4336812b016a01241f783eb0ede1d1c1308bdf04c61f248d68126819b02e4336812b028601243e0852d063a470c5ef821303a60774561867b158102e60958143016a03340708aad0172148c55383f316b502e605a81cd01c229fc17680cd155a02e409581430092115422687471566200486987d70682037c5128aa707e62a9428a8aa901b2460c2cc942d2316210c4dc839d078617d48c7915d14d61abc1138a4081c3033405c81cd0256050c024886b05aa0984070880121a62f7c06f87c115b22a345808a3307e60bb419d81bb07462b1428a8ae50fba03640c081fd161208d453c8b5103fe08c61018a6483ff0124095826117be1f0458083f3089a00940a190d300fa07fc4928230846b08ac38f917e84632c040248801088e007c1e1884100da299497686f71e8907fe024814321a604ac1308bdf0f8228cc226802500fa3e3480d807714f20f0c51f41fd87de0fac1244181817221ac0248143039a033407090d302560b541308bdf0f8228cc5808a8d089a009403e80b507de0fac2bb8a5104023ad436390bd14f20ba403b8f8c81c321640958143016a1d1c29180e0819b02e40e6812b028602d40248455089a0fac3e4818104c22f7c3a385230a6245b41af873f019a21645488add13ee295413f81fd14d1033600f8029019a2adc53f8aa713ce2abc059871d1cf9060605a82d5059a296205cc0b500922ac405c8b0f10aa2c4c0c087c917be0aec28e4181816a2ac4024814301722c3c42a8b1321a628c41d181bb10020734545833b0256037c56b851f1586145457180d9230650b42cc89c51086245c1e18181079d037e0a1804908aa111c3898f9e817304ac0a18523050a01240a1853113e2148c56b81cd151602d41af80b9149e037c13f41cd8256050c05a804907d60bc43e68bdf039a2ac45898855161e148c298851722d614b44f88ae31586147c30a916d149e2c1c11480b9041d073602487cd05e22f7c0958143016a0fac3a385230a2e14b40e6885906d22ba4566916d094a2c342078ed8839b050c291812b016a0fac5538aa9154a12941f98ed9155a103c8b68aae828702d40a1804907de0fb415a8c5d025607fc05a8ab1039a36c43b4826083ff04ac05a82b5028601241f783ed03fe0f34130953c83ff07fc05a82b5028601241f783ed2a7a050c0b28df483ff04ac223801f00d607fc11b826083ff01240a180b5056a))) (q (ReplayFast.packedGroup 6 0x22c7e541fb914207ea1bbc49d29224c421b6c6d92db90dae16591a325c90da640a94e121e1046e0bc811a86130c24013914286cf061c079421d898e1dcca0d92e5102a17ec25941f38296072200fc7730db21274a48847b0472131c2328da11d123a7404d93811dce007c2ab91a30515034e2fb80d2819f513459484170ab613a406740f588e6127431986d90e2e087497d84d5008e13940f980f486c34e1cad885610f2a18f2067c795061615840508151019d0d76ad8820486b70d5c92b4359a72a0812110cee91d7e090c757411f8042047a0f9c23f16a607cc2fc865f2a2e08821abc32b22c6463a1aac15f0206011c23884ed2a561794a58927f049a525a19cc1030671095609a8254869b0f6c0f882932b82319cb88826f0697096422892f08693040ca3e430986120574a45434789aa10121a1c4ed049a136a1a0c0d10a424bea19ec4e510761e1219dc45f0b9659aa19cc4e728210cce184815d2916032c01384bf2d8e450a194c40d22490c9e0a5837702450c8622e845f1ead0b4636e82d0819304bc2a280c8863b1b7ca82431ba69a139218ac4770db21dd414a9645262e55943e485f703ee0c5218cd4bb04dd0c5614a95a1055e582a189c775052a49a4ad082e70bee0f547c987410932203442140ff81fe063c2a5431182065122180c16509a50bfe73085691ded06a63bb81a885fb20bc36f849f171650ca0d4c29f03524c4217bc187168d0bc6272840280e3588403842ed9d8e189476242e58bca2e3a16fc6e109a50b76372821285b7176409542d98da2084a16ac14924050b4eac28e648597126416542d18ab20812167c4251cad0b3637294fc859715643718204858b550c74242c382aa4ab20a1c49d0db21dcca48814285831b7c8dc42bf9c9a013c73642bda7e21632142c3732a51083e24c820f05090aeeaa18e4e856b398c0278f00855f126410e8284854b11ec0cd931a851711ecb22428589325244870820484ff01849e8427588564bfa0c0c7750301075e13e81d283032094a0d412b83ae04ac0c0826d9f12202a131c37504e504ae0eb812b0302202a00fc01f0651094600f8b88849b007c1e8424b803e4b1a124c01f1671036e00f80da8473007c8724237803e437a11ac01f18e908c600f890a8453007c2a64227803e1ce210fc01f2449087600f88028427007ca0b420f803e4eda106c01f0419081600f8458805b007c01641ff86da0a9413840f5803e1c5c40180f4817316e405c40a7814e54620a1c01f0ee61b6423b90e502862db43c98653295a17e20fec027013e5b8a0eecf8b1e5a023c78141d7ad72060674d90f90301074e2308763219106060c081cd1d3251c4212804d07ca121402f8e9f2d4239a401c92fd1236074c75295431cfe1514099816d01365abc3688879052a3a9a0e9d6a11cd23a7c99f81551cfe59240e14181830239420e6c181038d072e2a1898e838f39440478e9683871094a6d4015802a10fc4688204837f131c2bc4181a77643e40c08e990306000a0dac5430b9615ea0c0d0f903021bac0018e988303060402093c31d4906060c093c31d4e3a6c74c803d084a39a4a8794711d3d060e1548183262d06c600f94e683531f8c871419ba3e6006424e877712fe01b42259490818f18a430c80c683334ddc5de4181800640b20a1c01f0db2127423b84f11051034e8a180d32a4104aea028ea6824f052c62140f5843a086c0f987d30f5103ce0a3958a81c31b7c13a40df8fa60d4418640d384661a8c8b140cd8aaa56b2063c63f0c720bdc2389279214613642c740c5976243d461040b9803e495ca418842816b00c409b806681673bfc1218eb8816302247cc40af80ae4c0c24b8283062a1082041c3730296586c13a406b8fca14d2024d50d1d4900ae77384251db900a677084251dd500969d690fd018d007e04180b90332050c0248029003e14b42908ad910aa2b74869942514022f7c5148a6f0f921f3462f8ad31506178c8c5872f14ba070c629401f8052020c05c81430b9202d402483e907d6007c291853123260e0428b838d043e27ac5228ad3159e0844167868d01ae1a948a6822915a9007e01480830172050c024844707d2007c1f5802515b22ae442a8add21a6509450080f3145229bc035853a804b020c05c81990256050c024844707d20fb41f587cb0b0a14342928bdf09e602b40158345038a02c405780f10bc6441c4588883138a2454108866d004a02cc58b82c3285a0c2454840b3817206640248bdf010607141a2866d004a2c5c3d08b04804b0fa41f59125010621541d28ae5004a3b6404a83ce804b020c42a80b9025600942268425081e3b9c584883504a23bb403f80cc8163038404140af838a0aba015c0c5010500a625f80830256050c05880af0a621464059802906d2215456283f3160100a60588049028602bc298808301720664015801f004a00a4869942517be1eac3e680d3158a289c536831115020d1c1d182bf03b20c6450440d3828602e45008049284a434c25f812b016202bc29885190166020c22383e9003e0fac1f9832714ea01ae62f85e303b2462c0358211019b1ddca5740b38172066402487c917be02cc06f8acc816702e402487c9019a1a7435a82c303f2020c1f5885515ca2b145288b09095a0d0c167826d049a103c3bb88d31dc644b441a84f8815f) (q (ReplayFast.packedGroup 6 0x352a223c039006a38ca21fc495034210b620c83bc884f17542e69036882f17742eb85d1207d09a61af82ea847f2d4c11f8269218608bc3a443e99a9a352c4278ce6877b4d4c9d48336846b050c880818304690ee64248d4c81cb039401643b197320ec46a7886b19d50ec6432886310ba33a21ccc84b10c633b21cbc4210a2a10721b5c4e901950d863f2964083bb07747c5809707610d3e20b8e4686473d9c2e68f6886431dd417542f389ae5462157c463064106d66a891151a92215467340f999ea0bcc6b180f910ba33ea0c1d5850287060c00f8ed9028616ec0da424f87320e5c1a79148836b050c23d9341036a569c12742a58c160eca0dac14303060abc0da9461077106d6152814328c205a402b836b08f64d0424a86d90d3206d41b08713181a01fc03e83df0e620c8c0748bc2836b05a40a1847b26821254165855703690dae6138142855f050c158851d07d20abc00c93c28307050c2dd8182846f143c7e641838dd636c40a1847b003e4f140c1823706d60ef476d8e711d0e175c87c83eb8422536c76543bd82861bac6d8818308f61b6424c82050aae0b2ca3093c300320abc0e38169036b5b440da865d2cce0e3641587a8855f11ec36c8499040a1dd4ab2882b055e19742da94aa86d711ec36c8499040a155c3b9949106d50a9687c814283071bac6d88143003e51841c6818302560a94a8f438d82864cfc0aa93c3003243e4a30847b0db212549a083e9049e0d843898717104a158425c84210e624c0c0e3424f892a1b643b986592801060e23d81831db6396476e845f00be023c04685430b963af4095877521f24cfc8838ecb02522cfc73841c7849e025c0e3438b80ae376428a842086ef3aec2158ec4862b065441e85c0836b015c24a930313a61cc42db41978bb25b520c0c45f0369050e0c08143003e3b620c0c315295e065c0a181811b921dcc24a86d90cb2463ca488058862b56940c0419783025694a5795a5056214743b984950db219648c79491276619b40a1826d1d9a249421189d72caa4d4a0c0c235092a1dd414a8f930cc257fa0a1c1810dd636c400f81971c7e0c540a19126862b007c0cb8e3f076e065c0c086eb1b620c5213ac5530aa209d20cbc197046b5a0ca5741978302125411a819684eb4e4410b4181803e06047568e39071638e4a9a894c83030ddc1f581810e360254044836300ae39720c0c427295e0fac044838d084e0fac1bb82750302395a13ac03308c610ac13a891f12820ef415c8e5e877b175c019846304ea024c728892121d2125428285e328ca393c4b983111c990e3621394af084e0fac1bb8089092a1b643ba94910dd636c473091032766196414e838d0846275ca469353215a0ef2213d68306ed105e04a8ec487d70fac72142f188e60d642af82f0882b13d42d243f582ba5aca1f5c3772d060faca5743f388e62ccc98b83ef803a101202cd39d00b20fca0c0c6eb1b6210bc0c043eb86ee0fac72286d90dd636c43ba8e31082a38f41fa848507de569c72343ef80760fba20ac4950db21dd4a4886eb1b6253ac21780190b390fd624a9491084610ac72391750cb2275c14e948d07e74d4c85687ef19850fbe22f8275123e250410e43eb86ee16641f4c495032d06069d98473092a1b643ba949103024bb49c8861d0c5e13543cd8b5486ef0fac1f48377003e0ede04a8ebc86ef1b643ba86eb1b62007c1db8edf06ee0fb6049812a876f168433683b687d7007c71f43e9803e0f868938e3e87bf26b403e43b388ca0eca1ebc5db02e616021e8c01f01610efe046812a876712c44b381be870704f41d9431385060d94ae841978eea56848af8196816302c47d19066816302c4784808f1e9102c604a80b0830712042428fa4803f0e0c189801f03060e9200fc40d0706007c2d083b78bee574a1c1c31310160edc1c183b98702396a1c1c3130706202a1dbc40d0256025c1c1824e876b0a741ea82e6876717342a183ad898e00e40a7431386da0c4a1d3cda5074e364a1d4c82f172d0e9e04a8d708717025475443138716007c2068312859f05ec964421d8bae1db425441cd86ca4b4443a41a7812a38f200fc01f0706069c136801e834f518436c801f0ee60ac428e8377043a19b40e681a7059e0e3671889251cad073636c801f0ee60ac428e8377043a396a00fc21d081a0e341d2933f27864f142dd81550082007c0e680971d8217647368e8303863aea00fc3a51cb639cc772801f1d990e9660796b9166a025c720439b88da151409a9476872b39b404a8e32871b0db41c5432990aa2ee210ec21d22020a660399585295d0876206821d011a04aca30838d043a1034046812b01121bac6d88773053251a40a596551ae20e5214cc38d043a1034046812b01121bac6d8804d09161dcc36c955f07b651a472181a72caa35c471c8e3505060a7414c845f0a8a38f4194833700763814719815d01f607a40ef85c902e2063c03c839b1c890e3610e840d011a04aca309135043b1dcc36c838d07020ac4aaf851d034e0e9423d93c5267e4bb4ab28e73025205543118617055e3b94808821d1d990e961c683a180e6202a1c6c7732dfe0e321cdc8971132226c48e892b12e20fe420a85a90bf6190c419911b0e7d0e567c19525071f157c8c0438d80e60e2ea3094ae870758849e143819d7e022c74e437d9fb2) (ReplayFast.packedGroup 6 0x5c427a89710b550beeabe829a85d3029c04a94611c79029e14d875b007e007c053845508ba00ec17d847705d255f442295eb2316559c0c8870f216a17ec11283a285d30bec14d875b0ba220d401f801f2ac24d648c5956702de0ba41af85e507610e8eaf482ac85f7029c22a803b08ba0a6c3ad803f003e0f3c17d88452ace064485a8225055a24fc6d4816e85f70f3c22a829b05f600fa184c065195103560d681cf03b62fb467b83a301aa0c2217dc75b0ba220d47608d931a9a1bac6d894611c760a047418135177254540ae8ebd038639b206bc0d705f5115622a803e899b559c98144aba756190c1c5416f908a462cab38191076a0202053c16f053600fc00f94611c7251843758db1014e38ea253c5c719511156a358eba82df05bc01f946b1d5105be14d875b106a007c0b7847702ca171c253416f88aa0a6c3ad86eb1b6220d401f801f014e05bc0ae873d094f32a4244c065177105be7368ec12a1e0ddc0b78224814f51a405396532ace1f8c0b48daf2be6367222aceab0dd636c401f8ebb1b2e029a14dc29b08a7007c776444d827a4a6c87581be8537113400f9461041b025472540a7a8d20a6c14b83db05d653a49fe92f100a64bd4af6820d104a029a226c01f1d920f3ea35803e871f2114ab395bc870b17ec145403fa8c200fa190cd4d26b2339a18bc1650bca0c8201fc03f295d0c261a2915085031b7c1c28b4e807f518401f40f78a860db201fc03f01bf11dc41781652cce474a01fc03f1c8200fc7738ee5007e3b34158851d003e17347768e5b106a0f6ca34956701be353465480651772052c0e78e8902f62fb206fc01f1dda20d46d285cd0eaa3ba41c28e89026a05ec88b858112de39cc4b1815d0612497a01fc03f1c8a0f6c00f8e4b0eb620d400f80c1056214740d686eb28d21884ab3822f19ee32a414091c111c2237c9f788ab12222c941a283cf062e03da01fd32f003e02247328e5f0eb620d41ed80891cba395c158851d007e394c00f94690c42559c6548065177205747268455098e080c69a80df19910e160a581c9871e0722184c86516f90abe0ef839106e647420dad461036a09a623995e2836b00fc0da42239a4a33844278d26836b52bc00f83db0e224e1c41f80f90f8609a201fd101007d050e652885518d1036e6a881b501b621b442d8d6481b706d46a88cf710a633ca01fd4af02865c1c417803e818335c40448d78807f00fc06084732c89030601f830907b6050c00f82eb229e462c06095ef003e546c1c38ee901b63dbc11d87550651036e74480db06521d5477641238296048a06dc1352ad5030606d8e3d1c86391c71980c11c95036e0448e651cba39847268e57018310aca87403f803e050c8c585fb0c6600fc15781f12bde4484147829106ca0e1490d83db2a360e1ca7480f52b86079406d852f27fa040c0608ecd1c4a37c45988de6818318c41348633089a03042298223085636b2060d32f0c6617ec06084551ef1030631985fb265e113422a80c11c7a111c21595f488ab022472f8e5d1c9a395c2a183b288a7338469188551a4d0c26081830886532ed41948b7a889b1db43ad8efe828753d40a142af8aca43741578f5487a3211441f831f0f221fc21dac44527ed050e6de94af0e22007c6de863107b647044228143238603e20a1c3db0c41007e0a1930f003d02e622780b8837f11940df421d88be0872062c66d018908b63b5822c82db01840b6439990ca0e621c5c4970715098e3748262836f1efc0db436d88ca2cfa190c4330db5094e01c861284a31c6c5b4424b8e562cca10ac471042908fe3a88880816302c493e416d87c605b211cc69904a108d62188b8284671a64497421b867e1a5a107c05f09f5066623c859e8307415437340f5849606aa00fc01f046a02c40a1950301a1039e03e80d3830e0e92068c3e11db102c60a1910102864c3c00f82350162114c0a1910101a2034c0a1934b0dd636c41d380f481a703440a1934b07a1034622a80d309321b643ba949102861bac11a8db101a20a7c2d082eb0466162c12c819881a308d40a181830eea10dc00f80d1089a039c253914f01a6083c2f1880a841f19e411c873b05cd039e10d916b1841034e0a191010286034c9a5820f003e08d4058849d02864d2c3758db1094e1b645a980f528320c9411f40d386da060c069847725da0f42069c143261e007c11a80b1046a129c107914f02861dd4068843701a6039c2f384271a1a343c4358cdc81a708d41078143086e03440c1877504a6007c253914f089a19e48d687a30f26034c27989bf0b92179c3ba86d925ea5244976845b0dd6007c11a8db1076a4fbc29d84f51db21db48938ce11a462154244420f828644040a1930f06420f420c1c6eb1b62129c0a186d90c3e18c4385870d041e060a1add15f07761d0211ccbcf099a06d20c1c143046a007c253870b03061c3425586d9093a08e41ad868e899b35443c444b5825640c2259c5e325c5129e0a1930f0966050c88084a68967050c11a801f283611ecac280b08957440405844a78eea0f42244cf631ebe3d842a1941c87a308d41e840d1884603441084459979e116499a8ce288b3344c68888491a1d11560a18235003e4c3c058445387b6202a134c8e304d111367b2892520f5109e20b84272a5e40e21b8c82506e20e4a1dccd490772))))) (q (q (q (ReplayFast.packedGroup 6 0xfa40bcc3d10761054601996708287429c72540dfabd6462c45b40658ba21bac6d880a108e60fc400f85c7037601940a1883502f2179c2b1882f2abe593426f96671ace18bc1d580df1a6a1edc07c838906fe332466b87f91042273c476890d036e132c59284ad0a3235020a1c0650142007c87c807f80fe392a06fc7df0a2e14b499884bd00362dd206dc8e3233218bc38840658376028400f85d10dd636c4032883502f20d0406d86252caa4f6421a8335065e1f7c36740db856211cc2e383db106a17440bc946905d608bc0ec946d04ce036c4658351055d036ea3483db05d608bca36826703be51ac8e840658142007c032866d02a101961ed82eb014243e400f80df037611cc2e38269229e205406d814b0652050c0328e4a8287050c25340dba1f205441ed8e4b1dea036c09a8e9281b7022423180db24460ca487481cf12860ab421481c928d63e9a0e4c9d31cc906ee3ad876d0142007c0a8c6eb1b6236dc9ec8efe8143481c05040d788ee20bcaaf966705790286050803f003e109c2f380eb01ae3b9c61393c508f63b4477d875b15de3bbc0a8812f02723efa0a8c4832cb60db473b40eb81423b9c0508e450126035e01f8ea10143481c01f85e701ae1754050801f02a207240ed8835091a06ec23d93c50b8e353457c875d20d603ac7ec41bb8142035c01f85e702a2007c0e481db106a17540dd81db0eba303c7a541db8baa007c84f90732482150c00f93c51fe204e41c283b28393175482e90870eba0f3441a832082a300fc2f380d70baa028400f815102f220d42294179864235341e3918b2ace0ec45a582e282a300fc2f380d70baa028400f81dd02a211ec9e285c708a620d42468af9267e04a40aa828702f23fa421d900e82f30f8c232836d167a3eec4b7936c82a3077401f85e701ae1754050801f03fa114c3aa815103923d9c8e0962d2c5e2114793812f02f107262ea801f03924704b16962f108a403c09681788393175400f813b238258bc422817983b62e9a0a8c48d056214742f385d5003e47044228cc11b963d9c7b58f0b0a8605e45f385a9034625bc0e4815112c64b6478c41fd906a3bb20eec0a11d99076e1bf83870732354a06bc03f0142409c903801f207a20d421385e701ae40843ae838f1a99035e81b85430bce109c00f903d091a20d406b847b0b8e2be423d93c300de00f4094836d1f95035e00f903d01ae013c94a84b481af330479940a18142025c0ed8835007e035c05087710ba2007c11485bb0bcd076e01f801f1d4d035e050803f05620e92050c03f0142035c07bc5bb0749035e07b93bb007e035c07b81db0333013c94a8e3e81ef03dc0508477007e007c0ee85c702ee174441a81991a99077601f880a81ef035c01f801f0eb63b243ad80f72776076e00f8e4a81ef007c0ed40a181ae174401f801f0bce0774050823b01ee07f41408ec883fb174400f902504560e9207bc5d103fa0a042e88aef0902392c23d93c300de00f40948ef501ee39f20fec5d1025607f441a84cd1a9908ee2e8823b1dae0a0641a81bb9a9a0c8442283c503762f8a11dd02f1e5e08ae41a822988f6171c6a640a18ba205dc41a8d4d06421f8442292f926b220fc8c583c507622f8c1e881bb1d2e58d45f180fd1ca2028408d417782ee3a9a0eec03f01ae007c3ad81db03ba3b243ad81fd094a392c77a93c3274a00f473e41fda7763cf20eec75b1dad076e3ad964702ef023473240eb827203da06bc03f00c6035c075817703ba0e94231801f00fe024c027807301fa04ac5968057092e076c156842308563a8ca668dd913a64c0c60680e90a062e74856822926e5076e24b8057106a12042e881da83bb00fc0498e9883b724f406c93ab12720a0c32190b528fe10820bbc03f003e024cb2340eb807e330206bc5d1007e007c2f380d7106a1d6c6a68321108a4be49ac883f2316559c196832b073a0f1466883b10f3e1e746a58cbd17c60bbc1e880eb216a04ac285866b079605dc0ba8d371a8e55a43ee822b2d1503ae2e8875b106a35341e28be30fc2018c07e81dd2c6a028408d80931ca102863ce8791063e587c050830d06e1035e01f801f00ff024c753403f80fe3b9c03f94611c8a025401f807f28d63b0a03fd20705f6035c03f829b007e51846e48dcb050251846e583231b921d7441a801f0dbe07fc4228ca91a9a076c5dc823b05d20a8436f81ff27de0f640ea833703fa4bc402980eb2bda143487842fb8536035c03f803f0eba20d400f835f0dbe07fc4228ca904ee4144af7830917720bec0ed8d4c86bf1d7441a801f0b9a1b7c0ff88451a9a32a40ed848885f70dfc1c38cf710ce359a0edc1db05d30b2467b41d983b2035606a8b24850f40442a3900e81af01fc01f946b1d7d029eb55858080ff0a6c41a803f003e17443ad80a700fe0a1c42292f9107e559c196839d03221e7c3f990b50a16179406b428785f601fa06cc49700ae1d6c2e8848d106a251449e93ab135224e432192750842110420a407f807e007c03f884525f257acab38191215601ea06bc32119a232f45f18d3707920bbc14387dd01b221ea03fc2e9014e0a6c01f88350ba21d6c22e8d4d00fe518404a91251c86349c2a1950f0a5e14b42908437283a2c946b28d350cda035a03fc48d00ae125c1c584ab00fe190c254828308461cb44e9841b134a) (q (ReplayFast.packedGroup 6 0x11c40583db01821c6c28e81f1165e5c44ae080f527de211c0f381df0ef620d406a41d7806609f49c181d6827f02247308757024a393c72f935d1c9a026c2178473026a150c2e580c10906117c36f83f3050620d409f896124be15e440a84bf0e2e2dd414dc62f0c3a00743cd829a827f150c8688939128e4b6c2d2872d06ca13d432182730046107a092c089024a4c1c731813f04fa07ce9458e52827f1d44369808903e604fc72641f3901603047d941259016022473081f31cc60bc4729814b07b60dcc0f896972e220e44959812485e31b4c0eb827d133a224c94d90951c9907ce06081f3101504961b9814b29fa4804181845108ae1cdcb01812500421082062c51d0e36202c007880b1c6235c472280c51c6a0bc40d58e3285e305ec2e592c9051f22d44b79116818b202c28e8563018a0616983814d82960f6c1b9926f07221f3441886e9029903164058d710e36391c178842f02960f6c1b986f107220a4414793ef03be06148b5877b2a2e0312178cd7103e710bc36f837303e609cc22781f705e10c569838e6084d34c1c723425f9cc6022472442058832097a055c9d3092e015c05541ef8976041c1fa40ab83de0f7a016c49700ae533421084312882190439b87a32b62081405583fd0059097e239862f04d107be19880e9084219940f7835c801f003c12f426b83ee09ba0c1d11d0306112c217834684bf10bc24994eb0a0a178c958801900b64bdc33284070f3a1124b1185bd032a21020bfc29105cd003e218849329d614142f1841900b605fc0ca800f0779095e149843507b62e1c173825f04ae09ac35a91db269a18d4a8884e5101e092a162c3db030e232ca5993ef2cba0084ae240838526020a0d5c3db020605e40ae8fb32892009c04f81df0bc657040d54269a6620d620d0c42f299901ee14995d3004601ea0bfc4930bc653ac2829623003247549d740f9893205fc2178418815304cc13440a5864e02a427b855b01f20294adf417f885e068424a85e30a0a4ac418a865d27de0cf49cf4059892a10bc20c87770cb205fc8c78058823356840388119043d0a16ad3828481f703ec9dd80fb06420b14a308ed4858b03ec191851d0da60c8416285451cae017c6cb848308be0f6ca9181612d42006400e806f1cde5704222844b04e609bc1b28283051e476445d88b91352110c29c83e527de190c765839703d10c869dd83208393172c4e98171259225dc45c84f512860724a664329892e015c284850507bd0c8e07d93bb1dae0bac190ce57061b023474c4285892a0a14184c43308310bae0b092c0850b1ddc32c8495273a0164010829d06b6463c3a0845729c5020e1428457010503ee71e82eb0a3a024c0448e991d56395c07d8ed506120c2e3bc946a861303ec76a8f891dae3b4cae98293252a58bc01186412a823b2c21b821125f23b44324960881f73e2476b803307b6365c22f827d05f64a6c0338e6f026a3a140c38367119652cc1b780fa85f722444cd820885df115ca2642eb8a3a25b471e81f12b82022474c8d971cae0f6c1498c672e220d2c88e42e9906a4a42171c287051506e604d80390a8a04bc1d984b1257a06e488c42bd88ca11ec36f828b0e2a17ec40a947507f50abe232945d275907f61a985c083b309f4b5781fc8397172c0e5414da89e4c62066c4770bca053406680512bce4c2c270882303b10a6e13187a8850f1e0c00f878085031094a87426982f64b244b5818084a3118423f84252b8e56ca11dc54501364b248ec857d016e02ec9a1833f120a22aca1d422f87b20f4c19b40e5883654cc072422b8ce61cb2114c18b02960792111c30b06d5086e2e58543084a0eb2106c03304ee019a0fec8892ab9076e081815d03d107667bf87a883ab3a04b488eb8839f1b4c01241c9884614fa0ddc0951c9106d604b910d02c204aa0c4ce610c12394a0bcc15d23d905be29f923d0301048e211841281f306241b7812281bf17ec85f40db885e4c0c10b90f51bb102ce05d937b0af901963758db101b60194050862508e6072438940658142036c00f80b32316076c03280f881b7019406d80a10166037c87c8065069e20d400f918b03b611cc1a08265189e05bc6b2867f0d161a546b08d5b1a4e10bca98416f906a073c0dd840d2a6257ca06dc0a121f2036a06fc0a121f2007c2e881db02f220d403281b68167076c03286eb1b62028400f80b301be22dc0e480f98ba2353441a87fb036d02ce0ed80650ba202cc41a801f02f2028487c83a50dd636c4050801f068206d4132834f074e076407c935907b20f4c0ea8d65189e07744e9867f076a54c46b040f9869e007c07c88452ace05bc195930325ee07f4128864919e221846af41fd876e38fa0ecc3d103b2359a059c1db00ca174405940db803e06da059c0a1016643e41d240b38166036a0dbc20d1d9102cea3086eb1b62028400f8341036a099477f83a7036e4d64ab38ec90166301a0dbc6eb1b6206dc07c83d907a60754af681ddac2a4bc20dbc4730376145c296862f299a238c77184290445036e050801f02f206dc41983d901b60ee20edc065003e1dc43ad8ec883b30fc48b585310a46145c6648b251a6a35043dc8bd282f335349ac918b02f1073e1e8916b0a62148c28b8cc9164a34d410d8d408393189495184350a464b743f186c48377148c2968402836f) (ReplayFast.packedGroup 6 0x4cbc2148547106a576c15640e19c863bd428e81a91de2024c74f80891cba369c14996111dde0f6c162834d170e3a2c7588241006609f407041a99c8614740498e9f011239746d38256805b43e4016406b9d3e023472e402d801614740359535101600b40d440dba95a49a2035c51d001606a4016880b00d6036a0e9c09b02f60a3c08841999c62066472541a983524a5472e41a98112390a077c4df08e2081c5d98b84817347cc00c82ab0352137c2f294c922c603bca1a90c708e20a7c24e943301721d220e5c47105b907260b282e483571434a66418582ca0f6c2f093de829b177ca6f414187b605020a2d2a7132503be0b293f281c318243a886d308c2074c00a9699132501ae24b8169046a50cc21894cd042e140c3149234805b10bc10b938f0032137c23881650bca01ac269927f251d002e0058ebb21f2002c0169485295d00b60058ebb21f2002c76484831d76117c71d805d295e00b476386d30ea203847418545074a03bc9f094ed2c22064c00c8ebd05060f9406188fd03b226843248ea924e63b14419862d0bc610d4b49840681df3b2471d94af1d8e03847418545026a0e943a8805d08be3b0c2e580ef072a020c75e83e508fa076411f89611d52108c21485791d8a12fc90440ef9d863b2476380ef1d7a0f940ec83391d5103be2e585450ea21b4c02b849705d10386a578ec9074a061c4e98ebd01c23b0c0a5897881c30e943698e3b00ba117c2b1959b12c242542f881b2805b002c75d94af1c763b241d2802d01c23a0c09a854527c2006424d84730906364c28e90a5276a102c20384bf084603bc2eb898e81df1d5c21a8ec4805b002c75d83a5295e38ec76484831d8604fc7418135005a3af40778395026a150c2e584730dd6117c36f81451d8a0bb49518435097e101c2bc801d12c209cc8689262828b0f9409a85430b9601742418d911b1a117c2148757029a05bc0e593dd127e1edc26186d50dae22d449a92c5030a4762077c00b1d92120c75e85cb1d7611cc22f80ad0012040c97792ab26be3b142fd95311d52108c3248757029a05bc0e58945127a1edc43e892701de4ccc122814502ba2c72016c5cb074a158c98189d302e206349ae83952c9e00b209fc2f7074903ee21a9279080503e62ad8597272e12ca070c49b0ab6429206ad549038d020e24081c8810342943c090c080b34294ad8856128822044070400b81f6016406a93bb01aa3e2404080d50016013c03f400b8102035428e8083001604fc74980f91e0206aca298efa83573a4c6db81ab069a3ae20d5c135006609f4aae888f21d206ca07cc54528a603e477d413f81aa147409f856907ca06ac7468dab1df207641a68eb283b300cc09a81d8835701741ed83e505262e1c173874b03564a2c88e81f12e22096422886d12b824bc485b84291b5d06ae14983db05ce2e1c2b1877b04ae1afc3c787990fc236cc6c5883104fa1bfa09fc0d50a3a15a406a80730a3a04fc7468135260e062617f818188be158c03d962f02e20d94997929f296e053209fd65b01f34c1c2e583db08fe0a4c9708b8700f651acb1795d30dbe0a8413381710e960dd40138023003a07dc9678325252613943d483f3089e108c25e853f09ea08f2005ce4b1c6a002c72480f907ca392cb57893d1ae2117c2e5814d04ae391a005ce35001603e62b48e44801715146b8845f0b964f64723814d127e24f445a89272b1a01ecb17800b268903d66b882c4810303547c48e3f01aa1474b2b8ee301f23a1c1f6813501aa147409f8ee10ea21b4c1ed8d9d05262e1c07a8ead223a5c4412c845123b6020209fc1350a8a0a4cb17807b2c220d940b885d71dba551c08940f99c7e0fb46ce82c48107061c04140d5a1f203540c083e10bae202c22f80f90112393c09a83db1f5a007c0448e630e3604fa07cc80b1c6a5c2400f847f08be03e47238429095224fc45a9269004e56840bc836523b238ca0c0d48701ab03540c08143031203440448e4f1cc6175c1f296af12c2207492f41898302595c06880891c9e4c1c73085d7026a15146b98d7707ca017422f87570c9210a40a693dd131e24fc49e86d50dae258c45a892724be563420887b7001612b449a947925b6061648293428303392c71f8e35030239242eb8e3108be017c2a280c31252134472383e5041e5abc4b0880b009a22f42a28e3100be35c46b58d6f251606ac71c8e330266026c964803723b215ec2bc887f0ff24d0c40f84c303da4dba0c0ce4b2cae175c71f8e3108be0314134414d885258f206ac51d01aa5bec40540d59016127cb2b85630286034406080d500ba022472f90951c9a04f40a6831508e6150c2e583e508be1d5c21484a927ba24fc368896306b24f2c0c040d58286117c2b18e311c8a172c06281851c8d03163ab84d108524f5202cc0fb252a0162054c8352519016687c80c50a3a202c1ed814300b2035422f80a90112398ca438e4f026a04fe169829524d2394c0c481eb05c200cc13e82412196019a054c80b1c623924a438e3524d2009c0bc800f1c66391440e80a8824b023475140f99c921d8c723400f81f2003a06ac01f0285031687c851d1016031438d800e818b031428e8089024a393c06a93071cc607cc3a886d3026a03d6019827d25950356062851d0112049472781351cbe117c7308757027e398c36981d71ca6))) (q (ReplayFast.packedGroup 6 0x14140ca96f7066e14a4b3e912b1f990b4e12b916f1c6a151c15e40bd848a117411882d304ae172c2a180bd057b45bc72483e31c62017c11f8e4b08ba1d9c156893f123a439cac282b2817b0f6ca7780bd05790b4e1ed94ed11e6178c8b781db05710af60d5811505710916122816508ee20bcb3485e51f9a47d42c98529051a113cb0b84192611091600f845d057a53bc0a188f3048a4cbcb1e893f123a5a8c12083490432543c38142bd87b6117416982f1057a0bf600f814308ba040c122932f2c7a24fc48e96a306660902178c01f07b6117498180bd050607bc15c932f05ba0bb409b82e485db036477742e5acb60eb216ec0d91ced0b4e1ed845d29da178c0ed82bd8572022472e8e4f1c0a393215cce431c6a381471942a5aaf25832113c4811cbd07be7498ef52c4a39f20d5ce911de6589473d40bd89760f6c0ed80bd035607ba0cbc3f11de239842578e8f044e39e2082c02100320412071c19708f644040718e511d4239a474a805f0a860db415287791d450ad63bc836c851f39f40278e7081c7023414780e31c990a5615a8ee0851f393473087790072131c15e426999263982070ce7f011a393a049c09301c1096e211947b1dc509661128e6084af391408a8ef8848b0fc411280cc8483253471c423d884a034210cc2191c6508d6369875108ba0f8c2a296af1326258488886fc835304540d442319c86045477942278b963ce2112c77901d50776af8857c819b2494723403d819a51c406696371d8200f476185cb03ba002c0018e55038e033479c95d51cd900f600581dd0006071c7638ec107e20f8c28e803d044a0ddc25195a711e6089c7648e831cda07ceb57896112e500f6066963700163b0401e8e6d0bae536a01ec0cd007a002c0ee80032a46071a0eecec1019a002c23d81dd1d86172c0f98e6d046239540e38f391d060524037423183ba0334005823108460894a66849700ae5184284954307bd08c60f98e6d03ba3b0c00580cd1d8251849d28e9683e74f1406641dd819a0774a3081c683bb033400581f31d064f0c0ee8019084626ac11241f38936156c12441dd9d82033400593c3003200f49d896ad1cd903361d2800b041638ec6c9800b07e2147400f8ec909060774a5781b11d8607cc211822506ee128ca6689d309ea03340b88e83260a375c73641f3803e0774a5781b11d863b240058e3b006a11743ad81f283bb007c7648e3b00163b04a5782311d86172c2a1875b106a077421182251bb25334981864309ea0a0c94641dd9d82007c764848300161d6c41a85430b9600d402e8d9308ba0f8c28e90032a1e42dc49f893d1cda1b444b1891d1272040c1fc85a90bf605c40ae81ff06d2077cb0283d903b908c6a57800b07e253b40c991412a1e39b42f1937483e70ab449f891d07ee12fc0f9422789260c242df40cf819e0dcca47421d80864484a6b8307046103663ad80d90559085e981849b29d2581c9eb96d0840b177c2a796230e6a45c40a641d98ef256a20a2c763103a087421e86fc81c34a54095402d84b64e6c3139248801700b40058ec128e200b41d280e100163b040a2849d286a0aac6c9851d039105160168ebb00163b040ec814527b63b1a0a2c1d9005a3b241d280e11c76118c75d8d9300163b0428e87510da6081476182171d7a137caca85e5132205147414217805a002c7608ebb075e0762102c3a50a9e126c306961128660f0c404884083b300b41d28ebb00163b040ec83a91d8d07660168ea91d92120c1d280e11c76118c02e8ebb00163b0423887510da609f40ec8ebd07ca137c2f2816528050766754827d092e274ca76924502e23b0c7418101250639b2072c20501c9072e2a79611044e183208bc4710685038601694ae818f499448c40b982ca573a016c0b9277600b472b800b1d9e02e4936830c8173002c0168ecf0a3a38f405c80891cae3e2476580e10112395c0498e991b2e0d347658ed31dae192421b82110112395c0498e99018e514c76a8ed10bca574c32085d11a1503860448e5701263a646cb93111dae0d340448e5701263a64063830b1da9031e0498e990112395ca298ed1018e133c74240c79d5609f436980931d320f9423181531bae39ba05cc02d252a46ca01bc5d105d100b687c800b005a038428e80c71f12202c05c801f04be07641f08dd7006e02247308e4d0852072c72f8e6108c25614729827d022e521c05a411788c2222c49f82b8806f07641f08dd707ca007c12f8e311c8e38cc02f804d0852072c72295951c6a05ec04d854708c20a5437295851c7200dc15c893f116a21dc957811683b311c426f84352c421012063c00b005a038406381d9025601fc027819c83b3002c01680e1018e0ea40ec83dc83e717946c141d988e20a4c1ed8b8705ce1ad436084070032007485c9292818f202c28e80c704be03040ebd1cf05f906a60448e62818f1474063959502ca050c3a886eb07c206a40448e610c92075c729804706aa4efc72681370ef62eba0ebc0890da611840eb81371bae39320d4c16508c238c4723805f009a10a45cf8010818f4a2c3758165018211c40d4849f09be53fc2f2824d018d06a60b2854f250d038607090f90e36390c0448c9d06c5038687c8ef51db6390c23180890126397474f80e11de611fc149807b28d64c1cb088171030e1d2c7788eef1d16) (q (ReplayFast.packedGroup 6 0x24e06680ab056203143758db1038e05a423d849305a2007c04982490542155c8d192f72da10336a3080c48157031400f803d0052033405593c5090601ac99f812901c502ae23d849700ae4cfc0aa83292dc202aa066c0c5278a00a499f93c30252055400c89ab0846033404680d101c201ac72685450bb20eb2068c03d27760312066ce9f2a1e39a2062c02d05620e9401682b1003e06dc01682b1003e0314a5783a7092e015c41780cd1bb208dc21040cd892e0b0411c82a125ed0316016875f05620254a57930313a6390ca768283030e3914b2d85cb018a108ca668dd909ea190c05440c5805a0ac404a94af29da3914981828308ba036202dc6df0046016c1399349262d030636f871681271b7c24b816908f60b8c124828b0e2e3dfc2e9880509720e3201fd5ef224247bca6b82a10776545a016c029007a00b440580732a6a0662016c029101600f4014809280573a9c73f96af1d4900a601e800b0a3a00b4017946128e2548c0b096a12d1a01bc01f80c1084a00a40158edb1ce23ab42e585430c1e0ecc09995431d0d0306a91816100de00fc96095432ca25a34b50947128c20f6c0d5816f03de1d44997845d07c612a4128893d03aa3aca01fc44b003a0f6c2f181e903ca47f40ca933927dd00be016803d07b6002c28e802f02ca179401f80ff084a447c0f496f1020e031412b80cd0182097c45980d11c963e0c2e8876704a20b4c159932b22510346718805f084a0502066c3db02ca07a407681e507c6061c0668d711c9238d4a4080610a8e0bc472540cd822a36cc73d8e9125e63eacaa640c5805e17940b283db007e03fc0f281e9020e447c22396f1084a0f8c0c28229032a030410c825f116638c471a805f009a026c0628f8301a20334a5c891b21de21d2068c77723410316017803f01fe06142f2816507b607940ca81e901824fbcb788143018a42b4b8740c5916638c4026842508ba0334b8892d5056500fe2f2816507b60fc400f8477105e473cb3485930e7a599c3bc8211086e45ac22c402f87b61174017803f04be08c407f8115084a022412b85cb0a860af2044c5e301e900fe017845d07e203ac06280892cfe1de401f40c5803e050cb2b8e431c7e38c472285cb018a07ea044c0eb005e03440448e5d1cbe58cc17e821881d700bc11e85e307b6117407580f583b608a415c40eb8bc600bc1ed808903b608a472e8e4f2c4a3932017c3db08ba0f8c2b480eb046203fc12b8543084a172c0178d711c920b1471a82b900c2057411f8e4b23e60414a40402f8b96150c2b4965107b604547c4802f1e02057408181df02e257e480140eb8ad20fc407582252cfd03ae2b4801f265e59441ed845d01d6390c7228e4b01ea596c8018835057224f40ae810312725b940ef40eb803e15a40a6818d01d60b146db8da7050235ea075c01f031a0f6c0c4873d265e0fc40f780eb0ef210dc0c08eef1d1639d441a8131171906061408181026a399a0c6cedb1dc6543c7384189a65e007cb2883db08ba0fc4094814b03de05bc075875b0ef212a449f88b503023bbc7458e750a8e271a0c0c2e51cce060473c416f9db63a1cb128e70829b007c2b4965107b60fc40ae810303b61cf446581df0b9205c40c68191029a06240cb8db71d263bd40ec813501d610dc5bc8b8d0e96213c0b74197806a11743ad84a9127e24f448e89392542065c7588da703a207647784197acb651ca0c4c01f0ad201cc1ed8eef1b563bec74681d9026a06220a6c01f1db6367476e8e871dc6076409a8835086e2e3207fce3f022a3b8205ec165105e59a48fa828d1b0500be08a8e7b2c663b82016c03d0016147401695432a4600640b0806f088a00bc21583db089203fcb4696a128e24eec0d48196805f550c1ed952302c201bc222844901fe00bc00c968d2d4251c4a30845d0356053405e932f035257641fc891f128212a43b18e611de23bdc73c8f391d1d06a61b083db0866106c20e865b054a1d9417086a905cd053622e9535260607bc14182ed2a1e0b7207fc0190a0a178c07f9623084216f40f48195020e07045ce82e0817b1214113402d87b611741f180bd084610ac25084a3005a17940b291f503ca5bc408384bb0182373418b814d04ae06a4724823526564fbc9a9865b267a1074289927e846b38c41e08e350e0e151c1e282351c961ddc87b402d817a128c215845d07e20f8c94a802d1b9a07ec118825703523924718805f048208642638f391c6a0a140a186d3103a2d02120c3f1017a10ac25084a3252a00b40fd81a91c9208c412b85431b9a030421183db08ba0f8c0ae810303b6077c7d98e3123a238d411a8e4b092a10fc3bb8659053a566211ac05f0da64c8488b41fb84b203ac04487791c8d00b605e842b09464a5421183db11e6178c4d581db009608640168231035239247238e35103a569c0998235028500b61f181fb1c8638c47238e35098e04cc4b9805f005907ee1f1805d011204dc72e8e611c9e131c4b9802d805a151404d896112ca09040fd83b2817b0f6c22e8245017a059488f85e5088e47d40f296f1020e12ec060916f1c92053412b82ff0ece0ab42e8893f05a6247414294b901990bfe12280bd0bca47d40b283db03ca5bc408384bb0182053412b916f1c62017c724814302830bfc0a08e3485ff0f8c2a382f18ba208fa0a6c107029a) (ReplayFast.packedGroup 6 0x1d7c15894af012e04ac0158e4704ca192412182a10cd22ff462382c92a263062015c001001602541588e3d0c4a390c22f8473004a0e9ca578097025636c436f823305ee0e5438b8e35102a20942a281330bae15ec4b090d123b20d94a478206805300940008ecb21f20094000802b1c7d009601490f9004a0004016c00b0562529a014c025000250dc0054025804a000476a90f9005100960148db1005a007c020945b004900b601480010016518402a40299b62000400581bb0052125c0b490a504ea00a424b801f00ae000400582b12b3e10bc6ec94cd0a0600b4a9980e700b100b6014842f1bb205a44cb861b0caa007413184e48057025400540298002069c0054025885e5334281935d08e6015c24b80e5080d0006012808f004a00a41df800128e200b2000c02500e600bc0358025011e00ac215802f004a049401e8025000202343bb802f00d2105c07e8049004a01cc0958ea1050a179c0d1811b1e7501a6015842b005e00940348124805700bc024802b004a121402f845d07c60234b508e69098e4bf448d8921123e43a44a0807f082e3a8425485430dda0cea03fc025011a00bc01596a11cd24bf448f89411246266c024845d00d23a8c303814480d30094046802f0256569c000c02f004a01cc0008176809300940398083009200be012808f005100ae0128073005e202a012c083004a0ac400181c701060094158800300d23974936802a80d3020c01282b10006071c0008083004a0ac40018e6500d210ac73084251cb24e7400c9523005501a604180250562000c0348e5f1cc61dac015853f127e247487392fd1ca65b5c72640698056009404182b10006398c3b580011cca01a472e847904261b440448e532d4a08b403f8e58811300ac04180250562000c03495531cb901a6015802501060ac40018e630ed6071c0348e592d1a394c2eb825080d3009415880830006071c0158e630ed60004732807f2d1a394c13c881d2d5100ae0418089004b0094a3880a70056009428e8029007a0fc420b80691ca2397472f96a11c9a4e9409c821b085609a2034d53523e6431c0cd812b2d4200640298211086e01a40aa81a52d0e0c7c08485e719ba071459040a7804a00f400093bb1cc900ae01e802500525a84a38802b2776396472e8e4d084a0b6c053402b805600f401294712d4200a4a9a8e511cba01fc72685d9014f536c15d402b804a51c4b508029000239940158e7d1dea46bc20682db03863a4a03fc42b2b4e3982015cee31cca096c02b91af27625a84a388e9302e239f4b2c8ef4804b00a401e800104da01fa000c08300560ac400181c70056023c01280a7010600ac15880030ebe00042418e5f015e5a5423c8163015648a47278e530bca18ac0e740af810600ac1588003004a397c05380010906150c0578061057502ae23c82b1000601842a3810d01890096041802b0562000c0e3802b011e00ac05386d30ebe00040559431097e00940b1847901060ac400180c5a452394a055c02b011e029c369808300560ac4001875f000239740628e4f27ce3934263802501550316041802b0562000c72e80a70002120c0308545015f0434055d68d1ca5029e01580830562000c0f1402b8002550c00094712d4200a4241871b01060f8c0538073011a012403580e1005639a436981330a8a05b44b084a3037d029e000803d28e25a8401484830e3611741f180a70da6031402780ab082e02bc0958e87051e5a3c76e40af8ea2120c4e9849700ae0f7c07480af299a26a421195fa8157031405580a6818b029c00094712d4200a41f1806b01c2394472685d903e502ae000803d28e25a84014871b07c6013c0558423094651ec76d8e8703e60a3a055c03d0052013c369800128e25a84241871b019a1b4c000803d28e25a8428e8483018a141405580af2b6e439a066cedb1d0e05b414740c5a606274c0b48217052e4dda055ceb11d0205b473540a7800200f4a3896a100521c6c0418ea51cc60a5473d8ef31d2217640534001810600bc1058001056200b2017c083005e0226158820a8107007c0448093010616ec77a4083803e020c04480931dc6109405582db278a4cfc73e815529b63a4a055c01f01125184049c1b7056200a403f4089811216ec044808308ba0fc4000802f05621d7c04a94af0362449472285e52646360c22384bf07ee247c4a082ac81130224613808908f6020c049812b011a025c01e93c5267e04a4055804f084a0afc72e80e105b6536a055c01f0106595c1f88edb1d0e39c416d80610a8a0ad41f54093a8c2022600f80830dd636c41f88001005e0224158875f012a52bc1d391251c8603e4722853f127e247404992fd1c65024e0c380f3261a051c1bc844f24b5000609583a5101600040ce4089803e020cb2b86eb1b6211741f883e3005e0ac43af8095295e0e9c8928e431c6a01842a280891c8a172c85b853f29b61b4449f893d072a258c48e893902ba040c0ff836906660a8471c8835007616a41fc81710bf6077cb0283d925e1022624d8193277a0224b0a822e8107007c04180931cca023c01481768127020c062801f00e6015c9e294611cfa3a9c04b85bb13a64cfc1b1817102aa17642c08e92810703142dd80c50156020c04b94611d3d020e04980ab0ebe03149e2808f012e518499f8ea11cd239440aa80831cfd)))) (q (q (ReplayFast.packedGroup 6 0x1b6377806c8033007c00c80b080db264c0b440518262536a00cc0d90032021c00c80ff00b1006623383e30032017c01b806b01ca039c04b848b00a20194036807100d21b94aa180810a8a04cc08c924d06ca592c8ec4119812e0394073805100ca01b40388069098e550c04081330a8a012c40e82ae80e3178c23c816305be05da036c01900d6122c04b846707c60314a3880692a8601b2028c05101160162028c051023101b6040813302f64b7c95f92c880a3025c0288069098e04e4ac2804b030a4eb2028c47924d2007403640198032018c058820b0162036400c806300e6045440540198312036401b80b1012e012c307805100b209e4038939d2b4e006406294c300d2131c4c640718096036402c82790162183c31d800104ca2fea028d2a901b202c4025860f07c6119c31d805100d201c408cc2eb00c901c6258892121d2131c09c93a280a3125403984790dca0464038926d043e05dc04081a30b060194028817317a21bcc5f4405188f201cc032805101020814062848f2d1d014623c80e701ca01442aa923109c220b40ab41898312018c14c4189892a036401b80b1012e554c03486e52416493415382a306ca062407385fb0c0e5b2c03f825d086610b20c4cb31059a02020c2c967274503fe07f8974830311bc05a417788f2084a052c18b05621474052416f84fa5614025416d82ba51520b4c81d0ec21bf20aac68f06ae50620a6d36b2ab101e6868952700f1051e04b8f390101051607f8036828705ec595932d001a4ad20a0c6d32bc904c6099823a8237119c08d41098d32042200ac439002904ae17a834c825307d499c40c188f60302067d0f3019d049e2638252824b04dc0628081165605ec4fc412388d6083a052c55b014a56fa08dc3e30922017c369811a81531d740544015800e005208fc08700b101e644a90d100f20c4c089411baab64eb208bc0c52df60202084c6df262e4ce496b4105ac4a020207fc0d9022a02c207ec753039d0006000822081f300041c040f580020df2079c0012c7503ae000949a81d300046cf40e780023682072c0011b49038e0008df081c300047b640d980023baa06ac00120ad034600090a0819b00047f740c580023b9a058c0011d9902be00090808157000481340a780023f7a04bc0011ce502560008de6812700047e5408f80023bb2046c001200902260008fba81070004809408180023a2203fc0011dd101f6000903a80d7000476c406980023b92032c0011d3901660008ebe80af00046d140558002414a025c0011d5d0126000901e808300047e9403d8002396a01bc0011c8100be1b29550805b131c0dc402582d6045a010c49b0101002e1ed926e80030084000800b00aa0ac4a5380251dae0254b588e3c804b0004010800b012a38f401294711d9d009601280010042002c158802d1d96529c04a8e3d00aa487c74283e52d5e264cb468eab04f20822016c0010042002c15894a72d060004010800b0562529c0008021005e3b440128ed70da600b4005876b00ae125c02a92451d0a151c01b402f8002008400582b1005e529a016c001004200b400080211d9e00f42e58ed10bb253b474c403d8042000400582b1294e00840008ecf005e5a0c012800100423b5c3698ed10a86125c02b800b0ed60ba2017d4ed0042000402a800a804300040058095007a000400582b1295e0084721802f012e04ac020849d055650d46b683a70391010601e8e4b0082391402485d1007a0084721802f0002002c04b812b02ca009436984711c7e11fc1f282b1295e1dac23095451c6a018411f895f1c72137c2f282792805012601e80211c8600bc000800b012e04ac0b28b9e804300f4000800b056252bc01094851c95008601e800100160ac4a57802f012e04ac0108e35024e061c0a58373089e047c03e4021807a00bc000800b012e04ac71f80411c8a009436985430b960f9415894af0ed65abc4b08049088a012c0998e3302f20084174404b83660092024c03d0002002c158802f1c7e009423080411c8a172c36983e50ed6150c23f806127ba10a41a784431172108cb578961126635ac6b793c9072a04cc96f91d90af215ec0be91370ff212fc26484c3120a100c2e289350bf638e40f6864b07cd0106017803d1c7e11fc6b6800100160ac41d394af012e04ac012876b27c2584424d801900960a0c0208e4308e218348f181cb106613d47259273134608544958123080901062eb802f0002002c04b812b056200f4a5793e10042126c0c996152c224ef46b683a7045e56fc71a80610a8a01041548e4a808300bc000800b012e04ac158803d295e584414193e10032064c71f847f07ca00943b58461047e030c21189a124e6178c41981e72d2607f201ec02f000206d4005402f8002002c158802f295e000400582b101a900beb41802f21f239144e9800100160ac41d281871c6a151c24b8057004a1dac72586d3006d00be000800b012e53b487c8e368057137c238849b0a9e177c9c292192866205409486d1219900a637282a9016217dc928402580520094000800b012e04ac76a80952a923922014c0250002002c04b812b28c2000400580951c7a26f4000800b012a0ac4a57802903623914015801f0002002c158878100c900ae000800b012a00a4acb8e3c805300040058029012a38e4012801f0126) (q (ReplayFast.packedGroup 6 0xe4031c133013605841ed81e503d205c4076837a8023062c0a4819f00224e5cb49405b80c623cc158804d08ca0f8c04c8073011e0204248806d04fe1b4c06c805b278a26ac04b842300a101b603695d5012d01b64d080990562023c144849100c623cc040804d00e6014421192b11356190c0a0805b01b1018e0268063012e01b42cc811700e322d444f89630072131c2328133047625ca036c04d0132178c031809700d6023c144849100be225c4d0949f02e201c4008808100da03b40b081e080e311ecb4980d910661d4c939406d8072131c2328545013604cc05b889d1146228423e892112ca0364258857d0bf6205406040638132178c026806b011e0a24232805f27ce056c040854500c6225ca4f8171249d018e061910501b1014697e892121d2228c48d90d10072131c2328050809b02c400590f9006d011e094802303ee4e82008c14928de0b52005c00b208200440318073198201c4a5740278672012a00cc2ef019d005e2a195d680230284248871b001601cc06280e5012e021c02c80851982375c08180690a8605741ed944903be17247ca8171106a16a44b788b51f66020412a811316fa2c7c1a2839f22a5003e273810302f2057411180270146027c06592352b820c140948336801725d40088019003e02c407280e708e6011c1d48069027a002c0078079018a005c26a804d080e265c9c8882506ea098c043953300b2326c8e08844809b1b7c00f808f003a09cc1b980810b9a074a00bc473080a0a6c201400b80d6011c0088019016211cc07380e5003e01cc36f81d700d204f40368075001601fc31292cd080e00740a68076801700640588011008e01ac072801f01ce01cc0eb8069027a01d426a84bf0dbe01341f284730062017c336808700b20f6c094866900ee101c9c8882506ea098c005839303d6020417c809b002d01de00e840104c60c6a03ac0e500da0a0c36f847301ce1014201801b003a09cc1318373272202049a7809b219e0312036c6df08e64c5c12583ee808f004400c80b1137a012c00f808f0922039c0728073084610d4217807f00d61924a9d8929125a222c4b188b5135221f40eb80690eaa11b409e929b0d36011c1418077063a4b2404040478e5a1ca44298849252d004605080d90da611bc38d811f0562147400c80730162039400880692b2a137c2f28471026e0f6c0b28b97104e20b405c9219024a462c062855123a220d407d87f100e9004605080d90022012c13e82fb2535004600c811f01624a2c00c80a1023e0364058804701ca1b4c23782b10a3a1244008800f018a01b404081430506060a036c0a10e36036403f874d027a052c036877b142901b605080d90032047c00880b1085e0ac428e800f0da611bc03640118142047c06c801900fe1d3405880e50da611bc03583e50c92004421180bd0102029403640bd87ca11bc248805f0a8a083c2f788bd27c90046026805f0022150c056c545022d028604c808e80eb2c9c5be4019823e045406c807500d2179400c84bf1b05006603a80690bca0064a80891b21a2473c91b80c5265a020203ac073023e006449280e125fa246c493953b027a131c018806b00f2053c97e892121d2228c48d90d1098e11a401883830262045a00cc46907e20f8c056821100fe02f409e807900ea17242f181bf076603144b086850dde1b4400c4075815a0fc410880bd00ea01e62a28543010223cc06240758dbe047c03a874b017a04f426380ad00fe039423480310032246c4b083fb0afa06fc2fd860b102a173402596052c2e03140f896070242042200cc13d00fe0fc4108842301c2124400c90d11272251c03c808111e603142e68835076616a403b822a80f304f404d932d25b603141b28493254901d605e813d098e02b41f8821101c2124423483e30062017c05080810136151436f80d721a201e496d80750399035e48d896103ba0fea050c3f111e6028205ec0690bca039408f82b10a3a1b7c09480bd223a0a44ab940bd817a047a056c11f056214743bc80e5015a01a42f280d6815b047c072877908460ac428e83f1003202b42b186df0252595407f811907aa05fa08cc5e3066e4fbc0c785070a7a14dc0f385c10fd613cc3cf81ae81ff1de405040e187e2006404740dd81ba023a06fc4972c5e0ffc08e90a4809f023c027806a81b70f6ca3592e12ba60a845c38779004e0074a36816d04cd022609c8088816b11b49f6405393a601aa021d4ef010100fe021821d00a600fa04cc01f013203fc8d880e08133006408c80990bc602d402284e7206a040c0ae8179296240540658223004e027c1829097063102d60aa816902aa036c034846f01be02d4040888921a2018c039809723b20d94ad094ae813303140bb817b003204640b181790132036c0aa8069026a51e48688961036505de06f808082c7055406f8081208205540b1816984f605bc02c416382aa11bc4db80c482af11c426f9385102a53fc2fd82d90e0902d605a904081b7055400c8063023201cc5cb8165105a4a1ca578f8701b5055607f8036825f0a1c0aa40ef88e20b2c07740df80e604bc0319487295d01b6062807f0b9a20742a1848f00be01b406f93ea825f046400c940d006d0226097808882330e8407fd0f90033007c07f801900c6051408f40ff92ea0062038c5e30621006601b96a10031) (ReplayFast.packedGroup 6 0x5c06d800e802f025c9e283a500160f8c232809700b24f1401b80e501ce006412a805d003e023c01e80210096083413b8889002e4df2010cb2f28ce0bcc01f40178016007c04786d50dae025c0ae81ad08ca4f1401b80e501ce006412a803d05421b7c0ff9357006a150c02b80e900ce2c6c44780f121d2229c00b85cd0af1005e26084c5110d00260058069000e02c400f8009002e00dc01e80210046108c02880428047002c03480070162007c0048017007a00dc010929500b2023ca668dd909ea190c2a185cd01520adc22640218016007c04780b1007a01ac010805905ee0204028807112de268424685430b9a20d43ae844d0b4a0adc207872c8043002c058803d28d61de417b83db0422041200bc00b007a0e94007d295009d00260428069000e02c4263846501364e04a308064800f005c02c8007012e003c04080690266002406c801f011e0084062854300ae03a4011806b07ca43e401b846d137a012c13b820d2376054c44788930ffe1b54874809d08da04040be8543237600c409985cd24460e6c89b87b726dd008e005800f01020084062800901b2007c047848d000e025c01e806913a606840b884f50b9a25da00bc00b004203140038097001e0204034800901b200f4099801f011e12342a1962f00f60d940b891d7116a25bc00b400f8016002406c801f007a003c06f807b030e013a007c00901b2002c87c813f007900260058007012e01a401090f9006e00c409e846b018a150c072803d00120204007888900ce09ec13e8059009605bc94a812b009d003e005805d007a434496291d702e20d944e989c900d611f40474009801601a4010800721f200dc02e846b012e03142a1803d06e60024035800f2536222423e808f242a008c992400f801600f413d8b6505260162004c00b007a274c94a80d2800f008403480c501ca039c0038011006e0024013800f001600f4149846d00ca013c00f958501b2012c0b7803300ce222471195a121a215cc0404027801600f494a80068023002c9dd803c800f009c003801126f2586403f8059003e036413d804b04ca0004187401180120164003801f01b209ec3b480c50bf62cea004c13b04aa4254032400780b2139c02280c5011e0024217938d26ba5394204845b0892036485480370bf61b4c13d80290e02001c4ce889300ce513412a4009818a023c246805909ce150c03583e500120364854846b0da600a42fd94dd26f200dc03f805d0b9a20d440e8010805311ac24680590a86009c02e827b21b1009e9b18036801301ac047805909ce4d7c95580092d3e012c03f82650002187416387590c92311c9bf8c2d18962ff42ba82771686059c01b4021801600f407280e700d2126c014808f2b3e00bc01084e7206a009c06c80bf2d3d009e0058059007a567c035846b00760204030854508fa22249b1803704aa0244106802700c900ee005803d240a42541d240218016039c01e80292b3e00bc02c806b011e01a404b90f9006e008406c803b07490086005809701ce00f4014959f005e43e401b803100d204f42368059093626f4852804b0ab608340408889111a223c86888a121d2008495184bf047602d2010c00b007a00a4acf80e7005e0394010403b88da01742cc827b25362224056847c805f15a40274029801600f41548029005e00dcb088c0e805f002c01e849b053e4e4c0058069005200dc01e93cf00ca04ec00f80d902de11ac0409585009605440644029801600f401493bb00b100a600580e701ca11d4158803d2b3e00a2006c171005d002e0059471001a01a200ec5e50601004e3d187930c3e5802008c8fb126227544d087270ce221c2006c00d0017002c01b400d801a5184024400dad420044009803b001a012403680cd009a131c06895430106018c2e48f3880270124a30800d21f23b52008c049001a5184b4680d4801b028402f846b0da60034009801d2d420044037805500824df42638961037901be008806f2a86596a037c01d2d42028408d84c7012d00460088048803b0124aea800d08d601240509549014e00440578543041e550c45e82cf0119004eb468048801b0f8c0508491009243e400880af0026003403996a102c2548c03780a7003a112caa1808d026603ac4d888b9113656ec1374049810e012487c80aa8093028403b8087009a1b4c23580792a8639fc04d81330a8a01b4248805f07c600e4263820f11f6046c452891b009202ec25882f90bf6181c25b807c810f01e403b95432d42028404480850a8a026c0b98111117a013409183e300e90216aa1808080f35a8404b407780ca03142e795432d42051c03a406dad4201cc02c806d01f25184123406d80b201b403b80a1011603d487c80ab098e03f203bc0a10922017c00880c50a86043403ad0f9016101b6036968d009501b602c808b00da01241618e7e80db0284369846b00b2124402f810b0a8a022c049813321f202ac03683e3098e268422189d921d206fc426857c80b748d413587a8809b036402d93c52a8643e404b804d01620f5c040404d809a0192036c0ab1cfe0f8c232827e80b7002c8ef804d801600dc008c05b00b201b4026805b04c202642f1801101c605841ed806f03ca01d40f4406d809a016c13085e300da05841ed96a100de07940f4809500eb112c0ca812927dd01b602685e3098e))) (q (ReplayFast.packedGroup 5 0x4a640af84dd222620142fd94030096154493c80010029005e00b80068027003c0068009000e000c009400f801a036400380090526003c0048b4926060024040806b00363e24047401b8022031424383e50a8e002c01b846f00ba1b4c49d88bd02ca0f6c00d81710bca079200dc547001600dc962911f012d005e00285e500c9004e26f80b08023006c007400d801e001c23b80e501ce0034025801300390036006800701ca0014073847700ca0b0430b801c801b001c002806507520014032807f000e02c43059323001600dc23483e3000a019400d80c5000e20bc0b2801f011e00cc23b81f9012e00341fd891b21a2004404081370a8e5a648eb86d106ca093c38b4011800a019417b80088017002c0088058801f0014032400b8012001c158800b0162443c00780648017002c00b401b8042002200bc2b10005003625f877c801716ec0034005801e0024005800728e2037414f80d9006e05bc2378005012e402c44490d1002e020437290c7001a09c200bc0072c260022002c00b01b2003c003800928e200dc00280b1021e037407280e700360314003801721e6020200dc4e302d6108c2ef903528f64fcc2c8967f23ee194ca9e4017801603640078009000e51c406e803702de00d4096955d11124344b1883652b410016004800f0016001ca3880dd093a036401b816f01ca039c26f801702d646f40228b6f246600942fd808100fe012c0968761006600acaae80c5112222240ba88cf21a200149b44017801603640078009000e51c406e803702de11bc07280e7012e005c00d900b02b2222486880f301de1d8403f401b800e025c26f8471001e002c06c800901ca039c01b80dd08de05bc24e900b049a2244444899b21a2005c3b0807f040e055c00d8e2901e5005e01b800b01b2003c00480dd02de025c237900b1112434401880070056584c079400f835a0e94004800b000601d2005c1ad000e03dc004801f035a003a004c00b0079001e005803d000e02c40048003277605140328f8901b900260058009018a005c01e80218326178c07280e7277a584492a810707b2079a00bc00b007a0024062849b00d2001c058801700ca00840118081074a11ec168802d0bf6026c2a28059027200e4263846501ca039c124910101820a2c2ab804b102a1d2c415857d0166016c4b4820304020a0c1e688e705ad008e0058069007a001c0588009018a019400b80210936156c12483a48043007c027947b08464bf448d892121a2228c87481272d6a020200cc17100a5005e04b800b007a00240628017278a0e9200bc6df003e574c023804e8013002c00f8007016200f40348009012e) (q (ReplayFast.packedGroup 3 0x1403293f90102002c01b805901b209ec237805d00221da4062801500d60f9424392a7280622240af8181012d00560098007001e00340048003016211c4002806527f20004047800b006e016406c827b018e01fc00a899d112606049c68096802b003c0068009000602c4005803700b2036413d846f0ed2039c072800700261c044c8860900950006003800f001a002400180b108e2002c01b805901b209ec237800500ca004406280130da6005c9fc80810002025c0a9810107ca0062000c01700220314246800d01b21b4c003800f0012000c0588471001600dc02c827b08de0014032805d0ed2039c07280132a7e) (ReplayFast.packedGroup 2 0x3800500ca17940048001011e1274003800f001a000c0588471001600dc02c80d904f611bc00280650022031407380e500264fe404080150da250cc2a885530552006404b9303002d00662a38101139a46ea00bc4712a7e4a6493c812e802b004c003800f001a002400180b108e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40344 : (runProg 6 (evenMask 217) (s40344,get4 s40344 0) p40344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h64 h68 h85 h86 h94 h104 h108
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40344 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z3132 121),(R Z7312 u104 104),(R u1 Z3 1)⟩,⟨Z898,Z4136,Z898,Z898⟩,⟨Z1758,(R Z5324 u86 86),Z1758,Z1758⟩,⟨Z2547,Z6366,Z2547,Z2547⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3331,(R Z7743 u104 104),(R (R Z350 u69 69) u72 72)⟩,⟨(R (R Z1119 u21 21) u30 30),Z4432,(R (R Z1119 u21 21) u30 30),(R (R Z1119 u21 21) u30 30)⟩,⟨(R u37 Z1960 37),(R Z5474 u86 86),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2657,(R (R Z6765 u4 4) u68 68),Z2657,Z2657⟩⟩,⟨⟨Z603,Z3589,Z603,Z603⟩,⟨Z1331,Z4684,Z1331,Z1331⟩,⟨(R u108 Z2197 108),Z5757,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2776,(R (R Z6881 u4 4) u68 68),Z2776,Z2776⟩⟩,⟨⟨Z747,Z3780,Z747,Z747⟩,⟨(R u94 Z1530 94),Z5149,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2361,(R (R Z5969 u4 4) u68 68),Z2361,Z2361⟩,⟨(R (R Z2910 u104 104) u128 128),Z7047,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3183 u30 30),(R Z7426 u104 104),(R u65 Z25 65)⟩,⟨(R Z934 u86 86),(R Z4196 u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1817,Z5376,Z1817,Z1817⟩,⟨Z2577,(R Z6570 u104 104),Z2577,Z2577⟩⟩,⟨⟨(R u65 Z437 65),Z3415,(R Z7809 u104 104),(R u65 Z437 65)⟩,⟨(R u85 Z1186 85),Z4508,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u8 Z2018 8),(R Z5497 u86 86),(R u8 Z2018 8),(R u8 Z2018 8)⟩,⟨Z2676,(R (R Z6788 u4 4) u68 68),Z2676,Z2676⟩⟩,⟨⟨(R Z666 u69 69),Z3637,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1380 91),Z5014,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2260 108),Z5782,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2815,Z6917,Z2815,Z2815⟩⟩,⟨⟨Z771,Z3820,Z771,Z771⟩,⟨(R u27 Z1558 27),Z5174,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2394,(R (R (R Z5998 u4 4) u68 68) u104 104),Z2394,Z2394⟩,⟨(R u121 Z2941 121),Z7134,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3259 u128 128),Z7475,(R u65 Z68 65)⟩,⟨Z989,Z4272,Z989,Z989⟩,⟨(R u37 Z1885 37),Z5403,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2593,(R (R (R Z6723 u4 4) u68 68) u104 104),Z2593,Z2593⟩⟩,⟨⟨Z499,Z3456,Z499,Z499⟩,⟨(R u8 Z1211 8),Z4572,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2122,Z5582,Z2122,Z2122⟩,⟨Z2692,(R (R Z6823 u4 4) u68 68),Z2692,Z2692⟩⟩,⟨⟨(R Z694 u30 30),Z3691,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u27 Z1398 27),Z5082,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2276,Z5834,Z2276,Z2276⟩,⟨Z2854,Z6949,Z2854,Z2854⟩⟩,⟨⟨Z790,Z3862,Z790,Z790⟩,⟨(R u91 Z1596 91),(R Z5193 u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2431,Z6046,Z2431,Z2431⟩,⟨(R u121 Z2973 121),Z7184,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R u64 Z3277 64),Z7648,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1036 u68 68),(R Z4348 u86 86),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1908 37),(R Z5451 u86 86),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2639,(R (R Z6744 u4 4) u68 68),Z2639,Z2639⟩⟩,⟨⟨(R u91 Z548 91),Z3530,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1248 u72 72) u86 86),Z4628,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u108 Z2155 108),Z5713,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u101 Z2738 101),(R (R Z6853 u4 4) u68 68),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u94 Z711 94),Z3742,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u91 Z1430 91),Z5105,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2325,Z5865,Z2325,Z2325⟩,⟨(R u64 Z2870 64),Z7003,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨(R Z825 u72 72),(R Z4064 u86 86),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1659,Z5290,Z1659,Z1659⟩,⟨Z2465,Z6172,Z2465,Z2465⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7251,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z3142 121),Z7358,(R u1 Z8 1)⟩,⟨Z909,Z4152,Z909,Z909⟩,⟨Z1762,Z5332,Z1762,Z1762⟩,⟨Z2554,Z6456,Z2554,Z2554⟩⟩,⟨⟨(R u8 Z357 8),Z3372,Z7755,(R u8 Z357 8)⟩,⟨Z1158,Z4448,Z1158,Z1158⟩,⟨(R u37 Z1970 37),(R Z5481 u86 86),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2661,(R (R (R Z6771 u4 4) u68 68) u104 104),Z2661,Z2661⟩⟩,⟨⟨(R Z612 u68 68),Z3595,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u94 Z1350 94),Z4700,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u108 Z2205 108),Z5767,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2784,Z6892,Z2784,Z2784⟩⟩,⟨⟨Z753,Z3789,Z753,Z753⟩,⟨(R u94 Z1538 94),Z5154,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2371,(R (R Z5974 u4 4) u68 68),Z2371,Z2371⟩,⟨(R u57 Z2917 57),Z7066,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3201,Z7447,(R u65 Z32 65)⟩,⟨(R u27 Z945 27),Z4220,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1824,Z5381,Z1824,Z1824⟩,⟨Z2581,(R Z6622 u104 104),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z450 65),Z3433,(R Z7815 u104 104),(R u65 Z450 65)⟩,⟨(R u85 Z1190 85),Z4524,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2032,(R Z5505 u86 86),Z2032,Z2032⟩,⟨Z2680,(R (R Z6794 u4 4) u68 68),Z2680,Z2680⟩⟩,⟨⟨Z671,Z3644,Z671,Z671⟩,⟨(R u91 Z1384 91),Z5063,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2264 108),Z5787,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2829,Z6926,Z2829,Z2829⟩⟩,⟨⟨Z775,Z3824,Z775,Z775⟩,⟨(R u27 Z1565 27),Z5178,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2406,(R (R Z6010 u4 4) u68 68),Z2406,Z2406⟩,⟨(R u121 Z2945 121),(R Z7146 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R u64 Z3265 64),Z7509,(R Z87 u68 68)⟩,⟨Z1011,Z4288,Z1011,Z1011⟩,⟨(R u101 Z1891 101),Z5409,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2600,(R (R Z6728 u4 4) u68 68),Z2600,Z2600⟩⟩,⟨⟨Z507,Z3465,Z507,Z507⟩,⟨(R u8 Z1215 8),Z4585,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2136,Z5649,Z2136,Z2136⟩,⟨Z2696,(R (R Z6827 u4 4) u68 68),Z2696,Z2696⟩⟩,⟨⟨Z699,Z3707,Z699,Z699⟩,⟨(R u27 Z1402 27),Z5086,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2294 37),Z5847,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2858,Z6973,Z2858,Z2858⟩⟩,⟨⟨Z796,Z3868,Z796,Z796⟩,⟨(R u64 Z1624 64),(R Z5212 u86 86),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2435,(R Z6070 u104 104),Z2435,Z2435⟩,⟨(R u121 Z2977 121),Z7193,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),(R u64 Z3281 64),Z7656,(R (R (R Z294 u69 69) u72 72) u86 86)⟩,⟨(R Z1040 u68 68),(R Z4368 u86 86),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1912 37),(R Z5460 u86 86),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2645,(R (R Z6749 u4 4) u68 68),Z2645,Z2645⟩⟩,⟨⟨(R u91 Z557 91),Z3563,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1252 u72 72),Z4648,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2159 108),Z5735,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z715,Z3747,Z715,Z715⟩,⟨(R (R Z1469 u21 21) u30 30),Z5112,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2336,Z5872,Z2336,Z2336⟩,⟨(R u64 Z2874 64),(R Z7011 u104 104),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R Z829 u72 72),Z4084,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5301,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2488,Z6209,Z2488,Z2488⟩,⟨(R Z3076 u44 44),(R Z7266 u104 104),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3150 121),(R Z7372 u104 104),(R u1 Z15 1)⟩,⟨Z923,Z4168,Z923,Z923⟩,⟨Z1786,Z5356,Z1786,Z1786⟩,⟨Z2562,(R Z6538 u104 104),Z2562,Z2562⟩⟩,⟨⟨(R u8 Z367 8),Z3378,(R Z7771 u104 104),(R u8 Z367 8)⟩,⟨(R u85 Z1176 85),Z4468,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1974 37),(R Z5488 u86 86),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2665,(R (R Z6776 u4 4) u68 68),Z2665,Z2665⟩⟩,⟨⟨Z640,Z3615,Z640,Z640⟩,⟨(R u27 Z1364 27),Z4716,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2252 108),Z5772,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z2801 u86 86),Z6902,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z758,Z3799,Z758,Z758⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5159,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2378,(R (R Z5983 u4 4) u68 68),Z2378,Z2378⟩,⟨(R u121 Z2931 121),(R Z7087 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3205 u128 128),(R Z7453 u104 104),(R u1 Z40 1)⟩,⟨(R u91 Z970 91),Z4240,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1847,Z5390,Z1847,Z1847⟩,⟨Z2585,(R (R Z6713 u4 4) u68 68),Z2585,Z2585⟩⟩,⟨⟨Z472,Z3439,Z472,Z472⟩,⟨Z1201,Z4540,Z1201,Z1201⟩,⟨Z2086,Z5529,Z2086,Z2086⟩,⟨Z2684,(R (R Z6800 u4 4) u68 68),Z2684,Z2684⟩⟩,⟨⟨Z676,Z3661,Z676,Z676⟩,⟨(R u91 Z1390 91),Z5071,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2268 108),Z5805,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z2839,Z6937,Z2839,Z2839⟩⟩,⟨⟨(R u8 Z779 8),Z3837,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u27 Z1572 27),Z5184,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2415,(R (R Z6018 u4 4) u68 68),Z2415,Z2415⟩,⟨(R u57 Z2949 57),Z7167,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 Z3269 64),(R Z7540 u104 104),(R u1 Z104 1)⟩,⟨(R Z1015 u4 4),Z4304,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1896 101),Z5416,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2619,(R (R Z6733 u4 4) u68 68),Z2619,Z2619⟩⟩,⟨⟨Z511,Z3496,Z511,Z511⟩,⟨Z1219,Z4596,Z1219,Z1219⟩,⟨Z2142,Z5689,Z2142,Z2142⟩,⟨Z2700,(R (R Z6843 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u94 Z703 94),Z3715,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1422 91),(R Z5092 u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2307 101),Z5851,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2862,Z6978,Z2862,Z2862⟩⟩,⟨⟨Z809,Z3879,Z809,Z809⟩,⟨(R u94 Z1634 94),(R Z5216 u86 86),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u64 Z2443 64),Z6092,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨(R u121 Z2981 121),Z7205,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u86 86),(R u64 Z3285 64),(R Z7664 u104 104),(R (R Z298 u69 69) u86 86)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z4392,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u101 Z1936 101),(R Z5465 u86 86),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2649,(R (R Z6755 u4 4) u68 68),Z2649,Z2649⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3569,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4659,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2163,Z5743,Z2163,Z2163⟩,⟨Z2760,(R (R Z6870 u4 4) u68 68),Z2760,Z2760⟩⟩,⟨⟨Z724,Z3754,Z724,Z724⟩,⟨(R u94 Z1477 94),Z5131,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2345,(R (R Z5956 u4 4) u68 68),Z2345,Z2345⟩,⟨(R u64 Z2879 64),Z7022,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4108,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1712,(R Z5313 u86 86),Z1712,Z1712⟩,⟨(R u121 Z2516 121),(R Z6264 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3100 u128 128),(R Z7270 u104 104),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3161 64),Z7385,(R u65 Z19 65)⟩,⟨(R Z930 u86 86),Z4180,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1812,Z5368,Z1812,Z1812⟩,⟨Z2570,Z6554,Z2570,Z2570⟩⟩,⟨⟨Z406,Z3385,Z7791,Z406⟩,⟨Z1181,Z4488,Z1181,Z1181⟩,⟨(R u101 Z1998 101),(R Z5492 u86 86),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2670,(R (R Z6783 u4 4) u68 68),Z2670,Z2670⟩⟩,⟨⟨Z654,Z3620,Z654,Z654⟩,⟨(R u27 Z1374 27),Z4732,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2256 108),Z5776,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z2805 u86 86),(R Z6909 u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z764,Z3814,Z764,Z764⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5165,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2382,(R (R Z5993 u4 4) u68 68),Z2382,Z2382⟩,⟨(R u121 Z2935 121),Z7109,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3221 64),(R Z7463 u104 104),(R u1 Z44 1)⟩,⟨(R u91 Z979 91),(R Z4256 u86 86),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1874 37),Z5399,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2589,(R (R Z6717 u4 4) u68 68),Z2589,Z2589⟩⟩,⟨⟨Z483,Z3446,Z483,Z483⟩,⟨Z1205,Z4556,Z1205,Z1205⟩,⟨(R u121 Z2102 121),Z5555,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2688,(R (R Z6804 u4 4) u68 68),Z2688,Z2688⟩⟩,⟨⟨Z684,Z3668,Z684,Z684⟩,⟨Z1394,Z5076,Z1394,Z1394⟩,⟨(R u108 Z2272 108),Z5821,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2847,Z6942,Z2847,Z2847⟩⟩,⟨⟨Z784,Z3858,Z784,Z784⟩,⟨(R u91 Z1586 91),Z5189,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2424,Z6036,Z2424,Z2424⟩,⟨(R u57 Z2953 57),Z7179,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u64 Z3273 64),(R Z7544 u104 104),(R u65 Z129 65)⟩,⟨Z1026,(R Z4328 u86 86),Z1026,Z1026⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5430 u86 86),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2626,(R (R Z6739 u4 4) u68 68),Z2626,Z2626⟩⟩,⟨⟨(R u27 Z531 27),Z3512,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1232,Z4612,Z1232,Z1232⟩,⟨Z2148,Z5705,Z2148,Z2148⟩,⟨(R u101 Z2729 101),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u94 Z707 94),Z3721,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1426 91),(R Z5098 u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2316 101),Z5857,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2866,Z6996,Z2866,Z2866⟩⟩,⟨⟨Z816,Z3891,Z816,Z816⟩,⟨(R u94 Z1644 94),Z5233,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2450,(R Z6140 u104 104),Z2450,Z2450⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7230 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨Z326,Z3321,Z7735,Z326⟩,⟨Z1108,Z4412,Z1108,Z1108⟩,⟨(R u101 Z1940 101),(R Z5470 u86 86),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2653,(R (R Z6760 u4 4) u68 68),Z2653,Z2653⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3575,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1307,Z4669,Z1307,Z1307⟩,⟨(R Z2191 u44 44),Z5750,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z2768,(R (R Z6875 u4 4) u68 68),Z2768,Z2768⟩⟩,⟨⟨Z733,Z3763,Z733,Z733⟩,⟨(R u85 Z1487 85),Z5138,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2351,(R (R Z5960 u4 4) u68 68),Z2351,Z2351⟩,⟨Z2898,Z7029,Z2898,Z2898⟩⟩,⟨⟨Z883,Z4123,Z883,Z883⟩,⟨Z1735,(R Z5320 u86 86),Z1735,Z1735⟩,⟨Z2537,Z6336,Z2537,Z2537⟩,⟨(R u57 Z3112 57),Z7287,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z3136 121),(R Z7335 u104 104),(R u1 Z4 1)⟩,⟨Z901,Z4140,Z901,Z901⟩,⟨Z1759,(R Z5325 u86 86),Z1759,Z1759⟩,⟨Z2548,(R Z6370 u104 104),Z2548,Z2548⟩⟩,⟨⟨(R Z352 u69 69),Z3337,(R Z7744 u104 104),(R Z352 u69 69)⟩,⟨Z1148,Z4436,Z1148,Z1148⟩,⟨(R u37 Z1961 37),(R Z5478 u86 86),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2658,(R (R Z6767 u4 4) u68 68),Z2658,Z2658⟩⟩,⟨⟨(R u108 Z604 108),Z3591,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u94 Z1344 94),Z4688,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2198 108),Z5758,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2777,Z6886,Z2777,Z2777⟩⟩,⟨⟨Z749,Z3783,Z749,Z749⟩,⟨(R u94 Z1532 94),Z5150,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2365,(R (R Z5970 u4 4) u68 68),Z2365,Z2365⟩,⟨(R (R Z2911 u104 104) u128 128),Z7051,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3192,Z7428,(R u65 Z26 65)⟩,⟨(R Z935 u86 86),Z4200,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1818,Z5377,Z1818,Z1818⟩,⟨Z2578,(R Z6572 u104 104),Z2578,Z2578⟩⟩,⟨⟨(R u65 Z441 65),Z3417,(R Z7810 u104 104),(R u65 Z441 65)⟩,⟨(R u85 Z1187 85),Z4512,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u8 Z2029 8),(R Z5501 u86 86),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2677,(R (R Z6789 u4 4) u68 68),Z2677,Z2677⟩⟩,⟨⟨(R Z668 u69 69),Z3639,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1381 91),Z5020,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2261 108),Z5783,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2821,Z6920,Z2821,Z2821⟩⟩,⟨⟨Z772,Z3821,Z772,Z772⟩,⟨(R u27 Z1559 27),Z5175,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2401,(R (R (R Z5999 u4 4) u68 68) u104 104),Z2401,Z2401⟩,⟨(R u121 Z2942 121),(R Z7137 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3260 u128 128),Z7476,(R u65 Z69 65)⟩,⟨Z1002,Z4276,Z1002,Z1002⟩,⟨(R u37 Z1888 37),Z5404,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2594,(R (R Z6725 u4 4) u68 68),Z2594,Z2594⟩⟩,⟨⟨Z501,Z3460,Z501,Z501⟩,⟨Z1212,Z4576,Z1212,Z1212⟩,⟨Z2124,Z5612,Z2124,Z2124⟩,⟨Z2693,(R (R Z6824 u4 4) u68 68),Z2693,Z2693⟩⟩,⟨⟨(R Z695 u30 30),Z3692,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u27 Z1399 27),Z5083,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2278 37),Z5835,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2855,Z6953,Z2855,Z2855⟩⟩,⟨⟨(R u8 Z791 8),Z3863,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1597 91),Z5201,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2432,Z6048,Z2432,Z2432⟩,⟨(R u121 Z2974 121),Z7185,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨Z247,(R u64 Z3278 64),Z7649,Z247⟩,⟨Z1037,(R Z4356 u86 86),Z1037,Z1037⟩,⟨(R u37 Z1909 37),(R Z5452 u86 86),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2641,(R (R Z6745 u4 4) u68 68),Z2641,Z2641⟩⟩,⟨⟨(R u91 Z550 91),Z3539,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1249 u86 86),Z4636,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u108 Z2156 108),Z5714,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u101 Z2740 101),(R (R Z6854 u4 4) u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z712,Z3743,Z712,Z712⟩,⟨Z1446,Z5106,Z1446,Z1446⟩,⟨Z2329,Z5869,Z2329,Z2329⟩,⟨Z2871,Z7004,Z2871,Z2871⟩⟩,⟨⟨Z826,Z4068,Z826,Z826⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5294,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2468 108),Z6194,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7253,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z3143 121),(R Z7362 u104 104),(R u1 Z9 1)⟩,⟨Z911,Z4156,Z911,Z911⟩,⟨Z1763,Z5333,Z1763,Z1763⟩,⟨Z2557,Z6472,Z2557,Z2557⟩⟩,⟨⟨(R u8 Z361 8),Z3373,Z7763,(R u8 Z361 8)⟩,⟨(R Z1169 u21 21),Z4456,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1971 37),(R Z5485 u86 86),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2662,(R (R Z6773 u4 4) u68 68),Z2662,Z2662⟩⟩,⟨⟨Z618,Z3596,Z618,Z618⟩,⟨(R u94 Z1352 94),Z4704,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2222,Z5769,Z2222,Z2222⟩,⟨Z2790,(R Z6893 u104 104),Z2790,Z2790⟩⟩,⟨⟨Z754,Z3792,Z754,Z754⟩,⟨(R u94 Z1539 94),Z5155,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2374,(R (R Z5976 u4 4) u68 68),Z2374,Z2374⟩,⟨(R u57 Z2924 57),Z7070,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u94 Z3202 94),Z7449,(R u65 Z33 65)⟩,⟨(R u27 Z954 27),Z4224,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1830,Z5383,Z1830,Z1830⟩,⟨Z2582,(R Z6624 u104 104),Z2582,Z2582⟩⟩,⟨⟨Z455,Z3434,Z455,Z455⟩,⟨Z1193,Z4528,Z1193,Z1193⟩,⟨Z2064,(R Z5506 u86 86),Z2064,Z2064⟩,⟨Z2681,(R (R Z6796 u4 4) u68 68),Z2681,Z2681⟩⟩,⟨⟨Z672,Z3645,Z672,Z672⟩,⟨(R u91 Z1387 91),Z5065,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2265 108),Z5788,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2830,Z6928,Z2830,Z2830⟩⟩,⟨⟨Z776,Z3830,Z776,Z776⟩,⟨(R u27 Z1566 27),Z5180,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2407,(R (R Z6012 u4 4) u68 68),Z2407,Z2407⟩,⟨Z2946,(R Z7147 u104 104),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3266 64),Z7528,Z88⟩,⟨(R Z1012 u4 4),Z4292,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1892 101),Z5410,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2606,(R (R Z6729 u4 4) u68 68),Z2606,Z2606⟩⟩,⟨⟨Z508,Z3489,Z508,Z508⟩,⟨Z1216,Z4587,Z1216,Z1216⟩,⟨(R Z2138 u44 44),Z5670,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2697,(R (R Z6839 u4 4) u68 68),Z2697,Z2697⟩⟩,⟨⟨(R u94 Z700 94),Z3708,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1403 27),Z5087,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2296 37),Z5848,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2859,(R Z6974 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z804,Z3873,Z804,Z804⟩,⟨(R u64 Z1625 64),(R Z5213 u86 86),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2437,(R Z6072 u104 104),Z2437,Z2437⟩,⟨(R u121 Z2978 121),(R Z7194 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R u64 Z3282 64),(R Z7661 u104 104),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1041 u68 68),Z4380,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1913 37),(R Z5461 u86 86),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2646,(R (R Z6750 u4 4) u68 68),Z2646,Z2646⟩⟩,⟨⟨Z560,Z3564,Z560,Z560⟩,⟨(R (R Z1253 u72 72) u86 86),Z4652,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2160,Z5736,Z2160,Z2160⟩,⟨Z2753,(R (R (R Z6860 u4 4) u68 68) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u94 Z716 94),Z3749,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1470 u30 30),Z5113,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2339,(R (R Z5953 u4 4) u68 68),Z2339,Z2339⟩,⟨Z2875,(R Z7012 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z830,Z4088,Z830,Z830⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5305,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2490 57),Z6211,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u108 Z3092 108),(R Z7267 u104 104),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3155,(R Z7374 u104 104),(R u1 Z16 1)⟩,⟨Z924,Z4172,Z924,Z924⟩,⟨Z1787,Z5360,Z1787,Z1787⟩,⟨Z2563,(R Z6540 u104 104),Z2563,Z2563⟩⟩,⟨⟨(R u8 Z368 8),Z3380,(R Z7773 u104 104),(R u8 Z368 8)⟩,⟨(R u85 Z1177 85),Z4472,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1995 101),(R Z5489 u86 86),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2666,(R (R Z6777 u4 4) u68 68),Z2666,Z2666⟩⟩,⟨⟨Z642,Z3616,Z642,Z642⟩,⟨(R u27 Z1365 27),Z4720,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2253 108),Z5773,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z2802 u86 86),Z6903,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z759,Z3810,Z759,Z759⟩,⟨(R u94 (R Z1548 u86 86) 94),Z5161,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2379,(R (R Z5984 u4 4) u68 68),Z2379,Z2379⟩,⟨(R u121 Z2932 121),Z7091,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3211,Z7455,(R u1 Z41 1)⟩,⟨(R u91 Z971 91),Z4244,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1852 108),Z5393,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2586,(R (R Z6714 u4 4) u68 68),Z2586,Z2586⟩⟩,⟨⟨Z475,Z3441,Z475,Z475⟩,⟨Z1202,Z4544,Z1202,Z1202⟩,⟨(R u121 Z2093 121),Z5530,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2685,(R (R Z6801 u4 4) u68 68),Z2685,Z2685⟩⟩,⟨⟨Z678,Z3663,Z678,Z678⟩,⟨(R u91 Z1391 91),Z5072,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2269 108),Z5812,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2841,(R Z6938 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z780,Z3840,Z780,Z780⟩,⟨(R u91 Z1580 91),Z5186,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2418,(R (R Z6020 u4 4) u68 68),Z2418,Z2418⟩,⟨(R u57 Z2950 57),Z7168,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 Z3270 64),(R Z7541 u104 104),(R u65 Z125 65)⟩,⟨Z1016,Z4308,Z1016,Z1016⟩,⟨(R u101 Z1898 101),(R Z5424 u86 86),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2621,(R (R Z6734 u4 4) u68 68),Z2621,Z2621⟩⟩,⟨⟨Z512,Z3508,Z512,Z512⟩,⟨(R u8 Z1220 8),Z4600,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u108 Z2144 108),Z5696,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u37 Z2703 37),(R (R Z6844 u4 4) u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z704,Z3716,Z704,Z704⟩,⟨(R u91 Z1423 91),(R Z5093 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2310 101),Z5852,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2863,Z6979,Z2863,Z2863⟩⟩,⟨⟨Z810,Z3881,Z810,Z810⟩,⟨(R u94 Z1635 94),(R Z5219 u86 86),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2444,Z6096,Z2444,Z2444⟩,⟨(R u121 Z2982 121),(R Z7207 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨Z300,(R u64 Z3288 64),(R Z7665 u104 104),Z300⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),Z4396,(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u101 Z1937 101),(R Z5466 u86 86),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2650,(R (R (R Z6756 u4 4) u68 68) u104 104),Z2650,Z2650⟩⟩,⟨⟨(R Z588 u44 44),Z3570,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4660,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2168,Z5747,Z2168,Z2168⟩,⟨Z2762,(R (R Z6871 u4 4) u68 68),Z2762,Z2762⟩⟩,⟨⟨Z726,Z3755,Z726,Z726⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5135,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2346,(R (R Z5957 u4 4) u68 68),Z2346,Z2346⟩,⟨Z2886,Z7023,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z866 65),Z4112,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1726,(R Z5315 u86 86),Z1726,Z1726⟩,⟨(R u121 Z2523 121),Z6316,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3105,Z7278,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3170 64),Z7399,(R u65 Z21 65)⟩,⟨(R Z931 u86 86),Z4184,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1813,Z5369,Z1813,Z1813⟩,⟨Z2571,Z6556,Z2571,Z2571⟩⟩,⟨⟨(R u1 Z411 1),Z3386,(R Z7803 u104 104),(R u1 Z411 1)⟩,⟨Z1182,Z4492,Z1182,Z1182⟩,⟨(R u101 Z1999 101),(R Z5493 u86 86),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2672,(R (R Z6784 u4 4) u68 68),Z2672,Z2672⟩⟩,⟨⟨Z656,Z3632,Z656,Z656⟩,⟨(R u27 Z1377 27),(R Z4906 u86 86),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2257 108),Z5778,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z2806,Z6911,Z2806,Z2806⟩⟩,⟨⟨Z765,Z3816,Z765,Z765⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5170,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2388,(R (R Z5994 u4 4) u68 68),Z2388,Z2388⟩,⟨(R u121 Z2936 121),(R Z7129 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3251,(R Z7464 u104 104),(R u1 Z45 1)⟩,⟨(R u91 Z980 91),Z4260,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1876 37),Z5400,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2590,(R (R Z6719 u4 4) u68 68),Z2590,Z2590⟩⟩,⟨⟨Z484,Z3447,Z484,Z484⟩,⟨Z1206,Z4560,Z1206,Z1206⟩,⟨(R u121 Z2106 121),Z5557,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2689,(R (R Z6819 u4 4) u68 68),Z2689,Z2689⟩⟩,⟨⟨Z686,Z3670,Z686,Z686⟩,⟨(R u27 Z1395 27),Z5078,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2273 108),Z5826,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2850,Z6943,Z2850,Z2850⟩⟩,⟨⟨(R u8 Z785 8),Z3859,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1590 91),Z5190,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2427,Z6038,Z2427,Z2427⟩,⟨(R u57 Z2954 57),(R Z7180 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 Z3274 64),Z7554,(R u65 Z130 65)⟩,⟨Z1028,(R Z4332 u86 86),Z1028,Z1028⟩,⟨Z1905,(R Z5444 u86 86),Z1905,Z1905⟩,⟨Z2630,(R (R (R Z6740 u4 4) u68 68) u104 104),Z2630,Z2630⟩⟩,⟨⟨(R u91 Z541 91),Z3514,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1234,Z4616,Z1234,Z1234⟩,⟨Z2150,Z5707,Z2150,Z2150⟩,⟨(R u101 Z2732 101),(R (R Z6850 u4 4) u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z708,Z3722,Z708,Z708⟩,⟨(R u91 Z1427 91),(R Z5099 u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2317 101),Z5859,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u64 Z2867 64),Z6997,(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨Z819,Z3962,Z819,Z819⟩,⟨(R u94 Z1646 94),Z5256,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u64 Z2451 64),Z6152,(R u64 Z2451 64),(R u64 Z2451 64)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7232,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3323,Z7737,(R (R Z347 u69 69) u72 72)⟩,⟨Z1111,Z4416,Z1111,Z1111⟩,⟨(R u101 Z1941 101),(R Z5471 u86 86),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2654,(R (R Z6761 u4 4) u68 68),Z2654,Z2654⟩⟩,⟨⟨Z592,Z3577,Z592,Z592⟩,⟨(R Z1328 u30 30),Z4672,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R Z2193 u44 44),Z5751,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2771,(R (R Z6876 u4 4) u68 68),Z2771,Z2771⟩⟩,⟨⟨Z739,Z3769,Z739,Z739⟩,⟨(R u85 Z1493 85),Z5144,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2353,(R (R Z5964 u4 4) u68 68),Z2353,Z2353⟩,⟨(R (R Z2906 u104 104) u128 128),Z7034,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z892,Z4124,Z892,Z892⟩,⟨Z1737,(R Z5321 u86 86),Z1737,Z1737⟩,⟨Z2541,Z6362,Z2541,Z2541⟩,⟨(R u57 Z3117 57),Z7298,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3137 121),(R Z7354 u104 104),(R u1 Z5 1)⟩,⟨Z906,Z4144,Z906,Z906⟩,⟨Z1760,(R Z5326 u86 86),Z1760,Z1760⟩,⟨Z2551,(R Z6372 u104 104),Z2551,Z2551⟩⟩,⟨⟨(R u8 Z355 8),Z3339,(R Z7745 u104 104),(R u8 Z355 8)⟩,⟨Z1154,Z4440,Z1154,Z1154⟩,⟨(R u37 Z1962 37),(R Z5479 u86 86),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2659,(R (R Z6769 u4 4) u68 68),Z2659,Z2659⟩⟩,⟨⟨(R u108 Z607 108),Z3593,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 Z1345 94),Z4692,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2201 108),Z5760,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2778,Z6889,Z2778,Z2778⟩⟩,⟨⟨Z751,Z3784,Z751,Z751⟩,⟨(R u94 Z1533 94),Z5151,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2367,(R (R Z5971 u4 4) u68 68),Z2367,Z2367⟩,⟨(R u57 Z2915 57),Z7058,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u94 Z3193 94),Z7432,(R u65 Z27 65)⟩,⟨Z936,Z4212,Z936,Z936⟩,⟨Z1819,Z5378,Z1819,Z1819⟩,⟨Z2579,(R Z6608 u104 104),Z2579,Z2579⟩⟩,⟨⟨(R u65 Z443 65),Z3420,(R Z7812 u104 104),(R u65 Z443 65)⟩,⟨(R u85 Z1188 85),Z4516,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u8 Z2030 8),(R Z5503 u86 86),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2678,(R (R Z6790 u4 4) u68 68),Z2678,Z2678⟩⟩,⟨⟨(R Z669 u69 69),Z3641,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1382 91),Z5053,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2262 108),Z5784,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z2824,Z6922,Z2824,Z2824⟩⟩,⟨⟨Z773,Z3822,Z773,Z773⟩,⟨(R u27 Z1560 27),Z5176,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2403,(R (R (R Z6000 u4 4) u68 68) u104 104),Z2403,Z2403⟩,⟨(R u121 Z2943 121),Z7140,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3262 u128 128),Z7502,(R u65 Z70 65)⟩,⟨Z1004,Z4280,Z1004,Z1004⟩,⟨(R u101 Z1889 101),Z5405,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2597,(R (R Z6726 u4 4) u68 68),Z2597,Z2597⟩⟩,⟨⟨Z504,Z3462,Z504,Z504⟩,⟨(R u8 Z1213 8),Z4580,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2134,Z5616,Z2134,Z2134⟩,⟨Z2694,(R (R Z6825 u4 4) u68 68),Z2694,Z2694⟩⟩,⟨⟨(R Z697 u30 30),Z3694,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u27 Z1400 27),Z5084,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2285 37),Z5841,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2856,Z6956,Z2856,Z2856⟩⟩,⟨⟨(R u8 Z794 8),Z3864,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1598 91),Z5205,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2433,Z6056,Z2433,Z2433⟩,⟨(R u121 Z2975 121),Z7188,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),(R u64 Z3279 64),Z7650,(R u8 Z261 8)⟩,⟨(R Z1038 u68 68),(R Z4360 u86 86),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1910 37),(R Z5453 u86 86),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2642,(R (R Z6746 u4 4) u68 68),Z2642,Z2642⟩⟩,⟨⟨(R u91 Z554 91),Z3540,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1250 u72 72) u86 86),Z4640,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R u108 Z2157 108),Z5716,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u94 Z713 94),Z3745,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1447,Z5110,Z1447,Z1447⟩,⟨Z2333,Z5870,Z2333,Z2333⟩,⟨Z2872,Z7005,Z2872,Z2872⟩⟩,⟨⟨(R Z827 u72 72),Z4072,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5296,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2474 108),Z6196,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7255,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z3144 121),Z7364,(R u1 Z11 1)⟩,⟨Z913,Z4160,Z913,Z913⟩,⟨Z1765,Z5336,Z1765,Z1765⟩,⟨Z2558,Z6534,Z2558,Z2558⟩⟩,⟨⟨(R u8 Z362 8),Z3375,Z7766,(R u8 Z362 8)⟩,⟨Z1173,Z4460,Z1173,Z1173⟩,⟨(R u37 Z1972 37),(R Z5486 u86 86),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2663,(R (R Z6774 u4 4) u68 68),Z2663,Z2663⟩⟩,⟨⟨Z621,Z3613,Z621,Z621⟩,⟨Z1357,Z4708,Z1357,Z1357⟩,⟨(R u108 Z2250 108),Z5770,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2796,Z6898,Z2796,Z2796⟩⟩,⟨⟨Z755,Z3793,Z755,Z755⟩,⟨(R u94 Z1542 94),Z5156,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2376,(R (R Z5981 u4 4) u68 68),Z2376,Z2376⟩,⟨(R u57 Z2929 57),Z7083,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u94 Z3203 94),Z7450,(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z964 91),Z4228,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1840 u4 4) u44 44),Z5385,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨Z2583,Z6656,Z2583,Z2583⟩⟩,⟨⟨Z459,Z3436,Z459,Z459⟩,⟨Z1194,Z4532,Z1194,Z1194⟩,⟨(R u57 Z2067 57),(R Z5507 u86 86),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2682,(R (R Z6797 u4 4) u68 68),Z2682,Z2682⟩⟩,⟨⟨Z673,Z3649,Z673,Z673⟩,⟨(R u91 Z1388 91),Z5066,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2266 108),Z5796,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z2831,Z6934,Z2831,Z2831⟩⟩,⟨⟨Z777,Z3833,Z777,Z777⟩,⟨(R u27 Z1570 27),Z5181,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2409,(R (R Z6014 u4 4) u68 68),Z2409,Z2409⟩,⟨(R u57 Z2947 57),(R Z7150 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u64 Z3267 64),(R Z7531 u104 104),(R u1 Z101 1)⟩,⟨(R Z1013 u4 4),Z4296,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1894 101),Z5412,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2616,(R (R Z6731 u4 4) u68 68),Z2616,Z2616⟩⟩,⟨⟨Z509,Z3491,Z509,Z509⟩,⟨(R u8 Z1217 8),Z4588,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2140 u44 44),Z5671,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2698,(R (R (R Z6840 u4 4) u68 68) u104 104),Z2698,Z2698⟩⟩,⟨⟨Z701,Z3710,Z701,Z701⟩,⟨(R u27 Z1404 27),(R Z5088 u86 86),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2299,Z5849,Z2299,Z2299⟩,⟨Z2860,Z6976,Z2860,Z2860⟩⟩,⟨⟨Z806,Z3875,Z806,Z806⟩,⟨(R u64 Z1626 64),(R Z5214 u86 86),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u64 Z2438 64),Z6084,(R u64 Z2438 64),(R u64 Z2438 64)⟩,⟨(R u121 Z2979 121),Z7196,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),(R u64 Z3283 64),(R Z7662 u104 104),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),Z4384,(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u37 Z1914 37),(R Z5462 u86 86),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2647,(R (R Z6752 u4 4) u68 68),Z2647,Z2647⟩⟩,⟨⟨Z565,Z3566,Z565,Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4656,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2161,Z5737,Z2161,Z2161⟩,⟨Z2755,(R (R (R Z6861 u4 4) u68 68) u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u94 Z717 94),Z3750,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5114,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2341,(R (R Z5954 u4 4) u68 68),Z2341,Z2341⟩,⟨(R u64 Z2876 64),(R Z7013 u104 104),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u1 Z840 1),Z4096,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5309,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2493 57),Z6212,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u108 Z3094 108),(R Z7268 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3158,(R Z7375 u104 104),(R u1 Z17 1)⟩,⟨Z925,Z4175,Z925,Z925⟩,⟨Z1788,Z5361,Z1788,Z1788⟩,⟨Z2565,Z6548,Z2565,Z2565⟩⟩,⟨⟨(R u8 Z369 8),Z3382,(R Z7774 u104 104),(R u8 Z369 8)⟩,⟨(R u85 Z1178 85),Z4476,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1996 101),(R Z5490 u86 86),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2667,(R (R Z6779 u4 4) u68 68),Z2667,Z2667⟩⟩,⟨⟨Z643,Z3618,Z643,Z643⟩,⟨(R u27 Z1371 27),Z4724,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2254 108),Z5774,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R Z2803 u86 86),Z6905,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z760,Z3811,Z760,Z760⟩,⟨(R u94 Z1549 94),Z5162,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2380,(R (R Z5990 u4 4) u68 68),Z2380,Z2380⟩,⟨(R u121 Z2933 121),Z7092,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3219 64),Z7457,(R u1 Z42 1)⟩,⟨(R u91 Z973 91),Z4248,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 Z1858 108),Z5394,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2587,(R (R Z6715 u4 4) u68 68),Z2587,Z2587⟩⟩,⟨⟨Z478,Z3443,Z478,Z478⟩,⟨Z1203,Z4548,Z1203,Z1203⟩,⟨(R u121 Z2096 121),Z5550,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2686,(R (R Z6802 u4 4) u68 68),Z2686,Z2686⟩⟩,⟨⟨Z680,Z3665,Z680,Z680⟩,⟨(R u91 Z1392 91),(R Z5073 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2270 108),Z5813,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2843,Z6940,Z2843,Z2843⟩⟩,⟨⟨Z781,Z3841,Z781,Z781⟩,⟨(R u91 Z1584 91),Z5187,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2420,(R (R Z6022 u4 4) u68 68),Z2420,Z2420⟩,⟨(R u57 Z2951 57),Z7173,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3271 64),(R Z7542 u104 104),(R u65 Z126 65)⟩,⟨Z1019,Z4312,Z1019,Z1019⟩,⟨(R u101 Z1899 101),(R Z5428 u86 86),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2623,(R (R Z6736 u4 4) u68 68),Z2623,Z2623⟩⟩,⟨⟨(R u27 Z518 27),Z3509,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u8 Z1221 8),Z4604,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u108 Z2145 108),Z5700,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u37 Z2712 37),(R (R Z6845 u4 4) u68 68),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u94 Z705 94),Z3718,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1424 91),(R Z5095 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2311 101),Z5853,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u64 Z2864 64),(R Z6993 u104 104),(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨Z813,Z3887,Z813,Z813⟩,⟨Z1640,(R Z5220 u86 86),Z1640,Z1640⟩,⟨(R u64 Z2445 64),Z6112,(R u64 Z2445 64),(R u64 Z2445 64)⟩,⟨Z2998,Z7209,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3317,Z7673,(R u8 Z305 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4400,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1938 101),(R Z5468 u86 86),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2651,(R (R Z6758 u4 4) u68 68),Z2651,Z2651⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3572,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4664,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2170,Z5748,Z2170,Z2170⟩,⟨Z2764,(R (R Z6872 u4 4) u68 68),Z2764,Z2764⟩⟩,⟨⟨Z728,Z3756,Z728,Z728⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5136,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2348,(R (R Z5958 u4 4) u68 68),Z2348,Z2348⟩,⟨Z2889,Z7024,Z2889,Z2889⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4116,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1733,(R Z5318 u86 86),Z1733,Z1733⟩,⟨(R u121 Z2525 121),(R Z6318 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u57 Z3106 57),Z7279,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3172 64),Z7401,(R u65 Z22 65)⟩,⟨(R Z932 u86 86),Z4188,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1814,Z5373,Z1814,Z1814⟩,⟨Z2573,Z6558,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z415 1),Z3412,(R Z7804 u104 104),(R u1 Z415 1)⟩,⟨Z1183,Z4500,Z1183,Z1183⟩,⟨(R u101 Z2000 101),(R Z5495 u86 86),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2674,(R (R (R Z6785 u4 4) u68 68) u104 104),Z2674,Z2674⟩⟩,⟨⟨Z660,Z3633,Z660,Z660⟩,⟨(R u91 Z1378 91),Z4916,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2258 108),Z5779,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z2811,Z6913,Z2811,Z2811⟩⟩,⟨⟨Z768,Z3817,Z768,Z768⟩,⟨Z1553,Z5171,Z1553,Z1553⟩,⟨Z2389,(R (R Z5996 u4 4) u68 68),Z2389,Z2389⟩,⟨(R u121 Z2939 121),Z7131,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3257,(R Z7466 u104 104),(R u65 Z66 65)⟩,⟨(R u91 Z982 91),Z4264,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1880 37),Z5401,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2591,(R (R Z6721 u4 4) u68 68),Z2591,Z2591⟩⟩,⟨⟨Z485,Z3449,Z485,Z485⟩,⟨(R u8 Z1207 8),Z4564,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2112,Z5568,Z2112,Z2112⟩,⟨Z2690,(R (R Z6820 u4 4) u68 68),Z2690,Z2690⟩⟩,⟨⟨Z689,Z3689,Z689,Z689⟩,⟨(R u27 Z1396 27),Z5079,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2274 108),Z5829,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2852,Z6944,Z2852,Z2852⟩⟩,⟨⟨(R u8 Z788 8),Z3860,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1591 91),Z5191,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2429,Z6040,Z2429,Z2429⟩,⟨(R u57 Z2955 57),Z7182,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R u64 Z3275 64),(R Z7644 u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1030,(R Z4336 u86 86),Z1030,Z1030⟩,⟨(R u37 Z1906 37),(R Z5445 u86 86),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2632,(R (R Z6742 u4 4) u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u91 Z544 91),Z3515,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1236,Z4620,Z1236,Z1236⟩,⟨Z2152,Z5710,Z2152,Z2152⟩,⟨(R u101 Z2734 101),(R (R Z6851 u4 4) u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u94 Z709 94),Z3724,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1428 91),(R Z5100 u86 86),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2320 101),Z5863,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u64 Z2868 64),Z6998,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z822,Z4052,Z822,Z822⟩,⟨Z1649,Z5275,Z1649,Z1649⟩,⟨(R u64 Z2455 64),Z6154,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7248,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3326,Z7738,(R (R Z348 u69 69) u72 72)⟩,⟨Z1114,Z4420,Z1114,Z1114⟩,⟨Z1958,(R Z5472 u86 86),Z1958,Z1958⟩,⟨Z2655,(R (R Z6762 u4 4) u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u108 Z595 108),Z3578,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1329 u30 30),Z4676,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R Z2194 u44 44),Z5752,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2774,(R (R Z6878 u4 4) u68 68),Z2774,Z2774⟩⟩,⟨⟨Z740,Z3775,Z740,Z740⟩,⟨(R u94 Z1527 94),Z5147,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2354,(R (R Z5966 u4 4) u68 68),Z2354,Z2354⟩,⟨(R Z2908 u104 104),Z7043,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z894,Z4128,Z894,Z894⟩,⟨Z1751,(R Z5322 u86 86),Z1751,Z1751⟩,⟨Z2542,Z6363,Z2542,Z2542⟩,⟨(R u57 Z3118 57),Z7301,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z3138 121),Z7356,(R u1 Z7 1)⟩,⟨Z908,Z4148,Z908,Z908⟩,⟨Z1761,Z5329,Z1761,Z1761⟩,⟨Z2553,Z6454,Z2553,Z2553⟩⟩,⟨⟨(R u8 Z356 8),Z3341,(R Z7746 u104 104),(R u8 Z356 8)⟩,⟨Z1155,Z4444,Z1155,Z1155⟩,⟨(R u37 Z1969 37),(R Z5480 u86 86),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2660,(R (R Z6770 u4 4) u68 68),Z2660,Z2660⟩⟩,⟨⟨(R u108 Z610 108),Z3594,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1347,Z4696,Z1347,Z1347⟩,⟨(R u108 Z2203 108),Z5766,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2779,Z6891,Z2779,Z2779⟩⟩,⟨⟨Z752,Z3786,Z752,Z752⟩,⟨(R u94 Z1536 94),Z5153,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2368,(R (R Z5972 u4 4) u68 68),Z2368,Z2368⟩,⟨(R u57 Z2916 57),(R Z7060 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u94 Z3194 94),(R Z7445 u104 104),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),Z4216,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1821,Z5379,Z1821,Z1821⟩,⟨Z2580,(R Z6616 u104 104),Z2580,Z2580⟩⟩,⟨⟨(R u65 Z447 65),Z3432,(R Z7813 u104 104),(R u65 Z447 65)⟩,⟨(R u85 Z1189 85),Z4520,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u8 Z2031 8),(R Z5504 u86 86),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2679,(R (R Z6791 u4 4) u68 68),Z2679,Z2679⟩⟩,⟨⟨(R Z670 u69 69),Z3642,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1383 91),Z5057,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2263 108),Z5785,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2827,(R Z6924 u104 104),Z2827,Z2827⟩⟩,⟨⟨Z774,Z3823,Z774,Z774⟩,⟨(R u27 Z1564 27),Z5177,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2404,(R (R Z6008 u4 4) u68 68),Z2404,Z2404⟩,⟨(R u121 Z2944 121),Z7143,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3263,Z7506,(R u65 Z71 65)⟩,⟨(R Z1010 u4 4),Z4284,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1890 101),Z5408,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2598,(R (R Z6727 u4 4) u68 68),Z2598,Z2598⟩⟩,⟨⟨Z506,Z3463,Z506,Z506⟩,⟨Z1214,Z4584,Z1214,Z1214⟩,⟨Z2135,Z5634,Z2135,Z2135⟩,⟨Z2695,(R (R Z6826 u4 4) u68 68),Z2695,Z2695⟩⟩,⟨⟨Z698,Z3706,Z698,Z698⟩,⟨(R u27 Z1401 27),Z5085,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2291 37),Z5843,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2857,Z6972,Z2857,Z2857⟩⟩,⟨⟨(R u8 Z795 8),Z3866,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1606,Z5206,Z1606,Z1606⟩,⟨Z2434,Z6064,Z2434,Z2434⟩,⟨(R u121 Z2976 121),Z7192,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨Z272,(R u64 Z3280 64),(R Z7652 u104 104),Z272⟩,⟨(R Z1039 u68 68),(R Z4364 u86 86),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1911 37),(R Z5458 u86 86),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2644,(R (R Z6748 u4 4) u68 68),Z2644,Z2644⟩⟩,⟨⟨(R u91 Z555 91),Z3550,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1251 u72 72) u86 86),Z4644,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u108 Z2158 108),Z5734,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z6858 u4 4) u68 68) u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u94 Z714 94),Z3746,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R Z1468 u21 21) u30 30),Z5111,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2335,Z5871,Z2335,Z2335⟩,⟨(R u64 Z2873 64),(R Z7010 u104 104),(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R Z828 u72 72),Z4080,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5297,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6204 u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3052,Z7259,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z3149 121),(R Z7371 u104 104),(R u1 Z12 1)⟩,⟨Z918,Z4164,Z918,Z918⟩,⟨Z1773,Z5338,Z1773,Z1773⟩,⟨Z2560,Z6536,Z2560,Z2560⟩⟩,⟨⟨(R u8 Z363 8),Z3376,(R Z7770 u104 104),(R u8 Z363 8)⟩,⟨(R u85 Z1175 85),Z4464,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1973 37),(R Z5487 u86 86),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2664,(R (R Z6775 u4 4) u68 68),Z2664,Z2664⟩⟩,⟨⟨Z639,Z3614,Z639,Z639⟩,⟨(R u27 Z1363 27),Z4712,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2251 108),Z5771,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2800,Z6901,Z2800,Z2800⟩⟩,⟨⟨Z757,Z3795,Z757,Z757⟩,⟨(R u94 Z1545 94),Z5158,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2377,(R (R Z5982 u4 4) u68 68),Z2377,Z2377⟩,⟨(R u121 Z2930 121),Z7085,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨Z35,(R u94 Z3204 94),Z7451,Z35⟩,⟨(R u91 Z967 91),Z4232,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1846 108),Z5388,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2584,Z6664,Z2584,Z2584⟩⟩,⟨⟨Z471,Z3437,Z471,Z471⟩,⟨Z1199,Z4536,Z1199,Z1199⟩,⟨(R u57 Z2076 57),(R Z5508 u86 86),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2683,(R (R (R Z6798 u4 4) u68 68) u104 104),Z2683,Z2683⟩⟩,⟨⟨Z675,Z3656,Z675,Z675⟩,⟨(R u91 Z1389 91),Z5070,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2267 108),Z5800,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z2837,Z6936,Z2837,Z2837⟩⟩,⟨⟨Z778,Z3835,Z778,Z778⟩,⟨(R u27 Z1571 27),Z5183,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2414,(R (R Z6016 u4 4) u68 68),Z2414,Z2414⟩,⟨(R u57 Z2948 57),Z7160,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u64 Z3268 64),Z7535,(R u1 Z103 1)⟩,⟨(R Z1014 u4 4),Z4300,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1895 101),Z5414,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2618,(R (R Z6732 u4 4) u68 68),Z2618,Z2618⟩⟩,⟨⟨Z510,Z3495,Z510,Z510⟩,⟨(R u8 Z1218 8),Z4592,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2141 u44 44),Z5685,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2699,(R (R Z6842 u4 4) u68 68),Z2699,Z2699⟩⟩,⟨⟨Z702,Z3713,Z702,Z702⟩,⟨(R u91 Z1421 91),(R Z5091 u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2304 101),Z5850,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u64 Z2861 64),Z6977,(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨Z807,Z3876,Z807,Z807⟩,⟨(R Z1627 u30 30),(R Z5215 u86 86),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2439,Z6088,Z2439,Z2439⟩,⟨(R u121 Z2980 121),Z7203,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),(R u64 Z3284 64),(R Z7663 u104 104),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),Z4388,(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u37 Z1915 37),(R Z5463 u86 86),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2648,(R (R Z6754 u4 4) u68 68),Z2648,Z2648⟩⟩,⟨⟨(R Z586 u4 4),Z3568,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4657,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2162,Z5742,Z2162,Z2162⟩,⟨Z2758,(R (R Z6869 u4 4) u68 68),Z2758,Z2758⟩⟩,⟨⟨Z719,Z3752,Z719,Z719⟩,⟨(R u94 Z1476 94),Z5128,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2342,(R (R Z5955 u4 4) u68 68),Z2342,Z2342⟩,⟨(R u64 Z2877 64),(R Z7014 u104 104),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z859 65),Z4100,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5310,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2511,Z6254,Z2511,Z2511⟩,⟨(R u108 Z3098 108),(R Z7269 u104 104),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3160 64),Z7384,(R u1 Z18 1)⟩,⟨Z929,Z4176,Z929,Z929⟩,⟨Z1799,Z5363,Z1799,Z1799⟩,⟨Z2568,Z6552,Z2568,Z2568⟩⟩,⟨⟨(R u8 Z373 8),Z3384,Z7789,(R u8 Z373 8)⟩,⟨Z1180,Z4480,Z1180,Z1180⟩,⟨(R u101 Z1997 101),(R Z5491 u86 86),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2668,(R (R Z6781 u4 4) u68 68),Z2668,Z2668⟩⟩,⟨⟨Z644,Z3619,Z644,Z644⟩,⟨(R u27 Z1372 27),Z4728,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2255 108),Z5775,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z2804 u86 86),Z6907,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z761,Z3813,Z761,Z761⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5163,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2381,(R (R Z5992 u4 4) u68 68),Z2381,Z2381⟩,⟨(R u121 Z2934 121),Z7108,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3220 64),(R Z7462 u104 104),(R u1 Z43 1)⟩,⟨(R u91 Z977 91),Z4252,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5395,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2588,(R (R Z6716 u4 4) u68 68),Z2588,Z2588⟩⟩,⟨⟨Z481,Z3445,Z481,Z481⟩,⟨(R u8 Z1204 8),Z4552,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u121 Z2100 121),Z5552,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2687,(R (R Z6803 u4 4) u68 68),Z2687,Z2687⟩⟩,⟨⟨Z682,Z3666,Z682,Z682⟩,⟨(R u91 Z1393 91),Z5074,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2271 108),Z5819,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2845,Z6941,Z2845,Z2845⟩⟩,⟨⟨Z783,Z3854,Z783,Z783⟩,⟨(R u91 Z1585 91),Z5188,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2421,(R (R Z6024 u4 4) u68 68),Z2421,Z2421⟩,⟨(R u57 Z2952 57),Z7178,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3272 64),(R Z7543 u104 104),(R u65 Z127 65)⟩,⟨Z1022,(R Z4320 u86 86),Z1022,Z1022⟩,⟨(R u101 Z1901 101),(R Z5429 u86 86),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2624,(R (R Z6738 u4 4) u68 68),Z2624,Z2624⟩⟩,⟨⟨(R u27 Z522 27),Z3510,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1223,Z4608,Z1223,Z1223⟩,⟨(R u108 Z2147 108),Z5704,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u37 Z2714 37),(R (R Z6846 u4 4) u68 68),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z706,Z3719,Z706,Z706⟩,⟨(R u91 Z1425 91),(R Z5096 u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2313 101),Z5854,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2865,Z6995,Z2865,Z2865⟩⟩,⟨⟨Z815,Z3890,Z815,Z815⟩,⟨(R u94 Z1643 94),(R Z5221 u86 86),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u64 Z2449 64),(R Z6138 u104 104),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7212,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3319,Z7675,(R u8 Z308 8)⟩,⟨Z1107,Z4408,Z1107,Z1107⟩,⟨(R u101 Z1939 101),(R Z5469 u86 86),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2652,(R (R Z6759 u4 4) u68 68),Z2652,Z2652⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3574,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4668,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2181,Z5749,Z2181,Z2181⟩,⟨Z2766,(R (R Z6874 u4 4) u68 68),Z2766,Z2766⟩⟩,⟨⟨Z731,Z3757,Z731,Z731⟩,⟨(R u94 Z1483 94),Z5137,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2350,(R (R Z5959 u4 4) u68 68),Z2350,Z2350⟩,⟨Z2892,Z7027,Z2892,Z2892⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4120,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1734,(R Z5319 u86 86),Z1734,Z1734⟩,⟨(R u121 Z2529 121),Z6332,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u57 Z3110 57),Z7280,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3175,(R Z7403 u104 104),(R u65 Z23 65)⟩,⟨Z933,Z4192,Z933,Z933⟩,⟨Z1815,Z5375,Z1815,Z1815⟩,⟨Z2574,Z6564,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z434 65),Z3413,(R Z7806 u104 104),(R u65 Z434 65)⟩,⟨Z1184,Z4504,Z1184,Z1184⟩,⟨(R Z2009 u104 104),(R Z5496 u86 86),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2675,(R (R Z6787 u4 4) u68 68),Z2675,Z2675⟩⟩,⟨⟨(R Z665 u69 69),Z3635,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1379 91),Z4920,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2259 108),Z5780,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2813,Z6914,Z2813,Z2813⟩⟩,⟨⟨Z770,Z3818,Z770,Z770⟩,⟨(R u27 Z1554 27),Z5172,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2392,(R (R (R Z5997 u4 4) u68 68) u104 104),Z2392,Z2392⟩,⟨(R u121 Z2940 121),Z7133,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3258 u128 128),Z7474,(R u65 Z67 65)⟩,⟨Z985,Z4268,Z985,Z985⟩,⟨(R u37 Z1883 37),Z5402,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2592,(R (R Z6722 u4 4) u68 68),Z2592,Z2592⟩⟩,⟨⟨Z488,Z3452,Z488,Z488⟩,⟨(R u8 Z1209 8),Z4568,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2117,Z5570,Z2117,Z2117⟩,⟨Z2691,(R (R (R Z6821 u4 4) u68 68) u104 104),Z2691,Z2691⟩⟩,⟨⟨(R Z692 u30 30),Z3690,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u27 Z1397 27),Z5081,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2275 108),Z5832,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2853,Z6947,Z2853,Z2853⟩⟩,⟨⟨Z789,Z3861,Z789,Z789⟩,⟨(R u91 Z1592 91),Z5192,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2430,Z6044,Z2430,Z2430⟩,⟨(R u57 Z2956 57),Z7183,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R u64 Z3276 64),Z7646,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1033,(R Z4344 u86 86),Z1033,Z1033⟩,⟨(R u37 Z1907 37),(R Z5447 u86 86),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2633,(R (R Z6743 u4 4) u68 68),Z2633,Z2633⟩⟩,⟨⟨(R u91 Z546 91),Z3528,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1245,Z4624,Z1245,Z1245⟩,⟨(R u108 Z2154 108),Z5712,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6852 u4 4) u68 68),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z710,Z3741,Z710,Z710⟩,⟨(R u91 Z1429 91),Z5103,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2322 101),Z5864,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2869,(R Z7001 u104 104),Z2869,Z2869⟩⟩,⟨⟨(R Z824 u72 72),Z4056,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1657 u128 128),Z5276,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u108 Z2462 108),Z6156,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7249 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3327,(R Z7742 u104 104),(R (R Z349 u69 69) u72 72)⟩,⟨(R (R Z1117 u21 21) u30 30),Z4428,(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R u37 Z1959 37),(R Z5473 u86 86),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2656,(R (R Z6764 u4 4) u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u108 Z598 108),Z3579,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1330 u30 30),Z4680,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2195 u44 44),Z5756,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2775,(R (R Z6879 u4 4) u68 68),Z2775,Z2775⟩⟩,⟨⟨Z745,Z3776,Z745,Z745⟩,⟨(R u94 Z1529 94),Z5148,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2355,(R (R Z5968 u4 4) u68 68),Z2355,Z2355⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7045 u104 104),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z896,(R Z4132 u86 86),Z896,Z896⟩,⟨Z1752,(R Z5323 u86 86),Z1752,Z1752⟩,⟨Z2544,Z6364,Z2544,Z2544⟩,⟨(R u57 Z3123 57),Z7303,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40344 ok40344)
