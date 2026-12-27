import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s16449 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 15972810772) (lf 286727) (lf 286727)) (lf 15638012103) (lf 1153058410315284664) (lf 98416625745946)) (node (node (lf 51129237020685) (lf 129753110380576) (lf 51129237020685) (lf 51129237020685)) (lf 6241869851) (lf 3211535) (lf 84664140333068)) (node (node (lf 3288703013) (lf 655428) (lf 3288703013) (lf 3288703013)) (lf 134155989721314) (lf 3342703) (lf 13288128524)) (node (lf 16711622837) (lf 1135037413930598572) (lf 8412724213885960978504) (lf 78070694838286))) (node (node (node (lf 11678236815) (lf 96767358402586) (lf 11678236815) (lf 11678236815)) (lf 6241787981) (lf 2089087) (lf 108863664209956)) (node (node (lf 105014166282383) (lf 127550328700964) (lf 105014166282383) (lf 105014166282383)) (lf 105180088500219139439820828) (lf 3162411) (lf 891797393312530444)) (node (node (lf 97318524477583) (lf 127556637229126) (lf 97318524477583) (lf 97318524477583)) (lf 62129454243941) (lf 8265096193911231774748) (lf 15838576652)) (node (lf 1135012671697354908) (lf 70926084202601) (lf 1117018059967430756) (lf 122055320911886))) (node (node (node (lf 46732801187861) (lf 130852219371546) (lf 46732801187861) (lf 46732801187861)) (lf 7449731143) (lf 70927023808577) (lf 1071955129416925232)) (node (node (lf 123708011454623) (lf 1062970465587003428) (lf 123708011454623) (lf 123708011454623)) (lf 9371954918371161194702) (lf 3342661) (lf 1044923081459761164)) (node (node (lf 106114751783081) (lf 1071978764487606352) (lf 106114751783081) (lf 106114751783081)) (lf 66527500509225) (lf 1116985074618597416) (lf 78067741655054)) (node (lf 106115691323553) (lf 2056437) (lf 12013043724) (lf 87965493886996))) (node (node (node (lf 10404368998033204142098) (lf 891800691847757856) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 14430150867) (lf 1157564758855778496) (lf 1071984266676387944)) (node (node (lf 1384489) (lf 990888681219424304) (lf 1384489) (lf 1384489)) (lf 141302345490593) (lf 3162463) (lf 96762392346636)) (node (node (lf 93696104730989123072213014) (lf 9445804944504986124382) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 16846266603) (lf 9371954894725486215220) (lf 8191075022739054264334)) (node (lf 11953868503918762827842) (lf 16712114389) (lf 135799215783950) (lf 1044931877552914452)))) (node (node (node (node (lf 4764917767) (lf 720660605190799386) (lf 4764917767) (lf 4764917767)) (lf 876621) (lf 17114833147) (lf 98416626106394)) (node (node (lf 14832378013) (lf 9445723845626832846880) (lf 14832378013) (lf 14832378013)) (lf 14967087323) (lf 3162395) (lf 4563566604)) (node (node (lf 7315234853) (lf 129749620490308) (lf 7315234853) (lf 7315234853)) (lf 61029942616135) (lf 3449251) (lf 1071965570347876364)) (node (lf 16711622809) (lf 1135037413527748780) (lf 1035937872975020104) (lf 1062927584633323534))) (node (node (node (lf 113261375897743) (lf 84667764604954) (lf 113261375897743) (lf 113261375897743)) (lf 7315497029) (lf 141304358887615) (lf 2023460)) (node (node (lf 122606218076303) (lf 120952453726244) (lf 122606218076303) (lf 122606218076303)) (lf 139103322218653) (lf 3326251) (lf 999883785980035084)) (node (node (lf 131403519221903) (lf 8707908146763358076998) (lf 131403519221903) (lf 131403519221903)) (lf 62129454243913) (lf 8412616109902717845544) (lf 1044956066809085964)) (node (lf 4362592315) (lf 62129856716849) (lf 1144050653250650224) (lf 140747018862606))) (node (node (node (lf 10671562903) (lf 87966299226144) (lf 10671562903) (lf 10671562903)) (lf 7449731087) (lf 70926889590849) (lf 120958292295748)) (node (node (lf 1008911880453079192) (lf 1153049056546455588) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 53332690051153) (lf 3195211) (lf 4563697676)) (node (node (lf 105564995961004) (lf 1153049056546455632) (lf 105564995961004) (lf 105564995961004)) (lf 1117020816129425576) (lf 9150485875051465343020) (lf 9529622542)) (node (lf 12953460897) (lf 2023651) (lf 12013142028) (lf 1062937480237678612))) (node (node (node (lf 981886983952629915) (lf 1062937480237973536) (lf 981886983952629915) (lf 981886983952629915)) (lf 51132995510293) (lf 3227907) (lf 720654007852449804)) (node (node (lf 10920940896786848227366) (lf 120958090969136) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 140752589668512) (lf 3309923) (lf 1044931877552914444)) (node (lf 1564851) (lf 59930565189677) (lf 954868681635692608) (lf 9445453619753585475598)) (node (lf 98531217821735768226848834) (lf 16443547829) (lf 78073312182286) (lf 127550328700948)))) (node (node (node (node (lf 1646761) (lf 792718200034066458) (lf 1646761) (lf 1646761)) (lf 1695949) (lf 70926889492573) (lf 135800423743520)) (node (node (lf 52229017165839) (lf 96761587040292) (lf 52229017165839) (lf 52229017165839)) (lf 14967070875) (lf 3293467) (lf 120952453234700)) (node (node (lf 59926672416781) (lf 15972810820) (lf 59926672416781) (lf 59926672416781)) (lf 131407143526599) (lf 3416479) (lf 122052099571724)) (node (lf 11585104751532957909018) (lf 110621361578709332299202606) (lf 1117015860944175200) (lf 8781541969884674048014))) (node (node (node (lf 3288604687) (lf 891797393983979546) (lf 3288604687) (lf 3288604687)) (lf 7315496973) (lf 9445881518900173848766) (lf 127555362160676)) (node (node (lf 8191210140077751713934) (lf 130849266335780) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9298167940976811278492) (lf 3359035) (lf 87963346403340)) (node (node (lf 1071953480082833550) (lf 15838576720) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 62129454227529) (lf 8265096200508301541416) (lf 1071978764487606284)) (node (lf 17114341567) (lf 70926084186193) (lf 135799215603724) (lf 720660604922314772))) (node (node (node (lf 1253401) (lf 1071944679626670112) (lf 1253401) (lf 1253401)) (lf 16040845519) (lf 70926621089889) (lf 120958292295760)) (node (node (lf 55528894275619) (lf 11811717168) (lf 55528894275619) (lf 55528894275619)) (lf 53332689952801) (lf 3178833) (lf 120952453365772)) (node (node (lf 483379) (lf 140752253354076) (lf 483379) (lf 483379)) (lf 1925227) (lf 1144008871808729132) (lf 84671925010446)) (node (lf 141300197695649) (lf 1859795) (lf 2023436) (lf 294932))) (node (node (node (lf 18143888236557) (lf 990879885126402080) (lf 18143888236557) (lf 18143888236557)) (lf 1761367) (lf 3514795) (lf 891790796242665484)) (node (node (lf 15637815465) (lf 130853695766576) (lf 15637815465) (lf 15637815465)) (lf 1876069) (lf 3244397) (lf 557068)) (node (lf 1564823) (lf 110016824881924623630630956) (lf 9371954901322555981888) (lf 990869989521391630)) (node (lf 126457663258823) (lf 974935) (lf 16576184340) (lf 120952453726228)))) (node (node (node (node (lf 1171471) (lf 1062934181702828058) (lf 1171471) (lf 1171471)) (lf 1925327) (lf 17249050861) (lf 135800424103968)) (node (node (lf 105014166282395) (lf 999895880608120868) (lf 105014166282395) (lf 105014166282395)) (lf 51133398294557) (lf 3309861) (lf 720660604922314764)) (node (node (lf 1433647) (lf 999907975236288582) (lf 1433647) (lf 1433647)) (lf 9076843046387410583718) (lf 756690506821730332) (lf 140746078945292)) (node (lf 12550774941) (lf 62129856946281) (lf 9372063005305799114848) (lf 1044913185855504398))) (node (node (node (lf 5436088333) (lf 999883785980477466) (lf 5436088333) (lf 5436088333)) (lf 6376005711) (lf 70927023841393) (lf 135805658841124)) (node (node (lf 88521357631641) (lf 15838576676) (lf 88521357631641) (lf 88521357631641)) (lf 105784551419033653416149022) (lf 3195205) (lf 87966299193356)) (node (node (lf 4362477609) (lf 1044956066809086032) (lf 4362477609) (lf 4362477609)) (lf 57731139051561) (lf 1026913081534218280) (lf 1153049056546455564)) (node (lf 17114325151) (lf 62129454063665) (lf 98417028366348) (lf 10334978068))) (node (node (node (lf 101165808427158) (lf 96767761055776) (lf 101165808427158) (lf 101165808427158)) (lf 7583965257) (lf 141304224751809) (lf 16577790056)) (node (node (lf 1368103) (lf 891809488611885104) (lf 1368103) (lf 1368103)) (lf 70925010313249) (lf 3342673) (lf 130849265975308)) (node (node (lf 64324987297813) (lf 129757942218856) (lf 64324987297813) (lf 64324987297813)) (lf 909419) (lf 1135002771931398190) (lf 720654010268516366)) (node (lf 680003) (lf 8121131109) (lf 135805256138764) (lf 891809487940616212))) (node (node (node (lf 51129237069837) (lf 1153009474127659040) (lf 51129237069837) (lf 51129237069837)) (lf 1108007568553951382) (lf 3260685) (lf 999877188910170124)) (node (node (lf 1342130966160048162) (lf 108857020432452) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 59930162274341) (lf 3211631) (lf 129749620391948)) (node (lf 4362543145) (lf 110016824881924623227781164) (lf 9298276011418640646208) (lf 7305703364793423233038)) (node (lf 44535120453701) (lf 2023639) (lf 12013142036) (lf 130849266335764))))) (node (node (node (node (node (lf 286739) (lf 1071977664975962132) (lf 286739) (lf 286739)) (lf 15570903238) (lf 1121531563521933496) (lf 135800021090330)) (node (node (lf 10805813403) (lf 130852622024736) (lf 10805813403) (lf 10805813403)) (lf 6376087635) (lf 3227925) (lf 87963077869580)) (node (node (lf 3288702989) (lf 120952453726276) (lf 3288702989) (lf 3288702989)) (lf 134156258156770) (lf 3482023) (lf 990900775847247884)) (node (lf 12953526425) (lf 1067481769849749676) (lf 8486529204579442917448) (lf 9530015758))) (node (node (node (lf 13825720463) (lf 8117360110635189665818) (lf 13825720463) (lf 13825720463)) (lf 7315529805) (lf 70927023726687) (lf 12013142052)) (node (node (lf 122606352326799) (lf 108857020432420) (lf 122606352326799) (lf 122606352326799)) (lf 105181121531399715726917660) (lf 3244331) (lf 84667764260876)) (node (node (lf 131403519221927) (lf 129755660517446) (lf 131403519221927) (lf 131403519221927)) (lf 66527500755045) (lf 9371954881531346681884) (lf 15972810764)) (node (lf 1135012671697289372) (lf 62129856913489) (lf 1117019159479058534) (lf 127552879132686))) (node (node (node (lf 10182981046451145187346) (lf 8707908122574102265882) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 5302181903) (lf 70927023743073) (lf 108863664209988)) (node (node (lf 864779649745649816) (lf 1071977664975962148) (lf 864779649745649816) (lf 864779649745649816)) (lf 8265145767599913156766) (lf 3162439) (lf 1071944679626637324)) (node (node (lf 864788446912544936) (lf 1153043558988234832) (lf 864788446912544936) (lf 864788446912544936)) (lf 108807456308923179341512744) (lf 8412616112101741101100) (lf 792711602964168718)) (node (lf 141300197744801) (lf 2007267) (lf 108863664209932) (lf 87966299193364))) (node (node (node (lf 10404369013426366930962) (lf 87966299488288) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 14698602707) (lf 1157563659344150720) (lf 1112519965414375528)) (node (node (lf 57727112241189) (lf 999895880608383024) (lf 57727112241189) (lf 57727112241189)) (lf 141302345474209) (lf 3211615) (lf 11811553292)) (node (lf 1564857) (lf 1941613) (lf 8265096210403906191418) (lf 8560009904213916385294)) (node (lf 11953940561512800755778) (lf 16712114357) (lf 1112485874513608718) (lf 5369266196)))) (node (node (node (node (lf 4765048839) (lf 720660607338283034) (lf 4765048839) (lf 4765048839)) (lf 745551) (lf 17114816747) (lf 1044933530176258074)) (node (node (lf 120957017759898) (lf 9445732852826087604256) (lf 120957017759898) (lf 120957017759898)) (lf 14832853203) (lf 3195163) (lf 108856348934156)) (node (node (lf 7315234829) (lf 140746078945348) (lf 7315234829) (lf 7315234829)) (lf 131407277777095) (lf 3473785) (lf 1153030364848504844)) (node (lf 1531963) (lf 110621361578709332567834702) (lf 9150620998433449492552) (lf 1152999578522910734))) (node (node (node (lf 2214715405) (lf 10335322138) (lf 2214715405) (lf 2214715405)) (lf 5167947789) (lf 141304358756543) (lf 120958292295716)) (node (node (lf 122606218043535) (lf 122052099571748) (lf 122606218043535) (lf 122606218043535)) (lf 9298167940976811344076) (lf 3375413) (lf 1044919782924828684)) (node (node (lf 131403384938639) (lf 14764703824) (lf 131403384938639) (lf 131403384938639)) (lf 62129454243881) (lf 8486403086197690269736) (lf 1071977664975962124)) (node (lf 4228341807) (lf 70926084186217) (lf 1144052852273938544) (lf 8191345238716696985614))) (node (node (node (lf 14429659287) (lf 10737713184) (lf 14429659287) (lf 14429659287)) (lf 14966972615) (lf 70926889525345) (lf 122057803939908)) (node (node (lf 1008911880453062808) (lf 1153052355081388068) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 70925010329693) (lf 3244363) (lf 108856349065228)) (node (node (lf 105564995961000) (lf 1153052355081388112) (lf 105564995961000) (lf 105564995961000)) (lf 9150634525732254580904) (lf 1008900882047959084) (lf 1044913185855012878)) (node (lf 17248559281) (lf 2023603) (lf 7986610188) (lf 1071944679626637332))) (node (node (node (lf 119859250970779) (lf 891800692518862880) (lf 119859250970779) (lf 119859250970779)) (lf 14765695186) (lf 3293443) (lf 78067741605900)) (node (node (lf 11879653543) (lf 122057602613296) (lf 11879653543) (lf 11879653543)) (lf 140752589652128) (lf 3309929) (lf 1071953475719790604)) (node (lf 1466535) (lf 68726792478765) (lf 1008911877164236864) (lf 78069889269774)) (node (lf 98530627489893313900199942) (lf 16443416757) (lf 135799216144398) (lf 108857020432404)))) (node (node (node (node (lf 13423149208) (lf 84667764342810) (lf 13423149208) (lf 13423149208)) (lf 1794253) (lf 141304224719069) (lf 806241101060374560)) (node (node (lf 52228882915343) (lf 96762392346660) (lf 52228882915343) (lf 52228882915343)) (lf 1810525) (lf 3326235) (lf 122052099080204)) (node (node (lf 59926403915789) (lf 1044957166320730180) (lf 59926403915789) (lf 59926403915789)) (lf 131407143297191) (lf 3383707) (lf 127550328799244)) (node (lf 12819325083) (lf 1144045712696983758) (lf 1135030259722092640) (lf 9530114062))) (node (node (node (lf 5436088335) (lf 108861986488346) (lf 5436088335) (lf 5436088335)) (lf 15906611405) (lf 9408965512754617893054) (lf 135805256138788)) (node (node (lf 1318945) (lf 140746078945316) (lf 1318945) (lf 1318945)) (lf 9298154428528259072156) (lf 3350935) (lf 792721498568917004)) (node (node (lf 1071961176731410574) (lf 15972810832) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 62129454227497) (lf 954855487496159272) (lf 1153043558988234764)) (node (lf 17114325179) (lf 62129722499121) (lf 16576053260) (lf 792718200033984532))) (node (node (node (lf 1261038684137005078) (lf 1153009474127298592) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 14966972559) (lf 70926621089857) (lf 122057803939920)) (node (node (lf 29140078370853) (lf 999895880608284720) (lf 29140078370853) (lf 29140078370853)) (lf 70925010329633) (lf 3211601) (lf 122052099211276)) (node (node (lf 1482931) (lf 129757271130206) (lf 1482931) (lf 1482931)) (lf 7449976939) (lf 9298023799943902789678) (lf 8117261024846317568014)) (node (lf 141300197630113) (lf 1859763) (lf 122057803939852) (lf 129749620129812))) (node (node (node (lf 51129505521691) (lf 999887084515360800) (lf 51129505521691) (lf 51129505521691)) (lf 52232641470535) (lf 3178765) (lf 78070694395916)) (node (node (lf 15637881001) (lf 140749300564016) (lf 15637881001) (lf 15637881001)) (lf 59930430971973) (lf 3309933) (lf 120952453627916)) (node (lf 1368215) (lf 110016382146554406048989228) (lf 1116998268758130752) (lf 1044913185855143950)) (node (lf 126458200129735) (lf 2040055) (lf 98418102239252) (lf 122052099571732)))) (node (node (node (node (lf 5301985295) (lf 792718201376342042) (lf 5301985295) (lf 5301985295)) (lf 1925339) (lf 17249050845) (lf 16577200160)) (node (node (lf 122606352326811) (lf 108856349327396) (lf 122606352326811) (lf 122606352326811)) (lf 68725718605853) (lf 3326245) (lf 84664811470860)) (node (node (lf 7449485359) (lf 1071965570347958342) (lf 7449485359) (lf 7449485359)) (lf 9076870068535266164902) (lf 864776897878818844) (lf 14764703756)) (node (lf 12953493661) (lf 70926084202605) (lf 9372081019704308629600) (lf 1071934784022380558))) (node (node (node (lf 5436219405) (lf 1044919782925271066) (lf 5436219405) (lf 5436219405)) (lf 7449747535) (lf 70927023841377) (lf 98418102403120)) (node (node (lf 123705863954589) (lf 15972810788) (lf 123705863954589) (lf 123705863954589)) (lf 105785658228184424664121374) (lf 3227973) (lf 10737680396)) (node (node (lf 7583703081) (lf 1071977664975962192) (lf 7583703081) (lf 7583703081)) (lf 66528037642313) (lf 9150611973642008690728) (lf 1153051255569743884)) (node (lf 1581121) (lf 70926083956785) (lf 135800423710732) (lf 990876586591076372))) (node (node (node (lf 50031738724379) (lf 8191147090228696973344) (lf 50031738724379) (lf 50031738724379)) (lf 7584096337) (lf 1157564759124410592) (lf 15839158380)) (node (node (lf 15503532199) (lf 108863462883376) (lf 15503532199) (lf 15503532199)) (lf 70925010214945) (lf 3277139) (lf 140746078584844)) (node (node (lf 11363716797751741530132) (lf 130857722298476) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 876643) (lf 1144009971320356910) (lf 720654011073822734)) (node (lf 811075) (lf 8389566517) (lf 130853897093132) (lf 96762392346644))) (node (node (node (lf 18143888187405) (lf 120957017227296) (lf 18143888187405) (lf 18143888187405)) (lf 1108003719927611542) (lf 3293453) (lf 1044913185854963724)) (node (node (lf 1342130966965370924) (lf 13288128580) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 130307766132963) (lf 3260783) (lf 130849266237452)) (node (lf 8120639529) (lf 130307900350637) (lf 9372062987713613070400) (lf 792711605111881742)) (node (lf 57729259987013) (lf 13872496543863466164280) (lf 1466388) (lf 14764703764))))) (node (node (node (node (node (lf 1161964990027153414) (lf 1062977062656868372) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 647245) (lf 1153058410315186360) (lf 806241100657721370)) (node (node (lf 121506840682651) (lf 8191345248612301635616) (lf 121506840682651) (lf 121506840682651)) (lf 8255168603) (lf 3277077) (lf 2416082956)) (node (node (lf 7315267629) (lf 122052099571780) (lf 7315267629) (lf 7315267629)) (lf 134156258181349) (lf 3391859) (lf 999907975236206604)) (node (lf 16711688377) (lf 1135037413930401964) (lf 1026930673720262728) (lf 990869989521653774))) (node (node (node (lf 13825851535) (lf 8560081968405024210970) (lf 13825851535) (lf 13825851535)) (lf 5436448781) (lf 141304358985951) (lf 16576544804)) (node (node (lf 122608365609119) (lf 13288128548) (lf 122608365609119) (lf 122608365609119)) (lf 105181121517887267174711324) (lf 3260715) (lf 10334978060)) (node (node (lf 105015240155279) (lf 130855172161606) (lf 105015240155279) (lf 105015240155279)) (lf 57731273498665) (lf 1008893185466564638) (lf 17180917772)) (node (lf 1135009372759752860) (lf 70926084202577) (lf 1144040757645934694) (lf 129751902421006))) (node (node (node (lf 10182981059645553156114) (lf 9445804907121590779930) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7449862223) (lf 70927023743041) (lf 12013142084)) (node (node (lf 8265006124671624773784) (lf 1062977062656868388) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 9371954918371161129118) (lf 3293511) (lf 1153009474127265804)) (node (node (lf 864788446912544936) (lf 1062977062656868432) (lf 864788446912544936) (lf 864788446912544936)) (lf 128108608659625) (lf 8486403088396713525292) (lf 78069889138702)) (node (lf 12953526449) (lf 2007251) (lf 135802974158860) (lf 10737680404))) (node (node (node (lf 102265185861787) (lf 10737975328) (lf 102265185861787) (lf 102265185861787)) (lf 1744981) (lf 3162371) (lf 78066667864076)) (node (node (lf 57727649128485) (lf 1044931877553176624) (lf 57727649128485) (lf 57727649128485)) (lf 140752589668572) (lf 3277151) (lf 990888681219162124)) (node (lf 1515687) (lf 68727060930667) (lf 954865383100809274) (lf 8707583856803861233678)) (node (lf 11953940565911115702338) (lf 16980549861) (lf 98415820701710) (lf 557076)))) (node (node (node (node (lf 1384601) (lf 87971265249306) (lf 1384601) (lf 1384601)) (lf 876635) (lf 17114816699) (lf 1112516661644951578)) (node (node (lf 1302559) (lf 8781695102167609573408) (lf 1302559) (lf 1302559)) (lf 16846135515) (lf 3244315) (lf 5368872972)) (node (node (lf 26941055082509) (lf 14898937924) (lf 26941055082509) (lf 26941055082509)) (lf 131407277777063) (lf 3187075) (lf 655372)) (node (lf 4228341787) (lf 110620845065368920025317422) (lf 1117002666804641864) (lf 891790796914212878))) (node (node (node (lf 3288457229) (lf 999883785980379162) (lf 3288457229) (lf 3288457229)) (lf 7315628109) (lf 140203773386943) (lf 122057803939876)) (node (node (lf 122608365592719) (lf 127550328799268) (lf 122608365592719) (lf 122608365592719)) (lf 8265136760400524181660) (lf 3408183) (lf 1071941381091704844)) (node (node (lf 131404458745999) (lf 14898937936) (lf 131404458745999) (lf 131404458745999)) (lf 66527500754985) (lf 900812291967615016) (lf 1153042459476590604)) (node (lf 4228341791) (lf 62129722695761) (lf 9372081032898448162936) (lf 8560280120191559106574))) (node (node (node (lf 14429708439) (lf 990879885126041632) (lf 14429708439) (lf 14429708439)) (lf 16040714439) (lf 70926889525313) (lf 1466448)) (node (node (lf 303139) (lf 891809487940780080) (lf 303139) (lf 303139)) (lf 53332690051105) (lf 3260747) (lf 5369004044)) (node (node (lf 105564995944616) (lf 122060555403356) (lf 105564995944616) (lf 105564995944616)) (lf 1117020816129196200) (lf 9371954890327439704108) (lf 693632410356760590)) (node (lf 17248559265) (lf 2056419) (lf 16576544780) (lf 96760244764692))) (node (node (node (lf 1286173) (lf 108862389141536) (lf 1286173) (lf 1286173)) (lf 16376307922) (lf 3318163) (lf 792711602964119564)) (node (node (lf 15637749927) (lf 127555160834096) (lf 15637749927) (lf 15637749927)) (lf 106993846205060452603936802) (lf 3178861) (lf 108856349327372)) (node (lf 1466519) (lf 68727060930661) (lf 9150593972437638709312) (lf 78070694576142)) (node (lf 98531217785703672605851654) (lf 991351) (lf 12013649934) (lf 13288128532)))) (node (node (node (node (lf 3020136461) (lf 10335059994) (lf 3020136461) (lf 3020136461)) (lf 1925325) (lf 17249050869) (lf 98417028661280)) (node (node (lf 88521357615255) (lf 11811553316) (lf 88521357615255) (lf 88521357615255)) (lf 68725987057755) (lf 3178789) (lf 127550328307724)) (node (node (lf 15906250925) (lf 13288210502) (lf 15906250925) (lf 15906250925)) (lf 9076870068535266394310) (lf 7084306414808068325404) (lf 129749620490252)) (node (lf 1126004372998078618) (lf 1076488969238724782) (lf 1144037459111051360) (lf 990869989521752078))) (node (node (node (lf 5436219407) (lf 10335420442) (lf 5436219407) (lf 5436219407)) (lf 1695823) (lf 2105473) (lf 129754385448996)) (node (node (lf 53328528793625) (lf 14898937892) (lf 53328528793625) (lf 53328528793625)) (lf 9298167940976408625308) (lf 3440961) (lf 87965493886988)) (node (node (lf 1071961176664227982) (lf 17180917840) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 66527500738633) (lf 9371954888128416448552) (lf 1062977062656868364)) (node (lf 12819226783) (lf 70926084153425) (lf 98416625664012) (lf 84666958954516))) (node (node (node (lf 10805780631) (lf 792721499911225376) (lf 10805780631) (lf 10805780631)) (lf 16040714383) (lf 70926620958785) (lf 14765416540)) (node (node (lf 10773348923201055662114) (lf 1044931877553078320) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 70925010313297) (lf 3244369) (lf 127550328438796)) (node (node (lf 1532083) (lf 130856782774366) (lf 1532083) (lf 1532083)) (lf 893035) (lf 9371810776238875213870) (lf 720654008121032718)) (node (lf 565315) (lf 1728691) (lf 135804584968204) (lf 130849265975316))) (node (node (node (lf 15944730714125) (lf 1044923081460154400) (lf 15944730714125) (lf 15944730714125)) (lf 122609976533143) (lf 3195149) (lf 9529573388)) (node (node (lf 7181131821) (lf 8560289146082511536176) (lf 7181131821) (lf 7181131821)) (lf 59930430971941) (lf 3342701) (lf 122052099473420)) (node (lf 9076653869361316282518) (lf 110016824881924623630434348) (lf 1135012667536048192) (lf 1062927584633061390)) (node (lf 126458200178887) (lf 2089207) (lf 135801497583636) (lf 127550328799252)))) (node (node (node (node (lf 9961593105864873598982) (lf 7305703371390492999706) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 128657491869900) (lf 139104664527069) (lf 98418102239268)) (node (node (lf 88521357582479) (lf 5369266212) (lf 88521357582479) (lf 88521357582479)) (lf 53332555767837) (lf 3424553) (lf 792718200033984524)) (node (node (lf 7449600047) (lf 120959567364166) (lf 7449600047) (lf 7449600047)) (lf 9076870067985174806694) (lf 8412616103305648078876) (lf 14898937868)) (node (lf 16979959965) (lf 62129856946257) (lf 1035953266137808996) (lf 1152999578523009038))) (node (node (node (lf 5436219425) (lf 127553684439066) (lf 5436219425) (lf 5436219425)) (lf 5436465167) (lf 70927023841345) (lf 135801497845808)) (node (node (lf 106113677910169) (lf 17180917796) (lf 106113677910169) (lf 106113677910169)) (lf 123710025162911) (lf 3260741) (lf 990879885126008844)) (node (node (lf 7583834161) (lf 1153042459476590672) (lf 7583834161) (lf 7583834161)) (lf 66528037642281) (lf 1035920280788975656) (lf 1153052355081388044)) (node (lf 96718788228421268019740704) (lf 111830139851395718072385586) (lf 98418102239244) (lf 1071941381091704852))) (node (node (node (lf 50031738740763) (lf 8560081971703559094304) (lf 50031738740763) (lf 50031738740763)) (lf 101553901350691461298487368) (lf 1157564759124410560) (lf 1044957171353976926)) (node (node (lf 15503581351) (lf 8191246178216592326704) (lf 15503581351) (lf 15503581351)) (lf 141302345490653) (lf 3277149) (lf 96761587040268)) (node (node (lf 16443187381) (lf 9445732885811436437596) (lf 16443187381) (lf 16443187381)) (lf 16040960235) (lf 8412616116499787612212) (lf 87970459942926)) (node (lf 55531042054213) (lf 16980582645) (lf 135805658841100) (lf 11811553300))) (node (node (node (lf 51129505521685) (lf 122056528871456) (lf 51129505521685) (lf 51129505521685)) (lf 1794139) (lf 3326221) (lf 1071934784021839884)) (node (node (lf 1342130966965354530) (lf 999907975236206660) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 134706081112293) (lf 3285391) (lf 140746078846988)) (node (lf 12416622761) (lf 130307497500845) (lf 9372081002112122585152) (lf 96766553096206)) (node (lf 57729796874311) (lf 141303956185273) (lf 127555362160660) (lf 14898937876))))) (node (node (node (node (node (lf 4764852231) (lf 1153052355081388052) (lf 4764852231) (lf 4764852231)) (lf 745549) (lf 8389615675) (lf 98416626008090)) (node (node (lf 14832345243) (lf 8781641058972081029152) (lf 14832345243) (lf 14832345243)) (lf 6376087579) (lf 3490073) (lf 96760244633612)) (node (node (lf 3020201997) (lf 127550328799300) (lf 3020201997) (lf 3020201997)) (lf 1892455) (lf 3252619) (lf 1044943972181000204)) (node (lf 16711622825) (lf 9298226494919463764140) (lf 9150611991234194735176) (lf 1044913185855406094))) (node (node (node (lf 113261375897743) (lf 891797393312874522) (lf 113261375897743) (lf 113261375897743)) (lf 6241755205) (lf 141304358887647) (lf 1466404)) (node (node (lf 87421577519247) (lf 655396) (lf 87421577519247) (lf 87421577519247)) (lf 105181121531399715324264476) (lf 3309867) (lf 990876586591076364)) (node (node (lf 131404458762415) (lf 8781650087062056714310) (lf 131404458762415) (lf 131404458762415)) (lf 66528037642343) (lf 7379472340983537303592) (lf 999920069864292364)) (node (lf 1135012671294636188) (lf 70926084202545) (lf 1135043453861691504) (lf 130851414065166))) (node (node (node (lf 2080579607) (lf 87965493919776) (lf 2080579607) (lf 2080579607)) (lf 6375989263) (lf 70926889590897) (lf 2023492)) (node (node (lf 1008911880453079196) (lf 1071984262045827108) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1843297) (lf 3162443) (lf 96760244764684)) (node (node (lf 97318457409704) (lf 1071984262045827152) (lf 97318457409704) (lf 97318457409704)) (lf 136904835899561) (lf 900814490990870572) (lf 78070694445070)) (node (lf 12953526433) (lf 2007219) (lf 5369126924) (lf 990879885126008852))) (node (node (node (lf 119857371906203) (lf 999887084515262496) (lf 119857371906203) (lf 119857371906203)) (lf 46734814781461) (lf 3195139) (lf 693632409685573644)) (node (node (lf 57728185999397) (lf 1071953475720052784) (lf 57728185999397) (lf 57728185999397)) (lf 1153045214564941984) (lf 3318163) (lf 999895880608120844)) (node (lf 1515671) (lf 68726792478821) (lf 8412616123096857378880) (lf 8781370833098833657870)) (node (lf 1630279) (lf 16443547861) (lf 78070694699022) (lf 120952453627924)))) (node (node (node (node (lf 1646745) (lf 8117288053041151606810) (lf 1646745) (lf 1646745)) (lf 12175328519692063703106) (lf 2072701) (lf 98417028399136)) (node (node (lf 52229017165851) (lf 9445804910420125663264) (lf 52229017165851) (lf 52229017165851)) (lf 14832853147) (lf 3277083) (lf 163852)) (node (node (lf 59926672416805) (lf 15838576708) (lf 59926672416805) (lf 59926672416805)) (lf 128108608413863) (lf 3219847) (lf 120952453726220)) (node (lf 8254873627) (lf 110621361578709332567638062) (lf 1008922872280514644) (lf 108861181181966))) (node (node (node (lf 5435940877) (lf 1044919782925172762) (lf 5435940877) (lf 5435940877)) (lf 6241755149) (lf 9445881521099734106334) (lf 135804584968228)) (node (node (lf 8191210140627843104918) (lf 129749620490276) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298167940976811344028) (lf 3506487) (lf 1153006175592333324)) (node (node (lf 1071961176731410598) (lf 15570108496) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 66528037642341) (lf 9150485872852442087464) (lf 1044957166320730124)) (node (lf 12953575583) (lf 62129722695729) (lf 98415820259340) (lf 8707908115977032499214))) (node (node (node (lf 117658348617879) (lf 999887084515000352) (lf 117658348617879) (lf 117658348617879)) (lf 13893165199) (lf 70926889394241) (lf 2023504)) (node (node (lf 811043) (lf 96762392510512) (lf 811043) (lf 811043)) (lf 70925010329681) (lf 3342667) (lf 294924)) (node (node (lf 434227) (lf 129757136912476) (lf 434227) (lf 434227)) (lf 1117020815994978472) (lf 1026915280557473836) (lf 693632413309550606)) (node (lf 106115288670369) (lf 2056403) (lf 1466380) (lf 5369004052))) (node (node (node (lf 18143888236565) (lf 10738073632) (lf 18143888236565) (lf 18143888236565)) (lf 16376365269) (lf 3326211) (lf 78069889089548)) (node (node (lf 12416589993) (lf 129754184122416) (lf 12416589993) (lf 12416589993)) (lf 15504023779) (lf 3195245) (lf 5369266188)) (node (lf 1564839) (lf 110016824881924623630630988) (lf 9298167925027583557696) (lf 9529753614)) (node (lf 117661570236615) (lf 974951) (lf 12012781588) (lf 655380)))) (node (node (node (node (lf 1207006484530167821) (lf 990876586591158298) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 1794255) (lf 141304224653533) (lf 98417028759584)) (node (node (lf 88521357615247) (lf 990888681219162148) (lf 88521357615247) (lf 88521357615247)) (lf 53332555816989) (lf 3227941) (lf 130849265844236)) (node (node (lf 15839133869) (lf 990900775847329862) (lf 15839133869) (lf 15839133869)) (lf 9076870068535266394278) (lf 7379454319987958022172) (lf 130849266335756)) (node (lf 12953542813) (lf 1144045712428351662) (lf 9298276029010826690656) (lf 999877188910710798))) (node (node (node (lf 3288604685) (lf 990876586591518746) (lf 3288604685) (lf 3288604685)) (lf 5436465223) (lf 70927023841401) (lf 130853897093156)) (node (node (lf 4362346527) (lf 15570108452) (lf 4362346527) (lf 4362346527)) (lf 105785658228184424664186958) (lf 3178821) (lf 891800691847462924)) (node (node (lf 1450033) (lf 999920069864292432) (lf 1450033) (lf 1450033)) (lf 66527500738601) (lf 8486529186987256873000) (lf 1071984262045827084)) (node (lf 17114325167) (lf 70926084153393) (lf 135800021008396) (lf 84667764260884))) (node (node (node (lf 12416458905) (lf 792721500716531744) (lf 12416458905) (lf 12416458905)) (lf 7583965263) (lf 70926084087873) (lf 15570722920)) (node (node (lf 10773348927599370608674) (lf 1062946276330995760) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 53332555735073) (lf 3293521) (lf 129749620129804)) (node (node (lf 31339638464533) (lf 140752387571806) (lf 31339638464533) (lf 31339638464533)) (lf 8255299691) (lf 9150593962542034059310) (lf 6493974567954688507918)) (node (lf 581699) (lf 9224480056518695862450) (lf 127555362160652) (lf 96761587040276))) (node (node (node (lf 51129237069845) (lf 1071944679627030560) (lf 51129237069845) (lf 51129237069845)) (lf 1108007568553951430) (lf 3244301) (lf 990869989521211404)) (node (node (lf 1342104577880981538) (lf 8781695110963702595632) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 57731139018789) (lf 3162479) (lf 127550328700940)) (node (lf 3825639465) (lf 110016824868412175078228012) (lf 1144019866925006912) (lf 792711604306575374)) (node (lf 1646665) (lf 2023655) (lf 12013043732) (lf 129749620490260)))) (node (node (node (node (lf 113811198828687) (lf 792718202181648410) (lf 113811198828687) (lf 113811198828687)) (lf 5436448837) (lf 16980484317) (lf 12013043748)) (node (node (lf 122606352326807) (lf 557092) (lf 122606352326807) (lf 122606352326807)) (lf 105181121531399715726983244) (lf 3457321) (lf 84666958954508)) (node (node (lf 7449468943) (lf 122059079008326) (lf 7449468943) (lf 7449468943)) (lf 1908841) (lf 9150485866255372320796) (lf 15570108428)) (node (lf 1135012671697354924) (lf 62129856946225) (lf 9150621013826612281444) (lf 120955809267726))) (node (node (node (lf 1812111379) (lf 129752707727386) (lf 1812111379) (lf 1812111379)) (lf 6375989319) (lf 70927023808625) (lf 999897535378866224)) (node (node (lf 123705863954585) (lf 999920069864292388) (lf 123705863954585) (lf 123705863954585)) (lf 122610245099679) (lf 3293509) (lf 999887084514967564)) (node (node (lf 97318524526761) (lf 1044957166320730192) (lf 97318524526761) (lf 97318524526761)) (lf 62129453998121) (lf 9150620980841263448104) (lf 720654007852498958)) (node (lf 12953575601) (lf 2023669) (lf 135801497583628) (lf 87963346403348))) (node (node (node (lf 50031738707987) (lf 8781442900588476366880) (lf 50031738707987) (lf 50031738707987)) (lf 102157552558725185994768402) (lf 1157564759124213952) (lf 1112516666208354398)) (node (node (lf 126455515512999) (lf 11811815472) (lf 126455515512999) (lf 126455515512999)) (lf 123710025212065) (lf 3342685) (lf 891809487940616204)) (node (node (lf 134152768102578) (lf 8781695135152958406748) (lf 134152768102578) (lf 134152768102578)) (lf 15906726115) (lf 8265096207105371308084) (lf 8117288046444081840142)) (node (lf 97926681115943860034904130) (lf 16712114405) (lf 806232303759261710) (lf 990888681219162132))) (node (node (node (lf 51129505521677) (lf 127554087092256) (lf 51129505521677) (lf 51129505521677)) (lf 6376104027) (lf 3162383) (lf 1152999578522468364)) (node (node (lf 1417261) (lf 1044943972181000260) (lf 1417261) (lf 1417261)) (lf 129757943210210) (lf 3309935) (lf 108857020432396)) (node (lf 12416622745) (lf 1135037413930598604) (lf 8412670170690432434248) (lf 8117360104038119899150)) (node (lf 57729796874309) (lf 9445854497302812360888) (lf 135805256138772) (lf 15838576660))))))
set_option maxRecDepth 524288 in
private def p16449 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8a4fec9fd00c1280e17c81e494030d5425749ff86aa03e24fec00301f127ee1138269081a13744e347c785e61f1a4fcc22903c127c601f89f0873f25fc10740f385f20d4c1cf40ed81da03ca4fbc28713eb091423349b1804626c401249e593ca005a056c0ab015a05d24d8c1b51361271e16689c693e7046401249f1811e0a1c030497586b203e2286c2410a1911ae1ae897486170934185418f894e11aa0c6c18d031e0ef24dac35d136927be083801681a3034402249d987c627624f6c0a304a6008a4f5c255025627a64cd802293cf0b8c158450784aa141a4f2c51303c5278e083898986b203344c443d793460f5c1b0821c93c312bc27149df86b212ba4eec31707a209e24edc241138527660c08400883b10744d1821c93af01d43a1440d844e10324eac24f0049274e0fd89ce93a3105c1bf49cf85ee078a206c26903c10a96152837e8813118c2308409086506ce0d9840d08652736108821907050a9620782a49397074410749c986ba0e0a4e3c27f054125ae02b896a84eb09d402749c385ee07ec4e149c5898612da4e1c1e3061212dc26181ec937f26fc4e042c1884e0b024e0c03f00ee01821b5c2f9007e08a40ea8355019a083c26784c703a2126c25d806101ae01040f2436786ce0a921b4c269045a0dac1b482a509ba246a4dfc489123526f606680f892eb09444ba49bb88ce13b24dbc9b701f126e61b98991123526de25484ce9353086c1c9499f83a603224c7c0f10295262608f80f8930b074c0a549638102005a48dc26903c91e36213845e8a1f0a0401f80628a1b0c240f644c583da0e3427f84c48a0f04a401244fd850e1a6227bc24d03dd0346068846489d30c3406f430b861607c2273c0eb01de05d2270c24f0045136e1158984868707541a142c584a20b120afc07502bd07860ea81e083cb07540f241df83aa077a0f1c1d503c507a60eb81e883db075c0f641eb83ae07aa266c91b046e1e32259c251133d11be259846e895312cc254449b8966126a249c4b3092512be28784ae800b143c00242ed89ce0bb212fc4fd04bd11a6283846888cf143423344658a1a1192265c50d09ed132628684e085db13a4176425f89b6097a107c4cd041d131e265820e895f13241074467898e083a0b0c4af02c10016233800488df11bc002446b88d60012234c4690009119623280048f8f08a44d4449f87e61f1a0c3c187093d0c661fb831884df0fcc137440387e6100a2b9c3f7131113ee1fb898e885f0fd4217419582aa0652219c3f508650ffe1f983fe88630fd421843cb87ee258a18ac3f706290c5e1fb831686370fdc18d404b87f2012a13bc3f904ed09e61fc827882570954095416b879605aa1a3c3470ae513961c782bb09f613f4272469980ea00fc34c8016936b093410e49a3851a268a4d9c211042e0ab24d8c12102e913fe27384fe935f0d540858998935b108c1c749ab8382049c0a549a983c614164c88372895b03c400943bd82c20ef428284ac825704ac01249a385160f5a48dc91b047e09044a040f381e605d2248c4a70921122e287848a863b0d3c1a682ef063911d6287847489bb137427e84bc8943268c250498d87e6263213dc3f904f5269e01b8716934b00dc3ad44838a0e120a244c4891347143425b49938512264a493c1c302ea0ff4231491b8f1a246c12289188f1b08ec11c8926885b1bfc016878c858b10b416249a1930e13b223ec4b308f90a8e4bf82a2933f0a2421382dd058926761fc83f5058105ae0b583d3062d0d0e1a181e2891f022406541d189fa123a0e1c1c303a205d24b3c96706e921f64a682d710f9266e04e80a102e92666118801712ce0dca279c4e709e5265e49687a1005e1c724cac3cf078209b24c9c2df0561133e267820e931712e426944d988fa12cc26c440187e61002202c3f3080913be28784ee92e30fcc4b847c7831225c20c8c15103211ed633680390ef51ec6143809300c11d0e01f80608973143c25c469980c225a4239451388fa12cc26044b18a2612c22d4c7430fb600bc343450b805e218a284c0790f69140e1f981870b51127e1f9834707fd056e08388ae829f053c0ad43fb87ea102421743ed8d6e1ad40fc86b882f705ec1f680e907f6127c281850a896b01dc34c431985de0c6224ec4b50a1212722d4c3dd07fd121e03f87b088e3048c0ba416f809e05d20afc07900e21f1a0a9c471090d04ce0a9815e826304c40b78132890b13f424245a7851e019a2b9c3f307be100a182c3f313150bfe17f83c3060913ae2b8859508a61662236c5730b4e10f42d44343897e0d0c23684ea932313c425dc507097509be0c2840484d709ac1e2826e931f036c18d4403830e100a4c6c1890809262e0c48402931303741778316930f1434250498583aa11cc25b81e104ca005c03682b2930708a41798372930311e44bfc4fd09b925f60ea822905f2078a253c46d094d25ee1ae821c92f307540f180d712ef12fc24cc4e7093125d6148821c92e70d6408d80f892e30f74200451181ca0bdc06a45058a221412261c50d09850e7e1cf837292df0d541b9496d89421434239447f8a1a11fa4b5c05502e925a628684888903122c287848092cf13cc273847a892f141c24b439784a20e5a4b2c3f701b605d24b1c0dd0639168e4b185a3066614fa4b1c321064a1502025c04b04f1) (q (ReplayFast.packedGroup 6 0x2a72554c2f9021e1412553c119153d2a96371803d0d752a8e4be8aa1897e129c54fc355021226f254ec3530a0921f6168887c953708e4168825c9533093c1fc4105820a25ba3a1c06f0e8529ae08d838e940f094c535480f821e0d5440749a183aa281a407c9a1101d03ce08d810501e526864d089bc93970a1c4e589f0938f01f413489c6952f0a3c03440f392ea2684079480f85f2043c1b9412f89c204bc4ea47bb890e1c4c0fd86fe890f07fc0fc870682bf057c243807b0102203a243c15f090e1eea54ac1070c452a4e454897512752a460e481a6951f084c10d8384951b138404e89b087f30fdc1fc81f49517005c28981e095130494543c0a1004128b64b280128913103424484de809727540928121145a093c4b2820103e207bc00983f700960f544b5495f91860bdc4af4655820e18da2fdc65504d217ea542c115083e04b2541c851074a214a540c40d0a26258a445c2c905aa222a446c88d10a229fe17b8a7d819a25da4b2c9d5024a1384127850701e203bc00881f103de05ac026896494f704545254887909a221c4bac0cd12e90f5e11983d694bb084452e4a7984760e8c12e4a77820e229a53ac107115929ce11c8a71850e119a4fac27f06b227d2537c28104fe20e2502c253140929b611d880092bb0b4416d895c814f008c05389b094d702a401146d581120a3c04b80668a2308ac08686d50a2129a617280c694cf067c041819494cb0f041e6830094c7138451281f494c30ba41584a5f86be0c5a512c3f9009a05d2508c3f71421264e119841f0112264a4d6c245135916961d084230b49162e253858a941f07140a649b984a602aa1b4c04900b108b611689b88677088c51243298466283a176c20d06d1097e194833a81e708a407941db83b60bb20ecc1d904bd07b612181ec86230934188471584561c52514c2e31451280e1148a02804f09540134963845e258a287c0770a1d1416114850503c50fae0bf83ea830f0f7c0c34a5d84320e12525c2331495296e0e4814c94b3262c0f14a57817e169a04ac0950185026604c81c1018d03ce08780f294ab087c11d83a313a627ee4c5825c832701f44fd40658106064c04c806494a7020c033412f836a04ba528c1f912f927c603789f0949f075c13f823f08cd25de4bb81e292e309fc4fa47c783aa1f1a286c1fd0a1912c602680b0895712c4255445988b206144b8473b802e11ec24c80d4836f0a0434c41618e76042436d4153836e10c2029c16102a6014a0b9c107021622e209ac173026905f60be83e90265293616a87249497107c1c24a4983fe1c7a523c0390f2529160158792948700bc43749af85f226ba520c70d147f1e4c01688de8f630f84182448181261ec4240833e947b03344b94a1f860a032a1c5c359143d0ae612784e103de023413882b88053135c01484ff041a0e2a51dc12312d528e627f838e946f0e34280c4a90a0128d6177831480a3014416380c8946703bc075899b004128c60e4848e89cb0254033439180460094046811909c900a612784d709a213fc26482bb056e0234138802903ea04641838390817702ec2704a178476087c206898b142d0b0e13882c2945f013413c4a2d81461382505c4bb03bd24a620c812c8eeb02a4035452f928a07e449441eb848607aa295c52b0ed61dcc17987748a5714ac17b82f90f5d14ae3c482f50f0d09ee13d8a0b04f10cee19d852f064e14aa38ac229043e1c52515c22b044a1912491c27903e90de6491890f03f224c20d1c08903450dc61b8820906f117ae2f585b1006a17322f5c02d007617aa514c08908360aba513c2f905ea1bda4d1c22905e607fc0f148fb8dde00d43374735892e123236ac4990b1711ec00b454185f6268a188c31103e90fae1f581328a7f1b5417c87348a5314a4389821f0ded14a61158225120d104e20983e7055d0cfe003824300390cce016878086630cc4199433b867a0cac2c5432986520cec19f853e86830fdc1fa8392867307f40fd8900866b07fc0fe88fa86630cd419c833f066214ea19cc3350a820ce42d0433586760d0419a8538866714a41998585066e1632199c333067a161a294c52d0a5e0cbc2944a2586a608ec23342c3811a0b0a511c0790502018215ac4d3097210320f6c00703d90abe157821305690a9e4bf82a692cf08c44b38016944307240a445a7810a169a0f5c00703d50a46148809b0585270612283591359137e14089c08927124c26f4a0188e6005a4fec1e109ba0a8224eca0109a50e26010812112d50e0610f81e086cf080c00940fd86aa03f210ac36703c905e614389fc816b05e405a41bd886210bc0b183c1080104b61c08215071103a61488068816b03a424e81bc80a7011c05a8052804f04b40508026943f046c07d430b84020c2a2c1c46108be0f742014325864a14bc29583230a510c961928337065a160a192c58b064a161a50ec28904a2087250dc2c904b90e5e21383969433108c2ca4a1785aa28561d2825c852b097414a836e94270b74160c2510581083e107897f053d28461f9834888d3041c066801708d211da507c41705c60ac410d837e800b03340024a0d83a6053224dc49b09e9035606680d49417092c0f84a09819a078c25080f8940f043c1a989bb01e527f61aa84cf092612a44fe497792ee03524efc24113bd28164d880ab8156) (ReplayFast.packedGroup 6 0x42c06b81e500020d4c085801b04561e4c00e8373073624d200ec37709d900061a9876d116609241cd811f06e613b427a847f130e132c233847d13fe03ec4d680170002062c02d88ab00da0074409808d01d1079657080d7841e042c115894905f22a9c27884f5092e12ec23e81e5002e00bc06680d700821d224a4c02f0edd230e1cc839b12910dbe01787a286970c0c1a5420f805e1e9a0eec41106a608ac0ea82cb04fe25c410784ed03ba0dba1eec119067d0dbe1a9839b06dd08fe00d823f07ba042c01781c90faa230c11581e3097e129c24c85d51165230e11587d503c612fc279810b118608ac0f184bf094e12640e4894b8baa22da49cc1e3097e13cc10a894711870eac4b747d585f20bcc45b45fb8e9e01d43a3423f821608fa1bac7d51502230a11fc3dd003608fc2fd802f116613644a584bf094e262211fc5fb07ba08ac01784d9097e13cc11f8ae707360d4c10a837505f21044454423f8456130423e8017097e129c0e4802f131e04641ab8075153e12dc23f84bf094e22c4409835501f627fc124818b00020074046823e8bf70f7407889ab005e0c7c0e4814b0232048c26c84bf096e129c23f83570bf60cfc046893915022a7c45449398112030c02a80570c9e19340ba45fb953e2b6a26cc97d114d0dc617c837112f90f76085801b0f521e4c3b783b106630be455c42af802e136412e429b87362aba10ac39b1539006e2fd801b042a044c45b81ff114d085600d85fb12720a6c0ff82f303a607dc54588a70c9a193c10a898300aa015c157858309ce10a40dc8933018e0d4c1cc8998855f0bcc45382150c9e19341b182ff03a605340a58331023211c4182893315260f741a9839913320aba10ac7ef0456075417082e3125a24ac501824712c6020413482149307004c07780eb03a608ac065899f0b0601b45638017126611ec1a9839909e6260a490ca8b03f2248214dc02f125d085610a829a95d30be445b4ac78372093421381ef009a09e41ea8a24951724bc0fd8914933301b44cc49398bf6006c3d181ff0f251eb61f983f508c114ae49c8a810fe9006e2fd852b021608ac0ea802f15a2078c3d682e105c624ac25f84a706aa0a6c00d8247153e22aa3d6c22b15a2078c260847d002e01b40e980cb0f5a24ac4c2ca810fdd1eb61158ad103c6130423e801700da2a2a295c10b04560d8c2fd852b03c6130423e81d3002e1eb44c282e315431e545408746930b01b4065874715022a2c3ca47ad84560d8c2fd852b03c612fc2538499159a26143b9474b8e962a043d64a8b88360aba3d8ca8b01950abe3d882ae88e326ac2384a8b8092031a3d8c7b108c517ee0e980f1131e053408c8a8b15d2229c2fd8a9315422b1a549c2f901fe08ac0ea893306a6092450184bf0536129c5494a03940624ac13487ee95cf24ec54087f88bf7229c17c81d301e2053407f898f1356048c573897d140607dc13280131452015402b85fb0c9e05d2574c793151700bc0e980f1029a03fc115876f05f22a2c3d38353073a1d241b9822d09e21e7c25d8ac7958e28a255ac1d3156a263a545c76f05f2074c078814d01fe0c2c5458ae886ef261c4f1429b897e12dc26084f308ce11f41bb829b002d2ba64be8ae7897e1264253898586aa26f406a811901c22612572c353073a0dd2553c353073a0dca54bc793151707e43c743e585de0f941a749f385f225f425f8499094e1756553814b01c20352177c34f069a0bbc181422d810209a41168963042b083423c897f08ee12ec1148214871b0aac158826500da2a2a0edc28f010e0ac2067c0cf03b503ce07988ef01e6175411588df112a0be40898a9703ee07fc0fc88ed11b6093c18581f111e20c1c1ce823b06a60dcc27684cb13e60e3254bc11305f22b5c4be88f1097e09542538a9695c700e442c4ad7873a2a72566c3550f8d03ce566893115ae27b456685d50456044449687ef01e60954011808d012e13f441a40f3914e03cc4994ae185f2229a56fc07513ee280256ec7f5107613f449f4adb915a0c2c4514ad985f2212256bcacd0baa2b5601b886e92b3256417b88b8952f2a9c012423f810a2a5a051c0a31156025c11f8a7110252b4e11f8a70958322c4560881295a30be417988ac86af2a7c3e7428586ae0a142334abf84762afa421c089055d2016402807510852b3e31f860509fa17ca4bbc2f712ed1f1e1d687c6959b00ec2ea4acb811a1a624dfc281137d2b2612781f113aa03740974ac784ca280a562c2551587025c0114ac186a627da162c2df05120b122eac5d50e19124e55b849309bd2afe1a9838c95570e745554abd8592137620684dd156d2aee04684e095730d542824ab7850209a403b82a0956b0464551449d893a203a554c11b06b203344db4aa5843e29f617b810114f9175655285d503ee07fc0fc85d10b9e1c7c38080a1849e07c4270830f01420274076896b0025286e25784f88bab1754371480f8472286a2eac7210766087c2ea8255004a046440786ce8bab0ecc3918aa90d9d174e2ea85d31335264611481e313220dda0d8c1b108612ace1ce835305f204242824a4f86aa293a153c40d04d201f415384bc90f709a443d495392a629cc41f4ab1897e129c4de4aaf86a60dd2552caa50e192aa61a98aa886e312fc2798370955b27ec4be42dd884e0b742304aab85f2))) (q (q (ReplayFast.packedGroup 6 0x41c3e94297800e276a0eec1dd052e0f6c14c81dd07b600bc53a43db83ba0a5c1ed874a853300bc2954051881a12f44bf848504d2122401f8ab7011a014402142978532077414b83828533077414b82990ec50a5e0d3829688e3078c178812c834f02240e48115083e069c542817d14b50a5e0ee814f09561eba0eec1dd052e11c4017802b081221244388107150111c614b81dd01e211c4017802b1092041c119811514f6107c0a383510436136c08c84e9930e26f2204c02f00561f0a14bc4cf08e107762388297099e13a40ee8aa1150200e43af41dd899e077214bc47104562a1417881e3098211f425f84a701e204542678a7b06a213a40ee801700f6051c204875483bb0a5c08381dc89d31d1c01c873e89b3053c4984383805e00ac43a4349825a0e0c4e4814d028e0d7c22c83cb0691133e078811514b5132e08a892889530dfc10d82b288e312a423844ab805e2512254c14f005e24c2238c14f0f49102608c89bc880f041c46243db820e1dca1d5c10711810dd6083881886df041c424435786ae0b54083885286af041c4264297820e1d52124c29708cd079620f8233070d0646091824882ef1edc0f287f2829f08ac085817706ae078c260847d002e01ec038814f03210d5e17c81918322229a0d5c1c506d1064601c817782ee141c0858001045606ac56c81e3097e1264253884910ee08540c885d4835705dc283810b000206ac4be82f9097e2b5c24c84a706aa175428281cb0762223a0d5c001109506460e5887882ef05dc0158a4702ef05dc0008a4282ef00043ae414f83c612fc253849915460d5406680d5132225e407e83db02ee053c20381ab09560642157c3f707e60d3214dc1cb0299067e0ca819e853300e43cc4249824e05d20eec02b00721db2094c42307210196540884c803b04644ba401b83960522000c001003600744ea806500020074010801b03ee12b405e898e803b000400e801b01d307dc24b806587562a2a00ec0010252046400d822b03aa27b4025823f099a042c124827f06de0d4c4b884cf08e612a44b1835703f21fb200dc001003a141c085801b03a613bc0ee835513e61f1c463401b821600040328021012e023400e850713da006c11580e909da078c4b08845096e0a1c4b489d7100d01960008119003a141c00d829b03a601940eec10b003a000428384ef03b90196000810b0a0e007408c822b09de01940f184bf094e2b3414c429b845603a40f184bf094e144c08584f10995028e0e9898e803b00740e4898e803b000400d8121021604640258a890a0e27b411581d50c9e074c1aa89f3003a136445188ab0c46189425b896b01462b04116c08301850076000801b0242042c4f6850701e2046432781d313e62a241ba83f307fa08b431b801d12d611c2116c01b000227b428380f102320484085864f1512074c4f9837507fa0fcc1aa804b099a08ac0ea839d15ae0bc414d801f055e189c11642af83a6267c06182c700da0aba14dc9ed004627a414d80970c022b7c2f7437589d2102417183748c9f193c1aa8657156225f232bc8cb073a22ca327c3550a0a0be445e4513953e232a27aca7108e50076115806d0112005c1ba801d08f5100e204858308060f0421944cb89962322278c35305e60e6428244ef86a6006c11584ed03a61f540f18505097e0e6424c84a7129513b61a980e915ae230c28244e984560e7411d8ad705e20d241838abf09f213fc27784d715ca097420782c708c513960c4831c899725f4250c4a112e911c64cd80c285332a7c463401b8036000414c847103ee12be54584979512141c1278a9913aa28b40f8812102d625aa238c10b0532006c000850704562b4449c4299803600041d582990216000428383b10036019455c43ab83ee07fc1cdc9210cb2195c1278a2d00ae2a3214cc01b06a6042c10a87c715d1079614389b680370a640f280010736006c1b7c0010096141c1b7439b809627b411f429b8c5a18bc4f4429983ca00044f68507009613340858a811002104411581d506a60e6c14d896709da13c423384bb053227e21bbc2f913210796000850703ca042c124c00113da012c11f824906df24cc189c1f91249092611581d506a6092449587ef15be1b5441a4249845607540fc891d0fda1b5456f8832847f24b40fc891e845b2a24508896b0242083e4c780bd004107960008507021600044f6804b099a079445d8955041e0ec4499420f92fa12ec26a822b01f624ca0f2c00113da1334115821507360be445a81e501f6229a0f2c423042a0be41cd8353000208ac0ea84d309ae134423a84ef097212bc27f89f7002e0a6c4fc827d071e01b42078265023200940108211012e0acc40b41dd93e622c207dc2cf04b903a617c82f31191035e11589630a26246a032c2f905e6231a00ec4a709320be42ea401b848a0772000c01d0036035c56888a7126a00041d5892e8003042c11580e901c21cec11f80e901de0004545824d03ee07c418983f7021601b43f7822d00ea24ac41a828f09ca0192074c001047e2a2c12681f703e20c4c1fb810b0456004c02a805700ca005c23d84f312dd019632687ef02ea01d4032883481af0074000823f03ee12b402a805701e226ac327864d02ea11c4274405b8112068200ec23f03fe0dbc11f8001005e0c2c54b400181ae24cc0ea822b0036) (ReplayFast.packedGroup 6 0x1c42838115031200e41748143017f08ac1be801708f6129c2554065801a02fc03280ff00f60494090814d038a056c12980ab020e183c308817482b7019407f814d0a0e0dbc0c4807105d205ec1ab826b02b6163c2988a83002a034c290819b0abd05ee11581d5046629ec54281db06a20bc40f184b7020e214442789f7101101960068065017f259405f416784060ba40b3406580f60464038822b0a0e05ec12980230152065c032815f0b15065e1298023015201ec0928121001a01c4115850704660a2420f838d057a065c10181f514be08720cbc41f04660454038822b04020d240a68a7b05e20bf40e2836103c60654260847d002e01b409981a482cf1384127822b0466107c0ed838d015e086c0b3816d03ca15cc5314189822a0a6a0bdc07b023201c41158507022a05340e582e90286019425184bb03c2056e43d87c480cb01944438a810311050e1158233083e2a3c1c6404180e2010200dc115003501ee4ea800d00f602fe078820280cb01943df407b80e2010402cc115028d01060a78041029e2202020c03912610036038814f0a0e083c02c89ed092e010407f815b01de03ac27d817b028201ec00680bf0286065c01180c3019222e452e82a908320b920cbc6291335050e0838040817f195454a83a3020e1624184862080f701c410780590082056c07580ef01fe125c54489ed029e01ec0a180bf09ce266c4f4804f04ee0f141e88301139a101a0bdc071041e0164020815b029e009401082110432023404b817b1466041c314417b81fe0f1c1e98301020e18d43008387083e18ac24485ee82b703fc24b8a890a0e004c05c81210636056c0a1c07b12d602fe08386308173008405e81428083083c02c849700e2141c02084fb017e04fc2a3854501720c9c1908549068e150a05cc0bf028204fc0778071029e08ac0ea800d0172008c061806d002e11dc25d81e305e227344ac40b9813a02e206fc0970046085c52940bf8a0e03844f68071045607540108097017e037c1cd8a3281bf025c11581d514fe17c431c8603032e18ba05fc021012e27b4283834b07b228ca020c20f00b2125c54480710456075428380130082048418d815b1512015402b812113da141c05c8023042e294c1a583e4817327b42838097003e0d2c1ec89b0808301644f6820f092e004c02b8a8900e2141c01280210422085c04b80bd017e02e40a1817b0082037c0adc15b12d60f1c1e983050355010651a831507a20f0c099826d055a0a745408041090a257a14ec29d05ee1f4214ec5810a3a15fc14e87fa890b08ac0ea8a8100820bdc45f8197102d01062ae851d008215fa22cc359106e2b7c49b417b845607541a5817b07cb25ac1ecc65f0c1a198c0cb85fe82f7053c09b80d901be28d418a83c3060a05ec08a8804873729fc2f786370c5a065c300434b8c1617f433081970cb901ee083863280b3016403d831d807229da0adc3bf07920fcc0d5407b863a016602c820f00e208ac283807b02b6038409f8547007222341d1887e82b701ec02c8119041e01c40a7850702b600e4038850710fe212c17b81150a4e150c2b985450656151a0c4c9750f9501ee283822b00e2083c02c811903120d2c453822b139e130423e801700f61fba1a5c87710920c9625089ce83570c04192405980b206ac01c831d820e212a0d5ca7700b1066601080130356050a02cc1990072083c038805901c208ac43f8a7f10950666107807100b20384453822b14fe24ba02cc1990042004c024805903060abe08a81428333083c038814f11020abc0cc41db883e076a157c22b00f6005c23b84bb007222bc4e78944841f01c40a780f100260abc544820f0242133c1a5865b12d5083e15780f1041e004a0bdc5170a3e14741ec817a855f03c4038814f0a0e0d3c08c812102b60abc1bc824f063a04541bdc14d08b229721bcc0f1055e004c283802300920dec02c81ef09c9056e44083790072056a1bcc37900721fda1bcc22b00f6005c23d84a712b625d445c434f81e2127c00942ef802e00e403d85f883331fdc01c87c8832f0d6456f4071873608ac283807103fe065c08c88a714ee21bc49989750fde01ec2c5419780e207fc18f89d5151501c61cd822b0a0e01c449089d50232062401c887e83131fd443a88ad128e29d403d817f802e05e64b6897480e30e6c0fb850701e2004c0388115055e127c0a68121038a072c02c804900461384242407183ee03c4009839b0456141c2768119024a01c412784e103de012402c81c5031205fc177834f07ca05341e283c105e203fc13c80a9032a0684036801708f613cc25384ab0072220c553888080e313b4090811903ee03c41a580130736141c1bc831d031201640b68049140a008c266821700ce05e40ad807110dd05e6189839d09dd019e0358067032e06640a64071847e08ac0ea883500e2023c0bc44ef83f21fb443688a500f626ba276c1f701e2004c1cd849e86970fcc1fb83bf07920d2a0adc10b02b512be16b895c85b30b6449b437d80f601fc3f8437b809201640c18189029a0d3c1bd837d043a098c15f8278895724cc4ba88a6893f00840a5804903060162242c31d093e29721cdc00103ee0e6c18f81ff095d0e6e0fb8485099e0e6a242c48500960de2242c1f7092e14ba12fc25f0b1a1624196852c87b71ffc540894e8533)) (q (ReplayFast.packedGroup 6 0x3400d800f004a049400e8071004602a4094823b02f2047435d84bb0e4a135416d825c825303fc0c4814102cd01c600e800f001a141c0388205040e082410f8129033e01c410f816a833f01c410f8209040e081400e800f001a141c0c481298d721c5c38987110e320b4c1d0812882d7003c012814101de0074092801b01fe00342e685c902d501c60388199801a1c320a7c6ab0d5e1aa41d089ac817f27dc38e4071803a003c01281250232006c07f800d0a0e02fc07789650282121c038814f0bba176c0b5c0a702cd053e283800d001e009408c801d017e25942438071028204940a74167899610640be8a65033d053e243811d080612ec16384d514f21c7a05fc01d001e009408c800d0a0e0624524807182ba01c439b814f1316273a038c179033100760078023011a006c07f800d0a0e03c40a6801d040a081c10f86b90d1a1c5c2e685c90312071438c80a7140a1a8c38889f108460b4c24584e305750076078801b01fe0534007800d03aa141c00e86b90d1a1c5c2e685c906b207140538a050d461c4412289ca803b003c0128121003a02fc00780250242006c07f800d0a0e01c407886bb0e4a1c8c16d823b02ce0e944fd81a282cf08ec119834905e2078c25d84d503121c9416d8a14817f08041bc407183ee0de200ec0f10311003e007801d02f5003e007824f0a0e05ac27d8253003603fc006821f00b214a438b86ff06121c4438b8a5d082e1c641fd85a4803b05ac070800d049e003c3dd8253003603fc283801d0e2e1c4c37f816705ee0c241a183a114ba105c38c401d801a093c00787bb04a608d400d80ff0a0e273452e807105e2007439b81e3082e12ec26a814e80e30034127800f0f76094c11a801b01fe273452e82f103c612dc25d84d500e2105c05f8179874605e2038c1d500e105ae0bd800d032e0034386800d049e003c3dd8253046a141c0b587090e6e274c25d84d50312053a0ccc0bf09a6135c25c84ff139e1cbc4e0873882d7003400d80ff049e094c00781990a0e048418d816a80e306944fa807082d71eec101821906f6097c525869502d61cba0ccc00f003603fc12782030331003e127801b01fe141c07889cd028e0bec1e5800f01e207dc1bd834c801f006c129800d035e003c02c41af81fe297410c870d081e03fc35d8a4b10fa1a3c153871a8093175c2ec89b08037006c0fb800d009200940908379035729243864049801a012402c801b03ee07542838235042e093c12983ed047e06ac0d781cb039e03c41a78359019a046400f89b7139609fc03386a6809308cc00d81f70a0e01241298289004a04841bc821d03560d7c18b81f08093006c0fb8507001e0094011812106f206ac51681ef03e201244ee41cf86261c5a0e5c6cd03f21b2a0d7c68d03f21a2a0d5ca8b03fe24820d2c6bf0e4e1c1439782d714a905ae038819305921b0452a86b680e31af438180710e51059e35c868d0e22064c387401b801a059c283801b004a0464367816b03471a3c206871a803b1b0c34b872b03261cc200dc00d02ce0164129801b0039016610f82270e1d007635886850da2064c369401b8a0e0034391816700b2047425f84a7003a00340b382530e1a016408e84bb09aa141c39182350e3e006c1d180be80b3141c00682530e46085c11a80f100b2008408c81a300ce1a920d1c1d5019a0d644db8281050e1c9a02cc0f1003e01620b3c00d02ce065e10f870c82cf00340b386ce82f700343674167801e059a0bcc3a50e7104764e7871e819f03340ea85c70d1a1c5c2e586ff0e221c4c1ac89c3139e0bdc53f830901c6002425f84b712f2039c06784a7050a119c0ac8975050604741de4177874a28620b9c491137905ae25f84a712ea1c8a0b3c025023229ec542835105e228220aec23b04721cc20a7c0bf02870ed439e40bf84ba02fc54d82db0e6502fe36280fb0d7d01c61688a548083049401081af0295003e10c8a7a801b003c020800d00e2053c05f814302ba080c270808d012e0dd41d58489053105760a180ff008207240adc0f10299050e05f800f00e2053c1ed40bf817e003c0b940bf801e01c40a78507028602fc4ad4143801e01c426c40bf817e1b5402040bf808227b40078071029e20fc3ff822b03aa01d400b847306b2254a05dc3b501f501ee04b822c801f0104006807b04062a64127850713da138404e80bf151a073c4b2800f01fe0532007c041001a01ec10184e113aa046404b89ed045607542838143001e1f3c3fc87f3019a0d641228176801f050c283804113da01ec0068203049e138404e80bf12ca2a24007809700e208ac0ea8a81031202ec518845915cd050e020800d00f6080c54c824f0a0e27b4270809d017e2a340e78a8913aa003c08c8097011a2594038822b03aa06240a18a6d0176032c03688010ffa1ee400b835909e902ee08a8a99049e2a340e780bb05ca107c0d18a91032a05741e783cd07ad050e115814312aa13f44204143845607541ac814300ea2b7c00b81791169050e41e8325102902fe1ea816b124501ee267804080cb074c17180ca8083010403d831d00c901ee05f814300ca01ec08c800d0a0e080c4b2815a817f04540a1806500f604940908119001a01c4283820312ca06240b380be8287019403d81190a0e03c40a1815b832e02fe01c80be828703c4032807b0232) (ReplayFast.packedGroup 6 0x2fe11280be8397029416240c38186185a0c6c245072105460a8818c8053091401441b5860e09c421382c104a226a20d7c48b09bd02f617d80bc835703941138a7c834b084c108833f058607aa0d1c19708da067e0cb819e8333068c23681970331068e21f8445087215e20cfc44d0b59065e2298441032d066621f84370ae9065e22485aa82ff234447482690fb905ee37680070cdd05e60bc853e8227044c088889082f30bcc17b86d682ef089c4e34173882e279a0b5c09b0b4d059e170878c829f04045544147801a07720a0c141028e15b42228598828f110c22b857a8283114c228843f0ae104960928951059224d209fc8df0dc604a6017877c824b0b2c167892a8243255c49682d51299042e01281b5004501062e7802f0bda042c2e7803b043e0754061800d13da010431f86050242037c320835915be17ca090c00d0b9e00ec061804113da042c10f82550046023406f8ace8217042c31d803b0b81042e00685c1005e179207cc41f108503d60728a7c81d70d741198a1c81d30034079404182aa010206fc103020e1872061c0c3007a00ec2dc40c38186037c019802f0b71030e00680c281bf177c01c85ae819f08cc4da40c38c2600e42de40bf845e08ac48140bd85fa0f5a05cc46308be0ff421581748157042402540a9927a0b344a140a7845202e203dc2fd0a810166115805880d708cc0ed4067807e11a200fc31f0405003600f800d0c8d018e083817e80430a1c27e89d7041205ca00fc01f0a0e0034488401f801a007c30f80210c86275408c85c1020e25d4253847b0bee258c3248a2b05de005c30a80750daa181a010c00d0c3e17dc2e0800d0c8a28ac010864b13da00e430a402183ae055400680210c0e00e430a8041812e008c10b806a80430d640838ade803f007c00687e4803f02ac00f804100ce008411280a88043007c054804113da003403189d50042023404b88fd104e01c608384fc80c7046402089ed001a01c427088fd06b2041c06f806280e304644f6800d011a025c083807b00e1019e00686ef06b2019c4ea88f880cf27b4066810700ce029c1178207001a04644de84a503a223e448184e10daa02344eb8828814f005c23d84a701f204644ea80211232023404b80a680cf003403a80671051007e00f80aa817308c411186ee803f007c02081e7040602e419c800d017e1bc406180bd0041030e18481e71512141c090896b0636004c09f81070a8902f60208a89001a0274273801312d602f409082af121d02fe1b1839905ea0bfc2c240b9803e003405c86f7001a007c4838225114201044f680670fd2244c47f882f09c2041c04684fc8173007c45b81d7008227b400f800d0dee14a43f4891306b2041c56f80df105d02ae006889e8153003437840a789fa20c2025c359146e25d200fc00d0de2007c085801f046201041a9800d00ce1f944f6804b001a243403181190042023403dc4fd105501c6416897500ea162a031c82b00ea2b7c00b81d708f6129c031406783922a2404b838900f5010600686f10082003401c886480cb0ba42ca401f801a007c267890e803f003400f890910d200e437c401f803e0102031c975113501060068900803f03c400f8115141d007e0318a0501e201040068507003e089437a86b505a2062437e843105d205da031c4e104020da4516401f801a1bc401c8359140a03c400688670f82211c430810703ae2b7c40580a7042e0454033801f028d007608480d4801b00340bd400f843e2af2006c00f0a0e0034391400f801e1c54031801d00ca00345598713021213c200ec01d001a019455a82f902122aac10a871880cb003c0068720803b003c0068063003a0194031c00d0e1a003c00681f90e02093c4ea811900c50196006870d001e0034283815d0d761c7439082d1073a2ab2031c1f703f21c0439081f1073a2a7c1838501157d0076129802502322a8c390400f801e05ea00dc6970d5a1224395400f801e2a244f6800d03aa141c00d80e101de03ac4b280f10f76037c00e86970e2e17742ed87310e6e1ab401f821f146625ac4cd89cf050e050425b80cd018625a4539897700da03d4031401d801e037c0068197003603c44b2800d001e27b43dd811d096e075403883590d4a29cc38e401b801e00740118097011a00940908a8913da0034283801b015602a434b87170bba176c39887370d5a00fc244821f02ba25ac14389cf0e5612dc25d896909aa018405d806d00ca1cf2054c01b0156003c00e8023012e27b40068197015102ae074800e8153047425b81d50d4a0d6405f40718f76075437f87130e221a8c1ac8ad3096e273a024c5b70b6a05d200ec00d0a0e1c8c127800f0036080c009801d0242045405c401d801e003410b8197003a025c529401d801a093c00d87bb023a12fc27f84b7001e08d44f681d5003a008408c83590312119c0a782870e390076006824f00361eec08e84b7001e080c0098057046a27b40ea8507003e174c05c80ff019e0d6453986a48037133c007c17b001e008c012812500360034283801d00e202ac05481290356059c0778965009205ac17b819901c205e410f85cd0b92139a0ccc5dd0bb6139a0bcc30906860e8c1d0871882cf059c10f819882d717142e18a0482cf0034386800f00e202ac00d80ff001a141c0a681670bba176c0e289b082cf)))) (q (q (q (ReplayFast.packedGroup 6 0x11f415386e30702130423e821f056220443d9810706e90ac610f80510fb90a9e03987df0dca0b0c00b41df83f200ec0ef82a709121a920efc03b0e3503f609f81dd001601ee01d8674808b010411b81dd06ba08cc20f808906120dfc1b0825305e201ec0b9821f03f20ac415982c704ca077c25d84d504ba1df401d82dc801707740f3804500161e0437788cf0fc62274481882904aa27b401180bf021a29bc565400b83ce0774022835d00b2002c12a83410e1a03f40818107112503f612a8023013a0234095802713da03f44b580ed002607dc4c283d98fe220dc27e893681fb194407e86090d3217e2005c0590ef619cc2f3876d0e8e1e54086837501ae11cc23b8479090625fc005404586ba264c525829b01fe01141ec8780808b0954011808d00890f661158233083e0dfc1788a4b01fe17ec54b89e4853717241be867283bb0a6c0ee8033099e0de214dc29b03b90f5601a86e2840b087c0fc82048537006410ac035027d077610a81dd0e19085626781ac841f00b43664209842a1bba0eec02b10dd00c6018829a835b237c0abc02d0e19014e18f81e700a503464b584ac80a719cc3c08a9703b9011e0728255004a0464080831b041203d2022c37d1456010e329860909fa17e2005c26912d2020411781d70bd21d3c140803f0d32083c28780d1008a010c02381ad0016055c02943978d0e1a240d58684863300340a381f90f0d0c360fc86f085bb0eec33f41918396074c3d6831909660b7404f83fd032228941868396871308cc1c443d183ce0f421e9c21f04421bca1e8c1fd055d0f361ac8a6a812b049c0ba896b01290f2e00687a6878f160c50643c5949a1c6a1c8c3910e410f0e1d8873c82df25ac0b743bd801a1dc21d5c11514410d1e1a3846287370b8c247430980820df2120c30904810816102805105aa07344794399882e0a0c0b9439187621c921bec25504660d7410e834100f60df21c6c00d0edd0e261ae89d0870f1dac0068890870b1e2400688d683d30fbc1f881e8870707fc4e7437d883e0dfa120c007048106fe09381bf02950de635d8379005e00343ae437b83ca22221bcc3790d75090608f835904810de601d885886ab1ad401d8854853b0a7435980350cd108160fc8204868b09a415043198512284a06dc0db068a0c62114c00d0f05017e1148355019a25f425f84b7094e119c02f846484e700d433a41d984e6076209dc379027600ec016886301e61d6a09dc37910ae04ec42a4379805600e401b877b01d2233a1bbc6b90d6a1acc01a80e90cd10dd603a801686e700bc3bc436b839a118a1b4c1f90e010d862f585e30b7e00bc31e435f81e61b721abc3f307ea1172018c031005a1ae214dc6e10056215a13bc11f02361dea0d4c27705361e6401c867a816b06a405a432f8d7600cc33a42bf83fe0cba0cfc445033d098e13182be81731eb405c434f851629821a6c10906d50d2e11389fc864708a44d042c185821be203ec32300f90d2655186da85531c3c35e82a9007a003437243438d461a3403b870e867b0a3c06740fb847203ea05dc23901750cee1da88f286470c8c28487e68483090426242c386460b0c372433991de00343d243379416131a15dc9e105750cce0c3812c81bb0fdc06e8174865f0d5408487c6865b07ec0d543278b22164c224856a82e70c9c0b9432b87c2287a03ac32b00ea20d2195c075065200bc006875082cf07340b3432980ea00ec410432780f60ca2191c08100ea20dc01d8823001a00bc3a9432189f226b218ec35502120dca18dc2f701a90afe15f8a2e862f06540d0418586a6061214ac7b50ead082610484e9092909ee07281ff1549061611d839d052a0cea09ec35d14f504ee079829c827304f409d81390a3504f628c813d0a2906060c283fe82670f8c0c0813284c3098413d431584620fec1c24313847a08ec33e42fd83a6059a17dc30113990bce11582ef820e29fa16bc0410c9903f607e827f0ca5068e0cc81a30af90b46003850c833b10dc21d855681970674065415583f6014207ec15504fa0a043ba860880bf017c07e42c5858a1a0c204873e858b0b1433280330d190b1620480390e8d057e3ce867f00721da2039c0730da2040437240738206041c44b406f82be01cc353869100de1af203ec69f0de601dc344407380e612d4341407380fa01cc34042c380ee1a72160c03b12110af642e88e500721ba2156c2ad0c3600dc01c863c855f1eec37b42ad8b7616fc01e85cc85531af438780330ced0a9e01d868e854700ec09f429d807200ec017875684bf1d743be803d0f25049612f870e82430494090427785360e0c13b4147801a19ec0a3878685371d8c1c186c0853319f401986c2850b05e437b428387e60fd422d42158056142a082c1050b46168410a859e84ef00cc389425f8dca00d433b425384a623ec01d833284a71b74467802f0eed08d613f82c9010208940fc826913f908c6205842e845b075411389f4843b09544bd405180ee014210dc22912fa0ddc25e820d05450856195853a820b041410a8539064614f210ac337065a1672082c33d064e0cbc29b401d803a126c0824197833211b40cb85768427089c2494199884206620b9c23302e5083e1138ab6840f088c5534205844e13720f7c221101d079616b888a83b7075c4ef41d1844e26fa0e7c1011479) (ReplayFast.packedGroup 6 0x27c028830b04a602bc52483d307aa04e433d40af8cd600d4363409f80820144126835d068204541d58a5b008e048c07784e712d601240388115008e296c028830b00a60042038c09f04e900460e482e5019212c400884f680c30bf433f4053822a011c52d892902fa014a028c005122a1c04017878e80930724024400b801610b446c400b801619c401a86de801700ec1b9400580e20954011808d01aa038c002800b00a208cc03d80eb043a09f40578061006e03b436687130dde1a343a180e502021cd418d406180c2224a057c6b910ae218c406822b015d01460f380e701ee00dc366871305521bbc02881aa81ef224c47286e111c2233c083807f03b9039e424887510e2215c196886281c701c406a800506f200e401e800b057a1b1c36e821f13a612dc4b480e300f603ac34e86e713e21a1a071c00506f200e406a803d0dba1b1c00582bd043e274c25b896903fa01c412a8023011a0aa41cb819309be1b9c503809481ab0034038c00501aa01c401840d5800a0de4019825f00e304f4002800b0352035403880e30f2a1d6c339822f00fe1e040fd82f70215038e00280d500e208240eb800b035207ec02c89cf096e001c26181ed060e033423284c108fa12f44bf847f06ba0b1401f80e300560aa435181770e22094423583950726046421382eb0349038e43886b9020e258a06ac00506f2035406dc03304bd035600281e706f200e4019823700160d7408a81a907a60f4433782a90cd6273c25d84d502da057c26584190312297406d8393084e19e40c982c480e3019c36640318062097a033c76d00562122023c12703820522004c2cb04fe0022010c98b01750026134834a800b0014033825500162b144f68023004a023408c80090042224c36687cf113a204c4558103045613f2010c255004602344f68ac503ce0184023810d004208ac56e80e5042601d40ee40219052241401087e280c3233c370881f11c61f6c11580708013002c002806704aa008c04689ed158a006406a800900c2038601d86ce80c31b1c1c387cd102222641128329040a00fc14384fd00c2225c07f848d083e12ec23840d583f207f41e8803b11a9002600580090076013c039c21f01ea1c7a027c03b0de10026020800504aa009408c8023011a27b456280670256009c00581e706ba01f410f804f012a081400480ff149601ca004c21f00121ba427e88f4801300fc10f80cd046e075c17b838312ee25e425f84b7097a130407180e702b2129c261846508fa26f407b81e900120dd4106835b02a21b9c13381d8812b087c412869d05ee041c19489e4809f1a1c2fa87e105de25ac027407d8dba1f5c40d88d3044a01c2023c6ef0e261b34028804680cf0034002405383920454265841914ca299c54840518f761bba027c0e106cd00160c182d700160d740028a7b022a07241d58a5b01c203bc0278237063207f402985b10cca19bc33b83d300a201243334053822a296c07783ab03920d7453d8137044a014c1c387410bc20ef402880490e99014e112811514b603841ae8a7b05de014a024c0830091014e11287450f0a041c4b1847b08ea126426980d502da0bc4265878a809f19cc3c0879903be1db2002c18305ae002c1ae8a7b022a07241d58a5b0232049c09180e101de00140418049077e0f2417d83408093048c04a40058016001403e8059009e00bc0fc815500a6012434d80770da1013e1a1807504250016003800b00ce00bc1e983d102aa014c002869b0d920144368400587a6001c12181d700921a7c379803f000a120426986f502da059c37e4049800e0e0c25b84c108fe130c19f81eb011a09c40b4804900aa013a0b4c1d7007e05a2029c6f70d56014c39441558d0a1a542d98689139e12dc23f84c3067e07ac046827102dd019e0eb821304420a3c05f8067102622740aa88a8851f1a8c377870f03f60164028406783ae02fc147806710510a3e0fd82ee84431c4c45b852900ce20ea109c7f50f9e1f8c34681df83f60bca0eec1fb036f0bdc11589e482cf10640b3418394820a8c1ea867482db0b541da825c82d30334237413981ea19b2085c10713c9014e11081f900a1011601d877c801701140ee800b00a60de400680ad807219d2029c4cf00150116005800d03ba014a005c00b008a2b14503807b015a0de401e80390dba1b9434386e703f2064a056c00b008a01ec5038ac5015a215c44988cf0dc223843ed88e3020e258c4c08176815b002c0228ac515aa1c3203dc233051e0872022c1dd008a01be03d877c808b07743c9400b80160774022825f04aa008c046806f06f200f401c869d0dba1b9434381f9091101be12a8023011a0ab40378893103e233c37088e10fb6016408381b680df01bc431808b806e1bba037c0ed00de022c05640ed901a00dc35140ad80b20954011808d021604ac0b489b902da077c2e480ad01da04e40c1801283bf00dc0818871036e1f0a0b6c1f702da00dc386416d90e212243e1416980b202bc15486b90d1a1c441668212815f00dc081887309fa1f0a022c00b008a09541be816d02d2008c07580ae808b077414a804501fb00f41bc4045934a0a6a005c00b008a094c12a89ed00460234378803b044a224440d87d700e2234a022c00b008a01041ae821f03f203f412a812b00460d044f4808d038e077c0bf83810982)) (q (ReplayFast.packedGroup 6 0xa61ac818c804b01140268009809e087c021806f074a108c0228005001200ec1b480fb09ae13fc12283cc801304dc1d282cf048a093c0128119001209740fb8ac88013093c1d282cf048a108c26b84d1005213fc2648307135a07d41068008809f013c021c06f008a10d400280df019e02a406a83a5059e108c00285950466087c20f80890086030407d84d30972078c04a8380818307e446d4043886a1384564812f018208040b284050085037e05488d081b70c542a840d58862054c54340cf80de0e941678423086a001417280c5813a16540dd83fb037a01ea037c06f000a24ca057c08112c6260406a406f800a01bc01d872281530034022406f808a001400688f0808b01bc054871100de02a402288e3005a1e5a054c06f008a02a42118245015e0e9c062827700fb0d6403e81ce818b083c3b640af80de011446f40a980de011400280e111cd027e01d8272813b16540d8856a812b099417884a880df01140378035008a00bc3714045800a011421a841f14f6022408a81c9152208c44ec804280fb14041c74049899e1cda010c1ff0042033a022c435000a07241d584cf02a6012408a80450a06296a022c005015e027404f81b105ca00140228095026201f204fc2e5013d0276057826f000a036c02280a905ca027203ec07d01c609dc2ac819d0ab502a6022813100fa038c13b8559089e02a2057c005022a07240968a65085e010c1ef80c4808b02bc06f804480d3020c03440e392760b2c4a0404982420b94024406d900601e43de4059817e016403686ee81c31c5c016879a81bf0e841db88e6815f0eec05783a511ed036e218842f02c60f041ff40d5844e0d12039c44d00e5033e10f838281930a0c49340c583020312054c55308761552007c00f0192033c16c8872812b164404a8592801f003c0548878819f0b4c165887081930b6c0f282cf110903160c3814c8177240c1658904813f048403d409d8b2a164c21e856a812b10dc2ca407d85aa0b3c393802f0f5501ee193807b0b2e114c2b7407b889a112c223856c80e710e42258570808b23940228712806300c4038c0db053901b611283d280b7109c1708460809305042758591088215aa021c1990346065c0cf84470af5003e257837a801309c415b40058086001401b800f009a0022021c00f0e190016002830b001e002402d807b00da010c42486b910ea1f0c006885700ea01c2021c005001203ac03d800f001a09540118049011a172451580df008501b602d80050012003c43186450091016e00788a7000a0c2c0078009009a016c02c806d021a01cc43a887105ee035c3e14073861609545628023011a24bc4f6810d07b2043417b80d70f6e01e4038c0cd0a2101b612a87130d721c3c17b8ac500461a8c04681d10d19016e0078900809b003446f4005801e001437f805b001e001445180090466087413e807b1062003446c810d04aa008c04688f90456013202dc00f000a228c004800d11b21bfc086891700b600dc435405b845e095456289ed004620c4537808d009b1a643f5404980f62a6412a8048801f003c00480e1009901260138023009227aa026c00d1129003e02d803900b600ec036805b0012003c026800d10b22a641858041001a0954013802313d60124476800d008e08944e78071098211f4039807c8093033c1468263032a012203ec00d054d01ce112807913dd01c600680950f6501b6004800d00da27b41aa406d80b60134004803b001a0954011808d00f9016e004800d00b600f4371405b8012016c4f686ba80b7003c185804d00120034378806d00b61b0413d86b280b72a641858041001a0954013802313d604ac04e805700e209ec02d872880e3087c02086e90dce1b940ff89cf0976135405d88f303860e6a036c30b04aa008c046806d149201ca036c00d0dd21a7417b81d10d0d016e067828d0516065413c8049819e0a2c119835d06220f5c20e837f07d2071c02d400f800a0024007806d06f1003e0268009001a00140248071043e003c01d8255004602344f6800d11ba207427e87d8801f0014004804d00e2087c4f68041001a1c1436f86a1013e0df4381868b06d2003a04fc7070f7603d2038c00d0dda00ec466404d8012281c04f804d001201ec03880c5007a0c2c562800d0579031610f8383097a25fc01e800d018a00e437240c5807207fc00686e702ee0e5a038c04d00e2002204fc04d0012003401e80390db901c6002806d807a003401c86de809b00245628378801300240268a45009a1c32029c2090f010026004886f009b014c02680090eb9014e01c8675009b00cc02640518da6273c397404d801200bc35d4049820e040436f404783fe23b2008c79501ae1d1a004c00900221c3409e8a3e808b00b43cc401180121e4c00481ad00a20024022824d06ba04541d58a5b05ae0d04023812301de139c4b5804900e20042022c30b00a606b2004c051061600240268993027a01b4022867b0cd619bc33c867f05ee087c0ff8a5901750136026800880db107c0448993067a0e2417181cd0826117c2318301060a10a418884b10189013609e82148013010404f80d505460144126835d022a0eac52d8341008e048c4b584e700e20724028830b00a60b943d880c900da013427b81f70f061e7c3d4899700121d2206ac02f013d02be1dc833a813f) (ReplayFast.packedGroup 6 0xe0425d84d5044a23b447488f1059229e2014c2e301120e62011c13f002f00ec008c8df0022002c49a8005008500464968901147e002c49a8059000a24ac499827f002220d43f78017021a229a00bc27f03aa13f456f808d06a2008c108801680232b0c3f782110432005c07f8010802f09a4040801701ae11e4178897f0549004620c8a5c8017004400588ee804f00cc079877c802b011c468400b8022009c005801506be01c200ac13b0017009c00a801111e61b8c0e682d70016106c1718089145200a41ab845f07c200bc02287b1018e09b41fe81b9079e05d4219812b0ef9002e111800b009a03cc27080970fae023408984fd1035013601782230472094c3bf85a903aa09fc164808104d202bc15082ed073d002e00580f311a1002e017825300161dfc11a85a8804f237c008c02500220b0200cc08905c6106c0e680c70f62117c0dc80b08023013400c8025002200f401d82d706ee1bf41718089008a010c20d81cd004e04ac3d880c880870224171841b039a00a422f81330085006601280150022242c00c8781009e04ec377404f814e1bbc08886ef05c602240e680c70fc6023404b84fd1051006600c804d84a60096012804c806303cc018404d81e60076026870c80230044487801d01e6004401ac0350f4900764988011803a0ecc00880a7002a013c01d86f30dda075c13f8239061a1272027c01d004b03cc04f401d8e1a0074079804c803b004405380150dde240c47c8111149e11cc4b187e280230054008803b006a00740798674803b00ec01e8377076608e412986f305921b24087801d04020bfc51381170a9d00761278ac30d3e1384046827f0572138c0d786888023029c00a8025009e03cc00886cd0ce6049417c824704fe0c8c38b830b0e260ebc072801c802300b43b682f90021013e05386ef04a604ec12784e11586023441484fd0fc501360168792808b0b8c04481cd00520cac514404383660682014c2e308360daa012c10f02221b3200ac8eb125a005401a87a0802b03cc486400f801e01b434b400f80ea1cac03b86ac8013003c0048003002a21cc388803711c500560078009002a00e401e86e6802b000c00780090d7e00ec42d400f801200540078711005600343cb400f801200540078039002b000c00486bf10e600bc0068760801f00cc0068678801300540018009004a01aa004c009001e00a40218045048a108c02786e10d9a0e9c026404f86b2091421181d505a608ac02780bb103d010e014800f0012022c4674029802a003c0048003086a0014169802908460ba4021404f850e023c15d4043846610d408a8315083e2a3c54280430556166c1f3844700e616640e28400802b00240078003086a0b9c00a8005008a108c1698063008a0e9c46f4045800a269c4734043886a02742ca81bb07f6054c03d83330289005600a800f0012001402c804300520034169824503aa0d64022870f0ce609fc04882ba808b00ac3ca876d045a01fc0838a00805300140144043884600a638b802b001a1e6a00ac00300120034029400f8012000c0028877084609140078857074e001443b811b00fa2122007c0030012218c007800510ee108c21a80150466001408a80db06de1ae2012c43505d1005621a800f000a21dc1d0887503aa1864061800510ee107c08a8a7b14ba0d4435c88490f8600a4115810715be2032007c1d5000a21dc438822704fe003c0218856801f10d4173800f002a0454424854b020e1ae200ac00510ee108c0068115000a21dc1d08875086a0b9c007815b022a1ae400281b10a9a0054078852300ce14d40cd80d30ac10026004800301f900260018025008a002421a80050dd61acc211806480130034022804f004a000c004406585d20b3c21a8062801310d416780050532108c004404f804a0b3c0018435000a0b9c022804f001a2164375842300c7165404e8431037202dc292404f859e10d414c8423018901160018025000a0e94022800d0dd501161d28298804b000c012800d15c500a6119841f150a021c1a780bc804b000c01c802f0eb900261198005022a0c540324003808a0024001804f120a02a4388822b000a250447181d50466107c0818025099a22ac0e7814f130e09f411f84da804b238c4a0811b159207dc10088ab064a24fa001c009008a000c0128711126e00144a08097086a018c47181031586085c03487f30316258c4b6838a804b01140018009000a00a401287270e6201bc50b869280df025c0fc84e10e09018e0418097039229a2014c6f5007600a2001c009008a013c4828937107229bc49b822703aa00144a0871100f2018c471810306b2005c23d8473094e25a42338973099a000c55d8a2280c71c4400289410756046403188aa809f002438e802580760092014c00d11a5009600480a911d500260378423048a002401283a700520254386822b009d00a601486d50089025604a81d5004a002403780bb874e0914211811b008601f41438812812b00240378025074e0914211804f913a013608d807c805300a4012800900de016438786ef04fe0754021402980de009400480bf005207541d382450846046c021807d04fe22a2021c3a7048a0d6408d8042805302fc004890301760024022806f004a09fc01488f9074e0d6408d81db064100a612783a7084600a2021ca1b1359))) (q (q (ReplayFast.packedGroup 6 0xc267823d00421bc400b807500b2292412e84d309a212e4028811d045a1b42010c021004f001c26780028043001c00280270df61b643988737043e0084022873c804f1bc410f823d14921c740228725084603ec26b8359023e28e2009c23d0026009c35d824b040207c4187830707f2010400180f101a207040a5814d023203fc367804b002d009e35d823d000e000c00f80590de229240e4807303c212ec26a825d058e0f14011c4cb08320d1c0c4401f9326001a009c00706f2000c2678012802f001c00287228027001c0028013043e1b3c380871f052e1c8a009c007009e001437d86ed04821bda003c007002603a401a8007002e00bc19c4017800e1c82009c0070df200ec00386f9005e0e12003c0070072001c00b801901d2004c3ae40198002000a00bc0170076001a00bc0070072004c00b8855001a1d6200bc0130452000a009c02f000f1bc407481830de203a433a80330d76001c38e8013000e007c03a80f10de203a402686cf0e3609fc0e48017073a052c391811906160da455140178d9e0be40ea8223002e0c2c391810900d9004e003871d0de203a433a801f01e2001c37880e9009a008c1ce83b1006207240a5811900260da455186ce80270b5c185801300321cf2011c08903921b3c2e882d70d1e008c00986a5050e01aa011c6cf06d2005c380897d058e0b3c25b80c70e4a11fc04683dd0145005e1b480230d9d004e10084ad00aa03c40428013002e026418780d08047088c556401f80d21bc2003c007003e03cc00d803d004d007e00388d1007a000c432401b80060a72007c00310b1001e00f800d0036092c011830b04020c4c0f88307000e096439186750d9e047c05540078046006c006830b06261bc40038073007e088c1c0800f09760f1426a839104b9008e3788a49000e01cc01f81d5001a088c0bc8381097e12dc25e84bb09e625fc26a81850e46016c1e2807704ba082c11e8023053d006e01f81c90de20b5c0068007044600b41b4804301e201cc00d8a5b006206fc0a583810232048c25d896b09aa01ec1e2825d07620d2200dc369001a00b41118073001e0f141c084bb09aa09741ce83c2801f09ac03980f1039202cc006813705c2028c5068015005203fc00d8047073a096c007821b0db1011e1b886ce803710d418f81d505ae088c207845f0172109421580d9032a011c1ce825b06da0d9400d86ad0ac6017419b40478ad214cc05a856480870da4101817905fe01cc032403f800e1c6a016c237005900c61df83c906062842003c007007e00c435a8071007a0d7a01fc007003f003419740078006001c12583f905ae0b7c00f820103e20c3c06881c1014a0224063401f8e3e001c16b801e805305c409a400781660a4c003401f8006092c1fc82df063e0bfc0e48a310112005402a8057018e0294273801f131a052c06e8104803f0224514841b132a0fac18b400785ae0de44f6801f073a0eb41d8825904ae00fc00386f30cee1c0c368872d12fa0b84014400784a20ec41ce89ed00060b7c367804300ce06440eb86fd0cfe25f400384b7098607ac138829102c2017c3574043808a01da01fc0030df61cdc36c8ab50e79007e1bc82d7003e00fc36889ed0de619dc381830d008e29441e282c7005300a425b403f84a2000c14482df0396267401f86cf008603c40e48a311476052a021c223050a1bdc1578042807f0b7c001831f05fe1b3c17a81c91462014c1018335131a16042b3858708aa0afc37e401f86f2007c01f80030de61cac39487030da2011c0fc8aab01e20f1407f8a0c807f1b3c34789ed021200fc376806106d22aaa01fc10902d627b40eb830d066205ec33786fb007e1a7a00fc31f05fe0de44f68079144e007c19a858480f31b2436c866b0d96268c4e282d080b7072417e805b00f21054182407980f201ee0e482fd05c2032a03cc1d3084e0b841e34077875a0ec439c40618f2200bc384403f807e018203ac71b05921c72039c68f04d21c6a037c089022a107c5488a3107d603e2036c3531376081a035c093069901a638f82bf0d9d010e021897c80cf0b7c38481910e150196135857e80c708b43974061819a04240c7898880a7106c17e401d80720072004c0090746050a004c0090e71009639583a30e51008e207841100c100763b280050ecd005e0f881f304c226ca009ca570025002e4b689628007008c005801d004a005c001401d8016009400189ed0039008e012800b0046000a027c3d10e01013611e82390cf100b611e8670804b009446880250dc603a401680250251011e111823703f227ec5284025808e00943784047807600b2021c4bf09e60c72016c8df02ae240407487928053130c0f681b503d5008e4f6813e802307fc3d1400b801627b409f80110016005e4f6809e8023237c008870c802b026c04180c68023002c01689ed0f25002e00886e3002e004400580150046010404485d102e61c92011c0110de2004438e80590022002c002801502ba010400b827300860da438d87230d1e0b2420683a913f5005e00886e300221bc400a8011002e011439240178e3a292438f871b077207bc15a868e802b1c34008c00b0022008c00a801711e62344020802911d6010402188e911b608d43ee404384022a640504015802a005c02288f2802b0044005800500762344475817f002a) (ReplayFast.packedGroup 4 0x1c498401f800e24aa00ec0071201006e00387ee802f001c4994015800e21ba009c007114d00460038792801f001c46f40098e1a001e00880390026004401c801b001e001c00484cf0eb9004600a8011007a003437140158022004e006800306f100460048674801f003c0088013001a00e40018007000a00ec42f40138012003c003801106c600740018009001e001c00283ca8023003c0088013007a00340018007000a1b0a009c00d000e00143754011801e002400380050cf9003e007803b001e00f4007813700061aea007c00f00721b8c006800f001202b2007c00f00260054004800d0022051c10f81d5047619d41c6879f139e12dc25d84d514f2041c1ac8249036d0056004800d0eba001c004800d0022051c10f838d139e12ec26a8a79058e01ba009c00d0f060026019802f00261aec0038003002a00242678007000a1c8c00b8a49000e00140128059074622dc03184b7023900260138007002a00140228008802f001c00286fb07461bda00ac0070006001400a8049000e000c00283b50e7a074c1708022802b005c0038003003e0e8c01084cf074a0e8c0ea80070006016411e8005004a292408e873906b212dc0e982e108ce0a0400a86aa8043001c00184cf116d005e0038003000a1bec1d184cf0ded004e00986bb000e)) (q (ReplayFast.packedGroup 1 0x1c0d380130016007a002c005002d0036008800d0012003c00180370029001600c8005000d006600480190012008601580148017041c00589e2800f) (ReplayFast.packedGroup 0 0x34004801b0042007400180050002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16449 : (runProg 6 (evenMask 217) (s16449,get4 s16449 0) p16449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h66 h68 h85 h94 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s16449 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z7276 u44 44) u74 74) u108 108),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u68 Z1854 68),(R Z3101 u108 108),(R Z6238 u82 82)⟩,⟨⟨Z689,(R (R Z7471 u44 44) u108 108),Z689,Z689⟩,(R u37 Z2285 37),Z3384,(R (R Z6901 u70 70) u74 74)⟩,⟨⟨(R u21 Z1096 21),(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R (R Z2591 u82 82) u98 98),Z3825,(R (R (R Z7002 u44 44) u70 70) u108 108)⟩,⟨(R u91 Z1424 91),(R Z2801 u120 120),Z5768,(R (R Z7129 u98 98) u104 104)⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R (R Z7336 u44 44) u108 108),(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,(R u37 Z1907 37),Z3211,(R Z6366 u82 82)⟩,⟨⟨Z758,(R (R Z7527 u82 82) u98 98),Z758,Z758⟩,Z2351,Z3517,(R Z6923 u70 70)⟩,⟨⟨Z1180,(R (R Z7778 u44 44) u108 108),Z1180,Z1180⟩,Z2648,Z5158,(R (R (R Z7019 u44 44) u70 70) u108 108)⟩,⟨(R u94 Z1549 94),Z2864,(R Z5857 u120 120),(R (R Z7153 u44 44) u108 108)⟩⟩,⟨⟨⟨Z478,(R (R Z7381 u44 44) u108 108),Z478,Z478⟩,(R u37 Z1970 37),Z3271,Z6486⟩,⟨⟨Z813,(R Z7554 u82 82),Z813,Z813⟩,Z2429,Z3641,(R Z6942 u70 70)⟩,⟨⟨Z1232,(R Z7810 u104 104),Z1232,Z1232⟩,Z2667,(R Z5412 u120 120),(R (R Z7039 u74 74) u82 82)⟩,⟨Z1640,(R u121 Z2931 121),(R (R Z6062 u70 70) u98 98),(R (R Z7192 u74 74) u98 98)⟩⟩,⟨⟨⟨(R Z640 u5 5),(R Z7444 u98 98),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u121 Z2093 121),(R Z3315 u120 120),Z6694⟩,⟨⟨Z989,(R Z7661 u104 104),Z989,Z989⟩,Z2471,Z3750,(R (R Z6974 u70 70) u104 104)⟩,⟨⟨(R u27 Z1377 27),Z7848,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u101 Z2734 101),Z5637,Z7077⟩,⟨(R Z1734 u2 2),(R u121 Z2975 121),(R Z6116 u82 82),(R Z7234 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z7293 u82 82),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u37 Z1876 37),(R u121 Z3132 121),(R Z6262 u104 104)⟩,⟨⟨(R u94 Z713 94),Z7478,(R u94 Z713 94),(R u94 Z713 94)⟩,(R u101 Z2304 101),Z3441,(R (R (R Z6907 u70 70) u74 74) u98 98)⟩,⟨⟨(R u21 Z1102 21),(R (R Z7745 u98 98) u104 104),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2600,Z3861,(R Z7007 u70 70)⟩,⟨(R u91 Z1430 91),(R Z2805 u120 120),(R Z5779 u120 120),(R Z7134 u98 98)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z7354 u98 98) u104 104),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u37 Z1911 37),Z3246,(R (R (R Z6376 u44 44) u82 82) u108 108)⟩,⟨⟨Z765,(R (R Z7540 u82 82) u104 104),Z765,Z765⟩,Z2371,Z3525,(R Z6927 u70 70)⟩,⟨⟨Z1184,Z7791,Z1184,Z1184⟩,Z2653,Z5376,(R Z7023 u70 70)⟩,⟨(R u27 Z1554 27),Z2869,(R Z5870 u120 120),(R (R Z7157 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u91 Z544 91),(R (R Z7403 u82 82) u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u37 Z1974 37),Z3277,(R Z6546 u98 98)⟩,⟨⟨(R Z828 u72 72),(R Z7563 u82 82),(R Z828 u72 72),(R Z828 u72 72)⟩,Z2437,Z3663,(R (R (R Z6949 u70 70) u82 82) u98 98)⟩,⟨⟨(R (R Z1251 u72 72) u120 120),(R Z7814 u104 104),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R Z2695 u120 120),Z5470,(R (R (R Z7046 u44 44) u74 74) u108 108)⟩,⟨(R u94 Z1646 94),(R u121 Z2936 121),(R (R Z6070 u70 70) u104 104),(R Z7199 u74 74)⟩⟩,⟨⟨⟨(R Z668 u69 69),(R Z7450 u98 98),(R Z668 u69 69),(R Z668 u69 69)⟩,Z2135,Z3321,(R Z6886 u70 70)⟩,⟨⟨(R Z1014 u4 4),(R (R Z7667 u44 44) u108 108),(R Z1014 u4 4),(R Z1014 u4 4)⟩,(R (R Z2486 u104 104) u108 108),Z3773,(R Z6978 u70 70)⟩,⟨(R u91 Z1383 91),Z2760,(R Z5721 u120 120),Z7081⟩,⟨Z1786,(R u121 Z2981 121),(R Z6139 u104 104),(R (R Z7253 u74 74) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z183 66) 68),(R Z7308 u82 82),(R u68 (R u66 Z183 66) 68),(R u68 (R u66 Z183 66) 68)⟩,(R u101 Z1889 101),Z3172,(R Z6296 u82 82)⟩,⟨⟨Z733,(R (R Z7502 u82 82) u98 98),Z733,Z733⟩,(R u101 Z2317 101),Z3447,(R (R Z6911 u70 70) u74 74)⟩,⟨⟨Z1111,(R (R (R Z7752 u44 44) u98 98) u108 108),Z1111,Z1111⟩,Z2632,Z3875,(R (R Z7011 u70 70) u104 104)⟩,⟨(R Z1470 u30 30),Z2831,(R Z5847 u120 120),Z7143⟩⟩,⟨⟨⟨(R u8 Z361 8),(R Z7362 u104 104),(R u8 Z361 8),(R u8 Z361 8)⟩,(R u37 Z1915 37),Z3262,(R Z6386 u82 82)⟩,⟨⟨Z776,(R (R Z7544 u82 82) u104 104),Z776,Z776⟩,Z2379,Z3589,(R (R Z6932 u70 70) u82 82)⟩,⟨⟨(R Z1197 u85 85),(R (R (R Z7800 u44 44) u104 104) u108 108),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2659,Z5383,(R Z7029 u70 70)⟩,⟨(R u91 Z1586 91),Z2873,(R Z6032 u70 70),(R Z7173 u74 74)⟩⟩,⟨⟨⟨Z565,(R Z7409 u82 82),Z565,Z565⟩,(R u101 Z1998 101),Z3281,(R Z6606 u104 104)⟩,⟨⟨Z892,(R (R (R Z7645 u44 44) u98 98) u108 108),Z892,Z892⟩,Z2444,Z3689,(R (R Z6953 u70 70) u82 82)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7822 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2700,(R Z5505 u120 120),(R (R Z7061 u44 44) u108 108)⟩,⟨Z1651,(R u121 Z2942 121),(R (R (R Z6076 u44 44) u70 70) u108 108),(R (R (R (R Z7208 u44 44) u74 74) u82 82) u108 108)⟩⟩,⟨⟨⟨Z673,(R Z7462 u104 104),Z673,Z673⟩,Z2170,Z3337,(R Z6892 u70 70)⟩,⟨⟨(R u68 Z1034 68),(R (R Z7671 u44 44) u108 108),(R u68 Z1034 68),(R u68 Z1034 68)⟩,Z2541,Z3813,(R (R (R (R Z6994 u44 44) u70 70) u98 98) u108 108)⟩,⟨(R u91 Z1388 91),Z2775,Z5737,(R Z7089 u82 82)⟩,⟨(R (R Z1814 u67 67) u97 97),(R u57 (R u27 Z3015 27) 57),(R (R Z6180 u74 74) u82 82),(R (R Z7266 u74 74) u104 104)⟩⟩⟩,⟨⟨⟨⟨Z300,(R Z7317 u82 82),Z300,Z300⟩,(R u101 Z1896 101),(R u94 Z3199 94),(R Z6320 u104 104)⟩,⟨⟨Z753,(R Z7507 u82 82),Z753,Z753⟩,Z2336,Z3495,(R Z6917 u70 70)⟩,⟨⟨Z1148,(R Z7771 u104 104),Z1148,Z1148⟩,Z2644,(R Z5084 u120 120),(R (R Z7015 u70 70) u104 104)⟩,⟨(R u94 Z1534 94),Z2860,Z5851,(R Z7148 u104 104)⟩⟩,⟨⟨⟨(R u8 Z368 8),(R Z7372 u104 104),(R u8 Z368 8),(R u8 Z368 8)⟩,(R u37 Z1960 37),Z3266,(R Z6396 u82 82)⟩,⟨⟨Z804,(R (R (R Z7549 u44 44) u82 82) u108 108),Z804,Z804⟩,Z2404,Z3633,(R (R Z6938 u70 70) u104 104)⟩,⟨⟨(R u8 Z1218 8),(R Z7804 u104 104),(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2663,(R Z5404 u120 120),(R Z7033 u70 70)⟩,⟨(R u91 Z1598 91),Z2878,(R Z6042 u70 70),(R (R (R Z7181 u44 44) u74 74) u108 108)⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z7427 u44 44) u108 108),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,(R u8 Z2030 8),Z3303,(R (R Z6640 u44 44) u108 108)⟩,⟨⟨Z936,(R Z7652 u104 104),Z936,Z936⟩,Z2451,Z3696,(R (R Z6957 u70 70) u82 82)⟩,⟨⟨Z1327,(R (R Z7827 u44 44) u108 108),Z1327,Z1327⟩,(R u37 (R u21 Z2716 21) 37),(R Z5582 u120 120),(R Z7072 u98 98)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u57 Z2948 57),(R Z6088 u70 70),(R Z7229 u74 74)⟩⟩,⟨⟨⟨Z680,(R Z7467 u104 104),Z680,Z680⟩,(R Z2219 u108 108),Z3376,(R Z6896 u70 70)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z7733 u98 98) u104 104),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,Z2560,Z3820,(R (R Z6998 u70 70) u98 98)⟩,⟨(R u27 Z1399 27),Z2779,Z5750,Z7109⟩,⟨Z1819,(R u121 (R u91 Z3041 91) 121),(R (R Z6202 u74 74) u104 104),(R (R Z7270 u74 74) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7281 u74 74),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z3102 u108 108),(R Z6240 u82 82)⟩,⟨⟨(R u94 Z700 94),(R (R Z7472 u44 44) u108 108),(R u94 Z700 94),(R u94 Z700 94)⟩,(R u37 Z2287 37),Z3415,(R (R Z6902 u70 70) u74 74)⟩,⟨⟨(R u21 Z1098 21),(R (R Z7742 u98 98) u104 104),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R (R Z2592 u82 82) u98 98),Z3830,(R Z7003 u70 70)⟩,⟨(R u91 Z1426 91),(R Z2802 u120 120),Z5774,(R (R (R Z7130 u44 44) u98 98) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),Z7337,(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,(R u37 Z1908 37),Z3219,(R (R Z6370 u82 82) u104 104)⟩,⟨⟨Z759,(R (R Z7531 u82 82) u104 104),Z759,Z759⟩,Z2353,Z3521,(R (R Z6924 u70 70) u104 104)⟩,⟨⟨Z1181,(R (R Z7779 u44 44) u108 108),Z1181,Z1181⟩,Z2649,Z5177,(R (R (R Z7020 u44 44) u70 70) u108 108)⟩,⟨(R u94 Z1550 94),Z2865,(R Z5863 u120 120),(R (R Z7154 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z481 u2 2),Z7392,(R Z481 u2 2),(R Z481 u2 2)⟩,(R u37 Z1971 37),Z3272,(R Z6534 u98 98)⟩,⟨⟨(R Z824 u72 72),(R Z7555 u82 82),(R Z824 u72 72),(R Z824 u72 72)⟩,Z2430,Z3642,(R Z6944 u70 70)⟩,⟨⟨(R Z1248 u72 72),(R Z7811 u104 104),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2670,Z5467,(R Z7041 u74 74)⟩,⟨Z1642,(R u121 Z2932 121),(R Z6066 u70 70),(R (R Z7194 u74 74) u104 104)⟩⟩,⟨⟨⟨(R Z643 u5 5),(R (R Z7445 u98 98) u104 104),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u121 Z2102 121),(R Z3316 u120 120),Z6696⟩,⟨⟨Z993,(R Z7662 u104 104),Z993,Z993⟩,Z2477,Z3752,(R (R (R Z6975 u44 44) u70 70) u108 108)⟩,⟨(R u91 Z1379 91),Z2753,Z5673,Z7078⟩,⟨(R Z1735 u2 2),(R u121 Z2976 121),Z6124,(R (R (R Z7249 u74 74) u98 98) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z7297 u98 98),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u37 Z1879 37),(R u121 Z3142 121),Z6278⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z7482,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,(R u101 Z2307 101),Z3443,(R (R Z6908 u70 70) u74 74)⟩,⟨⟨(R u21 Z1105 21),(R (R Z7747 u98 98) u104 104),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2626,Z3862,(R Z7008 u70 70)⟩,⟨Z1447,Z2827,Z5780,(R Z7136 u98 98)⟩⟩,⟨⟨⟨(R u8 Z355 8),(R (R (R Z7355 u44 44) u98 98) u108 108),(R u8 Z355 8),(R u8 Z355 8)⟩,(R u37 Z1912 37),Z3247,(R Z6378 u82 82)⟩,⟨⟨Z768,(R (R Z7541 u82 82) u104 104),Z768,Z768⟩,Z2376,Z3563,(R Z6928 u70 70)⟩,⟨⟨Z1193,(R (R (R Z7797 u44 44) u104 104) u108 108),Z1193,Z1193⟩,Z2654,Z5377,(R Z7025 u70 70)⟩,⟨(R u27 Z1564 27),Z2870,(R Z5871 u120 120),Z7158⟩⟩,⟨⟨⟨(R u91 Z548 91),(R (R (R Z7404 u44 44) u82 82) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u101 Z1995 101),Z3278,(R Z6550 u98 98)⟩,⟨⟨(R Z829 u72 72),(R Z7566 u82 82),(R Z829 u72 72),(R Z829 u72 72)⟩,Z2438,Z3665,(R (R Z6950 u70 70) u82 82)⟩,⟨⟨(R (R Z1252 u72 72) u120 120),(R Z7817 u104 104),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2697,(R Z5490 u120 120),(R Z7049 u74 74)⟩,⟨(R u94 Z1647 94),(R u121 Z2938 121),(R (R Z6071 u70 70) u104 104),(R Z7200 u74 74)⟩⟩,⟨⟨⟨(R (R Z670 u69 69) u73 73),(R Z7453 u104 104),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),Z3325,(R (R Z6887 u70 70) u82 82)⟩,⟨⟨(R u68 Z1021 68),(R (R Z7668 u44 44) u108 108),(R u68 Z1021 68),(R u68 Z1021 68)⟩,(R (R Z2487 u104 104) u108 108),Z3799,(R Z6980 u70 70)⟩,⟨(R u91 Z1384 91),Z2762,(R Z5734 u120 120),(R (R Z7085 u82 82) u98 98)⟩,⟨Z1787,(R u121 Z2982 121),(R Z6140 u104 104),(R (R Z7257 u74 74) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u72 72),(R (R Z7312 u82 82) u104 104),(R (R u68 (R Z192 u67 67) 68) u72 72),(R (R u68 (R Z192 u67 67) 68) u72 72)⟩,(R u101 Z1891 101),Z3196,Z6302⟩,⟨⟨Z739,(R (R Z7504 u82 82) u104 104),Z739,Z739⟩,Z2329,Z3449,(R (R Z6912 u70 70) u74 74)⟩,⟨⟨Z1114,(R Z7759 u98 98),Z1114,Z1114⟩,Z2639,Z3881,(R (R Z7012 u70 70) u104 104)⟩,⟨(R u94 Z1476 94),(R Z2853 u120 120),(R Z5848 u120 120),(R (R (R Z7145 u44 44) u104 104) u108 108)⟩⟩,⟨⟨⟨(R u8 Z362 8),(R (R Z7363 u44 44) u108 108),(R u8 Z362 8),(R u8 Z362 8)⟩,(R u101 Z1939 101),Z3263,(R Z6388 u82 82)⟩,⟨⟨Z777,(R (R Z7545 u82 82) u104 104),Z777,Z777⟩,Z2380,Z3613,(R Z6934 u70 70)⟩,⟨⟨(R Z1198 u85 85),(R (R (R Z7801 u44 44) u104 104) u108 108),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2660,(R Z5386 u120 120),(R Z7030 u70 70)⟩,⟨(R u91 Z1592 91),Z2875,(R (R Z6036 u70 70) u74 74),(R Z7176 u74 74)⟩⟩,⟨⟨⟨(R (R Z590 u4 4) u44 44),(R Z7410 u82 82),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,(R u101 Z1999 101),Z3282,(R Z6610 u104 104)⟩,⟨⟨Z894,(R Z7647 u98 98),Z894,Z894⟩,Z2445,Z3690,(R (R Z6954 u70 70) u82 82)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7824 u44 44) u108 108),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u37 Z2703 37),Z5540,Z7062⟩,⟨Z1652,(R u121 Z2943 121),(R Z6082 u70 70),(R (R Z7212 u74 74) u82 82)⟩⟩,⟨⟨⟨Z675,(R Z7463 u104 104),Z675,Z675⟩,Z2181,Z3372,(R (R Z6893 u70 70) u104 104)⟩,⟨⟨(R u68 Z1035 68),(R (R Z7672 u44 44) u108 108),(R u68 Z1035 68),(R u68 Z1035 68)⟩,Z2553,Z3816,(R (R Z6995 u70 70) u98 98)⟩,⟨(R u91 Z1390 91),Z2776,(R Z5747 u120 120),(R Z7091 u82 82)⟩,⟨(R (R Z1815 u67 67) u97 97),(R u121 (R u91 Z3029 91) 121),(R Z6186 u74 74),(R (R Z7267 u74 74) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u8 Z310 8),(R Z7333 u98 98),(R u8 Z310 8),(R u8 Z310 8)⟩,(R u101 Z1901 101),(R u94 Z3200 94),(R (R Z6324 u44 44) u108 108)⟩,⟨⟨Z754,(R (R Z7522 u82 82) u98 98),Z754,Z754⟩,Z2339,Z3496,(R (R Z6918 u70 70) u82 82)⟩,⟨⟨(R u21 Z1152 21),(R Z7774 u104 104),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2645,(R Z5144 u120 120),(R (R (R Z7016 u44 44) u70 70) u108 108)⟩,⟨(R u94 Z1538 94),Z2861,Z5852,(R Z7150 u104 104)⟩⟩,⟨⟨⟨(R u8 Z369 8),(R Z7373 u104 104),(R u8 Z369 8),(R u8 Z369 8)⟩,(R u37 Z1961 37),Z3267,(R Z6454 u98 98)⟩,⟨⟨Z807,(R (R (R Z7550 u44 44) u82 82) u108 108),Z807,Z807⟩,Z2406,Z3635,(R (R (R Z6939 u44 44) u70 70) u108 108)⟩,⟨⟨(R u8 Z1220 8),(R Z7806 u104 104),(R u8 Z1220 8),(R u8 Z1220 8)⟩,Z2664,Z5405,(R Z7035 u70 70)⟩,⟨Z1606,Z2879,(R Z6044 u70 70),(R Z7182 u74 74)⟩⟩,⟨⟨⟨Z628,Z7429,Z628,Z628⟩,(R u8 Z2031 8),(R Z3311 u120 120),(R (R Z6642 u44 44) u108 108)⟩,⟨⟨(R u91 Z971 91),(R (R Z7653 u44 44) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2455,Z3703,(R (R Z6958 u70 70) u82 82)⟩,⟨⟨(R Z1330 u30 30),(R (R Z7830 u44 44) u108 108),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u37 (R u21 Z2719 21) 37),(R Z5583 u120 120),(R Z7074 u104 104)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u57 Z2953 57),(R Z6094 u70 70),(R (R Z7230 u74 74) u104 104)⟩⟩,⟨⟨⟨Z682,(R (R Z7468 u44 44) u108 108),Z682,Z682⟩,(R Z2220 u108 108),Z3378,(R Z6897 u70 70)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R (R Z7734 u44 44) u98 98) u108 108),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,Z2568,Z3822,(R (R Z6999 u70 70) u98 98)⟩,⟨(R u27 Z1403 27),Z2786,Z5751,(R Z7110 u104 104)⟩,⟨Z1821,(R Z3076 u44 44),(R (R (R Z6206 u44 44) u74 74) u108 108),(R (R (R Z7272 u44 44) u74 74) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z7287 u74 74),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u37 Z1873 37),(R Z3103 u108 108),Z6246⟩,⟨⟨Z701,Z7474,Z701,Z701⟩,(R u37 Z2290 37),Z3417,(R (R (R Z6903 u70 70) u74 74) u82 82)⟩,⟨⟨(R u21 Z1099 21),(R (R Z7743 u98 98) u104 104),(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R (R Z2593 u82 82) u98 98),Z3835,(R Z7004 u70 70)⟩,⟨(R u91 Z1427 91),(R Z2803 u120 120),(R Z5775 u120 120),(R Z7131 u98 98)⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z7339,(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,(R u37 Z1909 37),Z3240,(R (R Z6372 u82 82) u104 104)⟩,⟨⟨Z760,(R (R (R Z7532 u44 44) u82 82) u108 108),Z760,Z760⟩,Z2354,Z3522,(R (R (R Z6925 u44 44) u70 70) u108 108)⟩,⟨⟨Z1182,(R (R Z7780 u44 44) u108 108),Z1182,Z1182⟩,Z2651,(R Z5294 u120 120),(R (R (R Z7021 u44 44) u70 70) u108 108)⟩,⟨(R u94 Z1551 94),Z2867,(R Z5865 u120 120),(R (R Z7155 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z484 u2 2),Z7397,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u37 Z1972 37),Z3273,(R (R Z6538 u98 98) u104 104)⟩,⟨⟨Z826,(R Z7561 u82 82),Z826,Z826⟩,Z2432,Z3649,(R Z6945 u70 70)⟩,⟨⟨(R Z1249 u120 120),(R Z7812 u104 104),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2677,Z5468,(R (R Z7043 u74 74) u98 98)⟩,⟨(R u94 Z1643 94),(R u121 Z2933 121),(R Z6068 u70 70),(R (R (R Z7195 u44 44) u74 74) u108 108)⟩⟩,⟨⟨⟨(R (R Z665 u69 69) u73 73),(R (R (R Z7446 u44 44) u98 98) u108 108),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z2117,Z3317,(R (R Z6884 u70 70) u74 74)⟩,⟨⟨Z1002,(R Z7663 u104 104),Z1002,Z1002⟩,(R (R Z2482 u104 104) u108 108),Z3754,(R Z6976 u70 70)⟩,⟨(R u91 Z1380 91),Z2755,(R Z5676 u120 120),Z7079⟩,⟨(R Z1737 u2 2),(R u121 Z2977 121),(R Z6130 u98 98),(R (R (R (R Z7250 u44 44) u74 74) u98 98) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z181 66) 68),(R (R Z7300 u44 44) u108 108),(R u68 (R u66 Z181 66) 68),(R u68 (R u66 Z181 66) 68)⟩,(R u37 Z1885 37),(R u121 Z3144 121),Z6280⟩,⟨⟨Z724,Z7484,Z724,Z724⟩,(R u101 Z2310 101),Z3445,(R (R (R Z6909 u70 70) u74 74) u104 104)⟩,⟨⟨Z1107,(R (R (R Z7749 u44 44) u98 98) u108 108),Z1107,Z1107⟩,Z2627,Z3866,(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108)⟩,⟨(R u21 Z1461 21),Z2829,(R Z5783 u120 120),(R Z7137 u104 104)⟩⟩,⟨⟨⟨(R u8 Z356 8),(R Z7357 u98 98),(R u8 Z356 8),(R u8 Z356 8)⟩,(R u37 Z1913 37),Z3257,(R Z6382 u82 82)⟩,⟨⟨Z770,(R (R Z7542 u82 82) u104 104),Z770,Z770⟩,Z2377,Z3574,(R Z6930 u70 70)⟩,⟨⟨Z1194,(R (R (R Z7798 u44 44) u104 104) u108 108),Z1194,Z1194⟩,Z2656,(R Z5378 u120 120),(R Z7026 u70 70)⟩,⟨(R u27 Z1565 27),Z2871,Z5872,Z7159⟩⟩,⟨⟨⟨(R u91 Z557 91),(R Z7405 u82 82),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u101 Z1996 101),Z3279,(R (R (R Z6602 u44 44) u104 104) u108 108)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z7643 u98 98),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z2439,Z3666,(R (R (R Z6951 u70 70) u82 82) u104 104)⟩,⟨⟨(R (R Z1253 u72 72) u120 120),(R (R Z7818 u44 44) u108 108),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R Z2698 u120 120),Z5493,(R Z7054 u82 82)⟩,⟨(R u94 Z1648 94),(R u121 Z2939 121),(R (R Z6072 u70 70) u104 104),(R (R Z7203 u74 74) u82 82)⟩⟩,⟨⟨⟨Z671,(R (R Z7454 u44 44) u108 108),Z671,Z671⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),Z3326,(R Z6889 u70 70)⟩,⟨⟨(R u68 Z1025 68),(R (R Z7669 u44 44) u108 108),(R u68 Z1025 68),(R u68 Z1025 68)⟩,Z2511,Z3810,(R (R Z6992 u70 70) u98 98)⟩,⟨(R u91 Z1385 91),Z2764,Z5735,(R (R Z7087 u82 82) u104 104)⟩,⟨Z1788,(R u57 (R u27 Z3003 27) 57),(R (R Z6142 u44 44) u108 108),(R (R (R Z7258 u44 44) u74 74) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u8 Z261 8),(R (R (R Z7313 u44 44) u82 82) u108 108),(R u8 Z261 8),(R u8 Z261 8)⟩,(R u101 Z1892 101),(R u94 Z3197 94),(R Z6310 u98 98)⟩,⟨⟨Z751,(R (R (R Z7505 u44 44) u82 82) u108 108),Z751,Z751⟩,Z2332,Z3488,(R (R Z6913 u70 70) u74 74)⟩,⟨⟨(R u94 Z1136 94),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u94 Z1136 94),(R u94 Z1136 94)⟩,Z2641,Z5077,(R (R Z7013 u70 70) u104 104)⟩,⟨(R Z1499 u85 85),(R Z2855 u120 120),(R Z5849 u120 120),(R Z7146 u104 104)⟩⟩,⟨⟨⟨(R u8 Z363 8),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u8 Z363 8),(R u8 Z363 8)⟩,Z1958,Z3264,(R Z6390 u82 82)⟩,⟨⟨Z784,(R (R (R Z7547 u44 44) u82 82) u108 108),Z784,Z784⟩,Z2381,Z3616,(R (R Z6936 u70 70) u98 98)⟩,⟨⟨(R Z1200 u85 85),(R (R (R Z7802 u44 44) u104 104) u108 108),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2661,Z5402,(R Z7031 u70 70)⟩,⟨(R u91 Z1596 91),Z2876,(R Z6038 u70 70),(R (R Z7178 u74 74) u98 98)⟩⟩,⟨⟨⟨(R u68 Z596 68),(R Z7424 u98 98),(R u68 Z596 68),(R u68 Z596 68)⟩,(R u101 Z2000 101),Z3283,(R (R Z6630 u44 44) u108 108)⟩,⟨⟨(R Z906 u2 2),(R Z7648 u98 98),(R Z906 u2 2),(R Z906 u2 2)⟩,Z2449,Z3691,(R (R Z6955 u70 70) u82 82)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7825 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u37 (R u21 Z2710 21) 37),Z5541,(R Z7068 u82 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u121 Z2944 121),(R Z6084 u70 70),(R (R Z7213 u74 74) u82 82)⟩⟩,⟨⟨⟨Z676,(R Z7464 u104 104),Z676,Z676⟩,Z2214,Z3373,(R (R (R Z6894 u44 44) u70 70) u108 108)⟩,⟨⟨(R u21 Z1051 21),Z7678,(R u21 Z1051 21),(R u21 Z1051 21)⟩,Z2554,Z3817,(R (R Z6996 u70 70) u98 98)⟩,⟨(R u91 Z1393 91),Z2777,(R Z5748 u120 120),(R Z7092 u82 82)⟩,⟨(R (R Z1817 u67 67) u97 97),(R u121 (R u91 Z3038 91) 121),(R Z6188 u74 74),(R (R Z7268 u74 74) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R Z326 u5 5),Z7334,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3201,(R Z6354 u82 82)⟩,⟨⟨Z755,(R (R (R Z7523 u82 82) u98 98) u104 104),Z755,Z755⟩,Z2342,Z3510,(R Z6920 u70 70)⟩,⟨⟨(R u21 Z1163 21),(R (R Z7776 u44 44) u108 108),(R u21 Z1163 21),(R u21 Z1163 21)⟩,Z2646,Z5151,(R (R (R Z7017 u44 44) u70 70) u108 108)⟩,⟨(R u94 Z1546 94),Z2862,(R Z5853 u120 120),(R Z7151 u104 104)⟩⟩,⟨⟨⟨(R u8 Z373 8),(R (R Z7379 u44 44) u108 108),(R u8 Z373 8),(R u8 Z373 8)⟩,(R u37 Z1962 37),Z3268,(R Z6464 u104 104)⟩,⟨⟨Z809,(R (R (R Z7551 u44 44) u82 82) u108 108),Z809,Z809⟩,Z2415,Z3637,(R Z6940 u70 70)⟩,⟨⟨(R u8 Z1221 8),(R Z7807 u104 104),(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2665,(R Z5408 u120 120),(R Z7036 u70 70)⟩,⟨Z1631,(R u57 Z2929 57),(R Z6054 u70 70),(R Z7186 u74 74)⟩⟩,⟨⟨⟨Z634,Z7430,Z634,Z634⟩,Z2032,(R Z3312 u120 120),Z6674⟩,⟨⟨(R u91 Z980 91),Z7655,(R u91 Z980 91),(R u91 Z980 91)⟩,Z2464,Z3746,(R (R Z6972 u70 70) u98 98)⟩,⟨⟨(R u94 Z1346 94),Z7836,(R u94 Z1346 94),(R u94 Z1346 94)⟩,(R u101 Z2729 101),Z5611,(R (R Z7075 u44 44) u108 108)⟩,⟨Z1726,(R u121 Z2973 121),(R Z6096 u70 70),(R (R (R Z7231 u44 44) u74 74) u108 108)⟩⟩,⟨⟨⟨Z684,(R (R Z7469 u44 44) u108 108),Z684,Z684⟩,Z2276,Z3380,(R Z6899 u70 70)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z7736 u98 98),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2578,Z3823,(R (R Z7000 u70 70) u98 98)⟩,⟨(R u91 Z1422 91),Z2798,Z5752,(R (R Z7111 u44 44) u108 108)⟩,⟨Z1824,Z3096,(R Z6218 u74 74),(R (R (R Z7273 u44 44) u74 74) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z101 1),(R Z7292 u74 74),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u37 Z1875 37),(R u57 Z3112 57),(R Z6254 u98 98)⟩,⟨⟨(R u94 Z707 94),Z7477,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u37 Z2291 37),Z3437,(R (R Z6905 u70 70) u74 74)⟩,⟨⟨(R u21 Z1101 21),(R (R Z7744 u98 98) u104 104),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2594,Z3854,(R Z7005 u70 70)⟩,⟨(R u91 Z1429 91),Z2804,Z5776,(R Z7133 u98 98)⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R Z7353 u98 98),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,(R u37 Z1910 37),Z3245,(R (R (R Z6374 u44 44) u82 82) u108 108)⟩,⟨⟨Z761,(R (R (R (R Z7539 u44 44) u82 82) u104 104) u108 108),Z761,Z761⟩,Z2355,Z3524,(R Z6926 u70 70)⟩,⟨⟨Z1183,Z7789,Z1183,Z1183⟩,Z2652,Z5317,(R Z7022 u70 70)⟩,⟨(R u94 Z1552 94),Z2868,(R Z5869 u120 120),(R (R Z7156 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u27 Z518 27),(R (R Z7401 u82 82) u98 98),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u37 Z1973 37),Z3275,(R (R (R Z6544 u44 44) u98 98) u108 108)⟩,⟨⟨(R Z827 u72 72),(R Z7562 u82 82),(R Z827 u72 72),(R Z827 u72 72)⟩,Z2435,Z3661,(R (R Z6947 u70 70) u82 82)⟩,⟨⟨(R (R Z1250 u72 72) u120 120),(R Z7813 u104 104),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2688,(R Z5469 u120 120),(R (R Z7045 u74 74) u104 104)⟩,⟨(R u94 Z1644 94),(R u121 Z2934 121),(R (R Z6069 u70 70) u104 104),(R Z7196 u74 74)⟩⟩,⟨⟨⟨(R (R Z666 u69 69) u73 73),(R Z7448 u98 98),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z2126,Z3319,(R Z6885 u70 70)⟩,⟨⟨Z1004,(R Z7665 u104 104),Z1004,Z1004⟩,(R Z2485 u104 104),Z3756,(R Z6977 u70 70)⟩,⟨(R u91 Z1381 91),Z2758,Z5711,Z7080⟩,⟨Z1765,(R u121 Z2980 121),(R Z6137 u104 104),(R (R Z7251 u74 74) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z182 66) 68),Z7301,(R u68 (R u66 Z182 66) 68),(R u68 (R u66 Z182 66) 68)⟩,(R u37 (R Z1888 u5 5) 37),Z3158,(R Z6294 u82 82)⟩,⟨⟨Z728,Z7488,Z728,Z728⟩,(R u101 Z2311 101),Z3446,(R (R (R (R Z6910 u44 44) u70 70) u74 74) u108 108)⟩,⟨⟨Z1108,(R (R (R Z7751 u44 44) u98 98) u108 108),Z1108,Z1108⟩,Z2630,Z3868,(R (R Z7010 u70 70) u104 104)⟩,⟨(R u21 Z1467 21),Z2830,(R Z5798 u120 120),(R (R Z7138 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u8 Z357 8),(R Z7358 u98 98),(R u8 Z357 8),(R u8 Z357 8)⟩,(R u37 Z1914 37),Z3258,(R Z6384 u82 82)⟩,⟨⟨Z773,(R (R Z7543 u82 82) u104 104),Z773,Z773⟩,Z2378,Z3578,(R Z6931 u70 70)⟩,⟨⟨(R Z1196 u85 85),(R (R (R Z7799 u44 44) u104 104) u108 108),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2658,Z5379,(R Z7027 u70 70)⟩,⟨(R u91 Z1585 91),Z2872,(R Z6030 u70 70),Z7167⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),(R Z7406 u82 82),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u101 Z1997 101),Z3280,(R (R (R Z6604 u44 44) u104 104) u108 108)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z7644 u98 98) u104 104),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z2443,Z3670,(R (R (R (R Z6952 u44 44) u70 70) u82 82) u108 108)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7820 u44 44) u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2699 u120 120),(R Z5495 u120 120),(R Z7060 u104 104)⟩,⟨Z1649,(R u121 Z2940 121),(R (R (R Z6074 u44 44) u70 70) u108 108),(R (R (R Z7207 u74 74) u82 82) u104 104)⟩⟩,⟨⟨⟨Z672,(R (R (R Z7461 u44 44) u104 104) u108 108),Z672,Z672⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),Z3327,(R (R Z6891 u70 70) u98 98)⟩,⟨⟨(R u68 Z1032 68),(R (R Z7670 u44 44) u108 108),(R u68 Z1032 68),(R u68 Z1032 68)⟩,(R u121 Z2516 121),Z3811,(R (R (R Z6993 u70 70) u98 98) u104 104)⟩,⟨(R u91 Z1387 91),Z2774,Z5736,(R (R (R Z7088 u44 44) u82 82) u108 108)⟩,⟨(R (R Z1813 u67 67) u97 97),(R u57 (R u27 Z3014 27) 57),(R (R Z6178 u74 74) u82 82),(R (R (R (R Z7265 u44 44) u74 74) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7314 u82 82),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u101 Z1895 101),Z3198,(R Z6318 u104 104)⟩,⟨⟨Z752,(R Z7506 u82 82),Z752,Z752⟩,Z2333,Z3491,(R (R Z6915 u70 70) u74 74)⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R Z7770 u104 104),(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,Z2642,Z5078,(R (R Z7014 u70 70) u104 104)⟩,⟨(R u94 Z1529 94),(R Z2857 u120 120),Z5850,(R Z7147 u104 104)⟩⟩,⟨⟨⟨(R u8 Z367 8),(R Z7371 u104 104),(R u8 Z367 8),(R u8 Z367 8)⟩,(R u37 Z1959 37),Z3265,(R Z6394 u82 82)⟩,⟨⟨(R u8 Z785 8),(R (R (R Z7548 u44 44) u82 82) u108 108),(R u8 Z785 8),(R u8 Z785 8)⟩,Z2403,Z3632,(R Z6937 u70 70)⟩,⟨⟨Z1201,(R Z7803 u104 104),Z1201,Z1201⟩,Z2662,Z5403,(R Z7032 u70 70)⟩,⟨(R u91 Z1597 91),Z2877,(R Z6040 u70 70),(R (R Z7180 u74 74) u104 104)⟩⟩,⟨⟨⟨(R u68 Z608 68),(R Z7426 u104 104),(R u68 Z608 68),(R u68 Z608 68)⟩,(R u8 Z2021 8),Z3284,(R (R Z6638 u44 44) u108 108)⟩,⟨⟨(R Z908 u2 2),(R Z7649 u98 98),(R Z908 u2 2),(R Z908 u2 2)⟩,Z2450,Z3694,(R (R Z6956 u70 70) u82 82)⟩,⟨⟨Z1321,(R (R Z7826 u44 44) u108 108),Z1321,Z1321⟩,(R u37 Z2714 37),Z5569,Z7070⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u121 Z2945 121),(R Z6086 u70 70),(R (R Z7228 u74 74) u98 98)⟩⟩,⟨⟨⟨Z678,(R Z7466 u104 104),Z678,Z678⟩,(R Z2217 u108 108),Z3375,(R Z6895 u70 70)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z7683,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,Z2557,Z3818,(R (R Z6997 u70 70) u98 98)⟩,⟨(R u27 Z1396 27),Z2778,(R Z5749 u120 120),(R Z7108 u98 98)⟩,⟨Z1818,(R u121 (R u91 Z3040 91) 121),(R (R Z6194 u74 74) u98 98),(R (R Z7269 u74 74) u104 104)⟩⟩⟩,⟨⟨⟨⟨Z346,(R Z7335 u104 104),Z346,Z346⟩,(R u37 Z1906 37),(R u94 Z3204 94),(R (R Z6362 u82 82) u98 98)⟩,⟨⟨Z757,(R (R (R (R Z7524 u44 44) u82 82) u98 98) u108 108),Z757,Z757⟩,Z2350,Z3512,(R (R Z6922 u70 70) u98 98)⟩,⟨⟨(R u21 Z1164 21),(R (R Z7777 u44 44) u108 108),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2647,Z5154,(R (R (R Z7018 u44 44) u70 70) u108 108)⟩,⟨(R u94 Z1548 94),Z2863,Z5854,(R (R Z7152 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z7380 u44 44) u108 108),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u37 Z1969 37),Z3269,Z6474⟩,⟨⟨Z810,(R Z7552 u82 82),Z810,Z810⟩,Z2421,Z3639,(R Z6941 u70 70)⟩,⟨⟨Z1228,(R Z7808 u104 104),Z1228,Z1228⟩,Z2666,Z5409,(R Z7038 u74 74)⟩,⟨(R u94 Z1634 94),(R u121 Z2930 121),(R Z6056 u70 70),(R (R Z7188 u74 74) u82 82)⟩⟩,⟨⟨⟨Z637,Z7432,Z637,Z637⟩,Z2086,(R Z3314 u120 120),Z6676⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R (R Z7660 u44 44) u104 104) u108 108),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,Z2465,Z3749,(R Z6973 u70 70)⟩,⟨⟨(R (R Z1357 u74 74) u82 82),Z7838,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,(R u101 Z2732 101),Z5618,Z7076⟩,⟨Z1733,(R u121 Z2974 121),Z6110,(R Z7232 u74 74)⟩⟩,⟨⟨⟨Z686,(R (R Z7470 u44 44) u108 108),Z686,Z686⟩,(R u37 Z2278 37),Z3382,(R Z6900 u70 70)⟩,⟨⟨Z1095,(R Z7737 u98 98),Z1095,Z1095⟩,(R (R Z2590 u82 82) u98 98),Z3824,(R (R Z7001 u70 70) u104 104)⟩,⟨(R u91 Z1423 91),(R Z2800 u120 120),Z5755,Z7112⟩,⟨Z1830,Z3100,(R Z6220 u74 74),(R (R (R Z7275 u44 44) u74 74) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16449 ok16449)
