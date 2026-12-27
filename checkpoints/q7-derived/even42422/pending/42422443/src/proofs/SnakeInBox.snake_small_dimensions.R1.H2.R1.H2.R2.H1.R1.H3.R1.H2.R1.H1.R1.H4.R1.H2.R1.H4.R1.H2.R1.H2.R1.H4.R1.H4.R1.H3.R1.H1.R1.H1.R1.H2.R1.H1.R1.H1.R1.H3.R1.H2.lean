import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s17743 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7305757406889440149516) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 129755660517446) (lf 92919941079177) (lf 92919941079177)) (lf 1117015867118911640) (lf 3522875)) (node (node (lf 1155085) (lf 107762474844186) (lf 1155085) (lf 1155085)) (lf 132504104607913) (lf 15504007331) (lf 3309933)) (node (node (lf 1269787) (lf 9445732852826087604256) (lf 1269787) (lf 1269787)) (lf 9298023808194401697964) (lf 2056437) (lf 125357748158536)) (node (node (lf 8191075032088930599054) (lf 140751448047696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 13490495625) (lf 141304358969585) (lf 8191047997842755108872))) (node (node (node (lf 1089541) (lf 140746884644876) (lf 1089541) (lf 1089541)) (node (lf 59927477755949) (lf 130856648556636) (lf 59927477755949) (lf 59927477755949)) (lf 12839492374438441861148) (lf 3227975)) (node (node (lf 95668115988614) (lf 103364428267546) (lf 95668115988614) (lf 95668115988614)) (lf 1396149973103722518) (lf 1062975421309026468) (lf 3473785)) (node (node (lf 51131384569883) (lf 7305703376888051138596) (lf 51131384569883) (lf 51131384569883)) (lf 12819325103) (lf 16980549861) (lf 16644964472)) (node (node (lf 864779649745649816) (lf 107763951239216) (lf 864779649745649816) (lf 864779649745649816)) (lf 184724396580936) (lf 3326217) (lf 8781496930589865377800))) (node (node (node (lf 13221798021) (lf 8707601871202370748430) (lf 13221798021) (lf 13221798021)) (lf 130304812884109) (lf 12913288357932669026334) (lf 3490133)) (node (node (lf 2080579607) (lf 129752707727386) (lf 2080579607) (lf 2080579607)) (lf 8120639529) (lf 1639378441399517284) (lf 123155503644696)) (node (node (lf 12684894365) (lf 107763951239216) (lf 12684894365) (lf 12684894365)) (lf 141300197728433) (lf 2072701) (lf 9297996777246626889772)) (node (node (lf 99517413499043) (lf 8117450201319434911804) (lf 99517413499043) (lf 99517413499043)) (lf 64327672045637) (lf 3408153) (lf 5682236762817187397644))) (node (node (node (lf 9740061028098481635332) (lf 108861181181966) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1071961176731410574) (lf 15101321377) (lf 3490145)) (node (node (lf 1261038684137005078) (lf 7231970441589584003104) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 137451571470490) (lf 1648378493627318318) (lf 105564793733166)) (node (node (lf 52229017165839) (lf 122058944790596) (lf 52229017165839) (lf 52229017165839)) (lf 125357748953220) (lf 9335178535360133824700) (lf 76974940848136)) (node (node (lf 11342766215) (lf 8191345268403510935620) (lf 11342766215) (lf 11342766215)) (lf 14967038163) (lf 3408169) (lf 90169349013516)))) (node (node (node (node (lf 155655) (lf 7674728317161321299980) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 8191345275000580702288) (lf 101716168319113) (lf 101716168319113)) (lf 6241869851) (lf 3408193)) (node (node (lf 9887652997285959254020) (lf 122056126218266) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1080969475564880044) (lf 55531981545509) (lf 3309935)) (node (node (lf 102815008792731) (lf 96768029491236) (lf 102815008792731) (lf 102815008792731)) (lf 4362592303) (lf 1859795) (lf 123159530176596)) (node (node (lf 8191210140077751713934) (lf 130856648556636) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1486246157188874250) (lf 141304224555201) (lf 90169080578056))) (node (node (node (lf 2483134469) (lf 7231817309306648477710) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 140752387571806) (lf 59926403915789) (lf 59926403915789)) (lf 139103322218653) (lf 3195211)) (node (node (lf 1269907) (lf 8191237158922709663770) (lf 1269907) (lf 1269907)) (lf 1564839) (lf 61029808136231) (lf 3416479)) (node (node (lf 51131384569869) (lf 103365099356196) (lf 51131384569869) (lf 51131384569869)) (lf 35738356162593) (lf 16443416757) (lf 1080987066072563736)) (node (node (lf 1008911880453079192) (lf 8707755012281399296048) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 184724396580936) (lf 3260685) (lf 108860778528776))) (node (node (node (lf 4764803079) (lf 120955809267726) (lf 4764803079) (lf 4764803079)) (lf 26941189316623) (lf 53332690051105) (lf 3473751)) (node (node (lf 5838725143) (lf 96767761055776) (lf 5838725143) (lf 5838725143)) (lf 16711622837) (lf 139104396091621) (lf 95668115193886)) (node (node (lf 121508719763613) (lf 122057602613296) (lf 121508719763613) (lf 121508719763613)) (lf 141300197630113) (lf 70926889361469) (lf 1080989266438029356)) (node (node (lf 6641602578041397330052) (lf 108864268189756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14295916741) (lf 3162395) (lf 8707502790911056789516))) (node (node (node (lf 9740205152083657170948) (lf 129751902421006) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 11215908654132681343016) (lf 123709890896033) (lf 3424613)) (node (node (lf 10805780631) (lf 8191237162221244547104) (lf 10805780631) (lf 10805780631)) (lf 68723570860085) (lf 141303419363537) (lf 105565196386356)) (node (node (lf 88521357615247) (lf 140750642741316) (lf 88521357615247) (lf 88521357615247)) (lf 12027664485213765386246) (lf 14093889002893577273406) (lf 5903597689503081414664)) (node (node (lf 11745419399) (lf 8707863109667572662340) (lf 11745419399) (lf 11745419399)) (lf 16711868629) (lf 3440941) (lf 103363488743436)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8191246158425383026700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828755251310133384) (lf 8707863116264642429008) (lf 828755251310133384) (lf 828755251310133384)) (lf 53332555817045) (lf 3178821)) (node (node (lf 11544002701) (lf 7231916395095520575514) (lf 11544002701) (lf 11544002701)) (lf 1387172460931514421) (lf 13134604257418382426148) (lf 3473779)) (node (node (lf 102265051635858) (lf 114360215797796) (lf 102265051635858) (lf 102265051635858)) (lf 8523341883) (lf 8389566565) (lf 16107962464)) (node (node (lf 35736342749209) (lf 1933420) (lf 35736342749209) (lf 35736342749209)) (lf 1712271) (lf 3162371) (lf 120955406614536))) (node (node (node (lf 1122437) (lf 6051252710184853962766) (lf 1122437) (lf 1122437)) (lf 97318390243469) (lf 138553499295900) (lf 3211601)) (node (node (lf 14295474329) (lf 9445615755937240875034) (lf 14295474329) (lf 14295474329)) (lf 1515577) (lf 130857387704486) (lf 3539327)) (node (node (lf 121506840682651) (lf 108862657576996) (lf 121506840682651) (lf 121506840682651)) (lf 35737953509409) (lf 140754200461496) (lf 1080987066475216926)) (node (node (lf 15235063971) (lf 8707854091473201627184) (lf 15235063971) (lf 15235063971)) (lf 5839167571) (lf 3211535) (lf 120955406614536))) (node (node (node (lf 10134560903) (lf 130851414065166) (lf 10134560903) (lf 10134560903)) (lf 61027123585039) (lf 70925010313297) (lf 3195229)) (node (node (lf 10671546503) (lf 120957017227296) (lf 10671546503) (lf 10671546503)) (lf 16711622825) (lf 131957302001836) (lf 138549740404776)) (node (node (lf 8117414157133615939724) (lf 108864268189756) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 581699) (lf 141304224653533) (lf 5239505895649074839560)) (node (node (lf 8412526040113556504708) (lf 8781641074365243818044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1810645) (lf 3440927) (lf 8117261023746805940236))) (node (node (node (lf 900803497552822404) (lf 6936696432321592819738) (lf 900803497552822404) (lf 900803497552822404)) (lf 97318524526761) (lf 17248821409) (lf 3408231)) (node (node (lf 12416458905) (lf 9445615759235775758368) (lf 12416458905) (lf 12416458905)) (lf 95509714816837451367415836) (lf 141303419347121) (lf 138550545711156)) (node (node (lf 122606352326807) (lf 129755660517446) (lf 122606352326807) (lf 122606352326807)) (lf 44535120453701) (lf 2105473) (lf 7305550239107557474312)) (node (node (lf 26940786663433) (lf 140750642741316) (lf 26940786663433) (lf 26940786663433)) (lf 14295834777) (lf 3309873) (lf 1146892)))) (node (node (node (node (lf 1204359) (lf 8781587004781436207116) (lf 1204359) (lf 1204359)) (node (lf 33538393350181) (lf 8781713142954398154832) (lf 33538393350181) (lf 33538393350181)) (lf 68725987057693) (lf 3293509)) (node (node (lf 1215997189164187654) (lf 8707655920994969059354) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 12685058213) (lf 134706081079461) (lf 3375481)) (node (node (lf 33537319477275) (lf 129753378816036) (lf 33537319477275) (lf 33537319477275)) (lf 12953575611) (lf 16980582645) (lf 16107995236)) (node (node (lf 53330676293657) (lf 7231970450385677025328) (lf 53330676293657) (lf 53330676293657)) (lf 1958111) (lf 3383707) (lf 140746616209416))) (node (node (node (lf 11074117765) (lf 8707583856803861233678) (lf 11074117765) (lf 11074117765)) (lf 130304007577741) (lf 69825498701855) (lf 3375445)) (node (node (lf 954862087519273106) (lf 8781587012478017601562) (lf 954862087519273106) (lf 954862087519273106)) (lf 4362543145) (lf 8255299691) (lf 131954817695755)) (node (node (lf 103914386186381) (lf 130852890460196) (lf 103914386186381) (lf 103914386186381)) (lf 96718788228421268019740704) (lf 8523833403) (lf 6862999537914772619308)) (node (node (lf 55528357437477) (lf 130853695766576) (lf 55528357437477) (lf 55528357437477)) (lf 14430134419) (lf 3326223) (lf 9445732839631948070920))) (node (node (node (lf 11208351879) (lf 103363622961166) (lf 11208351879) (lf 11208351879)) (lf 131404458762415) (lf 12987084341976450695200) (lf 3277151)) (node (node (lf 1253401) (lf 130852622024736) (lf 1253401) (lf 1253401)) (lf 138001528627387) (lf 61030076833839) (lf 16107536428)) (node (node (lf 34636831121435) (lf 130854501072956) (lf 34636831121435) (lf 34636831121435)) (lf 11953868501719538221060) (lf 139104127525053) (lf 7305541231908302716936)) (node (node (lf 6912548903) (lf 140750105870396) (lf 6912548903) (lf 6912548903)) (lf 14832804037) (lf 3326241) (lf 7231844329804901122060))) (node (node (node (lf 900812294652502148) (lf 6493992588950267789338) (lf 900812294652502148) (lf 900812294652502148)) (lf 132503030849705) (lf 7181475939) (lf 3539303)) (node (node (lf 1515673) (lf 114359947362336) (lf 1515673) (lf 1515673)) (lf 139101174472885) (lf 1085498367919390896) (lf 109964048269376)) (node (node (lf 122606218076311) (lf 122059750096976) (lf 122606218076311) (lf 122606218076311)) (lf 13490512069) (lf 70926620958785) (lf 8707502788712033533960)) (node (node (lf 10920724719606218145828) (lf 120959567364166) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1008923978503880856) (lf 3424567) (lf 7231916387398939181068))))) (node (node (node (node (node (lf 90117) (lf 8117414146134136815628) (lf 90117) (lf 90117)) (node (lf 97318121824393) (lf 130855172161606) (lf 97318121824393) (lf 97318121824393)) (lf 6376104027) (lf 3195197)) (node (node (lf 1206980094170578948) (lf 108861986488346) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 864788446912544936) (lf 126459139874978) (lf 3342701)) (node (node (lf 17044376608787) (lf 129753110380576) (lf 17044376608787) (lf 17044376608787)) (lf 9298010295745849426076) (lf 2007267) (lf 16107765832)) (node (node (lf 8191210140627843104918) (lf 122060555403356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14027399305) (lf 141304224751857) (lf 84671522357256))) (node (node (node (lf 872488965) (lf 6051225688587089690638) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 140752253354076) (lf 59926672416781) (lf 59926672416781)) (lf 12839492372788973043740) (lf 3293511)) (node (node (lf 1204243) (lf 8781496940485470027802) (lf 1204243) (lf 1204243)) (lf 1564857) (lf 1099004218327990436) (lf 3539321)) (node (node (lf 33537319477261) (lf 8191147092427720228900) (lf 33537319477261) (lf 33537319477261)) (lf 12819325087) (lf 16980549845) (lf 16913399932)) (node (node (lf 1008894837821505688) (lf 8707746005082144538672) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 184724396580936) (lf 3178765) (lf 7305793433487435923464))) (node (node (node (lf 1105927) (lf 96766553096206) (lf 1105927) (lf 1105927)) (lf 1062952877965025420) (lf 1843297) (lf 3359063)) (node (node (lf 5838675991) (lf 140747824168986) (lf 5838675991) (lf 5838675991)) (lf 8120639513) (lf 1639370194860933164) (lf 16107372568)) (node (node (lf 14832378013) (lf 108863462883376) (lf 14832378013) (lf 14832378013)) (lf 141300197728417) (lf 68727731888189) (lf 8412580083304722071596)) (node (node (lf 95119098552453) (lf 107764756545596) (lf 95119098552453) (lf 95119098552453)) (lf 1531287651155091538) (lf 3424537) (lf 6936615359831718608908))) (node (node (node (lf 9740205143286557491204) (lf 114358739402766) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1071961176664227982) (lf 15101305041) (lf 3514795)) (node (node (lf 1261038683667218440) (lf 8117414157129253093408) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 1548349) (lf 1648386740300103726) (lf 123156980039726)) (node (node (lf 52228882915343) (lf 1605700) (lf 52228882915343) (lf 52228882915343)) (lf 1026937276696404100) (lf 9445872510601273245884) (lf 8707493781512778776584)) (node (node (lf 15503532199) (lf 120959433146436) (lf 15503532199) (lf 15503532199)) (lf 14967038151) (lf 3424553) (lf 7231862344203410636812)))) (node (node (node (node (lf 286727) (lf 8117450174931155845132) (lf 286727) (lf 286727)) (node (lf 101716705222793) (lf 120960238452816) (lf 101716705222793) (lf 101716705222793)) (lf 8255168603) (lf 3440961)) (node (node (lf 94568470126724) (lf 1261594) (lf 94568470126724) (lf 94568470126724)) (lf 1080969475564880040) (lf 64328745918533) (lf 3482023)) (node (node (lf 837756402579759250) (lf 103365099356196) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362592287) (lf 137455329886418) (lf 16107864148)) (node (node (lf 1318945) (lf 1818718) (lf 1318945) (lf 1318945)) (lf 1712327) (lf 141303956250817) (lf 8707601867903835865096))) (node (node (node (lf 4630618117) (lf 8191048001141289992206) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723149) (lf 130857722298476) (lf 59927477723149) (lf 59927477723149)) (lf 138553499295956) (lf 3260747)) (node (node (lf 1728659) (lf 107762474844186) (lf 1728659) (lf 1728659)) (lf 1564823) (lf 1612349146651181094) (lf 3359103)) (node (node (lf 10478164998020239958042) (lf 7305793448880598712356) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 35738221944865) (lf 2039929) (lf 1080950782456741916)) (node (node (lf 1008911880453062808) (lf 114361021104176) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 16174948553) (lf 3293453) (lf 8117504215927661133832))) (node (node (node (lf 1543626759) (lf 122055320911886) (lf 1543626759) (lf 1543626759)) (lf 61027123601455) (lf 70925010329681) (lf 3490135)) (node (node (lf 10671562903) (lf 103364830920736) (lf 10671562903) (lf 10671562903)) (lf 12953526441) (lf 132507057823917) (lf 16107421726)) (node (node (lf 12684861581) (lf 1441840) (lf 12684861581) (lf 12684861581)) (lf 9445602264933595480224) (lf 68726792364093) (lf 9371972904725949218860)) (node (node (lf 8412526040113757855906) (lf 114361826410556) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1745107) (lf 3195163) (lf 5903651734897633214476))) (node (node (node (lf 110512261111941) (lf 130851414065166) (lf 110512261111941) (lf 110512261111941)) (lf 1369121227842879528) (lf 141302345474209) (lf 3457381)) (node (node (lf 1253527) (lf 107762877497376) (lf 1253527) (lf 1253527)) (lf 33539064438813) (lf 141303419363505) (lf 123157382692916)) (node (node (lf 105014166282395) (lf 120959567364166) (lf 105014166282395) (lf 105014166282395)) (lf 12027736542807803314182) (lf 1153061709118554334) (lf 6493893499862860808200)) (node (node (lf 8486285992611741450374) (lf 8781650085962545086532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15101255881) (lf 3408175) (lf 107761535320076)))) (node (node (node (node (lf 1106053) (lf 108861046964236) (lf 1106053) (lf 1106053)) (node (lf 828759099802173576) (lf 129756331606096) (lf 828759099802173576) (lf 828759099802173576)) (lf 68725987057755) (lf 3195205)) (node (node (lf 94568470126724) (lf 8117360110635189665818) (lf 94568470126724) (lf 94568470126724)) (lf 103916265447589) (lf 13134604253569890156580) (lf 3506547)) (node (node (lf 102265185853586) (lf 120957285662756) (lf 102265185853586) (lf 102265185853586)) (lf 4228243487) (lf 8389566549) (lf 136354475212896)) (node (node (lf 53328528793625) (lf 1949806) (lf 53328528793625) (lf 53328528793625)) (lf 1827015) (lf 3195139) (lf 1114120))) (node (node (node (lf 11074084997) (lf 7231844330904412749838) (lf 11074084997) (lf 11074084997)) (lf 130304007577765) (lf 138553297895580) (lf 3244369)) (node (node (lf 14295670941) (lf 108861986488346) (lf 14295670941) (lf 14295670941)) (lf 4362543157) (lf 130857387475110) (lf 3277185)) (node (node (lf 10537361549) (lf 114360215797796) (lf 10537361549) (lf 10537361549)) (lf 70922862469153) (lf 8523849851) (lf 8412490009113151242280)) (node (node (lf 1351717) (lf 8781641067768174051376) (lf 1351717) (lf 1351717)) (lf 6107603027) (lf 3244303) (lf 9445723832432693313544))) (node (node (node (lf 11208302727) (lf 8117360104038119899150) (lf 11208302727) (lf 11208302727)) (lf 11142112670088899641358) (lf 53332555735073) (lf 3277149)) (node (node (lf 14429708439) (lf 122056528871456) (lf 14429708439) (lf 14429708439)) (lf 67624059232283) (lf 138554573168812) (lf 109962706092076)) (node (node (lf 1302559) (lf 120958896275516) (lf 1302559) (lf 1302559)) (lf 1613893) (lf 141304224653501) (lf 5682227753418909384712)) (node (node (lf 8412526040113757855876) (lf 122058407919676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1745093) (lf 3178785) (lf 84671790792716))) (node (node (node (lf 900812293645844612) (lf 7231844337501482516506) (lf 900812293645844612) (lf 900812293645844612)) (lf 106114751783085) (lf 141302345375905) (lf 3424615)) (node (node (lf 1319065) (lf 108862389141536) (lf 1319065) (lf 1319065)) (lf 95509714830349899516968988) (lf 132507057660081) (lf 109963645616186)) (node (node (lf 105014166282383) (lf 130855172161606) (lf 105014166282383) (lf 105014166282383)) (lf 40136939708425) (lf 70927023841401) (lf 8117206978352254140424)) (node (node (lf 31339370061861) (lf 8781713136357328388164) (lf 31339370061861) (lf 31339370061861)) (lf 16711852185) (lf 3391797) (lf 129751768203276)))) (node (node (node (node (lf 1335431) (lf 120955675049996) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 122060555403356) (lf 26941055082509) (lf 26941055082509)) (lf 68725718556701) (lf 3342661)) (node (node (lf 1215997190170861578) (lf 7231970438291049119770) (lf 1215997190170861578) (lf 1215997190170861578)) (lf 16443154597) (lf 130307497435301) (lf 3408249)) (node (node (lf 51129505521691) (lf 130852890460196) (lf 51129505521691) (lf 51129505521691)) (lf 12953575599) (lf 16712114405) (lf 136354743648356)) (node (node (lf 10625756950164884652056) (lf 103365904662576) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1826959) (lf 3178761) (lf 7231916385199915925512))) (node (node (node (lf 13221601413) (lf 7305649321597894688782) (lf 13221601413) (lf 13221601413)) (lf 103915460010125) (lf 52232909938719) (lf 3391829)) (node (node (lf 954862087250788484) (lf 120956614574106) (lf 954862087250788484) (lf 954862087250788484)) (lf 4362543129) (lf 1941613) (lf 131955623100427)) (node (node (lf 121506572230797) (lf 140748495257636) (lf 121506572230797) (lf 121506572230797)) (lf 106115691323553) (lf 17114833147) (lf 7084360466799689891884)) (node (node (lf 55528894308389) (lf 140749300564016) (lf 55528894308389) (lf 55528894308389)) (lf 117661972979858) (lf 3358995) (lf 129751499767816))) (node (node (node (lf 13356032135) (lf 8781496933888400261134) (lf 13356032135) (lf 13356032135)) (lf 131403519221903) (lf 12987084341976450596896) (lf 3318163)) (node (node (lf 18143619768329) (lf 7231916398394055458848) (lf 18143619768329) (lf 18143619768329)) (lf 138001528610971) (lf 69826438324271) (lf 139649520484396)) (node (node (lf 52229017165851) (lf 108864805060676) (lf 52229017165851) (lf 52229017165851)) (lf 11953940559313576148996) (lf 9445872513900345131228) (lf 7674476113383164837896)) (node (node (lf 6912598055) (lf 8117459212916736180292) (lf 6912598055) (lf 6912598055)) (lf 1761367) (lf 3359011) (lf 7674566187574735667212))) (node (node (node (lf 106507) (lf 8117306067439661121562) (lf 106507) (lf 106507)) (lf 132504104607919) (lf 7181492323) (lf 3178861)) (node (node (lf 10805780617) (lf 120957017227296) (lf 10805780617) (lf 10805780617)) (lf 106115557073053) (lf 9445818464107209818288) (lf 123158187999296)) (node (node (lf 105014032031887) (lf 1704016) (lf 105014032031887) (lf 105014032031887)) (lf 13490512009) (lf 14167680482238421270592) (lf 8781289765007005958152)) (node (node (lf 10920724715757726105608) (lf 122059079008326) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1117015867253227672) (lf 3473719) (lf 8117360102938608271372))))) (node (node (node (node (node (lf 155653) (lf 103363488743436) (lf 155653) (lf 155653)) (node (lf 101716705222821) (lf 140750776959046) (lf 101716705222821) (lf 101716705222821)) (lf 6241869907) (lf 3309885)) (node (node (lf 1206988890263601156) (lf 114359544709146) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 8855301943827497320616) (lf 1876069) (lf 3162479)) (node (node (lf 85232590831888008332066826) (lf 130852622024736) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 9298023808193998979228) (lf 2007251) (lf 138551887888456)) (node (node (lf 8191210140627843104910) (lf 1802332) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 936859236700815496) (lf 141304224751841) (lf 87970057289736))) (node (node (node (lf 2483101701) (lf 84671925010446) (lf 2483101701) (lf 2483101701)) (node (lf 33538124849165) (lf 129757271130206) (lf 33538124849165) (lf 33538124849165)) (lf 12839492374438441811996) (lf 3342663)) (node (node (lf 1234031379621265427) (lf 7305793443383040573466) (lf 1234031379621265427) (lf 1234031379621265427)) (lf 1515687) (lf 1099008066820014244) (lf 3187075)) (node (node (lf 51129505521677) (lf 8781442902787499622436) (lf 51129505521677) (lf 51129505521677)) (lf 12819226783) (lf 16980549813) (lf 17047617662)) (node (node (lf 8265006124671624773784) (lf 8781532981377116962864) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 22549241928) (lf 3195149) (lf 8117450172732132589576))) (node (node (node (lf 1006706695) (lf 103363622961166) (lf 1006706695) (lf 1006706695)) (lf 8707709976289488437388) (lf 53332690051153) (lf 3408215)) (node (node (lf 2080563219) (lf 6493992592248802672672) (lf 2080563219) (lf 2080563219)) (lf 12953526453) (lf 1639378441399517228) (lf 138548666662936)) (node (node (lf 103914654638221) (lf 114361021104176) (lf 103914654638221) (lf 103914654638221)) (lf 106115288670369) (lf 70926889492573) (lf 9298023798844391161900)) (node (node (lf 125905692598437) (lf 8781532987974186729532) (lf 125905692598437) (lf 125905692598437)) (lf 1531287650685304900) (lf 3490073) (lf 8117206980551277395980))) (node (node (node (lf 9740205152082650513412) (lf 120955809267726) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1450033) (lf 17248821469) (lf 3375461)) (node (node (lf 10330428900450345598984) (lf 103364830920736) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35738222026805) (lf 141303419363565) (lf 138550143057966)) (node (node (lf 86441664369572614550798358) (lf 129755526299716) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 125358554259588) (lf 70927023726687) (lf 8781280757807751200776)) (node (node (lf 11745419427) (lf 8707854102468317904964) (lf 11745419427) (lf 11745419427)) (lf 14967038103) (lf 3457321) (lf 8117306059743079727116)))) (node (node (node (node (lf 548871) (lf 107761535320076) (lf 548871) (lf 548871)) (node (lf 828759099802173604) (lf 8781641085360360095824) (lf 828759099802173604) (lf 828759099802173604)) (lf 6376087579) (lf 3506497)) (node (node (lf 10470137988) (lf 129752707727386) (lf 10470137988) (lf 10470137988)) (lf 1080969475564863656) (lf 59930162274341) (lf 3359091)) (node (node (lf 86871888846994) (lf 107763145932836) (lf 86871888846994) (lf 86871888846994)) (lf 8523358271) (lf 8121131093) (lf 138552693194836)) (node (node (lf 18144022470681) (lf 129757271130206) (lf 18144022470681) (lf 18144022470681)) (lf 1827025) (lf 9482770504547611443392) (lf 103363220307976))) (node (node (node (lf 4630814725) (lf 84671925010446) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865974057410596) (lf 140753327095916) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 123160135106716) (lf 3342667)) (node (node (lf 10403111059) (lf 8707745992987516633114) (lf 10403111059) (lf 10403111059)) (lf 1368215) (lf 1612345298024710182) (lf 3383707)) (node (node (lf 10805813403) (lf 8117450188125295378468) (lf 10805813403) (lf 10805813403)) (lf 70922862567473) (lf 1693423836756607032) (lf 1080959578684112926)) (node (node (lf 1306097770557636643) (lf 8191345257408394657840) (lf 1306097770557636643) (lf 1306097770557636643)) (lf 132506252353737) (lf 3326221) (lf 114358336749576))) (node (node (node (lf 4764852231) (lf 1163278) (lf 4764852231) (lf 4764852231)) (lf 61026184060943) (lf 53332689952801) (lf 3539287)) (node (node (lf 10671546515) (lf 107762877497376) (lf 10671546515) (lf 10671546515)) (lf 16711688377) (lf 138554573168868) (lf 109962437656616)) (node (node (lf 14832345229) (lf 129754184122416) (lf 14832345229) (lf 14832345229)) (lf 9445602263833815416992) (lf 139105067180253) (lf 1080987068756918336)) (node (node (lf 8412490009117514285188) (lf 8191345264005464424508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14832804051) (lf 3277083) (lf 6936669403027247153164))) (node (node (node (lf 110512261243017) (lf 140747018862606) (lf 110512261243017) (lf 110512261243017)) (lf 1369129474381430828) (lf 17248821457) (lf 3539301)) (node (node (lf 10268893321) (lf 8707745996286051516448) (lf 10268893321) (lf 10268893321)) (lf 35738221977645) (lf 132507191877809) (lf 16107601972)) (node (node (lf 122606352326811) (lf 122059079008326) (lf 122606352326811) (lf 122606352326811)) (lf 12027736550504384708614) (lf 1153061708313116862) (lf 6936615357632695353352)) (node (node (lf 1384489) (lf 129755526299716) (lf 1384489) (lf 1384489)) (lf 15101255833) (lf 3178801) (lf 108861046964236)))) (node (node (node (node (lf 1204357) (lf 8117504218126684389388) (lf 1204357) (lf 1204357)) (node (lf 828759099802157192) (lf 130855843250256) (lf 828759099802157192) (lf 828759099802157192)) (lf 51133398294557) (lf 3227973)) (node (node (lf 1171471) (lf 8191147086930162090010) (lf 1171471) (lf 1171471)) (lf 12685090997) (lf 130307497681061) (lf 3539315)) (node (node (lf 1286173) (lf 122056797306916) (lf 1286173) (lf 1286173)) (lf 8523341871) (lf 7852564565) (lf 138553498501216)) (node (node (lf 35736342732825) (lf 2097280) (lf 35736342732825) (lf 35736342732825)) (lf 1958087) (lf 3252619) (lf 129751499767816))) (node (node (node (lf 13221568645) (lf 8191075022739054264334) (lf 13221568645) (lf 13221568645)) (lf 103915728511117) (lf 1826911) (lf 3293521)) (node (node (lf 810733705035399300) (lf 8117504225823265783834) (lf 810733705035399300) (lf 810733705035399300)) (lf 3825639465) (lf 7449976939) (lf 1966091)) (node (node (lf 12684861595) (lf 120957285662756) (lf 12684861595) (lf 12684861595)) (lf 96718788228421268288241712) (lf 8389615723) (lf 7822203208151649861676)) (node (node (lf 24741763391523) (lf 122057602613296) (lf 24741763391523) (lf 24741763391523)) (lf 5704933395) (lf 3260687) (lf 122054918258696))) (node (node (node (lf 13355786375) (lf 96766553096206) (lf 13355786375) (lf 13355786375)) (lf 97318524477583) (lf 70925010313249) (lf 3342685)) (node (node (lf 14429642887) (lf 1310752) (lf 14429642887) (lf 14429642887)) (lf 1414197357364871227) (lf 138554371768492) (lf 123156845821996)) (node (node (lf 18144022454295) (lf 1540156) (lf 18144022454295) (lf 18144022454295)) (lf 55531042054213) (lf 141304224522429) (lf 76974940848136)) (node (node (lf 2751782947) (lf 129754989428796) (lf 2751782947) (lf 2751782947)) (lf 2007253) (lf 3211553) (lf 87970325725196))) (node (node (node (lf 7379454317793297612932) (lf 8117288053041151606810) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 132503030849709) (lf 9445746397716005126304) (lf 3457383)) (node (node (lf 12416393353) (lf 8117504229121800667168) (lf 12416393353) (lf 12416393353)) (lf 139101174472891) (lf 141303419117745) (lf 16107651130)) (node (node (lf 122606352326799) (lf 140750776959046) (lf 122606352326799) (lf 122606352326799)) (lf 44535120453641) (lf 70927023841377) (lf 8190993954647226564616)) (node (node (lf 26940786647049) (lf 114362497499206) (lf 26940786647049) (lf 26940786647049)) (lf 16711950537) (lf 3359031) (lf 130851279847436)))) (node (node (node (node (lf 1335443) (lf 129751768203276) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 9445732885811436437596) (lf 59926672416805) (lf 59926672416805)) (lf 12839492374438441861204) (lf 3162439)) (node (node (lf 9961448981879698046982) (lf 7305757414586021543962) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 1098981675520925860) (lf 134705543946405) (lf 3424633)) (node (node (lf 33537051025421) (lf 140748495257636) (lf 33537051025421) (lf 33537051025421)) (lf 12953575583) (lf 16712114389) (lf 138553766936676)) (node (node (lf 10625756967207516225564) (lf 8117450194722365145136) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1958031) (lf 3211529) (lf 96766150443016))) (node (node (node (lf 1351813) (lf 8191093037137563779086) (lf 1351813) (lf 1351813)) (lf 130304812884133) (lf 69825364451359) (lf 3424597)) (node (node (lf 954862087519223940) (lf 8781641055673546145818) (lf 954862087519223940) (lf 954862087519223940)) (lf 8120705081) (lf 59930565189677) (lf 131956428505099)) (node (node (lf 121508719730843) (lf 8781713118765142343716) (lf 121508719730843) (lf 121508719730843)) (lf 141300197744801) (lf 16980598971) (lf 9297969755648862617644)) (node (node (lf 88255274378863047984037892) (lf 8781713125362212110384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1744981) (lf 3391763) (lf 130851011411976))) (node (node (node (lf 1122313) (lf 8191237152325639897102) (lf 1122313) (lf 1122313)) (lf 855780697969049742) (lf 15101321437) (lf 3342687)) (node (node (lf 31338296188937) (lf 96767761055776) (lf 31338296188937) (lf 31338296188937)) (lf 104466222637210) (lf 69826438291503) (lf 98967723868206)) (node (node (lf 18144022421519) (lf 114362363281476) (lf 18144022421519) (lf 18144022421519)) (lf 11953940565910645915652) (lf 9445872513900345000124) (lf 8117197971152999383048)) (node (node (lf 11342766243) (lf 108864805060676) (lf 11342766243) (lf 11342766243)) (lf 52232641470535) (lf 3227941) (lf 8117288045344570212364))) (node (node (node (lf 122891) (lf 96767358402586) (lf 122891) (lf 122891)) (lf 106114751766697) (lf 15504023779) (lf 3195245)) (node (node (lf 12416458905) (lf 9445723845626832846880) (lf 12416458905) (lf 12416458905)) (lf 139101174472861) (lf 811091) (lf 16107700288)) (node (node (lf 122606218076303) (lf 129756331606096) (lf 122606218076303) (lf 122606218076303)) (lf 14027399365) (lf 141304359002337) (lf 84671522357256)) (node (node (lf 10920724719606218145800) (lf 8781650087062056714310) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1117010369560772760) (lf 3506487) (lf 96766418878476))))) (node (node (node (node (node (lf 90119) (lf 7305793435686459179020) (lf 90119) (lf 90119)) (node (lf 97318121808009) (lf 9445804931310846591046) (lf 97318121808009) (lf 97318121808009)) (lf 8255152219) (lf 3350935)) (node (node (lf 1206988891270258698) (lf 120956614574106) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 1080961229026328744) (lf 59930162520133) (lf 3285391)) (node (node (lf 85232590957989897477251082) (lf 140748226822176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 4362592315) (lf 2056419) (lf 139651399532616)) (node (node (lf 8191210140627843072142) (lf 129757136912476) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 876635) (lf 141304224751809) (lf 90169080578056))) (node (node (node (lf 4630585349) (lf 6936669404126758780942) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723173) (lf 130856782774366) (lf 59927477723173) (lf 59927477723173)) (lf 139103322218709) (lf 3162443)) (node (node (lf 1237139) (lf 8117450182627737239578) (lf 1237139) (lf 1237139)) (lf 1515671) (lf 61029808365639) (lf 3219847)) (node (node (lf 51131384602653) (lf 7231970443788607258660) (lf 51131384602653) (lf 51131384602653)) (lf 1581121) (lf 16443547861) (lf 138555109113976)) (node (node (lf 1008911880453079196) (lf 108863462883376) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 22549364817) (lf 3244301) (lf 107761266884616))) (node (node (node (lf 2617319431) (lf 107761669537806) (lf 2617319431) (lf 2617319431)) (lf 1433647) (lf 70925010329693) (lf 3424599)) (node (node (lf 5838659603) (lf 90170691190816) (lf 5838659603) (lf 5838659603)) (lf 12416622745) (lf 1639378441399468076) (lf 138548935098396)) (node (node (lf 121506840682637) (lf 120958090969136) (lf 121506840682637) (lf 121506840682637)) (lf 141300197695649) (lf 70926889492541) (lf 8486529189186280128556)) (node (node (lf 125906229469349) (lf 8117459208518689669180) (lf 125906229469349) (lf 125906229469349)) (lf 14832804051) (lf 3522841) (lf 78074720927756))) (node (node (node (lf 9740205152083657170950) (lf 8707854072781503954958) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 26941189365801) (lf 15101304993) (lf 3391845)) (node (node (lf 1261038684137005064) (lf 8117450185926272122912) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 68723839311931) (lf 132507192107185) (lf 139649654702126)) (node (node (lf 88521357615255) (lf 130855037943876) (lf 88521357615255) (lf 88521357615255)) (lf 1630279) (lf 14093889002893577404478) (lf 5682236760618164142088)) (node (node (lf 15503515811) (lf 122058944790596) (lf 15503515811) (lf 15503515811)) (lf 999917328870719638) (lf 3506473) (lf 96766418878476)))) (node (node (node (node (lf 548883) (lf 8781532961585907662860) (lf 548883) (lf 548883)) (node (lf 792726454291169416) (lf 122059750096976) (lf 792726454291169416) (lf 792726454291169416)) (lf 1810525) (lf 3547567)) (node (node (lf 11543879812) (lf 130852219371546) (lf 11543879812) (lf 11543879812)) (lf 1482805) (lf 64328208785445) (lf 3391859)) (node (node (lf 102265185861787) (lf 108862657576996) (lf 102265185861787) (lf 102265185861787)) (lf 4228341807) (lf 8121131061) (lf 16107880534)) (node (node (lf 53328528793629) (lf 130856782774366) (lf 53328528793629) (lf 53328528793629)) (lf 1958097) (lf 9482761497348356702400) (lf 107761266884616))) (node (node (node (lf 9463472261) (lf 8707556835206096961550) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 140753461313646) (lf 103915728511141) (lf 103915728511141)) (lf 1135030266232471708) (lf 3178833)) (node (node (lf 12147990681) (lf 8781532969282489057306) (lf 12147990681) (lf 12147990681)) (lf 104465954029718) (lf 130857387704518) (lf 3441023)) (node (node (lf 103914654638235) (lf 8781532974780047196196) (lf 103914654638235) (lf 103914654638235)) (lf 70922862567457) (lf 206716307144760) (lf 8412724190796216795166)) (node (node (lf 11208532131) (lf 120958090969136) (lf 11208532131) (lf 11208532131)) (lf 131956429430984) (lf 3162383) (lf 8191345235418162102280))) (node (node (node (lf 9597689991) (lf 129751902421006) (lf 9597689991) (lf 9597689991)) (lf 61026049777679) (lf 70925010329633) (lf 3178845)) (node (node (lf 14429642899) (lf 108862389141536) (lf 14429642899) (lf 14429642899)) (lf 12416524441) (lf 1135039063399366828) (lf 16107503656)) (node (node (lf 14832607389) (lf 107764756545596) (lf 14832607389) (lf 14832607389)) (lf 565315) (lf 139105067049149) (lf 1144046262049292388)) (node (node (lf 8412526037914533249156) (lf 120958896275516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14832804037) (lf 3375389) (lf 7674539165976971395084))) (node (node (node (lf 756688309476966532) (lf 87971265249306) (lf 756688309476966532) (lf 756688309476966532)) (lf 1369129474381414440) (lf 15101206689) (lf 3359079)) (node (node (lf 10805780617) (lf 8781532972581023940640) (lf 10805780617) (lf 10805780617)) (lf 68723839311925) (lf 141303419347153) (lf 136351522422836)) (node (node (lf 88521357582479) (lf 1622086) (lf 88521357582479) (lf 88521357582479)) (lf 1646665) (lf 1148555359906676926) (lf 7231763262812585050120)) (node (node (lf 26940786663461) (lf 130855037943876) (lf 26940786663461) (lf 26940786663461)) (lf 15101239497) (lf 3211569) (lf 120955675049996)))) (node (node (node (node (lf 1335429) (lf 114358605185036) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 140751448047696) (lf 1417261) (lf 1417261)) (lf 53332555767837) (lf 3260741)) (node (node (lf 1215988393071165446) (lf 96767358402586) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 12416622757) (lf 125909316706469) (lf 3252619)) (node (node (lf 18143888236557) (lf 1343524) (lf 18143888236557) (lf 18143888236557)) (lf 8523341855) (lf 7852564533) (lf 139653010145376)) (node (node (lf 53328528777241) (lf 140753327095916) (lf 53328528777241) (lf 53328528777241)) (lf 1630351) (lf 3514795) (lf 130851011411976))) (node (node (node (lf 1155205) (lf 87970459942926) (lf 1155205) (lf 1155205)) (lf 130304812916909) (lf 53332690001951) (lf 3342673)) (node (node (lf 954848893111255172) (lf 114359544709146) (lf 954848893111255172) (lf 954848893111255172)) (lf 8120639541) (lf 7449960547) (lf 1144001175226966046)) (node (node (lf 14832345243) (lf 122056797306916) (lf 14832345243) (lf 14832345243)) (lf 96718788228421268288241696) (lf 8523833435) (lf 8412499018511429255212)) (node (node (lf 55528357404707) (lf 8707863098672456384560) (lf 55528357404707) (lf 55528357404707)) (lf 14430150867) (lf 3293455) (lf 8781650052977196253192))) (node (node (node (lf 10134610055) (lf 7231970431693979353102) (lf 10134610055) (lf 10134610055)) (lf 105015240155279) (lf 70925010214945) (lf 3162463)) (node (node (lf 7895918115861830975622) (lf 129753110380576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105016045559963) (lf 1957999) (lf 125355869110316)) (node (node (lf 18144022454287) (lf 129754989428796) (lf 18144022454287) (lf 18144022454287)) (lf 55531042021381) (lf 139104664395965) (lf 7231754255613330292744)) (node (node (lf 3154452519) (lf 130854501072956) (lf 3154452519) (lf 3154452519)) (lf 134705007206597) (lf 3277089) (lf 6936696424625011425292))) (node (node (node (lf 900812294652502150) (lf 87971265249306) (lf 900812294652502150) (lf 900812294652502150)) (lf 106114751783081) (lf 6913040483) (lf 3506535)) (node (node (lf 1253513) (lf 8191291205416773091360) (lf 1253513) (lf 1253513)) (lf 103916399665325) (lf 1153054011731837136) (lf 136351925076026)) (node (node (lf 122608365609119) (lf 120960238452816) (lf 122608365609119) (lf 122608365609119)) (lf 44535120437257) (lf 70927023808577) (lf 78074452492296)) (node (node (lf 31338833158153) (lf 8707800060372300988486) (lf 31338833158153) (lf 31338833158153)) (lf 15101141145) (lf 3408183) (lf 140746884644876)))) (node (node (node (node (lf 89070240841860) (lf 130851279847436) (lf 89070240841860) (lf 89070240841860)) (node (lf 33538393350157) (lf 129757136912476) (lf 33538393350157) (lf 33538393350157)) (lf 12839366271999406669852) (lf 3211591)) (node (node (lf 11745353871) (lf 8117414153830718210074) (lf 11745353871) (lf 11745353871)) (lf 466967) (lf 1099008066820260036) (lf 3449251)) (node (node (lf 51129237069837) (lf 7231916400593078714404) (lf 51129237069837) (lf 51129237069837)) (lf 17114341567) (lf 16712114357) (lf 16108011622)) (node (node (lf 10625756967207516209176) (lf 8191237171017337569328) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1712209) (lf 3227913) (lf 103363220307976))) (node (node (node (lf 1613957) (lf 90169483231246) (lf 1613957) (lf 1613957)) (lf 130303739076749) (lf 12913153249393756520478) (lf 3473749)) (node (node (lf 954862087519273092) (lf 122056126218266) (lf 954862087519273092) (lf 954862087519273092)) (lf 3825541145) (lf 68726792478765) (lf 136355548954635)) (node (node (lf 10805813389) (lf 103365904662576) (lf 10805813389) (lf 10805813389)) (lf 106115557105825) (lf 139654890217658) (lf 7084387488397454164012)) (node (node (lf 95119098552483) (lf 7305793462074738245692) (lf 95119098552483) (lf 95119098552483)) (lf 51132995625029) (lf 3375385) (lf 140746616209416))) (node (node (node (lf 40134926082057) (lf 107761669537806) (lf 40134926082057) (lf 40134926082057)) (lf 1071953480082833550) (lf 123710025212065) (lf 3375457)) (node (node (lf 1261025489527685128) (lf 8707655924293503942688) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 137451705696443) (lf 1648386740300103782) (lf 102266258800686)) (node (node (lf 34636831121423) (lf 120959433146436) (lf 34636831121423) (lf 34636831121423)) (lf 116561655931012) (lf 9445872513899808129212) (lf 8190984947447971807240)) (node (node (lf 11745435815) (lf 114362363281476) (lf 11745435815) (lf 11745435815)) (lf 1540282755446358038) (lf 3375401) (lf 87970325725196))) (node (node (node (lf 221195) (lf 103364428267546) (lf 221195) (lf 221195)) (lf 132503030833321) (lf 15369789603) (lf 3244397)) (node (node (lf 12416393353) (lf 122056528871456) (lf 12416393353) (lf 12416393353)) (lf 7084401006900703232156) (lf 1666398940121808978) (lf 123158724870216)) (node (node (lf 122608365592731) (lf 130855843250256) (lf 122608365592731) (lf 122608365592731)) (lf 114912455598217) (lf 141304359002305) (lf 7231817306008113594376)) (node (node (lf 97318121824421) (lf 9445732873716808532038) (lf 97318121824421) (lf 97318121824421)) (lf 1117015867253129368) (lf 3522871) (lf 7231970430594467725324))))))
set_option maxRecDepth 524288 in
private def p17743 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fc082409b80fa026a04ec07d0139025e03e809686d30d441b44307860e28c2041c07b0105021e03d8086811301ec044460f825a21d2300c60f0c01171e30785c68bf31a7c2fc463d8d3e19a2303c69f0c7916e630385b88bb71a9c2ed40118d4e0042325c6630c95190633186408ccf1a2c335465b8d521a3a2c9c6a90b25195e3548666835b1ab40d640a58d5a0292302c65b0c0918ae34386b28c431a5c31045bd8d4a16f22c8c6a50b2118a635286848c4f1a9432b44ff8d2a13fa2fec69309fd17ee34884fe871318ac1c445db8c520e222dec62707110a862fe82a08b7717ec15041ad8bb606b2052c5bb0149164e2de80a48023164c00845918b22004251ec07d14790d8601a836094d7160c5354aff877a10b232cc6870cb12bf602a80ef00622bee1bd807095f30abc078829701692bde309859c87af01041eb849d06c92bd62338ab880af03bc3e8820b04062a8c02b81a083d709540f546898cb61a22579c3cf06c909de2b284e280af2a8c19d8277055e015c0504af1806a0f3c577c38106bd2b960778ae4868b0d145744099809a01f41a8859d0b62187c0318065012e02641b480c30626075c5204aed805608a4246859495d701f42ce85b100c6025c06c815303452ba60288ae884b30cec12c828a95c301ec5704ae980a60aba572cae5016d2b9e25a84e294832acc03182bf14812b9600c806e84c309840fc4a6194c2130a571c14715852b7e1b8802b15be0e92570c02315c1168630385a095c3290c56fc6310b4a020a521c3750749242e22583a680f308a4485407780ee004c03c48e3879e01041af48038a9610822fbc0491565074e15084ff148617da0e5c1d3002e072a2ffc2a10c1e17fa2e5c6a70b951f5e00e80ba8f9b21c43eb87cd0236200a438c871022e049444f487191c6047c43847e984461fa256ec59d0b4b1a9c2d24adb8446255a55dc22315752b6602083608ca70ccc4ec46178ca61a1c30b487582d22ada3eec54b09891f46027803100dd1f2e3e581230232049c3e847cb8fba04a409087ca8fbb1f7408e887495af0f442154ad5865609b2569c0fb03512b4607981a28ce71a7c3394a7f88ba29fa347c68f09fd2b3e01b8133159b02a405e4acb8036073233ec6510c6101a633e86a70c61019e034800100cd191e34f864693f3152c4fc4073809e00bc03945d98c0e1762346c32b033918ee346863a9593050c2164ac781b202da562c32305bf14f416f4ac3805e0232301c6a70c052b062238420957f2aa40d44abd864e09b255dc2430db116b630385ac95730f3c21645d78d0e175a328c6a70ca117e62fc82a0956f02a40864ab5804602121d4c3a904de17c431a4ab3804601922e6c6870b992ac65538084955f0f4c05b4aad845e0a0a555c54b045604a426285dd010d2aa619e8347055d2a9e2ee84c48be3196c2f84a7d805629f2552c03f07b20d7a551c16f02e60aba550c1d903851a0622983a885ef177426142dd8cb61a020e0c2f7053a0b7401e81c10152007a1b1c03507020d8a2d7c5af0d4a166a54fc0f303552a7615382a3031118b631683889537184c3184a9980562a5e04283a3152b16b430386369527119c2184a9186460b722cfc6970b3d1aae1de842a8d331a643554a8f8b622a36353867c951717cc1484a8987fe0fe42c08a878a3a29d2542c6ad0d552a0e206816302092a0653d80848c271a9c3094a7d94fa020a53fc3d1085929f61ac8a7b8b5a181c30d49ab81ee01c24d3c9ab134e0dc44d042cb8a420b2c17c81c7053929e607d807094ef03ec0d24a6b85a229aa109c2a90546084a53ac2d10a6129060fc82a11482177a257c0c9146d11f623e84ae863f0c7c2b6456b8a7615aa3eac6a90c7514be286852e8d331ab434c4185858206122f2c68b0bc9182e305869d8d3e1a72350c11f0fa906160fe852f0bca1a2c350418183020aac0c24a739176206c08b88fa8b87118c21640e58b860392538c11f0f6129be51b81d90c93070c32486758d1619d2304c51f059214c22ccc5990c111a3635485c08c87166434684fe8c13190c51b45f38c121aa42f945f58b3217d415045e38c161a7c2f1466f8d5a19ba536c0e1054229042df45c38b861a7c3054a6b8a3214c22e2c0fb00e9165e2cb85c4927f03dc03a45639212253411487e68abf08ac49f4503837207e2130c66f0d5a177a12fc25f05520982258c46701e612960a181aa83d706bc0f544a18ac614042af44818a7a0b820f3c1e7090212c21a6c4a10a0612921a5c34d05460d2a534c2a305520842293c527093d299e09f8a64816302c4532c0370119298e11f8039011d298633f86158d2e185252fc037029a023252ec03b06c1296e01d808e94b30b2c16781a8842b08c404741e383c612ca107c20f054a08522f7c26b0b4a1a9c2f74595810a169c2ca861506b5295e2d48a558d0e194a529c34f091a0d6a528c34f091a00b41ad4a4f871e0e441314a4d849a291a0dec029037a021603d8084949700b40fa8373149301240324a4780fa0262522c3df09fe1914521c6a90d1d1876352861c94831ab42fa4a3f840e01ca51ec04d013128ee2d18a398d4a16ba2e4c6a50b911776340865b0b5506f60de85a70d2e1772330c6630cc128de1d883de946b078c1574a3388ee1242518c2b305ca0cd20e1c477095506fe0df81c3003d) (ReplayFast.packedGroup 6 0x1241b980628faf00f43eb81d097cb0dbc58f4be387620f0a5f0c11703f92f7e0dc81bb05e52d961bb83a2839f00f405d801d039d20fe0188b6500dd156e0b180f0885310a437f452d829e02e2291c50d0a59109e21385230ab51d1641f885f091a21a23a0c2c3018217e2177c22b05dd1cfe0228b8b00c91cf64c8873b8456255239cc21f0abe2532174c2e705d21fcc177c22512310ba6173822704561f82173c2e70e8a1cf4172874085cf0b9c39f82e90e750b9e17382ef0e712bb60138aed17b52f7654d83a297b70ddc013806297b300ac0424bd78292198e2aa842e8b93172451c866297ab169431883a497a701140268758963f00ac58f40cf819e007a542c0450139197e542865e97a32a6c1d242b78a1e0ada540c02b15020d625e7c04500c92f3608e8086979700f405a4595869e16525e4ca391479035e00a801301ad2f1e25a85bc9607011458185a2978b088c2624bc382820d0c0d24bc1801204125dfc02f00e12ef620185da977701341b54ba78b4a28e45d38082977303440658070976f00ac5c74bb5805e2d725d9c56508812a9e553808882ef0cfc144417182ee05c43454bb1809a0da25d7c471068606aa5d6ca95074d2eae01180450d2e025c55980630626030413381d70d090a561b8868081eb03d414a80b4975316ac2db8085174f000404b4ba580920da25d1ca9b06b107f60158082830b07640fe405f80be06122f1c1df0419079600f81e5055d07f60fe83398bc60ce21bcc03f06f12e86009801b03a12e7e1b883a28aef051c2164337861a0cda185c30b066d0cd6286857706692e5e1d28b83148d2b062018ac096db01f40b1840d16da025a529c5a70b4a18545298b9706b52e76014822901092e6e22283a097332de45214b7b88ca2dea339c61d0b3e1012323c5bd0cf6131210ac03904290f7e3398647095613f41ef4b978092167430f806300ca0dac15f8b408cb7196c55044058092100c2024b5f96be2ada32bc1f90bc21242305c049004e0d3c2ce861f0c62018c1b483a301b611340cb80830cd6169c32286150a2a0d6a2f0c6570bc10cd6296860b06692e5601b814d01252e4e0998ab697232e4454a86809723008c5c7c12501052e365be83a2965b051c5964b8b9606166a5c4c38914aa10720b6c12d02da2ada0bac175034d2e1e1a481aa970b0d241464b838b7218da5c0c5bd0c5d2dfe3178a3901e12df62d0863696f715442154b798c4218ca212c67d08492dde2ee808496eb2a540424b738812176a5b8ca390bd92dbe0b0809a80eb006403a4b6d8b7218b20bec17d156d2ae61fb8ab896d7150426a4b6981ee1f425b3c5a100c92d9600c80ba96c7184c1ad46a38bfe1a8a563c02d091a0d72522c04d012d101e0138359158e018a202c407080a009c1b9836900c6030c5224ac7877a2b1a522c35906b60da41b583c108ee291253fc14d14fd0de61e9837896c3093404d46ab8a821aaa30bc3590c2e2c5215bc2b70a5919861de83588bfb19842fe4b5f864604425aec239011d2cfe0b08449167d2d6e58a8b3b16b316e432a4b5782ae03c21bcc37906bd2d5624680fe96a70ef430a835888bb11742154b5182a62ada07fc4b5098503b607f80ed055d2d3e07b8b4d809e1a9a5a5c033009e28fa58ac44916292d2609b8b47815204425a2c59d0b4a1a925a1c465085505ee054817b156d0b7e32085fc82f704440bd82de968307641308aa08c8b0ec41ef83c30faa191251bc3d306bd19362ff864d07be28dc202841e8b9b10240ab85cd02092cfe59d819b0baf175c2da493f806224fa34ac1370d292cf601980709677058404b4b3981520f8601883d101ee02da1ddc3e107752cde0268157022e2cd604b8a3b01050b7e16f8432966701140314b1f963e020a598c23f165f00e40494b2d84720242595c21b01092ca656c8a3c8a5302d429480b6964f03ec3534b25810a2c7e53d835a95b316c42d28084955f00fc55743f387e606aa0dec49b15b102fe10d81f5163e17da05cc0bf002a02e2005c00b037903f607e81aa964711dc0ec84ab0a2a19c432b84909643086c5258b1f95ba2ad2587c6130b3e2bce5878ab48083010424d8af2963b0e0403846758aa21332333c23914b50d96020849b06c915be2c7858d0a7615ba2fdc4910cce17ea2ddc6750b752c6e1e9836489cf139c2684b19890a134258bc033009e081c07d806e962b100c20f4b138c362c462d68082961f00ac1b985f703720d6a586c1af04c52c2e01a83d315dd2c262d28082960f00e4118808a960b0334068801e960728e404b45cd8b9a16d404b4b0185be2a4a57cc01900e12bb657b835a950703ec03b4a7d95d201ba520c045149928c61a481a88cb7196c3384875880618b2358c1af003d180630086b08d6713141c384208d5b04b434a449d892e127428546a9807a2be2007c5c90812041400785bc8c47138434486228d4f00cc103806e868b0cec1a246a58046020a34fc03f15e503c6022809681d303a407882ae8d2f01145234695815202da349c24d1479198e0b186630013002404b4691803a02d2347c4b5049a138a345c20304160aba343c0450b4628e4523468580462902335c07b14f9165601585948cd30d3c576466380fe2a0a1acc34f06b10d761a7835c86b70d3c1ad436d86a20db2083c07f020d0dae1a8836a820b)) (q (ReplayFast.packedGroup 6 0xe5c318861317fa0ef454681c3096a2e5410b84c50a820faa0e1c40f038625ca351c6310ca22a343518955130a114c28f46a38476009c318861306b61214319859f17fa0ef4641426f80fe09ba33bc3b105be2f8a337c4b50989147e110854b07e3049c35943eb829a10ca199c0bd003a07420f8c133168d070e0138a43184218c431781f10c2618741ac835b17f22e9428a81c317c60cc632086768653145451981c30cde1992039c07312f509be2048bc680e7066c1cb87f113222354039894a83330014082407380e606640368703073a13e20ccc07303da013c0178071074a18d42f8839d011e13e40f182170d861c7c135826f0332076c198832906661c441f783f507d61c2c390870f0a3e030c351407380e6013c017806f07e20fdc1cd83a50c622a3464f839d09f232043884c9f805e023c10b839d085613e42a08711098a113425a8a26993b052c0454c9b841203b40374209841208041574111826a044256ac22115a932660a7842c992f2f4452841c9806608240e44c95853214b23eec2210fb9107e204841e8c8f12d4323441f8236107a649c333089e0672648c07f081230bc647cbc70c5d321611d8c16962b04ec21941c9852e0722409c0a9026602da21dc0a9026a2f2a1f6c07f1909066e1cb839b073a25ec27c836f069e0ddc1b88b150f52204c50089fb1406013c0178ac3089a0e9c03887110d6a0454317863701b20fb45e385d9033610ec3874c8d93ea0dcc3d64c8b86ee1e4a644c32f033908161028297039527461128910917b00ac08f88bd139b295c04448bd8812047c21048a385320504182c33f060921c6438811d025222f2438c8a3023e27420bec115024621c40be89cc96030e741cb8a02821f05a4098810d021e00640b98b0094f7022453d835882e7095c0b980a08f73111422887b88fa303bc3e84c3f80562dd65ba83a4920311142288900962b0dc44794a35846e30fa0f3c125162907360f381cd040a28d2643cc690d61321620685bc99070a643eb81cb01b207b40334107881a056c0834c8188a611344c14af786ee00f40e581d103da00745e580bd01b20ef40338af717f928762268457143931fe1b883a498f702a409a8c7a98fb02a463dc03d053202f263cc44d074d2f765ee835898ef074400e80f3179531d63188c0c8a0f2eb404145018a02141c2514c738b22166a638c6290c5d302e015837118dd2a6e1ad8a9b17352f5e14c81ca8b9b08ac6054335857a0cd20c8c11b0b99003e03f800e81cb06440724aed86ee2bb2555c07b15552f361158bcc8e730b8c39c455f8446157a07ac03101e901e6115807894c311ac5eb42f994c20d6a162c2f9058900ee01d835e8a37146c53a4c6f98d20e92636c33f051931ae1a281aa98d32a6c1ad4b39826e2ce2633c0cb030d04f62ac813c887f100c21f44db89b61102632c15315a1318e2238bb295a311bc5684c6181d202d262fc03101de1ab2622c0331889305e01e8c1698bb03a45e54c5b869e19aa62cc03b01250dfe09b8ab686c30dfc1b04bdb80922f6a62bc37517f10b5e10e8b54827b04f4219410b825e0b5c0b5810a98ab09040474a79806229e251fc033147d314e276851698a330bc54a8c3a989f013c53c4c4d86e2294216ac2d508811986330842c95d701145754c4b808a2cea613c4030841101e09980a9080d2dae5b5842096ff08fc26a406980d2290a5b3c35106212c6e01f8b1a8f9b2dfc34046b1889a0e8a300c3731761159e0b084490806309a29ccb670c35145e23783ae8623100c2de42d5862214e416a86010acd016e02d86b08523145c14847cb8f961f3228fc2c30a450c2e188851e81cb030415d80e506150b161628c498a4a0a72623c2291221311610381cc96072c0c3524b45804601145a280649887121458f451f8a7210e42b4433985720ce40fc42c98592147c14e4c41848e0a2a61fc55909a530f61e883f8935700c44d54c27984e10fa32ec5b90cb90bee17d834a98770494043429380660a4c10481c8987309ac15c826c986f086456a4b2b80522caa2abc5570a1530d608b8082986704cc5324c0184323002618ca41049a2dc65b8826a985700e46154c2f88a60e9a616c0390476023a615c23b0125308602483751842290a614cc29148d19f633e842097db10cc1f7843097031a5c0eb8045012e008c03180c106262fb21d0cb8107412e2e07b8076959b2e2c0314acb807a0f4414c8acc8027004c5654c298b6e1a2427146238c462fe2613c65d0b72025a612c46f0355308e02283a518432df40324c1f86ea290c5be85f6983b00bc0474c1b87de01da0b3c13b158502b6056816702193066093868c982f0a640e44c1582820d0c1824c1394ae021a608c2070519303e24c84950a15303622283a69817152c25a8aa698130764256c4770959301e0af80f095a711bc5694c05896a12e42fd4c0384820242600c32b04dd0416204811b02092bbe0178aee97ff049c2248403100501a603484c297fb009c1bb835897f700ac1ac4bf980920daa5fbc54109812c46111808495ff045457f429f88da0eba073c4211622195206fc0e7053e037a5f4c02317d12fd65ea808297e717242d14bf187160e341f34bef86ee01142d185a71472167c523809700ca2f6c060831303ae2fb615f8a6c97d704742e44be9808a2e365c6806297cf) (ReplayFast.packedGroup 6 0x1cec0a0833f109a085c1f1800b0056072c1ad86110c36185451c85a10c660c141d2897b09da30445428792860b00ac00583e3109a072c1ad86150c66186416e8613067e085c0a08299060a15040d983a5098212d45918a14884f12d426041cb867e085c0a0829905fe0c1429e803d097612140e581d103fe00745e580bd01d2109c19181a6988311a42184a85808a2ccc55980d903da06845428282959b01145664c258f3e04a43d84a158f7a28540778c24984f123448b4bd7875a13da5bbc07b191e0e922fec2990bf92c9600e801701792c8e2ce85b11755283e2338ca08e3f110c1d1441d870e1072354c0f302860f4438f8a928d4f00ac25a84c5154e19fc08a86150cc1192e05486a88bfb192c60b456982862b92275c02b156112f6054856886430c8462e42f1956a2b74599429385e22ad204dc33f195101862428b248017018404d800b045208ac149447380aa28fa149c36f069211c407d80770356081c0a089288017026c030884d01f60d241b78b41052600ac03b81ed08e206ac51881150112168c51c8afd02a60be44bd8371001624c217cc48d08160dc4498400b8016025a149c36f050b081c541409b813601841c18b4081370f8c14284eb00c2213417c82170456026c4e580fb040e0d2414186a700360a4c2388a31064a2ba204dc2070692085c1418247005601ec1a783a50c6218bc2d286131472020c1ad83590136045425e81530bb6069c20a846b13090be60158b75040e285425a82f9090a11cc4e584a5845e2f5a239c02b16ea0d242e68a0b08d61292142c28507c5116e114891687c719a448b428580c20d246088217013b30fc4bd4061850a2134030809d06de2d041a487ad08e23234205836f005601144998229156a168c2d38a390c2a0d741de80f307f20f8c507809702a6058c0d2812d116d02761a4845b09ea11cc3c98c41042e0a3414481ed048e027222dc66912650186142806109ea25ea178c0450b46169c51c859f012e291c613806280c32134142806085a700ac5bb406185a6018410b834912f611cc146828903da091c3c9809d808a2d1455981150b36069c51c809c80c30184169c36f168225ea030c061069215c4169847318821e4a169c18b00561eb455a8045007a16ac2d185a715021654302859f077a0f041df8485090e018c0e780d9051e0a6435689cb116e04a42a582f1117a172416985fd08b501861a4802b195a0dbc5a087ad156a11c42d185a71472167c0228caf01b22c8c0304caf8352054c04b4cad869232b42398c4109621ec2620c02b156a01146204cad869200ac3d68a0b156a01142358c418b46169c51c859f00c6019406c81ed18812d0627a8cac80b7016c1574285909a0a145a082290f120ddc6594b41850a00ac42680850b560b745a08c3f06ee1ef45aa87889683322c275802b010a16941a4866916821e22142c84d03660a146578c8b045600ac03d834f19661ef43cf84b5074a18c42d286130bb6020c1ac8415077a29843d84cb3874a32c631786331472167c5d54caf8056322c5ba4285869213ac657879306ee0a12657cc8b005602142d284eb06922d043c94cad88e60eba655c3bd17472e8c1d244a581de1292654c22f0519173609485cc850b085c0158ca9048e0a140f68c22995301145cb4ae795ce0e92620c1a905162a160a982471509309e06083130d0b093c3424a538056294a5a0c0450b3a16c45598b238d2e07b4620409d82a6027253dc02b085610c41de811514f510ee14c843a82f704dc0bd4ad788c62b5a500c1370865198e2248c268cbf053c217463f829e198a2f2c63f01ba17940fc464181e6119c0a1842f034a0b1405c456981e60f44591440b891a24ca039c07312f50f9625c840b0b79035e1f280d680e7252c1cb807288b315a432f845880e701cc320837706de0dc45a087a907aa0e5c50045ef8bde2c42500c02b14022c442d582dd073a24c416b8a02994f0dc41bb87a896832354039802b13222c442d2863118f22d041c9898a994b03dc0cd4b6781ee0f442004b418c822c3e1b8896e946719a403d834f0092302c1d28a3309162c3c25e86310c5e18cc5b38bfb0bb618742cf83b30bcd2c3e308861b0c3a168462b85f717b60afc0dc8b408d4718c43198b0f0d451906652894a8bcf307c62b8bdb057e07640fc83c30c82179a652c073132200ac651cbd5162132860a4842e921308a44844c9f890a1652627c21b12310f560198c4e85370f5414d80ba990b12d42704a33804e290c318862f0c66184c30e859f17fa28cc1ad4abf88e22afa039c0731903299c3f84c71869a1c62602c2210a96131a5a3c26f11152b9e6388ae69647050c05b4aa181e6050414c80b894df152c09084209467009c519806486632f8c1988aa094672e941b58bdb018629ba25bc4b718091c7e62480b880e701cc4bd40a7814e007a387c34f0c3a10142de46b382960a64642864b803a2f2a323c64b095d019e14c814b007202e405e80d9003a019c0f68c848777152c32341cf80c6019406c81ed039d070e1e583ba83370f4464a407380e6066c0e187f084c32a840ec80dd04c1070e0e1894a8d47012401386310c5e18cc309861d0b3e2ff41ad8bf9164601920e1c1c311a90eee05583ba8387070c4c883eb992e245a0e1c7931322070c35183a483870e941ce89910f26))) (q (q (ReplayFast.packedGroup 6 0xbc406d8270830b12d430e802b030a21820b7c00b04ca00ac41b816f11e50a3e1c58046830b01240c28ba50186018a13dc0c30c8909c66038685148d061630e807b069e2f1c5d281850e1e0ecc5f183e505bd096625d802b069e072c1f1873d04e2020c58f866b0b4e12141de859f04b109c608a8117024a222c565898484b700ac2528299182e121400e835b1796186c06c85a1166509661178c82808f25ec3c98047187d075604285a50c62168c51c82f1032703c40c983a2836300f414c84a5182e00740d885270179011e0e581d5109a099402384d71466094e1cb896e83ab00ac0d641cb80162352023c047132506b604f83a4830b187403d84b5174a1c3c32240478cd200ac1a78b77074a2e44318862f0c66184c30e859f06b60d6424583b30bce00ac03d834f16ee0e945c886310c6a18bc31985a50c261a242cf86a506b60d6408b848b076606b402381850faa0f0a0d6c06500c6036c1e186390faa02940c281d50b21061625a86710bd612b464284df062a094a0b7c29314a5027e318862f0c66169451c859f0d4a03c40c68b3281370d04144400b8016026c1b7809f035a013c0b980a102de0a3a04fc09b06de072c005818b09760d4c12a825b04ae06b402e839b16960e5c1a684b3013e2d0412c82f30ada145c132827504f209ec3a1874b0e8e1ccc15c830d0309027e00581ad04e203ec238809f146109c625d83530016026c1b781ad16960d3412d81cb04b20bcc27b874904e22a0a0d6c00b01360e4464583971919026e005809b162e0a5c22d81ac85e708a448e42d3825e068204dc00b073a002c1c8809a852f0e44005409b813602720d6c59500562dd4205409b9326002c1c8809a81470d2427a82888137002c14b8397035a08ac4aa879312de25ec051809a835b002c14b83970396085c114822b005624a44998789126224ec1a181ad18410a5e0e5800b04ca091c1c88353072e0e1425a822b0452062c4aa8793132a25ec4b7834315ce307c31186f909520c3419c428f8d162a0a142c79306e625ba0e5c00b0722072a0fcc12d0c95072e4bd8571001612ec1a981f906de0dc4645804f07360e741cb8b4b160205cc27b89fb069a0be40e541f9987e002c11481f901f62d3448b41f98ae2002c25d8353072e0e14381839d09ed06b60f68282814707b460f409b867e2ab2005c0a306de07e462980a306de0a5c142828f03f211bc0d6809b001600ac03d834f0f7e28bc55a84b50b9a16ac2d189d90b7a0b7411784c508261b5214bc1ad001628bc04d800b035a0a5a147c1ad03f2028c1b7800b051e0a141c587bf06e62812147c1f9035a026c0058259144611bc51784b5051d0a5e12c82f6851f109c2614259891a24ea0d6c28f0a8a028c1b78259050a07e423783af09da026c01582970f7a12d40d68aa70f6a047c239429781362ad42d582dd051e15140fc80a306de11bc1d784ed01361862147c98501460dbc0fc838b04b20a1423783af09da026c14785410a8e31040a4879f06e62722147c79306e611a4501425983f2028c1b7846f075e13b404d82d301460dbc04d81f908de0ebc276828f0056096407d8a83050206ac08a80890b560b745108b5512690966051836f013607e423783af09da0a3c3d88a2104b224d2147c02b052e04540a4808905e616ac2d384b505ba1854147835d0d56131a239c16d0f0511a655a85dd0cdd109e015867f0d0618542d6835d15fe0222169c545084e12d414782d3098d109e2a284ea85ef12d416984c285e700ac04485ab05ba2a9c2618547091a24a214bcc410a820b4c263866f051f123449c4259956a12d412c41f992f6028c1bb828f06de07e2147c97b0136028c1b784bb06a60dc41bb834d051e0be417987a8851f026c01580850b4a18c42d386150b560b7425d8353069a028c1bb836f00160a3c2468ac7077a0a5c179c0fb0dae01dc13f8718852f1efc26385410a8e15143cf8a0f0f610a3e49d8393121624da12cc48d05ed005e00d8016839715942b6874e813708a405184bb0396096414784ed122e1cf43c9820701350a3e12c836f12f60dc448b879308e625ba00bc01700e109661b7837718a625ea0e5c22b12aa028c1b7845b039607e614287928397028c0e58373071625ba0e5c33f0452085c00584bb09ee245c608879301460ddc4bd41ad8a8a12d403d834f088e100c1888b890cf60d5421340a387c6002c0e5884d132a11a4260802b16ea06b40518594835b151c1c789ca814712140158b7508d2028c08a80890b4e18541ac83bd03f21e4c0778207164e20fc0298051035907e601581150112169c30a8359077a167c26084bb028612840968045039e0a3c304802b011216ac3028955130a222c17988bd0af21c9a051c02b16ea11a401e81b301461e4c0778207164e00640298051179606b614b897b055e13b412c40a3890e0994015807b069e011455a82f11502168c2d380d9077a167c05b806501460afc2c881d503f206b42ef46a7840e004c5934469898226540158b7508d215042a385451396273c0a18c4088d300ac2348115011216ac16e86198cde264a234c02b007a264c33784690cfe081c5a98ae488d300ac5ba84b50cde1a0c55385ad156a30943d684690d4d130601584c116ea0e3c4bd44c18056327c0d98265094a264c10382930f250c162378a9e8397) (ReplayFast.packedGroup 6 0x2642053c387088101e630a835c80af015c5da87f080d7201408c87de80af0e4403580790282015a03cc06b0fa2082c0278b270d5201e4052839b12aa26544c581a1130901e63e8820304162a8c03c40a58542245a04ec16905a501e607d8471146101b60a783e080d701ac17980a480d701b404e821700d6095c12a8353009e00c45b4820b04f201e204dc02b0c2607a203cc4d109a61484251847f014e0aba036cb4d01da01ae19082f302de0e741cb809d042e01ac04d820700da235c03c82ff060a05f44c383d1029e10cc088842d0aaa2f5c144417d830a0a52088c3d1029e10cc162852c813701ac04e8217009e02841cb839d050e0a0c18e809b169a00cc06581cd03d6326a04dc31500f101ae04e8217009e02840a9839b06420bcc0158b69040e01ac03688d502fa27444e5809b0222060c23a898112ee049422a89790c2e0ef414084d50a8229ac33183fb032a193a140c4850a360d6c1fd8611032b0f6c313843e82fb0c8402780a107362da446a806d00d600ac0be809b0222060c17c847505020e9c37d86c10c620654584417d91aa0bcc1cd809d16d2081c105821700560e7413282cb02fa121426a84d114d6312414084f105f211d42b586e30df61c4c5ee86eb0e2e0bb4184833482fb00ac58f8c87024a05f2165c3d101b60e9431885a50106045c091887e839b11f40e64183829e15645f64111846e060c14484d301520bd40884183846e0a2426884d3063a0bf41658183019a02d204dc23709e2026a190c04f13550276179809c862b0d0427b430d8a9e155a182c9710452243a17fcc4712f90be62298a1c85ef11545044105975a021203cc07902090bce1c88397161e25ea177c299007a0bca082c2ef12ad00260ab800902090bce1ad8359090a0ef419942f187a218fa16fc3d10b85027e0a0809e854308944aa425b889623fa0f4c35b090a13520f2c1e503d20aba0cbc2a504b5040e2678197086101865b2802b00f618c431786330b4a184c2cf8af30d460d6c1ac870f0a2a0efc25b401180560044052810300c20274279803115020ef407b828f0706081c10589ab0da6006411b84cd189202ea131ca750801040e426801102061e4c1c5802b010a169c2cf85a30c3a28e454082f104c625ba081c84d00221e4c081897a84e308dc0d8426380562f3c15f80450c022fe45228a3d01860764189806f05422cec323425b8546098a037c2bf008a1a5c04b81d700dd09663dc87af08961eca0d0c02b025227340d041d582820cfc0d541b98b8e03820d0c5491581063e018856882072ad401581d517dd01be060831314d9004610b80110206063c0d0820700de06e4279828d050e0c6c6218c4509ce2c320dcc0110206063c0d0806f042e00ac1a7866b163e020c1de84850b4a1a9c318897b11aa0e8c3408457130a2dec4ca406f822a048c103806f11a906864268011044a06e409181a0837300ac04185a30b4e28e42cf8bab0f2506860c78011023a04a446a803d111612f44c2418f8022089448b410380220b8c39e401192aa085c08180a5002213cc0c78b19163d063e279818e832f0454621418f824a28d44c2410382062552095c0a9025a02d2081c011020604ac10188d50282085c077833f034202942798289064a293a095c21711aa0504077833f18da01dc1d681aa8207040c08a81410f0a20dc5a28b1f03da12140dc84a5118d040e00888d5013f0cfc182401180222554052897b042e027c12c8984813f00ac0d8848518dd00464268011013e2552037c0ef006201bc0818c6a813f027c4bd410381de00c460d8ae4813f23540a080ef067e06840d5815308860e8c3178a39148a2bf44b74011802221344bd82710f2600ac04f8b65031e065c566401192aa085c015801103660a64081883711f21e1459185a50c26020c1ad8115090a2bda081c299042e05bc015814111460cfc17f812b0aa61564081853d0eee218c57b84c9181e0a3414480ab03fe0c82081c1030f5a282c12d82f303da16745a28613023e0d6445b83bd18f9040e0a0829900560b7c242835b0c3618542d086330746040c179c02b04b607b45e742df807a31da095c1b3042e00ac3dd8a1310d22bdc2428b6316450046015884d00220d6c58f86150c6604ac1d288f88257186c2d086111472045410b802b067e2f4454287ac802323544bd802b00222fd2081c7b108a21efa008c2170282121405281b10f2600ac48b81b7037200445a8873e814b05bc4c8401185be00ac1a7807b008a01942ce859f0c2600443198359076a029408f841707462212062ca390d2d029602280650b3a004439f8103018a04ac05285ce85bf29c43be4297823e20ba0e5c40d02c62eca081c0450e7e01940818c728363156426a416f82de0b7c0d88207051d06c60e581b105e6048c01582970112169c30a8c2706b50bce334892885bf25ec61f829783621cea076c25504ae03b20d8c1b102de0f8c103822f0b2a121400982df052e25ea16fc1b1187d0ae609a8ab6852f0e0c51f429389ea0a7a147c383171506c60b7845b040e085c25d8353094a121458f8115036109c60158bf484b31a040c2ca95176d05be023879281b70dfc5a48ac51401011e0238391005609640428265051e036c529896e81b719a4015808502de169c30a859f0b4628e42ca848709162a041328185008a)) (q (ReplayFast.packedGroup 6 0x994533805f094212042b884f5011a02bc05885610a761c843928585071a0e4438886f503021b2c21c82c913a60b9437640b18a42146405986f70e360acc05840b38a32149437740b1860e0b942f98290815f02341938a5f022200dc5ae84a109ea30cc10a8265015e0a2c24084a10ae21bd405886ed18920a941518a4e81630af428782ca815f0854088808d064e297c01b8b5d094213d429580af0b1a297c088803716ba11b425040af8a560c9c250857d071a0ebc1c7856f070629a2046ca5f022200dc5ae84a109ea023c046827d0df9023652f8111006e2d7425084f5042a1b3c04682b105820ad462486ef0b0e1ba2046ca5f022200dc5ae84a109ea1bf452f8111006e2d7425084f50ae230cc240808f042a15fc1398589058a161c390838d1866299c1c88181011a1b7c36486e30dba1b9c1858699056d023637a81d7071a30cc533839103020c3c38886cb0e4a0c2c357869d0e82148c36180b10e15017e02f83ab0e45017e046872700be1c8a046c215022200dc0478b5d011a1b4413f8722811b0b24378891703761c7401f834c80bf00dc04782750dca023413f86d103ae2d7410a82650e0a245c05786f10a1e06ec02f871d0d8a0d34058835e815f02cc057870d0d8a143402f453d87220e340c0400980121a02296c07b15bd149e5228b83173d147e08b85c90b462f8223fc04908fd146e1a0811f17e5140e0eb82670a0513f63588b83167513de59d8b8318f113b601281f5149113ae61389c281fb11c407e44a98e7212a214dc03d0535139e111890889bf0f4432044cf994e3232265c4531201117e22f8576899302a45af44c782fa182a261c37d11c513062318c3c896710cc34944ad86f626aa1a3c07d147216f40068b3a81fb0d1c07e400f823e055c00785a3171e000400281908953157c4ab44a582da226a19ac02b06e22dd217fca6305fd002631880090c5d0a2619a8288894717440b2448b874a2df4599413f827e2c1a243c2a100e511fe1ba8b8c88fb0ebc2658a5c88ab12d45e2403f807e115223ac035163911ce00a8af888b7088c62743d5896a2db212ec0fb070611bc03b825d054e0b4420083ff064b0edc5f84079805601e4044427980562c4c1ae425d81f60e0c03b846f075e09e40ef832508b60f5412e432586360c94569446996e2291a22dc2790bc511561be8a36887f052c60141e783ce04945ad8655000216b45c743218962050c19082c5152509b6126826c886728e43178c2e8013172c51c8008884f00ac1a7807b081216f42d183408827052c532440b896a1f721fdc453185e18c43288a8d0a3d0f8e08f86a487c3008c04443c3827230aa1dac15714890ece23b865a875b0eb410f821b124d0eb64cc8225123d0e1e01e829903a10d0608f80828673047410f8088866b0dd45c843339732315a190c14301e60f4405c405780ae004218ac55919410c260a28c02860b0ddc1d28b8314810bfe0278072805f00bc62a42fd86ee325a17aca3b03f90bce3188ba70c5d06b6011837503590bb62d286130b422bca169c03716b90b2e1728a8b060d0a861bb816e8503190c31c83c4845b167c06e41e9808e23520cac02306ea2dd209ec02316e901a6137862e808f065409e803716ba011c52d8b1b042e12144bd8991096a01a2023c04712c504f64bd813d0fe207a41ba8b91130907a60f48ae10246073c4aa41e986ea2e4401181e9143e0e945ba81850c662b8410b822b126a167c08a80dd139d07a601f8375154a0f6434f848515c2045408b81e911822ae434a41e9896a0e943188a8d17ee10ca0c2c22916e904f64bd8375008e06144068b9113c60f445708123022e270c09e88aa830b0dd44068b9113da278c0f4818483d7045c45341e9829e008c1ba83a516ea18cc10b82290b3e0374486418580460dd402483a516ea18cc570822b030a167c08b803d00c6226c1e880d90d29073e0a7855907b210ca0bdc49b163503760118299007a01242fb806303da03643488c16808f011c01b8b5d12f603744c8837307d503760248373004e25ec132804714be00dc5ae817b0d0218cc2cf806517b60374317861d18ae129c25486310c260d6c5fe851506a206cc5838133168e195a0bdc281130d011e013837304ca05ec171897b008e12ec3f8817d03d20a24305822d0c2617a45fe835b0c7a181c28a849109fa0f0a023c1cf06e6013c0f581e9008e24620f5c1cf06e607ac3f041cf845e1fc40be81ce82f705ec4bd428186e6325c140417b804e0dcc3f8817d0c161694309808317fa048c08b83bd12a605ec43f4281804e0dcc1d28c210c6218bc31986130c3a167c5fe835b18ae0a045d24111806e04420e7c3730092182c3098299004e0d6c1ac82ef090a0ef408a81cf15ba07f2144c02706e602142d2860a850708d452d403b877a00ea03cc0790b4d0a065ed8515095217945f142578c6218bc31985bd0c2619ca105c4f10ce9080e3198a4283d7325c40e41e982fa01ec1b8802d06a2012430585a50c2602145798bfd06b6166c2cf848f036e18743198591174a1ac4063c0c70c8907361ba89de832b1e4c027c04f032a0e044d541a188ae0e9a0cac05712c506161158229124d060e4a782251219015e5a78056822308d464e405780ae013c088405780ae245c64b839112f504461b789aa81db0e744c9405780ae) (ReplayFast.packedGroup 6 0xdcc26342e9804e2f9a0d8c24103610b3e1cf82ce85cf00ac1ad42c3858614ba172c037102501861b880608133008c04c42cf8976121a165c47d14b5061601481848593058c43b42ad868a259212ac7eb04aa253a03cc84700f22502155c3ad0ffe1fe410c87e28553047c44d429f82c22cd214ec04d03b9098e51d8ab484bb08ac2a5808914ae108a045c133011509162eb868c8487009c1bb8a9a81cf100c22380e683c70a7c42a41e1844610dc12680010bdd071611d8c58826f0ec4240863b078904be5ea80868213147408440d5826e0b7a069c55109e208cc2694079849a259a00bc38301f601dc00b8263070603ec237801700ee29645748a78802f11bc1c183af01f601dc1c880d307160fe416783ff06460ef428e85830b1613a42778b41035604541c682ab053a091400b820d0552014c0c48bbf026204bc12e80d5100a0eec2758078802f034c1c180fb00ee11bc16783af07fe0c8c5a082ab071613a40f1858307f21474544801704120c6429f81c50906090a0e2c38308de03ec1d7807701a60b3c1ff832316820aac104831902d60a74122858b0356045427784e90b060fe41de838b090a071c0e28c1d06020784173880500f22b5c1b641e183c212a411087e6853b0e0c07d846f00ee0ebc1918b4107fe160c54482cf07f211cc01a836108ea0f2400f8ae9041a0c641834245870603ec03b846f01a60b3c1d783ff06462d04155838b09d2078c277858b0b060fe428e8017053a275412280d509060c641a681c5038e0b9c254852285570ab41658bb8853b11bc1c183af01f601dc069832308020ffa122c46f07060ebc07d807701a60c8c5a084ef07fe162c2c183f90a3a2a2416789d501aa0c6429f82438796142a06ac1ab00ee0824574829d177e091406a82e881a7034c121850517e1097616482e48487054c2378383075e03ec12e8391064a13a42778b4105560fa42c1858b0b0206ac08a838d0a1e2d0c640838b06be12a412183bb00560f6c28c8aa713f227221edc02b0112168c51c8a4510990eee096836d92b60d4444083bb12bd090e12189ec86bf00d41af42cb80660832121c02b06a6020407d81ab022a0fa406983db07ce142424f824309521b6c04485a313561874021897106da0da451584dd0595148e10b8c1d0fe5146625a8972877701fc204894f0776259a287c0fb08de0c941c183af055610062c5814103550ede16482e510390aae1c1846f01a603ec155432581a611bc1c180fb00ee29d4155c3250801098e23782a905562afc1918bf10a0a0edc131432387f22a1c1ff431986320c8c5694503802213cc1b7851689ff020416244f58aa60a6411e8c14893b0a64592849c88632eb4595442d975a2c42006ca39096a16f40068a4c878f10c421683c70619133e00589d485a32c4451d8a4c854f18c410b809a85470a9c1518186859f0b3c16883fe893b08f41c3448b83ea0094245447986ea1a0211ac139046a31620e5c44f03951186288853508f213fa04bc09717061a021e6c23901250e862228403074101c6230807081ff088c07f867b0d0628e42d68a4d00022c4210ec21d03ea30c205fc375017d02f61bb83a4815702ac01e814f05320f3405e448b808a2f3c2d78a4c859b08a455a42bd8aea0af2084c2cd0a6103560848a90819f035406744818186038a234c54b0cdd054605b80bb0532054222dc3730021116625a862c88731a1c55a4437849a11a2219c377184510be1bb8027008a0e945cb848b184618bc0eb82bf1472140c04b85df084b0c4c06085f48837011457644198e261c542b98716875713cc26943459282088c3f5433b84522642187c9470436244a185c125023e21ba0f5c1eb10150c1e29f849c85cb158c10e87e085971cdc1aa87348593116c2b142c594e60b143e9812510ed0b161628a7283d707ac47342c582361a82160c377187d0af62998439062e11620f0c99b0fd22752050c1150142078215bc0110fe10ad602787c700ae217a159c123023a21ca158c11b104d01ae158806b0fa50ac615888a1024621da158c11d022e2392152c8ab13860474406425584562592090c12111ca228408d89ce82430a9443b812111f507362678255039a2772152c127023222ea14fc01110bd095626787a68143106c20c870880b3016412a80a083c31b1c38684170e29007e0f0801e80770dbc01d4291804e2d1404185a70b3e168c51c8b808517047c296427f80aa03ec57d427d81f601541bd8bbe84eb151456042738aca27620eec02b15b22cea0b8c1570866025a088c16116c1035e3088615147218743198a45176210dc1d1406f9472167c0378ab2803f077400f40b386e205ba058c46b0aa210ba057c453084a1a02038ca8302e22a0c07d81a9068a0cec03880d70d15023648b89af03ea1ec202fc3911866299c01b8a5f16ba017c04680af0162151c2a580b302220e340c0898302b61b2a0ddc383053d044627a8a228167023402f80b10a96297c61988868163023401b8b5d14be30cc02f8a67015e0e341c88181111a261c4c685490892265c27a815b08da1cc2057c8d70a962342046c11114ce232c52f8111139e044401b8c3300be2d744ea88a1011a0854533854513b20e344e9815b089200fc236834d0a7a1cba046c03716ba04444ea8215007e13aa02fcc33006e297c0888b5d042a)))) (q (q (q (ReplayFast.packedGroup 6 0xd441cf837508f218bc30e8ba501c612d40a583dd0742000c23f84f90d721af41fa83ef0d7e1aec161850d0d361f541e2414b842a26d41fd89d302960712071c4790c6219440718bff023730b44eb40e3842a26d41fd8c2d13a5030625d845306a20e7c06080e3096a07a41d3811b0c6225845de813989f21ad2071c39f03ae061c25d839f00e626940af80e3047622bc09c8b2e83af27ac17f87b6818312ec2298351073e11e43188651018212d408d896117fe2ef4001847f184203640f686b3129d030623c86330b3e18bc30e86310c2612ec22981b312ce0e7c060807283a7298c4c841b9804e321a0cfc02706ea30840ec81f0831b298c50f4187809e1e5a0afc9a507f62712060c265018100b601687f082b30dd40464121804e061a016ca5f0059046e0f4807281db07d4600407f80fe26ec197899a812f08e45ca408d92c62bc43c940658f7a2bc44f74025804a01241ba8323173e18c43178633012e184c30e859f190e2ff45d28065091e0cc203bc77715e2217a01dc39b109900b603b87f111aa26144c8802d011a00ec076894b046a296c4aa8217020d03b602684b309ee264c1cc898a8077235401d888a811b264446a8985011a03b408d83fb12aa04e4561411b909a013c4a540ed86a221344458c9101d900b64c8898511aa245c0168962820f152c2298c2f0c62194454683f081c70d4422983a70c62100c31b85d90c5e189c2e583fb023609bc0ad810719260b5201dc453001200ec1da8b59083d023646a8917130a02340908792811b245c0468792805b309c016408d91aa11e40468631151a184c4c88c4d12c6057c071815912a9057e4c9815d873a21320acc283129505561a98c27069a0e14380412188f218bc51c8a3d0c3a315c0ed8375174a18cc2cf86310ca21f340ae815f009a13f42298025179e2ccc0fb818d0c99038e113846881830dc4024802708fe315c032826106b501d600a807480ef01dc16987f0805b0dc414a802d18d1025e01383710c6218bc31986130c3a167c5fe835b174a2f6c247827a80ff0cac329407780ee01fc06088d5122e0e744c280970f3a21541ba804909fa055204bc09711a901fe03b88d500fe0306585896280ff245c03f87610ffa023440d407f922e0d444c2845301821e744dc89a106ea11e401286310c5e11fc328861d01b2315c5d284a707a610fc4aa82e5024e225c204807f083e108425c851307620a02060c917012f1e4c046c47916fa0d1203bc8d500ee02343f88917005a135c1b880c1130a114c14a86310ca2184c1ad8359090a0ef426684d104820e7404b80e28183245c01684d706e2139463f8ba318de18c41de86510242114c1ce80c1012f013427e809702ab0e644da40c190da03dc21f82e50182152442c4121873a219402684fd0732286a071c54101c60306060842108120e64331882a8183049c158408d80ee0dc41a9839f011a1ff448b8761041e0e140dc408d818210fc26b837106a623541cf8917070a02344d7879d1336114c14a8049024e18c4317863306461944309861d0b3e0d6c1ac840500ca123c1df84210a860eca046c91709ae0dc404682950c6218cc309859f06b60d645258097073a1dda046c20f06e2023436640e385ca2b3c1638c4880ef01dc060c02d122d01de03b88d5122e26144c987f106e20a54318861306b20efc1de835b01ee0b944a5843f052a18dc2ec86350be218c4301845306a20a8c09080e310b2030441640e3887e2da44aa81ed1801025e14a862f0c3a28e41b8804d09fa025c51e8bbb04922ec2060c32b1832300461b807f02b205540f981d717be17fc230407780ee009c016878680ef235403b8371052a18c4309835906b6245c17483bf07821d5424482950c6e176431a85f10c62180c3ce843f08a6038c3c681270656300461b8c1917be067c0f981ef049603042a181d281c7114c3d081270656300461b8c19033e07cc0f78425018216fc07142e991aa0a54319859f1496252a03fc07f16e5031e25b85da8177031c2c8407798fe18cc2cf807712261e4463f86330b3e0dc45d183bd05d202ec06c82e481770dc4637848918fe18cc2cf862f0c3a2e8c28a835114962e9417489b31126030c03f82570c8901de3fd87e514961d7201ac381006a0f4c07b836300ee11cc0e380ba86c30e0407b8473155d0d7e1c081bc86bb132c47e43298c260b9a034c0690749092625782490c910bb61de80f705c90a8e3498b8318fd094630f82ed0c49093e03e802506ea0d44318862f1472187451e8a4518ae2e94610824f09b2094406481f70bb60c4415142bf80fa0094024837506a218c43178633147218742cf8a3d148a315c5d2806503b60c4c06481f70bf217fc2e88679095611ec2ed8bbd08120592151c5f90812128a12bc3e50ced07c66378329174507061ba8351074a12d412b41b983ea1b320c8c02706ea31fc6108c6f17460ccc31786330a2a11dc30e859f09222e94174866d01860afc0dc418786ea31fc6378ba3066618bc319851508ee18742cf8491174a0ba433280c30b310436094880282071544081821714f503460b1811f1669032e013835c816b02a401b81f1021a13240c382a30196034429481c1016900160268191000a2cda1a2c37509d90c961a1858e853f049414f4323973e2de41b54319849a0c1e0158b288603) (ReplayFast.packedGroup 6 0x184c5fd82e70a2a10541df85bd096e07140948113017902be0e281290226274a046c1c500f60d440fe85a306e2316c2d28631173e10442de8b9b163e0efc28a8013024202bc1ce808c824300940d984b6811b0e6c3db4041811a07140208185038a2b84061808d808207141b8802b040602340908ca3059e266c0948852824302341018041038a0304090899b10a6048c08e88d50c1e224a090c1c5036e0cd2060c1c5004a06cc0be8190811b080c02081c50026309203bc0130f25010600981c5004a023403b80c10082049408f88d50242075c02bc0f300ad01060e2808d00ee12ec1cf804103ae0592060c99d03ae1e92020c013038a0e7c1b3879b039a010203bc08d0976004c0e2839f06e200ac0398ca30296214c0898076811b07e4060895f022a004c0e28003024a047c46a812106ea008c09781e913d20ab4046412f86ea0714012823d09ea03742cf86330746114407188b082431dbc307877e818307e408a8013038a00941cf83710056044c060823d05de186c2d080dd0f61044e0e2802b06e20454009802502fa047c06388d5042e0bbc30d85a101ba1e0c071c0f30875038602481c500560dc403d802503660d441d28ba318160ccc3178515033e11dc30e812104ae0da2069c0130f21031e54084171531030e00987a680ef071403b81fc806b0c3428582af05b20c0a009c025006a004a027c3d90185004e0e28013009e02cc4b140578252047c063404f809e00d40124053853205045e54051822a03dc028805313822ce444d405381ee329421d81ea80a30e041e98aaf03ee0d8c0e38074809f258c00981c506e200ac651894a80370dc400d4041844604ba00dc4bb073e00ac0398ca303c5004e4c881c5004a000c0708207002601040c788d5036a015c1b8804f1386048c59c80d3115627c40ab82f30341004e012805706de06f41b880e10466081c0e28003009e278c02680f7150624fc03a88d50036014c02880130536001427b81c9055e125445589e702fe044c0e180e280af00941af80e100ae258a0c2c9e30252270a070c185004a0384020839f06ce269c0c28187133600940708041134207140158203023a048c46a8cab035906160c2802501c2010400181f306e2329459c82a483e700940708041030e089c4b14187804a3294070418581c2080c012804112c503860f9818703f2061401281c512be049408f812911aa2204070894e830b00940e28235135e049408f812911aa061444b4235838a00ac08a80251746302c1de8485093a089e0e2802b16ea083e10f895480af015c0e242038a5a0712061c22f0185063e1e8818e83f307142968962809f013c15a837110bd07de1e980f7017107ce1af802483d3049408f88d502da22b20edc129023e12944e941cf843e25620dbc21f12a506d66528024835b317c43e418593360386077843a81af035c17340c7912210ec4cd40c3982e053c14c8b24817f102453740bd8f42013c42d40bb88e22e1a046c445152d01c6448879b16722672030c4711041011e1df80c68077167c1014025838a245c05f803b06e20044015807b073e0d44030817d008e01c4024828904a20c0401283690b4a184c2268bfb05ce2bcc24781b70176166a030c8d500e200ec1b880bf00220c844c280b30736262c222806080ef169431880bc80e302fc01d837100ae1e4a01dc03b122d01961ba8bd4807700a403289630076076c4c2403b91aa00a405f898500ee01c401d879306ea02341d2403b818600ec4c540c3805223544c2807100f60d44222818506821e4c1ba804908fe2e6c31786330c3a167c5d28ab301860f740fb81b501c216442c985c080e30e04038898b030a020c08a836080ef02fc4c288d500ee1e4c0148085070201c44c581858b4a31d20bbc23702ed05661cf804f073607345cd89e6811b093c15f406582b2235403281ad011901960ac80bf030a258c1cf806500ee089442681e9073a073c4eb407786ea07ca032c39f00ee07a41ce8064830b02fc0ac839f030a21a40f4839d145506160468375030905660fc896302b2119c1e7831501490566014815916e907e60ac833b03e700a45ba40bf817e252a0f8c4670dfd02fe00187f1017e0dc40158b750436245a0f7cbbd18e9076e22981250a0d02fe4b181c512962c2c05f891683af0dd40118ca2817f02fc3c941c580061fc20c6c02306ea307c5218b750c5e099c5e440c18182219a0c3c37112c505c620184450cfa3032057c0af0ef5032651c861d0191055625d815482cb210c039894082bf114c46a40c9948a28f45dd8bb10626076c064816507be1742001ca5f0005057626f8a9d0d51000e1b3808114ce000a0a5c76b00e61e6a09cc0ad03f102be1cc8774805b152c20e87dc800700b400187f1042a23544c280af12960fec6168954823701cc42640af91aa063408d80af1321046e46a815d031a114c53189ed06e2149c004815317262302060c07313c9000e00180c10fe1038e16d850a81832354426804d130a114c0b883a70c5e28e452281531726222a057cb31093606f41b2811506de0ef4057854116fd000e016839b0fe20d4446a898508a6074c06082150006038c25a8c91074e18c408d8bbd09760e7c09c411b842a26d41fd89d304760f0c60e878081c723544c281d3042a26e41fd811a800708541a984bb08a6)) (q (ReplayFast.packedGroup 6 0x252a060c37715d500860c8802112c5012e2f886891472012a055c7d905662382037c40d02c6056202bcbeb0b462f3201dc027086500864c88021023500ce0398776805b1dc417e883a804325ec010816f072a1e4c1828992804301cc019886d006625ec0168021131601cc01d844d08ca1c4201dcae3106d00ce4c5802100e600b45718167031900b64bd802d131600cc3fb802b02e900ce4bd802d131600840be822300560304082402d823625ec01680330fee088c1608798806700840a4802d01de25ec4c58021157600ec3b08377074a18bc51c855b0fa500b60778021194a0084016803310422764110802b010a01bc2d1403388d6015a016c0ef12f600840198003005a09fc502402d8066000c01682230442200405580d2805b04c4019802d0db102fe2648c67087502ae100846b026202b41048aa902d629da010c021132100b607d847101fa068c0d5833d15d229f40df80cd04110086010819112c500864c2897b131603bc1a78021005a1ad40f780ab047602fc4aa40ab8db202ac59740bf8442041c46a40ab822a12fc0b8402d92f602ac01080ef131630343178627005a08ec0a282e30806111401c80f30d660a6410980d703a2121412180df0f3100b66068631151a19442228955017e03cc01683bd05ca222a055c97b131600840778073023e05bc6168445181a18c43288a8d01562114606862f080600341ca89d6815708840838c05017e00b443b835506ae02aa08fc27d088a1c440018471140903be0c88164817b0d3c0a88a4080c30d3c0a88110804306444c5806112f6008405e80ef0006276c3d1844502f500864bd80610322262c05e802101df000c40340218446000c4ed8445080630346288431085a043431888d5125600844df85a501de0a640958087023e229205ec97b131601840c3802b000606142164061813225ec4c5818900e606543f78c0d0c5e28e403080bd0ec1018622280610e210656111802b058210b422287b0831306443f5898b12f606444f18445085a008c3c740e58312003206fc18b08e20d0c3a6872901ca037c15d84410b2e183419b40b3804602ca0c8c97b031f0de40b7418d80c6060436541898d1e10f45b0418780061fb20c2c44512d505f62328711089a1f7a0bdc023085905d6216844d120d04e6264813882df000c4b7414988d605241a1816f07e62982086c129182604320b7c46b0aaa0c9200ac01d002905966138c7082b71194178404b844612d412680ff03c22934347869316c230e427081d91812012c18b85ba82b32d840a8c5b901d5053e013837718dd052e08e86a4827b00944c9412f86ee2a62090c1df032e0842073c1290a92039a063c1ed018d033e1bb81b8802b0054067411387a2197a006c07d001903e601e815081d701f422c40e1960a062206cc9511286087c3f640cf8772033c1f340d380aa0dec2e240c98192034c06c82f711ed037606e885d11d2055c45440dd80c620cc0ad882881b3113c22388f481af00f400e81af18c103260648a1681a70be412d40c985f20d72063c045179e16bc523408b806e022a032c16102460192061c32d08960ea2060c44d11a902f63e38c4b0fbd02ce022829e815f17542e985cb14722f02055c3a30c62184c176835881330154256408d88ae11344ff4077921e254410c894280df230c037811d13b101be46185c9145100961ca802512dd007e00f820c80cb113c644406382c20b2202bc3d11591013e11e8053003a0e1a024c23d05321f5a01ac21b12210096001897a8037009c29c835a8007071403b8375027a0094001801b0d3e125c1eb8057038a012410b822b12aa0a64055814f0336013c07c80eb03fe00d202bc1c500ee01240eb894a8037006c4c2404980060714012805700c62a941ec869f092e019446a806f022a048c4ea8049192901960a18af480c7015c50f801b80ee0dd400d81c500ee0dd40618129023e2e4446a806500ee030c08a806280df030c03b4065908a183c43f4063838a01dc0118375004a0e945ba8633042e08b200dc06500360e9202bc00302f60092024c3f7078d000e00189628037071455a8375004a06cc6584013843e253a001c1c500ee0dd401281b30006075c00981c5000602cc00d4003800601dc20780e0808312141c3403b807a12f2001c0031309004e19a8099085e0ca2001c01306ea071401280c3022a0124001822f00760372001c0030026030c0208375038a2e4446a8025031a015a024c1c50006004c061804106ea2e4446a804d03b611145cd8be90c5e01bc319404186ea07145c8807b0a5a0a2c06380410182070421780d70191004e06980130f4e071429681290026044c3c6404186e20714308862f17f6105c5cf4003811a278c0e280af06ea02340128b9111aa030c094811f0006215c07188288007071402080af0186045405e8375172223540118049011a009400181210c66167c0ca8ab300c6085c0f680d90bfa0952090c11f022a0e8c5cd844303b60cfc0ba81a702d222a2061cae1038902f60578041017a0dd413281e3038902f60e28041011a02bc1ba8b9111aa02f408f8115025e061205ec367038a1a942d2863102b102be061808d930a0dc402081c502de030404680af038a04a400981130ed902be1b88041011a0e741cd80af17360dc40e2807b004a06cc1a886310c5e) (ReplayFast.packedGroup 6 0x13c45c2402786f603dc59e4003800602640b7401f81ea007a00cc0fd11a9003651c80e48007000c02c4009909a09344c940038f26000c060400788ce050c25883d101e60c8401e80b703461a5400e831d01c1000e3c9800900760e7c1bb8027000e0e94132863100e62e8c54683bd00320034001813b162a02442a082170cdd000e004839f000e099401d80730032003425a8377004e2e8c1de83a50c622a343178305069e000c01c808f042e13142a0882507da11744254003873e001c132803b00e6006417e84b506ee0e943178003060a0d3c016882307260fb441e400d9866003200cc39f04ca01cc1828868801b0bf41bb802717460ef41d286330b3e18c45468305069e2124034840b1046019c4134009801a1d5401d839f003209940398003001a00240158047162210b402587710ed211341c98774808f00ec006879480672f840ab8106801b00ec1cf8377000e0c141d282650c6201cc2d286130f8e0e7c1328073004e0ddc16086a5008e328c5958217022a0bbc420400980760064004800d0ec2103c0c5802b0066026c11184b5162210b455885ab0b461a2451c868f057a2d82019c03b073e0994019400d860a0e7c13280730f8e0c140138377073e09940398ca3109d00261cf803b00320994039807700b61d8c3ae8751001200343af405b8056022c01d801900ee05b4096805b01c603cc5d78259086210b43c5405b811600ac01d8019073e099403b807300f604ac1268bd9020a16ac221805b0be22af2045c01900760e7c132807300ee022c3b0802b0236026e01d87ba81171d443bc877301ae1d9a03dc7510ef21dcc0a2876c80ef0ddc1d28631151a01ec1a7839f04ca01cc01383050b4a01dc5d183bd029e0d4c63d874480f70c141cf826500e6011c3e287c908161f0a03bc07716221a9414b886680ef1f143e480690f81011e09582c080771e4c023807b000e00ec045807711aa053c24281b114c6031203bc187028e2cc40018265004e0ddc0a78ba3090a0ef40d8845f016201dc4a8890f12da25d40fa80c2811701ec0038047013610fc0018377074a053c318848501922cc411f811512d603340458882819b057c0b540c991aa03161bb83a50c6a17c4001895101da243a060c07b00060e7c08f409b94ce011a03dc159000e0c141cb884c808f1fc401dc0070076000c132802706ee0e945ba814f174618c410d8485077a16943528115008e127448740478102036201dc007073e009402383970076009c1bb83a5060a2dd43188217043e026c2ac8844808f001c1cf8025072e011c01dc2c110a20ddc1d2803b0c5e099c0624047860a21241bb83a50c621694352814f004e2e8c5ba821b00f6011a046c4b70bb6138c270853708ee17ea023c515069e105402340098006002202dc12d153d0066003879280130e4c3ac400792960164013837706a60e7c003800900320e5c02d8239165a024446a8003012e0e6c0468b650c62184c1ad848509aa0e14214409789e21544269405b80b2002400c8397042a000c1bb805b12e10066004800700b2009c1bb8019073603040018397012e02345b286310b4a184c1ac835b077a12140c381fd17c2048c13880db1139025e00184f1012e20440678485041503061cd839f004a0ddc1a9839711aa1fc400180c1070a032450389fd089607c2064c377073e009406083a5058218c410b85a5013607f42ac854d0ad6043c17087070de60bac13989d2812f15441bb810308862d94153812e803301640858990801321340b28007012e01140648165000e01641bb800909fa28945ca8231003100260b2800700b22354233814706ee009c00486608193001c53f8164818313c406640078006094c003405b873e0552003c151000d006648b8377091a294420d86110c2a28e431981928013009c1bb86150c2618cc38f80c0800f261400c80590012016c43580070472009c1bb839f006e299c61983cd022a059c318813f0c2613c41ad80c9090a05c4412416797361a0441a413f8c62184c58c835a800f04fc003884f004e0ddc1a78069074a2e8c3188633077a19442cf806702ce20ac43b8bff104d059e0998b06800f0ddc0b486810c6218bc31986130b3e213c1bb834f00d2325c25a883d10460c440038166827f0ddc09f83eb109d016e02d886a82e32d940b5863080b7016c11c8a67006e30cc1e68115004e0ddc41b84530d0218c4309835b090a20b40b5c65108122daa02dc353029e12143a28231040a21a401b800306ee0d3c0348861105a2e4c054817902fe016a0b4c839192e20c20b3c037080d002602c8019130a299c1bb8c3311aa0024445401982ca01643f8898506ee2e4446a800306ee0e5c1cd81670c6216940fe83e30252220c00c895082cf000c5cd89fa82cb01641bb82b682170a843f8402189f20082074c5a50b9606645c7409d832e079202cc18f12c5006619f8169013a016407481730032042a0acc15113250436115810c82a30e7c012414988060d1a0a2c4b5155504c616b8a8f16c102fe05f82b8824f049c2248161048a0442095c21f15b5047e0128a02801b3034201800d0c5d046e111804b0109041e51d8b6081fb25ec57e816e81f7121413c40ef849a262206fc3931351012e2d5804b0b45035e25a842681a7034c4e0811d114d034e09482a8819b11c408140218042))) (q (q (ReplayFast.packedGroup 6 0x1e4c43b80b300d213cc51a810e80a7010444087930046014c04285a3147203c40a9806901aa1e4c0c3806a80a700e403487930046006c26b809500a6020c58185a314721a5c044807900d203543c9801b09ae02540c1809d00d502264b0894102c2027c466405380a600e403480d50112027c4a040898f2601ae4b0895f01662332029c18300d20354029812912bd014e03480d500721e4c00d84d7012a274c4cd89c1013a02cc4704039808201a43c9801b148216c42d2806b0072022401f80d5156a2cac4af80b311aa03cc00980a900a62432044c03f115500e600d879300d201ac0448a410b62169455a8095007202ac595838b121d02ae10780e3017d0226020888a807329042d885a516560d3c2d986210b6e1a24309804500460b44126807d06e618041ee82e700722fea035c793003629042d885a5008201a403589d30112222406a8b2b130624540718154811301a401f896080d7087c1f08bd9025200fc45480d513c101063c980230036010404489d300d6290451d833880d7010404489d3023a01ac0348793003600fc4cf81fd0b4628e4065408980361e4c034804100d602242ad85b10b4a008c28d80d301ba02ac261801302d902ae3c9855b0b6216940118069008201ac044851b01a604040408095007e0aac1f0815d022e02aa06ec99b0236037401f891e81bb130c4a040d38046025c19c8946812f00fc4e040898ab616c42d280230a3607f408a811d05be254a035c041020201a43c9801b010203742ad840d0b6216e42d2861301120d3c55a81fd01d6085c08e89d509e6134424282e706de059c03540898f2603742ad85b10b4a008c28d816300d200fc0208101012a025c044800701a604dc47040d3807e015c4b2408981a6270404489e4812f1e4c06e80230a3601a401f801b012a044c4af803f11d6156c2da86590b6216940e5811707c2085c04b8968822700fc072c00713c50376034803f01ba279c03480950016140c51240dd8f26010406e85a314722d5c46940dd8296274a020c0dd0f2601042d18a3916ae156c034809f11a503763c9801b0082168c51c855b019729044a4404180d2032c23180410f26008c00d84d7007e0f440ad8113013e03942ac8c35012a04040c08793008a006c0af88e911e203744768565096a1adc5b6415f8f26011400d834f12060f5447f40cb80821e4c011834100d2032c5f0809f11a1032e034803f0f26008c1a089e28083006c3c980230682057c0c285b10c2605cc0348041007e278a020c0f30f262ad40be82171542014c1de801d0082032a0c2ca410ab626b20bec793061e2ad20b9c15f0f26008c1a08069007e23545f0895e82bf01a40a1c46307a2326208dc225023a0f82068c40318c5006e01281850036259a027c5590225006e012801b144200940338025144e009406a8095000e223c28f88d8807b054c06c814315a1006e0128067004a0344447815f004a06140688173003600f4011811b02fa03cc237804f03fa04a40c4800b173a2c444924189927a275459581d51379061e0968ad082fb0114011829f11b1046e0af8025030a03440b9801b007a0114011829f11b2038c0278ab503fa04ac09484cf1335013e096804e807b0114011829f080605f44f988af01e6046c497803d01c61ab44e283bd0252097208dc12d059a013e2d18a3918ca03c200dc38b004a280c0af804502e6008c14f80d1081e0614012818703120dcc0c68877052203cc08a8871009e006c08d418d86e60114011829f11b20a44071812912b1062604a817d115e027407189a500f2271410f8438830f27bc48d80951642116c4dc40d182be0094011804501a2289a0c2c025007e019a0bfcb8f0182168a0bec02511dd05ee1c182928183189c51c80c082f30e344c74177871a260a0a4c38d12d9035e0b2805a8183112420181610292136c5b740b1804a035c1268b6f147a03040584175804a264a0b9c025144d05c60128a2082df00944f7416d808a098c526416b871a279a0acc1a9022a05620b4c4f302ed059e279851682cb0bd4349415f804a1ef2060c393018105660a98b02826f045c58140318cc60aec2898136803f02a4018801e821f043c47d41579132237c28f89b682ab2edc46a4151936a2374059879c81fb005c07e414f91e627ec28f88b2826b287c512829f1205007e09a843b003d051e1118229124105161c68068803712140f6801a827f0d3c43a413b84ea22c209cc38b13f504be2af81dc823f005c47d40f59246147c43c40ad936a237428f8896813b02a409684f3046600f407a80ad03fe027208dc23d0bf9043e45d851f1435042e314800c80b3297c02c410793ca2b544e0409d850e0a3418d809c820b046c4cf41038b9a274a05fc135017d02d609980b481eb04b409c40ed8abe2ad2072c56b085502de11180b681c3097c37140db91da046c46d40d982a60dfc031408984560222012c38f004900d6195821904d1000e001803481af000c50c40cf8006272a066c00310310326001875a818b000c3ed40c380061f3a060c00313ed02de001897c8163000c508409b80062052048c0031419023e00188f4811b000c45c408b800622d203dc003128901de001897680e7000c4ae4069800625ea033c00312fd016e00189f480b3000c3d540478006202201dc003102d00e628a808c805b) (ReplayFast.packedGroup 6 0x2c016800f012a2ed40dd802f04be01fc1a586e101de251a006c025001a002c016800f00be251a006c00d0026312c2db85f1004e2644005802d0052003c126848b003a10fc04b83730716271a009c02d001e05da006c00f02e2003c02e801311f6135c4c8800b001a00b2009c00f00ba2644005802d0052122c468846f0716004c14289e28067053416f4031801e00043f7402382220934011402d800a003c52f80768057003c03b4029922e074c0054027801e2882011c5b50cb216dc3448565089e05840538276801f01a4005805f00d20e34007898a803f00dc09980b50125003e0078161089205d40128069001602544a5824d16c2049c2da865901a2007c23680e0803f104c4ec401d83ea00d200dc24d0e59004e1be82ca801f002c53388d4801b02544a5830914c6199c11c84f309a20eac29085010aba00b409080a2801700043f84005800200ea001c045049a30a2000c001028a002a000c0690022000c000803f002e0e0c01289ab008627bc482802b053e05e2001c1710003261401f838d1316003c001817b002e0014009817f00020032009c09911e5003e001817b002e013400288d5001b058459d865d01a100164f88907005605fa001c00f001a001404c805b004a01ec03380030631001604c80f701fa0014006802501020a3c00d8013003e0b140fe85a31472002451e896e80130254004894a8037026400d804d12dd006e04c800f001a009404a80a517b2168c51c894b149a002451e8a02801f003c02a8026801f006c00780fd001a00740118029043e2f6418c85a3119e28e4088814880530934465895100660594183887f024a2ce40db4023804a073c012897311b20a740bc401d8036003c4cd80fd001a00ac46489430246013459a8161071a252200dc00f01fa0034067807b0036048c46a401b804a035c033400f81ee03f4002800d010208f421d82990336003c00d83bd009203e405c848508e604545f2401b80360dbc62d830b00ed006e59e84731742006c5e5400f871a003a00dc11501f5003e0078383000a003407b819b087608f407e808100360ef402480f9093201d400a83fd07f211b453a401b81ee066c14c843b00360e1c24284ff04f1006e07b801d179604540a7802502ca264a007c0f7087603f4006838d0159001607b80fd001e006c01180290abe00c401c819b071623244a3887d000a250a01cc01b005200c4114802301fa00340158879118a2cdc07a8393028d00c62af80f70876139a014c023001e03f40ba800d0056237c0148b39136205fc1c689b6805303f401188df001a00ac44c8157166e037a011c01b01fa05d407b800d0102088c09588d50066223421d83b68037003c1c18175001a252c1268bd90b56168c2f88a39149a010c49f81ed04d5003e07e8175001a2354007807b17b2168c51c804b0161003e05b807a801b003c01f800f001a05aa008c28f0706118c1e88b67075e29ac215400d801a003e5858072801b009402e8017001e00440b0803f134a003409281e7089205fc06080010ba6193c2b38b3f00620672006c435001a00fc4d1801102c202144ce840d022e02bc1e8801316f6266c03289ba801f003c00b801a801f005c0118111001e16c2009c463009d003e2d2803f1656003c2d28b2b007e004c01f80f702c22434652843b12be03a4440400f8102021c61d811702460144486400d801601740078223003605845d482dd0be21a24011824d03c203fc22a800d190a30e428885a303b211dc5ce81fb0bc2124a011c03f02dd006e01f88cc801f003c008c03f11b5003e012805d007e00444d2840d00ae12d41a3899b001e168c4ce8b9d194a247a008c025007e01c444889a5080605fc0f3844900520ef4086891f18f6266a005c01b0f26008c03480410072014c01f8011001600f4035810501b602cc042406b807a002c0088039008201a43c9804500fa01ac43b8079025d01ae01e800b00d501f6005803d00720104034889501aa05444d6403d808201a43c9807d01aa22fc01e8b03022a0b7a03ec07d00161e4c4c280b311a901f60348793007e02544b0845b0271002e0088069007e025403e808300160392041c039008221f40348039011201f603e8039129201f403480110f26008c00d809f020501f620780f300d211bc0088053007201043c9801b09ae01f404f809d0942020c08a8129014206ac4ec8109063e111c20c408388de03cc04e800b007e008c581808302a616a45688a55025a04ea04ec34902b202ea03ec4b5007e01f404e80ed0b5a04fc4d0409d81e611bc01f89410282100c25a807d069e04fc1c485b90c5603c40a98bc3034a26ec19385650a8a111c2bd401180a600e44a6805300d21e4c0118095013a00441b780a9013e001c5a089d5143e28940738a2c8153014c02088c10f26014c0348023008a035409a409d80d200fc4f6805380d200fc0294085912203544ce405380a60212044c0d5128d021601c894a80d701a406a80390f2626d446480b3135d014e0298069012a140c3c9898b11aa02cc034805300d603544c2406b80d201043c9806b010a02740448888813b025428140898102018c581811505be1f2a042c039008221f2035c039008201ac43e407990ee02cc0a1889280d70104444823700d213cc3c9802300d6059c0b48c6d06de091c063406b8082)) (q (ReplayFast.packedGroup 4 0x2e0068033001a017c005800f135d003600780011036001401f8009004a000406a80110eae1d943a9834f096a0e2c5e98b6c8017003c000800b007e003404d8af1019100361e9803f001e2bbc02c400b80120094000800b001a00c406a80150eae1d943a9834f00dd005601280010fea00c407b83830982005c21a838b002a01b400e400d80160024012800f0002033404d80c9008e2ce407e80c3001a0312005c00f004e016400780fd00e6002c0b080d9011d002e0058b390055002e00c80fd086a02540c08029029a006c0054029801200940078091001a022a00dc2650012009425d809502b613ec12f801b0279002e04a843504ca03f40c0800909760094067800b011a046427c872a804f003c01389e3029a2b0c3d34027986600940078027144230cc0138025029a2b0c3cb40278066299c00788fb0012299c031800f00c2002c098840d10f630b444f400b80120cac0054023800203140048025019a10d425d82650046008200ec0010fbe00241268001022216dc2f88ad51009004e20680bc801b1034030400b84420024136810b0bd900260048a5f00150026016800f0012047c0064009831600944c8800b005a025400984f309de003460e8ac3005e0bec12f807f00121b82006c00d001e1ec2009c00d001e1ec40c580251322) (q (ReplayFast.packedGroup 3 0x16dc2f88009043a09340038003007e000453384bb001e239c4968c2d020d001e000803300070004012800f0006297c0484001800a10d40078001012a003404d80070045003600580050012003401280010062035440f80130fa5003600a80110007002c0028009096a000c2b28265086a009425d8020800b0004006803b001a001400ac001007e1faa008c0250002033401f880e800b00340128001103e00241a7800b008a12d45b6800d001e000440d8005001a000406a87d2800b0014006c069006601a402f803f14ce002c02284350012009400780951366267425a834f16da007c449400b8016003c03b8a5f0019) (ReplayFast.packedGroup 1 0x1a41c8884d028a262c012800f000e2624003800114ce002c02284350012003c04a84b500060d3c5b6801f1175000e002800b1482))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17743 : (runProg 6 (evenMask 217) (s17743,get4 s17743 0) p17743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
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
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h56 h72 h74 h85 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6433 u21 21) u52 52) u85 85) u116 116)
  have u89 := (R (R (R (R Z6434 u21 21) u52 52) u85 85) u116 116)
  have u59 := (R (R (R (R Z6435 u21 21) u52 52) u85 85) u116 116)
  have u123 := (R (R (R (R Z6436 u21 21) u52 52) u85 85) u116 116)
  have good : Claims4 f s17743 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6983,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,(R (R Z7791 u52 52) u116 116),Z1018,Z1018⟩,(R u108 Z2275 108),Z3596⟩,⟨⟨Z247,(R (R Z7322 u21 21) u85 85),Z247,Z247⟩,Z1245,(R u121 Z2529 121),Z3816⟩,⟨⟨Z618,Z7482,Z618,Z618⟩,Z1548,(R u121 Z2931 121),(R (R Z4862 u8 8) u72 72)⟩,⟨⟨Z772,(R (R Z7611 u21 21) u85 85),Z772,Z772⟩,(R u108 Z1859 108),Z3295,Z6774⟩⟩,⟨⟨⟨Z35,(R (R Z7033 u52 52) u116 116),Z35,Z35⟩,⟨Z1110,(R (R Z7838 u52 52) u116 116),Z1110,Z1110⟩,(R Z2353 u38 38),Z3645⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z7349 u52 52) u116 116),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z2590 u116 116),Z3862⟩,⟨⟨Z681,Z7503,Z681,Z681⟩,(R u91 Z1590 91),(R u121 Z2977 121),(R (R (R Z4898 u8 8) u56 56) u72 72)⟩,⟨⟨(R Z824 u72 72),(R (R Z7648 u52 52) u116 116),(R Z824 u72 72),(R Z824 u72 72)⟩,(R (R (R Z2032 u38 38) u39 39) u56 56),Z3359,Z6837⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7092,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1141,(R Z2406 u39 39),Z3713⟩,⟨⟨(R u27 Z518 27),(R (R Z7392 u52 52) u116 116),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1403 27),(R (R Z2774 u38 38) u56 56),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u74 Z709 74),(R (R Z7568 u21 21) u85 85),(R u74 Z709 74),(R u74 Z709 74)⟩,Z1647,Z3158,Z5452⟩,⟨⟨Z914,Z7691,Z914,Z914⟩,Z2134,Z3433,Z6885⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z7141 u52 52) u116 116),(R Z162 u8 8),(R Z162 u8 8)⟩,(R Z1198 u85 85),(R u108 Z2468 108),Z3762⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z7434,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,(R (R Z1498 u85 85) u89 89),(R (R Z2829 u39 39) u56 56),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z733,(R (R Z7592 u21 21) u85 85),Z733,Z733⟩,(R (R Z1761 u97 97) u102 102),Z3209,(R (R Z6727 u52 52) u116 116)⟩,⟨⟨(R u91 Z970 91),Z7754,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u108 Z2197 108),Z3509,(R (R Z6946 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6993,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1029,Z7803,Z1029,Z1029⟩,(R u37 Z2285 37),Z3615⟩,⟨⟨(R Z272 u38 38),(R (R Z7327 u21 21) u85 85),(R Z272 u38 38),(R Z272 u38 38)⟩,(R Z1251 u72 72),Z2551,Z3824⟩,⟨⟨Z647,(R (R Z7489 u21 21) u85 85),Z647,Z647⟩,(R u27 Z1558 27),(R u121 Z2942 121),(R (R Z4869 u8 8) u72 72)⟩,⟨⟨Z776,(R (R Z7621 u21 21) u85 85),Z776,Z776⟩,(R (R (R u37 Z1888 37) u38 38) u39 39),Z3306,(R (R Z6802 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7058,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R (R Z7845 u52 52) u116 116),Z1114,Z1114⟩,Z2371,Z3663⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z7357,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u91 Z1387 91),Z2613,Z3875⟩,⟨⟨Z691,(R (R Z7518 u52 52) u116 116),Z691,Z691⟩,Z1614,(R u121 Z2982 121),(R Z5038 u56 56)⟩,⟨⟨(R Z828 u72 72),Z7657,(R Z828 u72 72),(R Z828 u72 72)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),Z3376,(R (R Z6852 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7101 u21 21) u85 85),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1154,Z2439,Z3721⟩,⟨⟨(R u27 Z531 27),(R (R Z7411 u21 21) u85 85),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1424 91),Z2790,(R (R Z4770 u8 8) u72 72)⟩,⟨⟨Z713,(R (R Z7573 u21 21) u85 85),Z713,Z713⟩,Z1652,Z3174,(R Z5495 u56 56)⟩,⟨⟨Z930,(R (R Z7701 u52 52) u116 116),Z930,Z930⟩,(R u108 Z2145 108),Z3441,Z6898⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z7167 u52 52) u116 116),(R Z167 u8 8),(R Z167 u8 8)⟩,(R Z1222 u8 8),Z2476,Z3778⟩,⟨⟨(R u74 Z592 74),Z7448,(R u74 Z592 74),(R u74 Z592 74)⟩,Z1507,Z2893,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z752,(R (R Z7596 u21 21) u85 85),Z752,Z752⟩,(R Z1787 u39 39),(R Z3234 u59 59),Z6733⟩,⟨⟨(R u91 Z979 91),Z7760,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u108 Z2252 108),Z3530,(R (R Z6960 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7004,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1039 u116 116),Z7809,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z2330,Z3632⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z7333,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,(R (R Z1330 u10 10) u25 25),(R Z2563 u52 52),Z3839⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z7493 u21 21) u85 85),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u27 Z1566 27),(R u57 Z2951 57),(R (R (R Z4885 u8 8) u56 56) u72 72)⟩,⟨⟨Z783,(R (R (R (R Z7627 u21 21) u52 52) u85 85) u116 116),Z783,Z783⟩,(R u103 (R u101 Z1988 101) 103),Z3317,(R (R Z6812 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z7068,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1133,(R (R Z2379 u102 102) u109 109),Z3690⟩,⟨⟨(R u74 Z498 74),Z7361,(R u74 Z498 74),(R u74 Z498 74)⟩,Z1394,(R (R Z2642 u116 116) u123 123),Z3886⟩,⟨⟨Z701,(R (R Z7535 u52 52) u116 116),Z701,Z701⟩,Z1623,(R (R Z3100 u116 116) u123 123),(R Z5294 u56 56)⟩,⟨⟨(R u65 Z866 65),Z7675,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u57 Z2067 57),Z3384,(R (R Z6870 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7105 u21 21) u85 85),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1168,Z2449,Z3743⟩,⟨⟨(R u91 Z555 91),(R (R Z7417 u21 21) u85 85),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1429 91),(R (R Z2802 u102 102) u117 117),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z721,(R (R Z7579 u21 21) u85 85),Z721,Z721⟩,(R u37 (R u1 Z1672 1) 37),Z3198,Z6713⟩,⟨⟨Z934,Z7721,Z934,Z934⟩,(R u108 (R u74 Z2156 74) 108),Z3463,Z6926⟩⟩,⟨⟨⟨(R Z189 u72 72),Z7296,(R Z189 u72 72),(R Z189 u72 72)⟩,Z1228,(R u108 Z2480 108),Z3786⟩,⟨⟨(R u74 Z603 74),Z7452,(R u74 Z603 74),(R u74 Z603 74)⟩,Z1525,Z2900,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z757,(R (R Z7602 u21 21) u85 85),Z757,Z757⟩,Z1819,Z3264,Z6739⟩,⟨⟨Z995,(R (R Z7765 u52 52) u116 116),Z995,Z995⟩,(R u108 Z2264 108),Z3550,(R (R (R (R Z6967 u21 21) u52 52) u85 85) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7014,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1106,Z7815,Z1106,Z1106⟩,Z2345,Z3639⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z7340,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,(R u74 Z1350 74),Z2585,Z3858⟩,⟨⟨Z674,(R (R Z7498 u21 21) u85 85),Z674,Z674⟩,(R u91 Z1580 91),(R u121 Z2973 121),(R (R (R Z4890 u8 8) u56 56) u72 72)⟩,⟨⟨Z796,Z7633,Z796,Z796⟩,(R u103 (R u101 Z1998 101) 103),Z3341,(R (R Z6817 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7079,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1137,Z2392,Z3707⟩,⟨⟨(R u74 Z508 74),Z7375,(R u74 Z508 74),(R u74 Z508 74)⟩,(R u27 Z1399 27),(R u37 Z2714 37),(R Z4573 u56 56)⟩,⟨⟨Z705,(R (R Z7562 u52 52) u116 116),Z705,Z705⟩,Z1631,(R u57 Z3118 57),Z5431⟩,⟨⟨Z896,(R (R Z7683 u52 52) u116 116),Z896,Z896⟩,(R u121 Z2106 121),Z3390,Z6877⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7124 u52 52) u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1183,(R Z2458 u44 44),Z3754⟩,⟨⟨Z565,(R (R Z7421 u21 21) u85 85),Z565,Z565⟩,Z1477,Z2819,(R (R (R Z4809 u8 8) u56 56) u72 72)⟩,⟨⟨Z727,(R (R Z7586 u21 21) u85 85),Z727,Z727⟩,(R Z1734 u38 38),Z3204,Z6722⟩,⟨⟨(R u27 Z945 27),(R (R Z7729 u52 52) u116 116),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u74 Z2161 74),Z3475,Z6936⟩⟩,⟨⟨⟨(R Z193 u72 72),Z7308,(R Z193 u72 72),(R Z193 u72 72)⟩,Z1234,(R u57 Z2493 57),Z3792⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R (R Z7464 u52 52) u116 116),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,Z1539,(R Z2908 u116 116),(R (R Z4849 u8 8) u72 72)⟩,⟨⟨Z763,(R (R Z7607 u21 21) u85 85),Z763,Z763⟩,(R u108 Z1846 108),Z3283,Z6745⟩,⟨⟨(R Z1011 u52 52),(R (R Z7783 u52 52) u116 116),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u108 Z2271 108),Z3575,Z6972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6986,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1021,(R (R Z7792 u52 52) u116 116),Z1021,Z1021⟩,(R u37 Z2278 37),Z3599⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z7323 u21 21) u85 85),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R Z1248 u72 72),(R (R Z2537 u97 97) u117 117),Z3817⟩,⟨⟨Z619,(R (R Z7483 u52 52) u116 116),Z619,Z619⟩,Z1551,(R u121 Z2932 121),(R (R (R Z4864 u8 8) u56 56) u72 72)⟩,⟨⟨Z773,(R (R Z7618 u21 21) u85 85),Z773,Z773⟩,(R u108 Z1862 108),Z3301,(R (R Z6775 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7054,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,(R (R Z7839 u52 52) u116 116),Z1111,Z1111⟩,(R Z2354 u38 38),Z3649⟩,⟨⟨Z406,Z7351,Z406,Z406⟩,(R u91 Z1379 91),(R Z2591 u116 116),Z3864⟩,⟨⟨Z685,Z7507,Z685,Z685⟩,(R u91 Z1591 91),(R u121 Z2978 121),(R (R (R Z4899 u8 8) u56 56) u72 72)⟩,⟨⟨(R Z825 u72 72),Z7649,(R Z825 u72 72),(R Z825 u72 72)⟩,(R (R (R Z2033 u8 8) u38 38) u39 39),Z3372,Z6839⟩⟩,⟨⟨⟨Z88,(R (R Z7095 u21 21) u85 85),Z88,Z88⟩,(R Z1145 u85 85),Z2435,Z3716⟩,⟨⟨(R u27 Z522 27),(R (R Z7394 u52 52) u116 116),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1404 27),(R (R Z2776 u38 38) u56 56),(R (R (R Z4747 u8 8) u56 56) u72 72)⟩,⟨⟨(R u74 Z710 74),(R (R Z7569 u21 21) u85 85),(R u74 Z710 74),(R u74 Z710 74)⟩,Z1648,Z3168,Z5458⟩,⟨⟨Z921,(R (R Z7693 u52 52) u116 116),Z921,Z921⟩,(R (R Z2140 u10 10) u44 44),Z3434,Z6890⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z7148 u52 52) u116 116),(R Z163 u8 8),(R Z163 u8 8)⟩,(R Z1200 u85 85),(R u108 Z2472 108),Z3763⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z7438,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,Z1500,(R (R Z2830 u39 39) u56 56),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨Z739,(R (R (R (R Z7593 u21 21) u52 52) u85 85) u116 116),Z739,Z739⟩,(R Z1762 u97 97),Z3210,Z6728⟩,⟨⟨(R u91 Z971 91),(R (R Z7755 u52 52) u116 116),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 Z2201 108),Z3510,Z6949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6995,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1032,(R (R Z7804 u52 52) u116 116),Z1032,Z1032⟩,(R u37 Z2290 37),Z3616⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R (R Z7328 u21 21) u52 52) u85 85) u116 116),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R Z1252 u72 72),Z2558,Z3830⟩,⟨⟨(R Z665 u69 69),(R (R Z7490 u21 21) u85 85),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u27 Z1559 27),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R (R Z4872 u8 8) u56 56) u72 72)⟩,⟨⟨Z777,(R (R (R (R Z7623 u21 21) u52 52) u85 85) u116 116),Z777,Z777⟩,(R u103 (R u101 Z1985 101) 103),Z3308,Z6803⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7063,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1115,(R (R Z7849 u52 52) u116 116),Z1115,Z1115⟩,(R (R Z2376 u102 102) u109 109),Z3666⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z7358 u52 52) u116 116),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u91 Z1388 91),(R (R Z2616 u52 52) u59 59),Z3880⟩,⟨⟨(R Z694 u10 10),Z7522,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1620,Z3052,(R Z5069 u56 56)⟩,⟨⟨(R Z829 u72 72),(R (R Z7663 u52 52) u116 116),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u103 Z2043 103),Z3378,Z6857⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7102 u21 21) u85 85),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1157,Z2443,Z3722⟩,⟨⟨(R u91 Z544 91),(R (R Z7412 u21 21) u85 85),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1425 91),Z2792,(R (R (R Z4780 u8 8) u56 56) u72 72)⟩,⟨⟨(R u74 Z714 74),(R (R (R (R Z7574 u21 21) u52 52) u85 85) u116 116),(R u74 Z714 74),(R u74 Z714 74)⟩,Z1656,Z3178,Z5498⟩,⟨⟨Z931,(R (R Z7708 u52 52) u116 116),Z931,Z931⟩,(R u108 (R u74 Z2147 74) 108),Z3443,Z6917⟩⟩,⟨⟨⟨Z183,(R (R Z7168 u52 52) u116 116),Z183,Z183⟩,(R (R Z1224 u8 8) u56 56),Z2477,Z3780⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R (R Z7449 u52 52) u116 116),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,Z1508,Z2894,(R (R Z4831 u8 8) u72 72)⟩,⟨⟨Z753,(R (R Z7599 u21 21) u85 85),Z753,Z753⟩,(R Z1788 u39 39),(R Z3258 u123 123),Z6736⟩,⟨⟨Z985,Z7761,Z985,Z985⟩,(R u108 Z2254 108),Z3538,(R (R Z6961 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7005 u52 52) u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1040 u116 116),(R (R Z7812 u52 52) u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z2332,Z3633⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z7337,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1344,(R Z2565 u52 52),Z3840⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z7495 u21 21) u85 85),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u27 Z1570 27),(R u57 Z2952 57),(R (R Z4886 u8 8) u72 72)⟩,⟨⟨Z784,(R (R (R (R Z7628 u21 21) u52 52) u85 85) u116 116),Z784,Z784⟩,(R u103 (R u101 Z1995 101) 103),Z3319,(R (R (R (R Z6814 u21 21) u52 52) u85 85) u116 116)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7072,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1134,(R (R Z2380 u102 102) u109 109),Z3691⟩,⟨⟨(R u74 Z504 74),(R (R Z7366 u52 52) u116 116),(R u74 Z504 74),(R u74 Z504 74)⟩,(R u27 Z1395 27),(R (R Z2645 u116 116) u123 123),Z3890⟩,⟨⟨(R u74 Z702 74),(R (R Z7542 u52 52) u116 116),(R u74 Z702 74),(R u74 Z702 74)⟩,Z1626,(R u57 Z3106 57),Z5321⟩,⟨⟨Z883,Z7676,Z883,Z883⟩,(R u57 Z2070 57),Z3385,Z6873⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7112,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1169 u21 21),Z2450,Z3746⟩,⟨⟨(R u91 Z557 91),(R (R Z7418 u21 21) u85 85),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1457,(R (R Z2803 u102 102) u117 117),(R (R Z4803 u8 8) u72 72)⟩,⟨⟨Z724,(R (R Z7582 u21 21) u85 85),Z724,Z724⟩,Z1712,Z3199,Z6715⟩,⟨⟨Z935,(R (R Z7723 u52 52) u116 116),Z935,Z935⟩,(R u108 (R u74 Z2158 74) 108),Z3469,(R (R Z6928 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z7297,(R Z190 u72 72),(R Z190 u72 72)⟩,Z1229,Z2481,Z3787⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R (R Z7457 u52 52) u116 116),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,Z1526,Z2901,(R (R Z4839 u8 8) u72 72)⟩,⟨⟨Z758,(R (R Z7603 u21 21) u85 85),Z758,Z758⟩,Z1822,Z3265,Z6742⟩,⟨⟨Z1000,Z7766,Z1000,Z1000⟩,(R u108 Z2265 108),Z3564,(R (R Z6968 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7023 u52 52) u116 116),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1107,(R (R Z7833 u52 52) u116 116),Z1107,Z1107⟩,Z2348,Z3641⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z7343,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,(R u74 Z1353 74),Z2586,Z3859⟩,⟨⟨Z675,(R (R Z7499 u21 21) u85 85),Z675,Z675⟩,(R u91 Z1584 91),(R u121 Z2974 121),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨(R Z799 u8 8),(R (R Z7639 u52 52) u116 116),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u103 (R u101 Z1999 101) 103),Z3351,Z6819⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7086,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1138,Z2395,Z3708⟩,⟨⟨(R u74 Z509 74),(R (R Z7384 u52 52) u116 116),(R u74 Z509 74),(R u74 Z509 74)⟩,(R u27 Z1400 27),Z2753,(R Z4605 u56 56)⟩,⟨⟨Z706,(R (R Z7563 u52 52) u116 116),Z706,Z706⟩,Z1640,(R u121 Z3132 121),Z5432⟩,⟨⟨Z898,(R (R Z7684 u52 52) u116 116),Z898,Z898⟩,(R (R Z2112 u97 97) u109 109),Z3401,(R (R Z6878 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7126,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1184,(R Z2460 u44 44),Z3756⟩,⟨⟨Z570,Z7424,Z570,Z570⟩,Z1489,Z2821,(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z728,(R (R Z7588 u21 21) u85 85),Z728,Z728⟩,(R Z1735 u38 38),Z3205,Z6723⟩,⟨⟨(R u27 Z954 27),Z7735,(R u27 Z954 27),(R u27 Z954 27)⟩,Z2170,Z3477,Z6938⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z7314,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1236,(R u57 Z2499 57),Z3810⟩,⟨⟨(R u108 Z609 108),(R (R Z7475 u52 52) u116 116),(R u108 Z609 108),(R u108 Z609 108)⟩,Z1540,Z2909,(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z764,(R (R (R (R Z7608 u21 21) u52 52) u85 85) u116 116),Z764,Z764⟩,(R u108 Z1853 108),(R Z3288 u56 56),Z6746⟩,⟨⟨(R Z1013 u52 52),(R (R Z7787 u52 52) u116 116),(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u108 Z2272 108),Z3577,Z6976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6988 u52 52) u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1026,(R (R Z7793 u52 52) u116 116),Z1026,Z1026⟩,(R u37 Z2281 37),Z3603⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z7324 u21 21) u85 85),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1249,Z2541,Z3818⟩,⟨⟨Z640,(R (R Z7484 u52 52) u116 116),Z640,Z640⟩,Z1552,(R u121 Z2933 121),(R (R Z4866 u8 8) u72 72)⟩,⟨⟨Z774,(R (R (R (R Z7619 u21 21) u52 52) u85 85) u116 116),Z774,Z774⟩,(R Z1867 u116 116),Z3302,(R (R Z6789 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7055 u21 21) u85 85),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1112,(R (R Z7843 u52 52) u116 116),Z1112,Z1112⟩,(R Z2355 u38 38),Z3651⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z7353,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,(R u91 Z1380 91),(R Z2593 u116 116),Z3866⟩,⟨⟨Z686,Z7510,Z686,Z686⟩,(R u91 Z1596 91),(R u121 Z2979 121),(R (R (R Z4900 u8 8) u56 56) u72 72)⟩,⟨⟨Z826,Z7650,Z826,Z826⟩,(R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56),Z3373,Z6842⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7096 u21 21) u85 85),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1147,Z2437,Z3718⟩,⟨⟨(R u27 Z524 27),Z7399,(R u27 Z524 27),(R u27 Z524 27)⟩,(R u91 Z1421 91),(R (R Z2777 u38 38) u56 56),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨Z711,(R (R Z7570 u21 21) u85 85),Z711,Z711⟩,Z1649,Z3172,Z5462⟩,⟨⟨Z922,Z7695,Z922,Z922⟩,(R (R Z2141 u10 10) u44 44),Z3437,Z6895⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z7159 u52 52) u116 116),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1201,(R u108 Z2473 108),Z3775⟩,⟨⟨(R Z590 u44 44),(R (R Z7440 u52 52) u116 116),(R Z590 u44 44),(R Z590 u44 44)⟩,Z1501,Z2887,(R (R Z4824 u8 8) u72 72)⟩,⟨⟨Z747,(R (R Z7594 u21 21) u85 85),Z747,Z747⟩,(R (R Z1763 u97 97) u102 102),Z3219,Z6729⟩,⟨⟨(R u91 Z973 91),Z7756,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u108 Z2203 108),Z3512,Z6953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6997 u52 52) u116 116),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1037 u116 116),Z7806,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u37 Z2291 37),Z3618⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z7329 u21 21) u85 85),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,(R Z1253 u72 72),Z2560,Z3833⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z7491 u21 21) u85 85),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u27 Z1560 27),(R u57 Z2949 57),(R (R Z4874 u8 8) u72 72)⟩,⟨⟨Z778,(R (R Z7624 u21 21) u85 85),Z778,Z778⟩,(R u103 (R u101 Z1986 101) 103),Z3315,(R (R Z6807 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7064 u52 52) u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1117 u21 21),(R (R Z7850 u52 52) u116 116),(R Z1117 u21 21),(R Z1117 u21 21)⟩,(R (R Z2377 u102 102) u109 109),Z3670⟩,⟨⟨(R u65 Z443 65),Z7359,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1390 91),(R (R Z2618 u52 52) u59 59),Z3881⟩,⟨⟨(R u74 Z698 74),Z7525,(R u74 Z698 74),(R u74 Z698 74)⟩,Z1621,(R (R Z3074 u52 52) u59 59),(R Z5231 u56 56)⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z7673,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,Z2054,Z3380,(R (R Z6859 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z7103 u21 21) u52 52) u85 85) u116 116),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1158,Z2444,Z3724⟩,⟨⟨(R u91 Z550 91),(R (R Z7413 u21 21) u85 85),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1427 91),(R (R Z2800 u102 102) u117 117),(R (R Z4789 u8 8) u72 72)⟩,⟨⟨(R u74 Z715 74),(R (R Z7575 u21 21) u85 85),(R u74 Z715 74),(R u74 Z715 74)⟩,Z1658,Z3192,(R Z5734 u56 56)⟩,⟨⟨Z932,Z7718,Z932,Z932⟩,(R u74 Z2150 74),Z3446,Z6921⟩⟩,⟨⟨⟨Z187,(R (R Z7169 u52 52) u116 116),Z187,Z187⟩,(R (R Z1225 u8 8) u56 56),(R u108 Z2478 108),Z3783⟩,⟨⟨(R u108 Z600 108),Z7450,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1511,Z2895,(R (R (R Z4834 u8 8) u56 56) u72 72)⟩,⟨⟨Z754,(R (R Z7600 u21 21) u85 85),Z754,Z754⟩,(R Z1791 u39 39),(R Z3262 u123 123),Z6737⟩,⟨⟨Z989,(R (R Z7763 u52 52) u116 116),Z989,Z989⟩,(R u108 Z2256 108),Z3545,(R (R Z6962 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7010,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1041 u116 116),(R (R Z7813 u52 52) u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z2336,Z3635⟩,⟨⟨Z300,Z7338,Z300,Z300⟩,(R u74 Z1345 74),Z2574,Z3841⟩,⟨⟨Z671,(R (R Z7496 u21 21) u85 85),Z671,Z671⟩,(R u27 Z1571 27),(R u57 Z2954 57),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨Z789,(R (R (R (R Z7629 u21 21) u52 52) u85 85) u116 116),Z789,Z789⟩,(R u103 (R u101 Z1996 101) 103),Z3322,(R (R Z6815 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7077,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1135,Z2382,Z3694⟩,⟨⟨(R u74 Z506 74),Z7371,(R u74 Z506 74),(R u74 Z506 74)⟩,(R u27 Z1396 27),(R u37 Z2703 37),(R (R (R Z4033 u8 8) u56 56) u72 72)⟩,⟨⟨(R u74 Z703 74),(R (R Z7553 u52 52) u116 116),(R u74 Z703 74),(R u74 Z703 74)⟩,Z1628,(R u57 Z3110 57),Z5422⟩,⟨⟨Z884,(R (R Z7678 u52 52) u116 116),Z884,Z884⟩,(R u57 Z2074 57),Z3386,(R (R Z6874 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7114 u52 52) u116 116),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1180,Z2451,Z3749⟩,⟨⟨(R u91 Z558 91),(R (R (R (R Z7419 u21 21) u52 52) u85 85) u116 116),(R u91 Z558 91),(R u91 Z558 91)⟩,(R (R Z1469 u21 21) u25 25),(R (R Z2804 u102 102) u117 117),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z725,(R (R (R (R Z7584 u21 21) u52 52) u85 85) u116 116),Z725,Z725⟩,Z1726,Z3200,(R (R Z6718 u21 21) u85 85)⟩,⟨⟨(R u27 Z938 27),(R (R Z7727 u52 52) u116 116),(R u27 Z938 27),(R u27 Z938 27)⟩,(R u108 (R u74 Z2159 74) 108),Z3470,(R (R Z6933 u21 21) u85 85)⟩⟩,⟨⟨⟨Z191,Z7301,Z191,Z191⟩,Z1231,Z2485,Z3789⟩,⟨⟨(R u74 Z605 74),Z7462,(R u74 Z605 74),(R u74 Z605 74)⟩,Z1530,Z2905,(R (R (R Z4845 u8 8) u56 56) u72 72)⟩,⟨⟨Z759,(R (R Z7604 u21 21) u85 85),Z759,Z759⟩,Z1825,Z3267,Z6743⟩,⟨⟨Z1001,(R (R Z7772 u52 52) u116 116),Z1001,Z1001⟩,(R u108 Z2266 108),Z3572,(R (R Z6969 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7031 u52 52) u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z7836,Z1108,Z1108⟩,(R Z2350 u38 38),Z3642⟩,⟨⟨(R Z326 u39 39),Z7344,(R Z326 u39 39),(R Z326 u39 39)⟩,(R Z1355 u89 89),Z2587,Z3860⟩,⟨⟨Z679,(R (R Z7500 u21 21) u85 85),Z679,Z679⟩,(R u91 Z1585 91),(R u121 Z2975 121),(R (R Z4892 u8 8) u72 72)⟩,⟨⟨(R Z801 u8 8),Z7646,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u103 (R u101 Z2000 101) 103),Z3352,(R (R Z6825 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z7090,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1139,Z2398,Z3710⟩,⟨⟨(R u74 Z510 74),Z7386,(R u74 Z510 74),(R u74 Z510 74)⟩,(R u27 Z1401 27),Z2760,(R Z4657 u56 56)⟩,⟨⟨Z707,Z7564,Z707,Z707⟩,Z1642,(R u121 Z3138 121),Z5441⟩,⟨⟨Z906,Z7685,Z906,Z906⟩,Z2117,Z3403,(R (R Z6879 u52 52) u116 116)⟩⟩,⟨⟨⟨Z141,Z7132,Z141,Z141⟩,(R Z1195 u85 85),(R u108 Z2462 108),Z3757⟩,⟨⟨Z582,(R (R Z7430 u52 52) u116 116),Z582,Z582⟩,(R (R Z1494 u85 85) u89 89),Z2824,(R (R Z4813 u8 8) u72 72)⟩,⟨⟨Z729,(R (R Z7589 u21 21) u85 85),Z729,Z729⟩,(R Z1737 u38 38),Z3207,Z6725⟩,⟨⟨(R u91 Z964 91),(R (R Z7737 u52 52) u116 116),(R u91 Z964 91),(R u91 Z964 91)⟩,Z2181,Z3491,Z6940⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z7320 u21 21) u85 85),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1238,(R u121 Z2516 121),Z3811⟩,⟨⟨(R u108 Z610 108),Z7478,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1542,(R u57 Z2926 57),(R (R (R Z4855 u8 8) u56 56) u72 72)⟩,⟨⟨Z765,(R (R Z7609 u21 21) u85 85),Z765,Z765⟩,(R u108 Z1855 108),Z3293,(R (R Z6766 u21 21) u85 85)⟩,⟨⟨(R Z1014 u52 52),Z7789,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u108 Z2273 108),Z3578,(R (R Z6978 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6992,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1027,Z7796,Z1027,Z1027⟩,(R u37 Z2284 37),Z3613⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z7326 u21 21) u85 85),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R Z1250 u72 72),Z2547,Z3823⟩,⟨⟨Z642,(R (R Z7485 u52 52) u116 116),Z642,Z642⟩,(R u27 Z1554 27),(R u121 Z2939 121),(R (R Z4867 u8 8) u72 72)⟩,⟨⟨Z775,(R (R Z7620 u21 21) u85 85),Z775,Z775⟩,(R u37 Z1885 37),Z3303,(R (R Z6793 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7057,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1113,(R (R Z7844 u52 52) u116 116),Z1113,Z1113⟩,Z2367,Z3661⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z7356,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u91 Z1381 91),Z2606,Z3868⟩,⟨⟨Z687,Z7512,Z687,Z687⟩,Z1606,(R u121 Z2980 121),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),(R (R Z7656 u52 52) u116 116),(R Z827 u72 72),(R Z827 u72 72)⟩,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z3375,(R (R Z6844 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7097 u21 21) u85 85),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1148,Z2438,Z3719⟩,⟨⟨(R u27 Z528 27),(R (R Z7407 u52 52) u116 116),(R u27 Z528 27),(R u27 Z528 27)⟩,(R u91 Z1423 91),(R (R Z2779 u38 38) u56 56),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z712,(R (R Z7572 u21 21) u85 85),Z712,Z712⟩,Z1651,Z3173,Z5494⟩,⟨⟨Z924,Z7699,Z924,Z924⟩,(R u108 Z2144 108),Z3439,(R (R Z6897 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z7160,(R Z166 u8 8),(R Z166 u8 8)⟩,Z1202,(R u108 Z2474 108),Z3776⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z7447,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,Z1504,Z2889,(R (R Z4825 u8 8) u72 72)⟩,⟨⟨Z751,(R (R Z7595 u21 21) u85 85),Z751,Z751⟩,Z1765,(R Z3233 u59 59),Z6732⟩,⟨⟨(R u91 Z977 91),(R (R Z7759 u52 52) u116 116),(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2222 u123 123),Z3514,(R (R Z6959 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6999,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1038 u116 116),(R (R Z7808 u52 52) u116 116),(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z2329,Z3620⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z7330 u21 21) u85 85),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,Z1307,Z2561,Z3835⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z7492 u21 21) u85 85),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u27 Z1564 27),(R u57 Z2950 57),(R (R (R Z4879 u8 8) u56 56) u72 72)⟩,⟨⟨Z781,(R (R Z7625 u21 21) u85 85),Z781,Z781⟩,(R u103 (R u101 Z1987 101) 103),Z3316,(R (R Z6808 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7065,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1132,(R (R Z7851 u52 52) u116 116),Z1132,Z1132⟩,(R Z2378 u109 109),Z3689⟩,⟨⟨(R u74 Z497 74),Z7360,(R u74 Z497 74),(R u74 Z497 74)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z2641 u116 116) u123 123),Z3883⟩,⟨⟨Z700,Z7529,Z700,Z700⟩,Z1622,(R (R (R Z3076 u44 44) u52 52) u59 59),Z5292⟩,⟨⟨(R u65 Z859 65),(R (R Z7674 u52 52) u116 116),(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R Z2063 u72 72) u102 102),Z3382,Z6869⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7104 u21 21) u85 85),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1167,Z2445,Z3742⟩,⟨⟨(R u91 Z554 91),(R (R Z7414 u21 21) u85 85),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1428 91),(R Z2801 u117 117),(R (R (R Z4795 u8 8) u56 56) u72 72)⟩,⟨⟨(R u74 Z716 74),(R (R Z7578 u21 21) u85 85),(R u74 Z716 74),(R u74 Z716 74)⟩,(R u37 (R u1 Z1666 1) 37),Z3194,(R Z5859 u56 56)⟩,⟨⟨Z933,(R (R Z7719 u52 52) u116 116),Z933,Z933⟩,(R u108 Z2154 108),Z3451,Z6924⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z7294 u21 21) u85 85),(R Z188 u72 72),(R Z188 u72 72)⟩,(R (R Z1227 u8 8) u56 56),(R u108 Z2479 108),Z3784⟩,⟨⟨(R u74 Z602 74),Z7451,(R u74 Z602 74),(R u74 Z602 74)⟩,Z1513,Z2899,(R (R Z4835 u8 8) u72 72)⟩,⟨⟨Z755,(R (R (R (R Z7601 u21 21) u52 52) u85 85) u116 116),Z755,Z755⟩,Z1818,(R Z3263 u123 123),Z6738⟩,⟨⟨Z990,(R (R Z7764 u52 52) u116 116),Z990,Z990⟩,(R u108 Z2260 108),Z3546,(R (R Z6965 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7012 u52 52) u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R (R Z7814 u52 52) u116 116),Z1095,Z1095⟩,Z2342,Z3637⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z7339 u52 52) u116 116),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,(R u74 Z1347 74),Z2577,Z3854⟩,⟨⟨Z673,(R (R (R (R Z7497 u21 21) u52 52) u85 85) u116 116),Z673,Z673⟩,(R u27 Z1572 27),(R u57 Z2955 57),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z790,(R (R Z7631 u21 21) u85 85),Z790,Z790⟩,(R u103 (R u101 Z1997 101) 103),Z3337,(R (R Z6816 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z7078 u52 52) u116 116),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1136,Z2389,Z3696⟩,⟨⟨(R u74 Z507 74),(R (R Z7373 u52 52) u116 116),(R u74 Z507 74),(R u74 Z507 74)⟩,(R u27 Z1398 27),(R u37 Z2712 37),Z4251⟩,⟨⟨(R u74 Z704 74),(R (R Z7557 u52 52) u116 116),(R u74 Z704 74),(R u74 Z704 74)⟩,Z1629,(R u57 Z3117 57),Z5425⟩,⟨⟨Z890,Z7679,Z890,Z890⟩,(R u121 Z2093 121),Z3388,Z6876⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7118,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,Z2455,Z3750⟩,⟨⟨Z560,(R (R Z7420 u21 21) u85 85),Z560,Z560⟩,Z1476,Z2806,(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z726,(R (R Z7585 u21 21) u85 85),Z726,Z726⟩,Z1732,Z3203,Z6721⟩,⟨⟨(R u27 Z941 27),(R (R Z7728 u52 52) u116 116),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2160,Z3472,Z6935⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z7303 u52 52) u116 116),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1232,(R u57 Z2490 57),Z3791⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z7463,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,Z1531,(R Z2906 u116 116),(R (R Z4846 u8 8) u72 72)⟩,⟨⟨Z760,(R (R Z7606 u21 21) u85 85),Z760,Z760⟩,Z1831,Z3271,(R (R Z6744 u52 52) u116 116)⟩,⟨⟨Z1003,Z7773,Z1003,Z1003⟩,(R u108 Z2267 108),Z3574,(R (R Z6970 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z7032 u52 52) u116 116),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1109,(R (R Z7837 u52 52) u116 116),Z1109,Z1109⟩,(R Z2351 u38 38),Z3644⟩,⟨⟨(R u103 Z346 103),Z7347,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u27 Z1365 27),(R Z2588 u116 116),Z3861⟩,⟨⟨Z680,Z7502,Z680,Z680⟩,(R u91 Z1586 91),(R u121 Z2976 121),(R (R (R Z4894 u8 8) u56 56) u72 72)⟩,⟨⟨(R Z803 u8 8),Z7647,(R Z803 u8 8),(R Z803 u8 8)⟩,Z2011,Z3353,(R (R Z6835 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z7091 u52 52) u116 116),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1140,(R Z2404 u39 39),Z3712⟩,⟨⟨(R u74 Z511 74),(R (R Z7388 u52 52) u116 116),(R u74 Z511 74),(R u74 Z511 74)⟩,(R u27 Z1402 27),Z2762,(R Z4709 u56 56)⟩,⟨⟨(R u74 Z708 74),(R (R Z7567 u21 21) u85 85),(R u74 Z708 74),(R u74 Z708 74)⟩,Z1646,(R (R Z3155 u109 109) u117 117),Z5443⟩,⟨⟨Z910,Z7688,Z910,Z910⟩,Z2122,Z3432,(R (R Z6880 u52 52) u116 116)⟩⟩,⟨⟨⟨Z161,(R (R Z7133 u52 52) u116 116),Z161,Z161⟩,(R Z1197 u85 85),Z2465,Z3758⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z7431,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,(R (R Z1495 u85 85) u89 89),(R (R Z2827 u39 39) u56 56),(R (R Z4814 u8 8) u72 72)⟩,⟨⟨Z732,(R (R Z7591 u21 21) u85 85),Z732,Z732⟩,(R (R Z1760 u97 97) u102 102),Z3208,Z6726⟩,⟨⟨(R u91 Z967 91),(R (R Z7744 u52 52) u116 116),(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R Z2193 u44 44) u59 59),Z3508,(R (R Z6942 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z7321 u21 21) u85 85),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1240,(R u121 Z2523 121),Z3813⟩,⟨⟨(R u108 Z611 108),(R (R Z7479 u52 52) u116 116),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1547,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4861 u8 8) u72 72)⟩,⟨⟨Z766,(R (R Z7610 u21 21) u85 85),Z766,Z766⟩,Z1857,Z3294,Z6769⟩,⟨⟨Z1016,Z7790,Z1016,Z1016⟩,(R u108 Z2274 108),Z3579,Z6982⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17743 ok17743)
