import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s17881 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8117206980551277395980) (lf 57349) (lf 57349)) (node (lf 35737416622121) (lf 140753461313646) (lf 35737416622121) (lf 35737416622121)) (lf 9371954918371161194654) (lf 3326223)) (node (node (lf 918828891648401540) (lf 8560081961807954444302) (lf 918828891648401540) (lf 918828891648401540)) (lf 33539064438813) (lf 132506789404841) (lf 3506553)) (node (node (lf 1261038683667202056) (lf 103364428267546) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 8412670172895966150788) (lf 1666398940121808978) (lf 1135012667535654940)) (node (node (lf 15503515783) (lf 8707755012281399296048) (lf 15503515783) (lf 15503515783)) (lf 121510330671253) (lf 139104127525053) (lf 9372063005305799114848))) (node (node (node (lf 4630618117) (lf 107761535320076) (lf 4630618117) (lf 4630618117)) (lf 103366442524820) (lf 15504023779) (lf 3359031)) (node (node (lf 9731956873) (lf 8707854072781503954958) (lf 9731956873) (lf 9731956873)) (lf 1135012671898730668) (lf 16040943843) (lf 16107307036)) (node (node (lf 981886983952621714) (lf 8707854079378573721626) (lf 981886983952621714) (lf 981886983952621714)) (lf 876635) (lf 16712114357) (lf 1080966175753977886)) (node (node (lf 1044936280432255112) (lf 122058407919676) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 6376104027) (lf 140204578824415) (lf 5682263782215928414216))) (node (node (node (lf 11208302727) (lf 8191237151226128269324) (lf 11208302727) (lf 11208302727)) (lf 4362543145) (lf 9003074085041039229124) (lf 3178833)) (node (node (lf 1220629) (lf 7231970434992514236436) (lf 1220629) (lf 1220629)) (lf 12819226783) (lf 9298240007367613317292) (lf 131956428898400)) (node (node (lf 10671579279) (lf 120958896275516) (lf 10671579279) (lf 10671579279)) (lf 1062970472097415308) (lf 140754200363192) (lf 1080962878158569516)) (node (node (lf 11879686285) (lf 140750642741316) (lf 11879686285) (lf 11879686285)) (lf 68725987057755) (lf 70926889590849) (lf 1114120))) (node (node (node (lf 684626317392527492) (lf 9445732841830971326476) (lf 684626317392527492) (lf 684626317392527492)) (lf 12819341499) (lf 131407143297191) (lf 3408231)) (node (node (lf 5838725143) (lf 8560280123490093989908) (lf 5838725143) (lf 5838725143)) (lf 17248559281) (lf 9372022478413690945710) (lf 131952669949980)) (node (node (lf 15101075601) (lf 1818718) (lf 15101075601) (lf 15101075601)) (lf 16040714383) (lf 70926889361469) (lf 1135039059573309492)) (node (node (lf 11879702671) (lf 8781650087062056714310) (lf 11879702671) (lf 11879702671)) (lf 69825498701911) (lf 9482770506747171569856) (lf 8781541966586139164680)))) (node (node (node (node (lf 155655) (lf 5682263784414951669772) (lf 155655) (lf 155655)) (node (lf 1369129474381414440) (lf 8707908159957497610334) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 1843297) (lf 3424537)) (node (node (lf 9961593097067773902854) (lf 8560172033800502018062) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 68723839311925) (lf 1117024664621465828) (lf 3539325)) (node (node (lf 12416393365) (lf 107762474844186) (lf 12416393365) (lf 12416393365)) (lf 1035941177349128326) (lf 2056419) (lf 1135030259721961500)) (node (node (lf 10920940896786848227366) (lf 8560289146082511536176) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 990909030104334484) (lf 9445872513899808129212) (lf 1117024664419237990))) (node (node (node (lf 13221568645) (lf 122055186694156) (lf 13221568645) (lf 13221568645)) (lf 134153036538004) (lf 8634112179769926238370) (lf 3350935)) (node (node (lf 97316510998665) (lf 6936669407425293664276) (lf 97316510998665) (lf 97316510998665)) (lf 4362592287) (lf 2056427) (lf 131951999713310)) (node (node (lf 33537051025421) (lf 103365904662576) (lf 33537051025421) (lf 33537051025421)) (lf 1925325) (lf 16443547861) (lf 1135039058096914462)) (node (node (lf 12550774947) (lf 140750105870396) (lf 12550774947) (lf 12550774947)) (lf 6107586587) (lf 1153061709118554302) (lf 8191020976244990836744))) (node (node (node (lf 13355835527) (lf 8560181039900245147660) (lf 13355835527) (lf 13355835527)) (lf 12953526453) (lf 1099008066820260036) (lf 3342673)) (node (node (lf 117108257235091) (lf 107762072190996) (lf 117108257235091) (lf 117108257235091)) (lf 70922862567473) (lf 13503584176538449985582) (lf 139654084034686)) (node (node (lf 14966579351) (lf 108864805060676) (lf 14966579351) (lf 14966579351)) (lf 909391) (lf 8523833435) (lf 1080980470344876076)) (node (node (lf 15906218125) (lf 8560289157077627813956) (lf 15906218125) (lf 15906218125)) (lf 12839492374438441861148) (lf 141304359002353) (lf 7231916385199915925512))) (node (node (node (lf 756688309946753156) (lf 8781316789903305113614) (lf 756688309946753156) (lf 756688309946753156)) (lf 138001394393243) (lf 1071983720075411622) (lf 3309933)) (node (node (lf 14429659287) (lf 103364428267546) (lf 14429659287) (lf 14429659287)) (lf 1614019) (lf 132507192074417) (lf 864785690750451740)) (node (node (lf 123158188507280) (lf 2097280) (lf 123158188507280) (lf 123158188507280)) (lf 14430150867) (lf 141304224768221) (lf 1135039059975962682)) (node (node (lf 131404458762415) (lf 129757136912476) (lf 131404458762415) (lf 131404458762415)) (lf 105785658228184424664186958) (lf 3514795) (lf 129751499767816)))) (node (node (node (node (lf 1335429) (lf 8117234002149041668108) (lf 1335429) (lf 1335429)) (lf 7084346957107568115856) (lf 8657838173) (lf 3195163)) (node (node (lf 783713206245908614) (lf 8707754993589701623822) (lf 783713206245908614) (lf 783713206245908614)) (lf 68723570810909) (lf 1117024664621465768) (lf 3309953)) (node (node (lf 32437673631771) (lf 8560181047596826542106) (lf 32437673631771) (lf 32437673631771)) (lf 860231) (lf 8389599349) (lf 1135043453861691420)) (node (node (lf 101716705222793) (lf 8117450201319434911804) (lf 101716705222793) (lf 101716705222793)) (lf 1761367) (lf 70927023726687) (lf 76974940848136))) (node (node (node (lf 882786900221427845) (lf 6936768482219049484300) (lf 882786900221427845) (lf 882786900221427845)) (lf 1515687) (lf 64328745918533) (lf 3547567)) (node (node (lf 1204243) (lf 96766955749396) (lf 1204243) (lf 1204243)) (lf 8523341855) (lf 1639378441399517228) (lf 131952939237420)) (node (node (lf 51129237020685) (lf 120958090969136) (lf 51129237020685) (lf 51129237020685)) (lf 1925339) (lf 1693423836756607032) (lf 1080987067146305576)) (node (node (lf 128655344107682) (lf 8191246189211708604484) (lf 128655344107682) (lf 128655344107682)) (lf 14832853147) (lf 2105473) (lf 7231817306008113594376))) (node (node (node (lf 1122313) (lf 129751768203276) (lf 1122313) (lf 1122313)) (lf 12953526441) (lf 131407277777123) (lf 3277149)) (node (node (lf 810731505810817156) (lf 108861583835156) (lf 810731505810817156) (lf 810731505810817156)) (lf 106115691421873) (lf 132507192058031) (lf 1080958478769815576)) (node (node (lf 8191210140077751713934) (lf 130855037943876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 7449862223) (lf 16980598971) (lf 1117024660526923820)) (node (node (lf 1062952877965025420) (lf 127556637229126) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 9298167940976811344076) (lf 141304358969537) (lf 103363220307976))) (node (node (node (lf 1155085) (lf 96766553096206) (lf 1155085) (lf 1155085)) (lf 1548349) (lf 7047274537) (lf 3285391)) (node (node (lf 14429708439) (lf 120956614574106) (lf 14429708439) (lf 14429708439)) (lf 1613893) (lf 141303419347121) (lf 837768490630152220)) (node (node (lf 3154452519) (lf 130856782774366) (lf 3154452519) (lf 3154452519)) (lf 14698569875) (lf 141304224719085) (lf 9371954901322555981888)) (node (node (lf 12819226767) (lf 129757271130206) (lf 12819226767) (lf 12819226767)) (lf 140202833862871) (lf 3195149) (lf 9445723832432693313544)))) (node (node (node (node (lf 873787397950718084) (lf 6936669403027247153164) (lf 873787397950718084) (lf 873787397950718084)) (lf 8855301943827363070096) (lf 17248821471) (lf 3211569)) (node (node (lf 927837191354310790) (lf 129751902421006) (lf 927837191354310790) (lf 927837191354310790)) (lf 106115557138605) (lf 16040960235) (lf 131952670171176)) (node (node (lf 102265185853586) (lf 130852219371546) (lf 102265185853586) (lf 102265185853586)) (lf 860169) (lf 8389566517) (lf 1080958479172468766)) (node (node (lf 828759099802173576) (lf 8117459208518689669180) (lf 828759099802173576) (lf 828759099802173576)) (lf 122060220809414) (lf 141304358985951) (lf 7231763262812585050120))) (node (node (node (lf 2617368583) (lf 8117414146134136815628) (lf 2617368583) (lf 2617368583)) (lf 1368215) (lf 134706081112293) (lf 3490121)) (node (node (lf 14161191059) (lf 1212436) (lf 14161191059) (lf 14161191059)) (lf 17114341567) (lf 9298240007368016167084) (lf 131953878761530)) (node (node (lf 17044242358287) (lf 130853695766576) (lf 17044242358287) (lf 17044242358287)) (lf 13758931085) (lf 140754200461544) (lf 1135039058768003112)) (node (node (lf 59927477755949) (lf 122058944790596) (lf 59927477755949) (lf 59927477755949)) (lf 14698569883) (lf 70927023808609) (lf 8559982879317617229832))) (node (node (node (lf 92918464454789) (lf 8560280119092047478796) (lf 92918464454789) (lf 92918464454789)) (lf 16711622825) (lf 128108608413863) (lf 3318163)) (node (node (lf 954862087049461892) (lf 122055723565076) (lf 954862087049461892) (lf 954862087049461892)) (lf 12953559225) (lf 9372026984762366017710) (lf 810734797835190300)) (node (node (lf 12953313425) (lf 129755660517446) (lf 12953313425) (lf 12953313425)) (lf 16040714439) (lf 16846119099) (lf 7084387492795500675124)) (node (node (lf 61026049777679) (lf 8191345269503022563398) (lf 61026049777679) (lf 61026049777679)) (lf 1135028616763703500) (lf 141304224686273) (lf 8781532959386884407304))) (node (node (node (lf 9887652997285959254020) (lf 1163278) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 68723839311931) (lf 132506789404901) (lf 3391859)) (node (node (lf 1261021641035644936) (lf 7231916395095520575514) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1026937276964839618) (lf 1153054011731837104) (lf 864793387331960860)) (node (node (lf 15503532199) (lf 8560172052492199690288) (lf 15503532199) (lf 15503532199)) (lf 121510330785989) (lf 141304224653501) (lf 1117024664016584800)) (node (node (lf 131404458745999) (lf 130857453863016) (lf 131404458745999) (lf 131404458745999)) (lf 122610245099679) (lf 3326221) (lf 78074720927756))))) (node (node (node (node (node (lf 155653) (lf 8190993956846249820172) (lf 155653) (lf 155653)) (node (lf 35737416605737) (lf 8560289170271767347292) (lf 35737416605737) (lf 35737416605737)) (lf 9371954918371161129118) (lf 3227925)) (node (node (lf 112161729937549) (lf 103363622961166) (lf 112161729937549) (lf 112161729937549)) (lf 68723570860061) (lf 136904835915945) (lf 3187075)) (node (node (lf 10268893333) (lf 8117414153830718210074) (lf 10268893333) (lf 10268893333)) (lf 1630279) (lf 2056437) (lf 131955623100444)) (node (node (lf 8486285992611741450374) (lf 122057602613296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 134705007206549) (lf 9445872513900345131228) (lf 9372081019704308629600))) (node (node (node (lf 4630683653) (lf 108861046964236) (lf 4630683653) (lf 4630683653)) (lf 134153036562613) (lf 15772459235) (lf 3424567)) (node (node (lf 97316511015049) (lf 8781641049076476379150) (lf 97316511015049) (lf 97316511015049)) (lf 1135012671898681516) (lf 16846282987) (lf 136349106503708)) (node (node (lf 15944730714125) (lf 8781650062872800903194) (lf 15944730714125) (lf 15944730714125)) (lf 12175328519692063621130) (lf 16980549861) (lf 1080969474288910366)) (node (node (lf 11745468579) (lf 127555966140476) (lf 11745468579) (lf 11745468579)) (lf 6241869851) (lf 140204578693311) (lf 81372987424776))) (node (node (node (lf 13355786375) (lf 8560172032700990390284) (lf 13355786375) (lf 13355786375)) (lf 4362543129) (lf 1099008067021611234) (lf 3211601)) (node (node (lf 29139004497941) (lf 103364025614356) (lf 29139004497941) (lf 29139004497941)) (lf 17114325167) (lf 1957999) (lf 131956697333860)) (node (node (lf 12819095707) (lf 127555966140476) (lf 12819095707) (lf 12819095707)) (lf 1695823) (lf 8523849851) (lf 7084387488397454164012)) (node (node (lf 15906250925) (lf 8191345268403510935620) (lf 15906250925) (lf 15906250925)) (lf 68725987057693) (lf 70926620958785) (lf 120955406614536))) (node (node (node (lf 756683911430455428) (lf 81373390077966) (lf 756683911430455428) (lf 756683911430455428)) (lf 105016045559963) (lf 1071984270166999238) (lf 3457383)) (node (node (lf 10268893331) (lf 8781641052375011262484) (lf 10268893331) (lf 10268893331)) (lf 9445602264933595545776) (lf 141303419363565) (lf 783720896249823260)) (node (node (lf 105563720712336) (lf 1900648) (lf 105563720712336) (lf 105563720712336)) (lf 1071978770998018190) (lf 68726792364093) (lf 1144046258828066868)) (node (node (lf 16040468655) (lf 9445732873716808532038) (lf 16040468655) (lf 16040468655)) (lf 53332690001951) (lf 9482770506746634698944) (lf 120955406614536)))) (node (node (node (node (lf 548871) (lf 6493920523659648335884) (lf 548871) (lf 548871)) (node (lf 106114751783081) (lf 8781713150650979549278) (lf 106114751783081) (lf 106114751783081)) (lf 6510338141) (lf 3490073)) (node (node (lf 9961593105863866925062) (lf 8707745986390446866446) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 35738221912093) (lf 9150666052579048063144) (lf 3359103)) (node (node (lf 101715094446217) (lf 8191237158922709663770) (lf 101715094446217) (lf 101715094446217)) (lf 1035945575395639430) (lf 2056403) (lf 1144037459110920220)) (node (node (lf 97318121824393) (lf 8781650074967428808752) (lf 97318121824393) (lf 97318121824393)) (lf 1098999269653364884) (lf 9335178535360133824700) (lf 1135043461646352504))) (node (node (node (lf 10000375941) (lf 127552744914956) (lf 10000375941) (lf 10000375941)) (lf 466967) (lf 1876069) (lf 3375425)) (node (node (lf 11879456909) (lf 84672327663636) (lf 11879456909) (lf 11879456909)) (lf 8523358271) (lf 1941613) (lf 131952670801960)) (node (node (lf 51129237069837) (lf 107763951239216) (lf 51129237069837) (lf 51129237069837)) (lf 1794255) (lf 16443547829) (lf 1144046257351671838)) (node (node (lf 102266259734690) (lf 8707908141265799938108) (lf 102266259734690) (lf 102266259734690)) (lf 14967087323) (lf 1153061709118423230) (lf 8559955857719852957704))) (node (node (node (lf 13355901063) (lf 120955675049996) (lf 13355901063) (lf 13355901063)) (lf 12416622761) (lf 1099008067021611204) (lf 3424599)) (node (node (lf 117108257235077) (lf 8117450179329202356244) (lf 117108257235077) (lf 117108257235077)) (lf 11806208975238779568176) (lf 13503584176538181550126) (lf 774702701744455704)) (node (node (lf 12819095695) (lf 1605700) (lf 12819095695) (lf 12819095695)) (lf 647183) (lf 17114833147) (lf 1080981569856520236)) (node (node (lf 130304812916909) (lf 8781650085962545086532) (lf 130304812916909) (lf 130304812916909)) (lf 12839492372788973043740) (lf 141304359002337) (lf 96766150443016))) (node (node (node (lf 106507) (lf 84671925010446) (lf 106507) (lf 106507)) (lf 12819325083) (lf 1908841) (lf 3342701)) (node (node (lf 10671546515) (lf 107762474844186) (lf 10671546515) (lf 10671546515)) (lf 1630403) (lf 141303419363505) (lf 131952938418204)) (node (node (lf 123158188458128) (lf 122060555403356) (lf 123158188458128) (lf 123158188458128)) (lf 14295916691) (lf 141304224768189) (lf 1080987068756918336)) (node (node (lf 131403519221903) (lf 130856648556636) (lf 131403519221903) (lf 131403519221903)) (lf 105785658228184424664121374) (lf 3383707) (lf 130851011411976)))) (node (node (node (node (lf 1204359) (lf 9445399575458545303564) (lf 1204359) (lf 1204359)) (lf 8855234388183685070992) (lf 1585337444088922204) (lf 3375401)) (node (node (lf 927828394321764486) (lf 120955809267726) (lf 927828394321764486) (lf 927828394321764486)) (lf 68723570745373) (lf 1117024664621449384) (lf 16107307019)) (node (node (lf 85232590831888008332066826) (lf 8707755000186771390490) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 581641) (lf 8121131109) (lf 1144050653250650140)) (node (node (lf 128105521225897) (lf 8191237177614407335996) (lf 128105521225897) (lf 128105521225897)) (lf 1540282755446358038) (lf 14093889002893577273406) (lf 5460875831733246869512))) (node (node (node (lf 1105927) (lf 8191147079233580695564) (lf 1105927) (lf 1105927)) (lf 1515671) (lf 130307766132963) (lf 3178821)) (node (node (lf 1812111379) (lf 103364025614356) (lf 1812111379) (lf 1812111379)) (lf 12953575611) (lf 1639378441399468076) (lf 1135001673762045996)) (node (node (lf 51131384569877) (lf 122057602613296) (lf 51131384569877) (lf 51131384569877)) (lf 1053962173398220994) (lf 1693419988130267192) (lf 1080989266169593896)) (node (node (lf 128655344124066) (lf 8560181070686570725444) (lf 128655344124066) (lf 128655344124066)) (lf 14967070931) (lf 70927023841401) (lf 7305604282303086018568))) (node (node (node (lf 2751668233) (lf 130851279847436) (lf 2751668233) (lf 2751668233)) (lf 12953526425) (lf 128108608643271) (lf 3293533)) (node (node (lf 954846693886673028) (lf 8117459186528457113620) (lf 954846693886673028) (lf 954846693886673028)) (lf 12953575613) (lf 140203907735727) (lf 1080966175351324696)) (node (node (lf 10671562897) (lf 140750642741316) (lf 10671562897) (lf 10671562897)) (lf 6375989263) (lf 17114816747) (lf 1135039059036438572)) (node (node (lf 1433647) (lf 129755660517446) (lf 1433647) (lf 1433647)) (lf 1008927827197329612) (lf 141304358904001) (lf 107761266884616))) (node (node (node (lf 1206980094170578948) (lf 103363622961166) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 35738222026805) (lf 8121032805) (lf 3309935)) (node (node (lf 14429642887) (lf 122056126218266) (lf 14429642887) (lf 14429642887)) (lf 6778691653) (lf 141303419314353) (lf 864790088797028380)) (node (node (lf 6912548903) (lf 140752387571806) (lf 6912548903) (lf 6912548903)) (lf 8043744303020015894674) (lf 141304224719069) (lf 1117024661869101120)) (node (node (lf 16040583343) (lf 130856782774366) (lf 16040583343) (lf 16040583343)) (lf 140202833862863) (lf 3244301) (lf 8781650052977196253192)))) (node (node (node (node (lf 1089541) (lf 8117261023746805940236) (lf 1089541) (lf 1089541)) (lf 11363716799950966136852) (lf 17248821469) (lf 3309873)) (node (node (lf 79724190736521) (lf 130851414065166) (lf 79724190736521) (lf 79724190736521)) (lf 139100905971885) (lf 15906726115) (lf 131952938606636)) (node (node (lf 119857371898002) (lf 140747824168986) (lf 119857371898002) (lf 119857371898002)) (lf 1477237857080344584) (lf 16980582645) (lf 1080959578684112926)) (node (node (lf 1044936280432255142) (lf 8191246184813662093372) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 122060220809366) (lf 141304358887647) (lf 78074452492296))) (node (node (node (lf 4764852231) (lf 7305793435686459179020) (lf 4764852231) (lf 4764852231)) (lf 104465954029718) (lf 130307766132933) (lf 3162443)) (node (node (lf 10403111059) (lf 129752305074196) (lf 10403111059) (lf 10403111059)) (lf 12819325103) (lf 8855504637150434525356) (lf 131954281414720)) (node (node (lf 52228882915343) (lf 107764756545596) (lf 52228882915343) (lf 52228882915343)) (lf 15906611405) (lf 1153058410180968632) (lf 1144046258022760488)) (node (node (lf 59926672416781) (lf 127556503011396) (lf 59926672416781) (lf 59926672416781)) (lf 16846119067) (lf 70927023808577) (lf 96766150443016))) (node (node (node (lf 92919001325701) (lf 8707854071681992327180) (lf 92919001325701) (lf 92919001325701)) (lf 16711622809) (lf 131407143526599) (lf 3342687)) (node (node (lf 954862087250813060) (lf 127553281785876) (lf 954862087250813060) (lf 954862087250813060)) (lf 12953559217) (lf 8855513644349823500462) (lf 837756396002066460)) (node (node (lf 15100797073) (lf 130855172161606) (lf 15100797073) (lf 15100797073)) (lf 13893165199) (lf 2072701) (lf 1080966177230372916)) (node (node (lf 11142328850567662002214) (lf 8707854103567829532742) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 1135030266232471756) (lf 141303956250817) (lf 108860778528776))) (node (node (node (lf 95117487743109) (lf 120955809267726) (lf 95117487743109) (lf 95117487743109)) (lf 33539064504365) (lf 136904835916005) (lf 3252619)) (node (node (lf 1261038683667218452) (lf 8560081968405024210970) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 954875284410613892) (lf 1153054011731804336) (lf 131953878056988)) (node (node (lf 11745419427) (lf 8707746005082144538672) (lf 11745419427) (lf 11745419427)) (lf 121510330785941) (lf 141304224522429) (lf 1135039062526099552)) (node (node (lf 8781505959783715618958) (lf 140753058660456) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 140202699579551) (lf 3162383) (lf 6493893502061884063756))))) (node (node (node (node (node (lf 548869) (lf 8559928838321111941132) (lf 548869) (lf 548869)) (node (lf 1369121227842879528) (lf 8781650099156684619868) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 9371954918370892693662) (lf 3375385)) (node (node (lf 112161729912964) (lf 7305793436785970806798) (lf 112161729912964) (lf 112161729912964)) (lf 35738221977645) (lf 132506789388457) (lf 3219847)) (node (node (lf 10268893321) (lf 8560136011600552755226) (lf 10268893321) (lf 10268893321)) (lf 1035945575865442498) (lf 2007267) (lf 131956428505116)) (node (node (lf 1384489) (lf 127555160834096) (lf 1384489) (lf 1384489)) (lf 134704470204565) (lf 9445872513900345131196) (lf 1117024664285020260))) (node (node (node (lf 9463472261) (lf 1146892) (lf 9463472261) (lf 9463472261)) (lf 1098981675520925844) (lf 15369789603) (lf 3473719)) (node (node (lf 11879456911) (lf 8781650056275731136526) (lf 11879456911) (lf 11879456911)) (lf 1564735) (lf 1958123) (lf 138548129792028)) (node (node (lf 33537051025429) (lf 8707908122574102265882) (lf 33537051025429) (lf 33537051025429)) (lf 1695949) (lf 16980549845) (lf 1080989265498505246)) (node (node (lf 12550791341) (lf 129754989428796) (lf 12550791341) (lf 12550791341)) (lf 6376087635) (lf 140203773386943) (lf 6936642379230459625480))) (node (node (node (lf 10134610055) (lf 108861046964236) (lf 10134610055) (lf 10134610055)) (lf 8120705081) (lf 1062977070778040516) (lf 3260753)) (node (node (lf 83418980732527781374738436) (lf 8117414150532183326740) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 17114325151) (lf 13503584176538450182222) (lf 136355549151352)) (node (node (lf 14966579355) (lf 129754989428796) (lf 14966579355) (lf 14966579355)) (lf 647239) (lf 8389615707) (lf 1080966176693501996)) (node (node (lf 12684992653) (lf 8707854102468317904964) (lf 12684992653) (lf 12684992653)) (lf 12839492374438441861204) (lf 14167680482238421270592) (lf 127552476479496))) (node (node (node (lf 756688309476966532) (lf 81373390077966) (lf 756688309476966532) (lf 756688309476966532)) (lf 12685107355) (lf 1071984270166999206) (lf 3178861)) (node (node (lf 10671562903) (lf 9445723839029763080212) (lf 10671562903) (lf 10671562903)) (lf 565315) (lf 132507192107185) (lf 810742494416699420)) (node (node (lf 123155906756752) (lf 1933420) (lf 123155906756752) (lf 123155906756752)) (lf 794703) (lf 114852675792889672658288700) (lf 1080969476167958586)) (node (node (lf 97318524477583) (lf 122060555403356) (lf 97318524477583) (lf 97318524477583)) (lf 69825364451359) (lf 9482770504547611443392) (lf 122054918258696)))) (node (node (node (node (lf 1106053) (lf 6936642381429482881036) (lf 1106053) (lf 1106053)) (lf 97318390276241) (lf 70925010329693) (lf 3522841)) (node (node (lf 9961593105864873598986) (lf 108861181181966) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 68723839311901) (lf 1080992019110461608) (lf 3383707)) (node (node (lf 12416393353) (lf 8560172040397571784730) (lf 12416393353) (lf 12416393353)) (lf 8486466157489704943750) (lf 1859795) (lf 138554572242972)) (node (node (lf 128104984289447) (lf 7305793462074738245692) (lf 128104984289447) (lf 128104984289447)) (lf 1098995421161226388) (lf 9445872510601273245884) (lf 1144050660901109880))) (node (node (node (lf 13221601413) (lf 129751768203276) (lf 13221601413) (lf 13221601413)) (lf 1396149973103722518) (lf 59930162520133) (lf 3440961)) (node (node (lf 11879456905) (lf 8117261028144852451348) (lf 11879456905) (lf 11879456905)) (lf 4228341791) (lf 68726792478821) (lf 810742500590780460)) (node (node (lf 51131384569883) (lf 108863462883376) (lf 51131384569883) (lf 51131384569883)) (lf 1925327) (lf 16443416757) (lf 1080958479843557416)) (node (node (lf 128654538801314) (lf 108864805060676) (lf 128654538801314) (lf 128654538801314)) (lf 14832853203) (lf 1153061708313116862) (lf 84671522357256))) (node (node (node (lf 13356032135) (lf 122055186694156) (lf 13356032135) (lf 13356032135)) (lf 12416622745) (lf 1892455) (lf 3178845)) (node (node (lf 117110136316053) (lf 8191237155624174780436) (lf 117110136316053) (lf 117110136316053)) (lf 11806492703664705601592) (lf 132507192090799) (lf 131951596109848)) (node (node (lf 14966579343) (lf 120959433146436) (lf 14966579343) (lf 14966579343)) (lf 7449731143) (lf 16980599019) (lf 1080987067414741036)) (node (node (lf 130304007577741) (lf 120959567364166) (lf 130304007577741) (lf 130304007577741)) (lf 139103322218715) (lf 141304359002305) (lf 8191147077034557440008))) (node (node (node (lf 122891) (lf 8559982882616152113166) (lf 122891) (lf 122891)) (lf 16845856923) (lf 57731273498665) (lf 3162479)) (node (node (lf 14429642899) (lf 108861986488346) (lf 14429642899) (lf 14429642899)) (lf 1728707) (lf 141303419347177) (lf 1135001672419213340)) (node (node (lf 1368227) (lf 130856648556636) (lf 1368227) (lf 1368227)) (lf 14698602707) (lf 139105067180253) (lf 9150593972437638709312)) (node (node (lf 11745419407) (lf 140752253354076) (lf 11745419407) (lf 11745419407)) (lf 123710025195735) (lf 3227913) (lf 140746616209416)))) (node (node (node (node (lf 1335431) (lf 84671790792716) (lf 1335431) (lf 1335431)) (lf 8855301943827497320592) (lf 141302345490653) (lf 3359023)) (node (node (lf 927837190414786694) (lf 122055320911886) (lf 927837190414786694) (lf 927837190414786694)) (lf 106115557187757) (lf 1925227) (lf 16107307075)) (node (node (lf 85232590957988797898440714) (lf 127553684439066) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 860229) (lf 8121131061) (lf 1144052852273938460)) (node (node (lf 128104984289417) (lf 9445615774628938547260) (lf 128104984289417) (lf 128104984289417)) (lf 122609976631495) (lf 14093889002892771967038) (lf 78074452492296))) (node (node (node (lf 1006706695) (lf 8560081960708442816524) (lf 1006706695) (lf 1006706695)) (lf 1564839) (lf 128108474425541) (lf 3195205)) (node (node (lf 10134659219) (lf 107762072190996) (lf 10134659219) (lf 10134659219)) (lf 12953575599) (lf 139104396091565) (lf 131953073455150)) (node (node (lf 51131384569869) (lf 127555160834096) (lf 51131384569869) (lf 51131384569869)) (lf 14832738501) (lf 141303956283625) (lf 1080990365681238056)) (node (node (lf 1417261) (lf 9445624786226239815748) (lf 1417261) (lf 1417261)) (lf 16846151899) (lf 70927023841377) (lf 84671522357256))) (node (node (node (lf 9740061028098481635332) (lf 140746884644876) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 16711688377) (lf 131407277777095) (lf 3342685)) (node (node (lf 954862087250813074) (lf 8560181044298291658772) (lf 954862087250813074) (lf 954862087250813074)) (lf 12953575601) (lf 140203773452463) (lf 1135039057694261272)) (node (node (lf 12953313433) (lf 1622086) (lf 12953313433) (lf 12953313433)) (lf 7449731087) (lf 17114816731) (lf 1144046258291195948)) (node (node (lf 61026184060967) (lf 130855172161606) (lf 61026184060967) (lf 61026184060967)) (lf 1135030266232520916) (lf 141304358772929) (lf 8191237149027105013768))) (node (node (node (lf 1206988890263601156) (lf 107761669537806) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 35738222026797) (lf 7047258153) (lf 3342703)) (node (node (lf 7895918115861830975622) (lf 130852219371546) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11953940565910645915652) (lf 1153054011731837160) (lf 131953475354652)) (node (node (lf 11342766243) (lf 103365904662576) (lf 11342766243) (lf 11342766243)) (lf 1744981) (lf 141304224719037) (lf 1135039060378615872)) (node (node (lf 16040452239) (lf 140752387571806) (lf 16040452239) (lf 16040452239)) (lf 140202833862815) (lf 3260685) (lf 9445732839631948070920)))) (node (node (node (node (lf 872488965) (lf 8191048000041778364428) (lf 872488965) (lf 872488965)) (lf 103916265447573) (lf 140752589668572) (lf 3326257)) (node (node (lf 9731956877) (lf 140747018862606) (lf 9731956877) (lf 9731956877)) (lf 864795044787683500) (lf 16846266603) (lf 131954280783936)) (node (node (lf 119859250970779) (lf 8191345245313766752282) (lf 119859250970779) (lf 119859250970779)) (lf 745551) (lf 16712114405) (lf 8412526032412612132894)) (node (node (lf 1044931881915957384) (lf 8560181066288524214332) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 118211594469526) (lf 141304358887615) (lf 8559928836122088685576))) (node (node (node (lf 9597689991) (lf 107761535320076) (lf 9597689991) (lf 9597689991)) (lf 3825639449) (lf 134705812644037) (lf 3195211)) (node (node (lf 14161240211) (lf 130851816718356) (lf 14161240211) (lf 14161240211)) (lf 12819325087) (lf 9298240007368015970476) (lf 131955623592020)) (node (node (lf 52228882882575) (lf 108864268189756) (lf 52228882882575) (lf 52228882882575)) (lf 14832738445) (lf 140754200461496) (lf 6862999537914772619308)) (node (node (lf 59927477723149) (lf 129755526299716) (lf 59927477723149) (lf 59927477723149)) (lf 9224371956933029675162) (lf 70927023611969) (lf 103363220307976))) (node (node (node (lf 92919001391241) (lf 8781641047976964751372) (lf 92919001391241) (lf 92919001391241)) (lf 9150449853405299277976) (lf 131407143526567) (lf 3514795)) (node (node (lf 2080579607) (lf 129752305074196) (lf 2080579607) (lf 2080579607)) (lf 17248559293) (lf 9372026984762365821102) (lf 1026907583170199580)) (node (node (lf 12953264273) (lf 140750776959046) (lf 12953264273) (lf 12953264273)) (lf 16040845519) (lf 70926889492573) (lf 1080969475765305396)) (node (node (lf 11879702695) (lf 8560289158177139441734) (lf 11879702695) (lf 11879702695)) (lf 1826911) (lf 9482770506747171700960) (lf 8117459179931387346952))) (node (node (node (lf 94567664820356) (lf 129751902421006) (lf 94567664820356) (lf 94567664820356)) (lf 33539064504349) (lf 128108608659625) (lf 3424633)) (node (node (lf 10330428896601853558792) (lf 8707655920994969059354) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1026932878448541828) (lf 1153054011597586608) (lf 1135009369000722460)) (node (node (lf 15503515811) (lf 108863462883376) (lf 15503515811) (lf 15503515811)) (lf 117112149942421) (lf 139104664527037) (lf 1144046261780856928)) (node (node (lf 1450033) (lf 130857722298476) (lf 1450033) (lf 1450033)) (lf 9371954918371161194702) (lf 3211535) (lf 6936615359831718608908))))) (node (node (node (node (node (lf 90119) (lf 8781289767206029213708) (lf 90119) (lf 90119)) (node (lf 1369129474381430828) (lf 8781713149551467921500) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 9371950412022486253726) (lf 3408153)) (node (node (lf 1171471) (lf 107761669537806) (lf 1171471) (lf 1171471)) (lf 35738221977629) (lf 136904835899561) (lf 3416479)) (node (node (lf 10268876937) (lf 7305793443383040573466) (lf 10268876937) (lf 10268876937)) (lf 963883583311200390) (lf 2007251) (lf 1117015860944044060)) (node (node (lf 57727649128457) (lf 8191345257408394657840) (lf 57727649128457) (lf 57727649128457)) (lf 1098999269653364932) (lf 9445872513900345000124) (lf 1135039062794535012))) (node (node (node (lf 10000343173) (lf 120955675049996) (lf 10000343173) (lf 10000343173)) (lf 134152768102548) (lf 15504007331) (lf 3440955)) (node (node (lf 9731940489) (lf 8707908115977032499214) (lf 9731940489) (lf 9731940489)) (lf 4362592303) (lf 1925347) (lf 139647641436188)) (node (node (lf 51129237069845) (lf 9445804907121590779930) (lf 51129237069845) (lf 51129237069845)) (lf 1794253) (lf 16980549813) (lf 9298185920734395400222)) (node (node (lf 15772016813) (lf 130854501072956) (lf 15772016813) (lf 15772016813)) (lf 6376087579) (lf 1153061709118554334) (lf 81372987424776))) (node (node (node (lf 11208351879) (lf 8117459182130410602508) (lf 11208351879) (lf 11208351879)) (lf 8120639513) (lf 1099005867797004484) (lf 3293521)) (node (node (lf 83418980840616371454885892) (lf 7305793440084505690132) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1581121) (lf 13503516619794991923246) (lf 138554572406908)) (node (node (lf 10671546511) (lf 130854501072956) (lf 10671546511) (lf 10671546511)) (lf 778319) (lf 8389615675) (lf 1080969475228434476)) (node (node (lf 15906349229) (lf 9445723865418042146884) (lf 15906349229) (lf 15906349229)) (lf 12839366271999406669852) (lf 141304359002361) (lf 129751499767816))) (node (node (node (lf 756688309946753158) (lf 8559955861018387841038) (lf 756688309946753158) (lf 756688309946753158)) (lf 16845873339) (lf 1044962122311188646) (lf 3195245)) (node (node (lf 10268893319) (lf 8707908119275567382548) (lf 10268893319) (lf 10268893319)) (lf 581699) (lf 141303419363561) (lf 837764092583575580)) (node (node (lf 123158188507288) (lf 1949806) (lf 123158188507288) (lf 123158188507288)) (lf 22549364814) (lf 141304224768237) (lf 1080989267377553466)) (node (node (lf 105015240155279) (lf 127558113624156) (lf 105015240155279) (lf 105015240155279)) (lf 69825364418591) (lf 9482761497348356702400) (lf 127552476479496)))) (node (node (node (node (lf 1204357) (lf 81373255860236) (lf 1204357) (lf 1204357)) (lf 132503030833321) (lf 8657838175) (lf 3162395)) (node (node (lf 87420906365063) (lf 8560181040999756775438) (lf 87420906365063) (lf 87420906365063)) (lf 33538661785629) (lf 1117020816129425576) (lf 3441023)) (node (node (lf 828746454143238280) (lf 108861986488346) (lf 828746454143238280) (lf 828746454143238280)) (lf 581701) (lf 137455329886418) (lf 139654083887132)) (node (node (lf 128104447402121) (lf 107764756545596) (lf 128104447402121) (lf 128104447402121)) (lf 1098999269653250196) (lf 2089087) (lf 1144052859924365436))) (node (node (node (lf 13221666949) (lf 130851279847436) (lf 13221666949) (lf 13221666949)) (lf 1564857) (lf 59930430971973) (lf 3522881)) (node (node (lf 792713258540826760) (lf 8559982885914686996500) (lf 792713258540826760) (lf 792713258540826760)) (lf 8523341871) (lf 1639370194860933164) (lf 864785696119324716)) (node (node (lf 33537050976269) (lf 1441840) (lf 33537050976269) (lf 33537050976269)) (lf 1794243) (lf 9298276040562678857908) (lf 1080962877890134056)) (node (node (lf 128655344124076) (lf 8117459212916736180292) (lf 128655344124076) (lf 128655344124076)) (lf 16846135515) (lf 1148555359906676926) (lf 6936669400828223897608))) (node (node (node (lf 7305658333200028598407) (lf 127552744914956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16711622837) (lf 13208337187768711561254) (lf 3195229)) (node (node (lf 117110136283269) (lf 8560172037099036901396) (lf 117110136283269) (lf 117110136283269)) (lf 11806492703664705568816) (lf 140203907735783) (lf 1080950782188306456)) (node (node (lf 14966841503) (lf 122058944790596) (lf 14966841503) (lf 14966841503)) (lf 5302181903) (lf 16980599003) (lf 1080989266438029356)) (node (node (lf 130304812884109) (lf 122059079008326) (lf 130304812884109) (lf 130304812884109)) (lf 139103053766869) (lf 141304358969569) (lf 7231970428395444469768))) (node (node (node (lf 221195) (lf 8707556835206096961550) (lf 221195) (lf 221195)) (lf 1126004373065261210) (lf 8121032807) (lf 3211631)) (node (node (lf 10671546503) (lf 1261594) (lf 10671546503) (lf 10671546503)) (lf 1859779) (lf 132507057856689) (lf 1144008871808172060)) (node (node (lf 1859747) (lf 140752253354076) (lf 1859747) (lf 1859747)) (lf 14430134419) (lf 139105067049149) (lf 9298167925027583557696)) (node (node (lf 16040452263) (lf 127558247841886) (lf 16040452263) (lf 16040452263)) (lf 140202833862875) (lf 3178765) (lf 8191345235418162102280)))) (node (node (node (node (lf 1335443) (lf 6493947545257412608012) (lf 1335443) (lf 1335443)) (lf 8855301943827497287824) (lf 15101321437) (lf 3178801)) (node (node (lf 927837191354318991) (lf 127552879132686) (lf 927837191354318991) (lf 927837191354318991)) (lf 139100906021045) (lf 7449976939) (lf 131951999082526)) (node (node (lf 120409073901723) (lf 129752707727386) (lf 120409073901723) (lf 120409073901723)) (lf 565257) (lf 8389566565) (lf 1080956280149180446)) (node (node (lf 128105521160329) (lf 108864268189756) (lf 128105521160329) (lf 128105521160329)) (lf 122609976533143) (lf 141304358985967) (lf 6493893499862860808200))) (node (node (node (lf 1543626759) (lf 103363488743436) (lf 1543626759) (lf 1543626759)) (lf 1564823) (lf 130307497681093) (lf 3342661)) (node (node (lf 10403094675) (lf 108861583835156) (lf 10403094675) (lf 10403094675)) (lf 12953575583) (lf 9298240007368016167116) (lf 131953476108340)) (node (node (lf 1302559) (lf 129754184122416) (lf 1302559) (lf 1302559)) (lf 15906480325) (lf 141303956185273) (lf 1117024660258488360)) (node (node (lf 33538393350157) (lf 120959433146436) (lf 33538393350157) (lf 33538393350157)) (lf 14967070875) (lf 70927023841345) (lf 8191047997842755108872))) (node (node (node (lf 92919001325703) (lf 8191345237617185357836) (lf 92919001325703) (lf 92919001325703)) (lf 12416524441) (lf 131407277777063) (lf 3162463)) (node (node (lf 7822230218758660702340) (lf 8781541973183208931348) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 17248559295) (lf 9372026984762366017742) (lf 1144046256949018648)) (node (node (lf 15100797081) (lf 120959567364166) (lf 15100797081) (lf 15100797081)) (lf 14966972615) (lf 17114816699) (lf 1144046258425413678)) (node (node (lf 61026184060943) (lf 140750776959046) (lf 61026184060943) (lf 61026184060943)) (lf 1135030266232520908) (lf 141304224751809) (lf 8707745983091911983112))) (node (node (node (lf 1206988891270258698) (lf 108861181181966) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 35738222026781) (lf 8121032745) (lf 3482023)) (node (node (lf 1253401) (lf 140747824168986) (lf 1253401) (lf 1253401)) (lf 125908377182341) (lf 1085498367919587504) (lf 1135006070465789980)) (node (node (lf 11745435815) (lf 8191237171017337569328) (lf 11745435815) (lf 11745435815)) (lf 51132995510293) (lf 141304224653533) (lf 1144046259633373248)) (node (node (lf 131403384938639) (lf 129757942218856) (lf 131403384938639) (lf 131403384938639)) (lf 140202699612375) (lf 3293453) (lf 5460875833932270125068)))) (node (node (node (node (lf 1409392645) (lf 103363488743436) (lf 1409392645) (lf 1409392645)) (lf 134702859493557) (lf 6913040483) (lf 3391797)) (node (node (lf 97316511015053) (lf 8560280120191559106574) (lf 97316511015053) (lf 97316511015053)) (lf 1135012671898730676) (lf 1941739) (lf 131951597060120)) (node (node (lf 119859250946194) (lf 8560280126788628873242) (lf 119859250946194) (lf 119859250946194)) (lf 876623) (lf 16712114389) (lf 1080962877219045406)) (node (node (lf 8560118009301034123400) (lf 8781541995173441486908) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1794139) (lf 141304358756543) (lf 8707502788712033533960))) (node (node (node (lf 10134560903) (lf 8117450174931155845132) (lf 10134560903) (lf 10134560903)) (lf 8120639541) (lf 134706081079493) (lf 3293515)) (node (node (lf 945840594210685075) (lf 8560081965106489327636) (lf 945840594210685075) (lf 945840594210685075)) (lf 17114325179) (lf 9298226494919463764140) (lf 131955757809750)) (node (node (lf 10671579287) (lf 1540156) (lf 10671579287) (lf 10671579287)) (lf 15906480269) (lf 136905574121656) (lf 7084360466799689891884)) (node (node (lf 12685025453) (lf 130855037943876) (lf 12685025453) (lf 12685025453)) (lf 1810525) (lf 70926889590881) (lf 107761266884616))) (node (node (node (lf 6198790635083801870468) (lf 9445723834631716569100) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1414197357364871227) (lf 127008828350631) (lf 3539297)) (node (node (lf 5838675991) (lf 130851816718356) (lf 5838675991) (lf 5838675991)) (lf 17248559289) (lf 9372026984762097385646) (lf 1134993975837704220)) (node (node (lf 15100747921) (lf 1802332) (lf 15100747921) (lf 15100747921)) (lf 14966972559) (lf 70926889492541) (lf 1080989266974900276)) (node (node (lf 12819243183) (lf 8707863110767084290118) (lf 12819243183) (lf 12819243183)) (lf 69825498701915) (lf 9482770506747171700928) (lf 8191246156226359771144))) (node (node (node (lf 112159850864772) (lf 130851414065166) (lf 112159850864772) (lf 112159850864772)) (lf 68723570860085) (lf 136905372803303) (lf 3449251)) (node (node (lf 1261038683667218440) (lf 7231970438291049119770) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 1026937276495052932) (lf 958547) (lf 131954280759324)) (node (node (lf 15503581351) (lf 8560181059691454447664) (lf 15503581351) (lf 15503581351)) (lf 134705007206597) (lf 139104664395965) (lf 9298276029010826690656)) (node (node (lf 35737416622125) (lf 140753327095916) (lf 35737416622125) (lf 35737416622125)) (lf 8265145767599913156766) (lf 3293455) (lf 78074720927756))))))
set_option maxRecDepth 524288 in
private def p17881 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb9417a411580de0452089c06f02250236036808c811301b4044407380d601ca03bc06b00ed01e603580788cbb0d845704659868a2782318c359152918a61ae8abe8c1b18c430646238cfe188a300c6290c010c8e34283228c73197431c45018d0e140230ac68d0c29195e32c86908c4b1a0c312463f8d0619b231ec6830cad0c8e31e83228c7718fc19146258c760c8a116c625045928861a7806d1441283601482fc918b0dbc53f442984b22312186c2eb06190c16175830486e70bac50642ed85da0dca17dc2e905f50c2e175830a860f0bac18342ef85de10a217cc2e905f10c06174830085ff0ba417f42fd85d20bf2023c361008d121e2438a60871f0ba41c74b1d814a01241ad8a2c92ff01ac09180b312fe01e258dc35906652c061d78b00963306440c58143027e08ea105c0a5020e2bd40c8818b1502082c0b14b17864a0cac1e946738cb219ca58ac435087a143a589c59109912aae1b08aaa84172a0405282d5041608ec02280909623074c2634b0f8aa206c2585c03f16152c3616a81e9042d0cf6053833c9617010411d4b09892e132219ec33d004a01fa583c33514a501a60ca806780ce00340344b05894a078c0d641f78ac60f22023c04703ee0252581c24b01a12c061d6850e832f065c11d4ad18bc62b442f24ad7894e2b5a234c493092210842344aff8a6a179a2f8c6850be126564c8855d13292bf60e88752923b247442b812d103924760948135123916ae2aa85aa95f7158c2584af986ee237a57bc22f021d290e521820695eb00f4013805e83f316740fc84dc8c3719640e9861b040d2bce15e826e95e312a42874aef868a2552576c4a5035d1876314861c8cf30da428745018cf21402575c02b016e036256ec1f5094a2b72541c2e915052ba6574850e8cf7193c32146678cce1a1432144a186fe0de4250425184a2066a301c67b0c05192e33f864a95d30bbc253833295cf12a45714ae582de0062571c4a70a1d2b860fa8ac294f30eac53c4adf8666128625184a10a1d2b760d9801501312b6e54d823b0a6e179a4f0c349068e278256cc3b702392b5e0b781b2954b10645524ad58b4a100a2c5c5050a12162a569c59b09b92b4628d858a94b30cd452c4acf959e01fa206c40d07912b3e193811a959b041c0304acb802a2ae2564c10904752b1e007811e8bf318a42fc409b807a026c5484ac5894a07440d7464f8d0a193a561c4a509b9188e311822c958312941994abf8756166c20a84028b0b14942c24abd816e163255dc03d0142024a55cc4a503652ade1db811a956b0cf404e807e9567007403a4ab1862e1f6a557c31f153d2ab60528aab83d60252554c26502392a9e26e84eb03a12a962cd8402954700a4032456b8ad615d42874aa180860c22315c62b05992a7e54c8074953b158c0de81350962286c03b46538cd2194a54dc2d705be08ea54cca1b09612a5e5408a14952b11541844a938bce134c2f04a9183ea0252547c6590c352a3618789d69517003c544c33f010905d61758a1904760c24185817506ae00641b7839a950f063c11d4a85832e042c0324a83805e0cd41c082fa947b0cec51e4a81828e052c11d46698cb219a2202c33901091006202832b080129fe076839a8c430afc3104a7d8aa2161253dc233045e054253cc41707ad29de2fc86290c9117b633d85ec94eb17f4345c6850ccd18ae315868d0d1529ce12c853a94e30e9c09d811294df1a2403a46358d0a18d24bfc11312f3183c2f7494386d20e72344c5f90c5218da317c62f0c621a2249ac97f061e25e210dc4330a1d03ee07d821a918b121c29d48a98586136a415c527044d206e099881a8bd3152c2d340fd8bd203f233ec62d0cef19fc33e4663926a250c0db882a8bd317a43404249849208922c1c5090b05187e454812b1189182633f86088c0f19dc33140fb8c0e03ea302c60501f5181e30f860694db1084233461f8d0e187a310c5570b5517ae2f586210459182e06188b28bd317a430545478aae143a12fc54704bd29ae2a585a894d3038c0874a6786d20e322c6c3b1023516262c685030b1129960748a6386d20e6a530c51d14a1297e291858b14bb142422142cf854e0b3c511c22d144618aa52dc17d084e1192225c5030a160e2a222c4450a0a112a3c6c2590f17147c29f47738ee61e2c2db878c94b30e041e94a57828a295605b811a94a700b403f4a13857216aa0cfc257033d1506015807e84ab09542a0438f805a284a184c2eb06110e260168339010106861c48507071d06760ce82310341294612c853e949f096c2a04a4d84b614fa525c42108c9292628e8538948f0e6c28585aa948b0814521c5f10d0a1862520c093012a018c03080f10582095c50c4a3f83c6136a338c5f50ca319c43284a3d893e0cca51dc1c9097528e61d9850e84c7098c0a18118946f075c0454a35893e072425e4a33876e0cca518c175033501d60358074945f146c29e408b80da022a516c1e1012928ae00a8011145306540314a2780c60184512c2570335288e3468620944300ec0454a1f8bde17ee34185fa943b041411d460f8d06183a308c6110d0a17f250dc6690cb217da50cc1790475285e15f855704dd28561b0809894270ce417e4a1184ae03a41ce8193021e0d5c0218308941f05e4232419381d20e6a0c6c193031a08ea506c04b0619) (ReplayFast.packedGroup 6 0x1a5e1d586970dea1bec09d831511991bee394871f04fe1c8234bc06d07560e7c1a586fb172e04ec2fe87290e4a1a5c5e146fb8622266a37ac1250e1a1bd413f86fa8cdb2e5c308866c93bf135426885dc8baf059c198832b0ae617342ec84d70bae116c58045d782ce0b7c16b85d906620cac2e684d709ba15dc2eb807105ba0b841d883af056615cc4ef8c07181707440d84c07865e005c00a801101ea05ea602c68711b529b618a831113591e1653689d105f20c3c4dd45d782ce175c1e7816505c215dc2b985d906620cac2e684d709ba07bc16f8c07180a11ac536847388e61cdc23a878488e711dc2398732980b0c9c6058ba1180a213a605c0af12c6124c2288bf1089130265858064980f066c602c4511601277e1d683ab1602116c1cc489193be244c5cb889098070b04600cad71601025e1d783b1064e0cbc19581f5012e2ffc5ae8ac51572004455a4bff82ce0acc56e4bfd892e0d243124bfb837612c2058c0f701612fe6098865f0ce20f1a1edc3a1068e0c8a1eac3d5064e0f6a5fbc0ef01ca018254cc59107d501e654c807897eb0edc0a283fe97e700a43484bf1805a0bea5afc3a316bd2fbe53b83668217042c10e80d0811317dc2ff8075000202225f6c329064e09945f5c11f17d3005c0d8465f803e04c4039460d80c2018c0728a10898302dc132811e897312e419484c08a9f183432f417b803205ec11d40ff81ba03fa2a6c54d0a9e0cca5f3c0430c6129461748335066514ce243878d05fd146e2f285e30a36294228ac5150a650ace159826e97cb01241ad8094859b16dc15582cc97c70aa4166467d8552170412285310cfa0b32556c499097910361d0840c86c30eac1ae8332812f07842528361155a025c199801502822f865ae8ab897bf189433284b096c30cc425d4415882a2d825eec02b01092f6e1c28b3a96c30d745b04b8d898212ec2a68b8c893b15dc20d83d7066212da1e8c3d10937127424d837f17b30de42874bd78cd212ba324c6010c912f5600e84af1437286c03a4bd387460c8a5e8c01f00e92f3e102808d179b17ec30b4bcb85d61094210801906160c241ab88c495bf0bac56f4bc988b208ea595c357061114ae29582228c772cac31d4b71867e2dc25e3c09f038207840408095065200540d644a9876a12a25e2c3b507662eda5e1c4ad06452efe01d8bbe97830d540444bbf869e022256fc35915bd2ef60eb808c8d230d6c02183090d220c1a51bc355146d2eee1eb83d30a4a15342874bb986d20e2a5dbc437087e143a254c4a906652ed624b84ae945b00f45164197831e065a109c0a303c2084a5d9c3ab14792ec61b7839c945b028c5164baf81722eb61ca82ec9757296c1864ba986b60bac51e40b18162031206dc2eb01b52e9e026823a943f022450f8072946712945194b9f867e2e7a5d2c43b071d2e8e008808497430094053807e973f072404241cd867e02ac0e680828d131a245994b9d88b20c2a5cdc16f05dd14f6290853c8d0f04ec3434b99866e10ec5064069815a01a25cbc35302760232346c0d10a5a034a2a8c55115e516962d2868c972b0dac1c54b93829a0d7c55d404781420d840238a8115752e46050803d15230d845484b8f88360f5a556c36115592e3624d850e97170344069852d04452e2605981230cd92e1e0b78446970b15dc25e4b839602143c24e833297030ba419b833296ff1194286839a96fb0eec136811e96eb0d4c5ba453d849e14f206dc4991635035606d800f01a92dee24f81c303592de60a0809896ef0ee42874b75827602225b2c49f03862d925b9c33f004a029c5b8c1c90101084e0e1819509de084a5b1c02916c515c62b8850e96df0cec2bb84b68b4b13941ac8499015a010c19b802916c60bec0318307021a041453281750b4a07a426e468d815a010c175833700522d8c50682fb00c6041c21b843b0316119434645af8bde01e22a5c5e70bca152c2d74b6d857e155c2d7421b8872086a303c325065a12ea116c60704590116049804504752d161aa8b44943b043450e4b6b8bf201ca346c68d06152da615d826e96cf0cdc21f84bf0a4a0c022c3c5250b0d2d9619b84ef087612ea5b1c04300c12d0e27386830b362d0a5b0c59b07f92d7e059812702252d762ac8af296b703ac077801896b315742594b55815607045aa801100f92d5e009806096ab07045824b5388aa0c12519c35d14652d462948442969f15742584b4d94ca0c1a5a5c24d04452d1e0558b469693070403e4a538672294a5a3c1c107112d1601a8a3696870cc426b4b41825601da59fc631001a0bfa59ec0ad032a085a59dc37d0a1d2ce60178300966f00440d64b35876e1a0a599c37705e92cc628e847b0842110a597c59b0bc52cb60828a10965719cc2634b2980522c9e0218062822b0e8c0598114964b00740394b2386b2115426d4b21874e1a1a58fc1dd04752b8601a808895ab06ec5594ac982062b220f5c359060d025e05281eb06c2025a55fc035011518be19681ac8acb18bc2b24aa586b6012404c4a95816e034a542c0750002022a53fc1d7144129c609d866d00120222530c49703ae1322520c0490c6128460c58191047527861ad8049012525fe19a8a0c8d2300f4520468d86d22842343c01f12fd07e61b081f88d0b009c542468386ba2a9233fc35d15a919b60378a7085eb)) (q (ReplayFast.packedGroup 6 0x17342e88ab913be122c4b144d380a60eac1d88a7b06620cac2eb8b010842134c273843309b6078c0d2863303a201ec0b585db092118ce16e857b053e0f54067822689a70eac02983b1002217640a885d71602108419580f109a610ac0da80b5075a0ebc19886d509b6074c0f186cd0aee07245db83d506ea0e7c31980670fce0c5c4dd4633803619b431946d589c613ac366c5dd08890446198832b0222175c580842109ae138c27585dd09ce11122eec5dd005a00a405745dd82d60b741708b0703a1175e2b9852907a9044602983ab076200442ec815101e202d419883270656175c26e84d7093a078c2ee857b0ae62c0422884d30e5204422eec3310656135c1d583b114f60f542ee851f0e1a2c022ecc2c1057a2ae22ebc4e707560ec40298a7b09aa0b742bd83d50f16178226ac4e709d6138c00880b500a60ec41d5832b16ba1ca455c81f309a205441b9811180ce21bc4e840b587560ec40298a7b06620cbc23580b507aa15dc2bd857316ba300c0a8823901de03ac5808c0102de078c00c81b1033611ac198832b0e5214fc0b585cd0bb2135c2108472816b014c1d883ab016a04440a882c1057a3002088c05308d602d408884d502d60f3c1d583b10d9a175a369c20102e20b3a367c34b01191b3619780eb01de2c040b78019075a13ac1c6866d804e00ac05744d5879e0eac1d88a7b075a0cc419784d50bae14fc2f0859d099e30040a8854701de03ac0b78b9b05ee00622ebc5e70bc614fc2ce823302a113560f98151046614fc5494111816a014c1d783b105ba0acc600832b07560ec416b815102b20b8416f83cf0221134e22d8372822311ac29f84d2816b0f3c02983b107560cac1bf85290a3e14b407980b516ba04440ac82df05ae0b840a880f101de0a0c56284d393be03c411c846b06e6066c03386f485070cac19e83070de904461d88b5d01e60eac19585e10bce167426784d309d6054456280f1067a0dcc37a40b585ba0a7c2f085e7057a133c0a880f106e629b2029c3ab02ce0b742eb83d5016a0e0c1bf85290a5a03cc02984e702220a0c26a88dd11b2219446188c9085e04ec36e872705221c7226ac16702220a0c1d883af05660eac18a898f13721c94443428387620c54484411182ce0ec41d782b3075627bc48a81111346049446d4111822204ec44b41118db2268a07ac8e7135624945048725114d014e2eb83d5016a14a4079852d0a3e0dfc1c1816707620ebc16e82b305c20b5c16f83ad0756177433684d515722b1400b801502da0cf411d819901ea0e6422a847302221b8436680530f89044636d86cf0ec21d6c38f828302211b3e06186d50d9e1b4c14881118222240236dc7ab062e233a336c5d707aa02d429480f30a5a147c1bf838302ce0ec41d782dd05660b8416b82df058e0cc419584db03a607bc11d866d067a20cc0cc81b50916088c34b86da8cdb175c1ea80b50a5203cc0b382dd05c20b5c16f866c8db70cc419584db03a60ec411186df0db519b6198832b09b6059c1d883af05660eb41d581d1036200546038309073105960dd81b9103d03ce198832709c612da05ac5d702ce0ec41d782dd05660b8416b82df02ca0c9c05a84e3155a072460081ef01e518de40b87fb101602cc33646338e420bd431986370bf617e403a878714422122390c90d1112210c4e48687119d03ce2718327066212dc1ea866301e61bee2198b0081e702bc1d6819b01e5198e1d683af176d174e210830881e70e340138c08816b059c1d883af05ba0acc17082d705be0594198832706561c8407984e70ba613840e981ef0cc602d45d0802703a22fa45c540b585c20b7c16e80af00562e2c05a8a9a8cc7059c1d883af05660b1c0b286fb0cc620c4195823b04461bd2419c331064e021400881b090630c9c5d08331160205bc6054805825201da3afc16f1601198e1d5839f064e0cac3af8ba10cc61ee63dc82071102262445f868710691ee630c86170be217ec3c3834b14422e5c04589dd00660c223c3c80517a2219a3afc331015e1d7c5cd8b008ebf0eac1958445005a101411d81b504462614103861710de17ec4478b9713b91bee1d883310df6249447d890510da2c040dc834b02de081c0d8861703a217ec19e808b006a1ee237dc3b1065608ec3af822380960c22079c1670e42176c2eb83b1075e0b7415982d705be0594198832b09b607bc0798c07044606c2336c833101619b4418422382ce0b7417082df0656074419e822306e62a6a111c1990446059c1d883af056612441d587870dea21bc37d888e90df0c4c3f346f586220c643ed46df87620eac36f86f48f0f0ec43af87678f720c4c488475f8622243a079c3b1075e0b7415982e1075a0eac198832f118a0e6c0798b0102de06c400c872980f607422edc331065617442ed84d68e43059c16e82df07620ebc15985d70e422c02392c13b024a1b62390cc0113be1c36228853e8dbf1b7c2ff8a8f040e0c444c046df8622224236dc8fd10de1c8448946d98dbe1b6413f86da8deb239c50489ab0e1a229a34bc3b107561a5c37a470d816619b6092866c8deb1bd438688fb12221c861038bcd14411c3649a82070c2e1bec2fd8a208df727744ce813b0df51bd6444830f111d1a5e1d886f50d2e0c5418888848deb1bd418a88fe8deb1bd421788ea8deb1e1c3b3827f0ebd) (ReplayFast.packedGroup 6 0x1bd43c2404f867a00c42bd8053075e0ec4027826f046e2bda027c03116aa0cf42b9804f180201ec2688b0108a210840ce847312c501ee1d583b100a600c42b98c0103ea07cc04788330346013c2bb822506620cac5808b9b088a139c26b85cd02d201ec07385db04ae1242047c0e502a100c61128053075a0c9c1ea803101de05742a0838d064e00c41ea805301de057403f800d07562994195804f07620ebc05a8059019a025c0088ab913be0c34047833d03de066429486f50192258a077c053009e0f5401883b1075e02d402c80cd012e0eac53285e71526139c55c80150506258a066c2dd04a50166066848a806302d41ea8225009e014c198805905ba179c2f08a9309c6139c2ce84cf01de00c45808445173500c61d683b1065e14b41c182a3035200c40828a1d161602fc0c1805b003100c601880e7021d03be14f852d1801016605a83d5009e023c1128053075e0ec404b845705ae0164079852918021d7c0f782490bb6039c564803080b3014c027808f07620ebc04b84570656055456e82d7058e0eac1ea8a65044a0eb456281d303de277c02c80ef04922a6c5648373071a14a4244819f08e6213c07a893503761a5a02cc0cd0a5a0162077c4e7009e0ec41d78097011e2b144ef805308ae055416b82c707aa2b140f78a1d06560eac53283050dea0cac1d58a65060a2b140f783b1073e2b2456281d315ba1d9c07787b884a7071415140b58756014c02782530bce139c086832b075a064c05a4225809e014c1988225079e0dfc29a82f70566094c58085e70bc2133c5cd42b3844a14d417b800d0ba2013c1e7808f07020dfc1598053075e0ec4198810f047203945808b9b13be300454b8097015e0b740b44535844a0e041bf83cf0566013c029853515260b7c087875f01cd14d6112837f0a6a013c1e783ab00a6299415983af07620cac600809705ba179c05ac5e1099e0c1405a45d1844a0dfc1e7804f00a60ebc1d88327005a294c042815d038a2a4c04b8c00844b0f541938bf1044913561d883310656300450b84e081cf0cbc071c0e701c60062112c5730a6a15dc2ec83af07620cc4193832b09aa08941804535866214d226ac5730aee0ebc1d88331065600442498c01035a285c553449383c607cc0e8826f03610896221816f0842124c26b84db142e0892249c4eb0b92074427081b103e609ba159c32700520acc17d44578bce2a4c2718ac485670ec41d68053020e041405f8029021a013c1d783cf06fe115c2f082dd0566014c1248c0088af0cbc2ce875f161600620fcc02100e9032e1a5808a8193139c249404f80a60cc4197832b04b613543af85d1020e040c29f84e70bba0f5406580c90032115c0fc804f08aa176c26d41f9866207e411d445786620cac22b81ef09b5177627383310656171c26e85db83de07cc11d45d98af60f522e8c4d500a6096c1d683310a7e17442bd83d5071a14d658084350a69174626a805304b614fc3af83af07620cbc2e8833d021e29a411b80e501ce2c04137801908a220cc2ed807b02d1174612d853f09ce1d7c1d883310656174423d84db09ae078c50b81b1160210cc0e845d1866214d458040f38aee03ca29ac451173513562b9851f07a9134e0dd820c849307bc0f98a1c844b06c40f181d0819f183c2fd835314e1025e50b82b30bc1023e17084eb0bcd01661248225049e2a4a029c3af07620cac02981f500b2025c5ff857701e62d742eb8c0080b3014c02c83ad07620cbc16e857b038a05ac0b383d50142023c0a380cf0a5a0e0c1bf829f017e00c40d48018819f07d4580848f06560eb41d5839b019e02d2247c3310656139c22884da819f116c18640b58dea258a02cc1f507620cc419581ad035e00540b78095142a05645ae857b05460f542968b0080a70ec41d5805314f6016405a8b5d05ba15ec15180cf09a502d602c80b507560ec40298a7b06620c9c0d881af1066005c008816d02de074c0f184d303362e2c2738b010ae614d45568a9302b21ac4077c0ef041a059414ac1bd1251083649b8111836e2512077c63701d705944164059816a0eac1d8805314f603ac02c85d10ae60f5426a851f02d62a4c2f3820d1572139c518405987560ec402980b501d629ec1938011157207bc0f1819b03322e8402c816b05ba07442bb80f30866175c58040eb94f60cbc5ae82bd052a06a40df815102d608e407780eb0332016400c40b580a60ec41d5832f0222123c05a82bd03522d6c0a840b5891e044402985d10ae602d41ea45d187620eac1978c0302a203bc0758c010346006205ac0530222123c1e784d5016a147c2f384e712c513561d883ab064e0cbc0ac82dd05ae0b8403f815101de03ac00c81a303a230042eb80f2891f044405a805307620cc42698b5d036206bc0b78b010ae6175c1ea851f13be123c4b144d387620eac19782dd0af60a8c15083d50a5a0af40a880ef01d62b94580411187560ec40298a7b0662004408881b116ba0b742bd82a3019f0f54067848b8a5a089a088c01100a60ec408881bf03c62f82088c111036a02d424582dd0af6071c0b583d50bba0eb4336838d07620eac1cf851f0bce139c4f78897122a3014427448b8222134c02983ab076200442ec815101e20c9c26a849d03a10446269811100a60eac1d880110bb2054407880b500f607140b58b5d09aa))) (q (q (ReplayFast.packedGroup 6 0x262023c825062e011c01287c0808f0c5c1878101008e027417882e500fe2ad4029864d0fb61ed43f987eb0fca01241ad8be5061201bc1d3849703a6113431d464d807a22ac34882e5139e27344ea890f11a2102c4a2864d13bd014e07a869100a5011e1878315062e2824012804694131f9c52087da808f027401e8061021a011a080cb9302021f6a329c6530965024e006800f013a050404949df87460ddc09383c69393111436147f386920d1c48281010fe526ae0dc85630965268e01e80a106b60c244f084590296051c4cec1971211266e2e68a6a931f05042c641a58546069414f42e3856a0b8a1eac55b07a90d3624b834d06450ae615c85ac931311841864985836a081a4a2c06f128926060dc856312f3125c25848fb80de23ea4a2c3a317f9250e3428bc9061124de0dc8afa926b157c2584833861e211234bc49717bd186630c84b28993125c321866f060213242c786968c3318641044085838a09945f68833158e021230cc68b0c3104761d8811c91cf01bc473492997760cca492c315061e274230bc63f0c2d1d6601e875892270b6c1514911864e0cc425e490d86d20e1a0f3c0a503ce052c04847b787460e843db40f1814a2f940f381e501e2242650e8066920b0d241a287e08feb102c20887f48323041c57a40f181462f940f389e106b600f40c88309060e03c450c490183961b6a47ec33b170520d6192883491f70d1c473c3a70c49236624f81e1035d233e1d884c0919b0eec5bb48bf807a22ae0508726915306c45b481ac8233127c08c48a7864e0cc425f48918c86113a447cbef00e522262818509088d01165408044910303c411d486f893e2e1c0d8486d86a22c4a433c5910d911d6605180948dcb02b43ac418b8142062a1c1c1bd07051b4e12086d28d0f17a4372411386962a12066c12b0225032606680c88cfb0e9c343449d86761272288c5110cf921961ae8b42900b01ac54e46d588321b5239ec31110dd17660de8804852b06ec14a410b804e042a088c1bb022100c620d80308047008c599446d838e1cf203fc09d00fd0dce23683728a2b106c2ec423f847e1452424c145166904560938114849300b412441f3867207ca421c4a717350166126805881d303a44a144298a3a10a241ac32d097907760ee81df14391b6e19d86da843302b416d821890630d5c1758bb2902f0ec41eb462f828618ba405c1570b191fee19d85810f73127c25e4263892e131a08cc26517d204620bdc0b704c60b6c2608265037e0cc437381b1053a06bc09f8015002208740bd47ab804e02dc3938107015a0194068824b03351e2e013810715291e1e45484d68f0b050c16a816888fb108423e8a0e8bbb02dc2ee47678756105c1e9468980421a2432f475f88220d9a202c02d08091d663ac8061165a018a3acc041007e287450880668e87051455b473f837e09840ef81aa8e7b127c13081ae8e530e845fc4727804e2b32392c029145107062938a7c82370d5c19940a9804a0704054807c8127046c19580928e43149c5a5471f894a13a451f471d876e295a386c49f03591bd601482fa822f045c5ae439986d20e6226fc03d01462aaa26cc4df065a1362373c0b702311b962d6862105720a8236fc0f102a1188e16185ac89a70d542694615825204bc45541138746044c4bc80768c2715ec1eb41898a4206220edc0370072188a0c4c24f0a7d05c612081710312184c30a85eb03b604e401b8bc08dbb13c42bc84bc8db7160425e45c78b8e28ba03fc141159e01fc009832501251b6628f8a4c82ff05fc0fd46d58b3e053c201465b8c02196a366c2c90ac2171234bc40908051a3e01280a700f919b61358ad88cab081412082068c6f06dc09a80768c6715fc287462f87622aa22eec265023103ce1a980f28bb72f3410245d18ad2143a2c9c24d044114d61b480d688af012432384570ce60c8426244d389a6022a271c39106190f2633d83c8813f070404f44d5816e29541dc858d0d1a0e1c06944d38bfe19cc2644493802a296c184448f802e047a0c5c03d0322062c54080908917075c5228076817702ec09f811a8913092c1104473838a01f2089c12b022511765f7865e88af0d6c32386410ce618f41f583e9026e0e4404c830d03a6113426544518132056c04a444f88160d1c1b3441f86920d1c4e543f5864e2d821e7c02905fd0e0e2b1849700f10dce0b98305883e113a180c34906cd0bde13281ae85db1a3c2c9409f813e07841768081001a0044317809485db07841928329166e2f1a159c33f039e020a147c1bb00e90a0e0dd8aae850303c41cd427d87922dac32a426f876e0e5405e82ec845714941c54101813a05344f040f9820208ac07c4253809a2e72025c04b174d092619c82fa844b04a406741f3805a0c020f7c64906cd03d607a89bc833f0bac58d410980920d6c183410386b22d4a07ac3170fd103ce09d8ae081df0cd417c40eb87ea0b142d640e7873a2cac1cd40cd85160a3c1408758816b02d406486e504e61ba2064c0b504ee09f439f40b58dce1cf41438742812f134c075405393a60c3c4de404f8ae62bfa018c0310af615cc04b804f0aee0ebc1d8833103a21d7c029409787620cc419581e309d6300403dca1709b9014e24981ac809f00c419e85730af60f3c029804f020604242ed832709aa2c0422e848f08b6) (ReplayFast.packedGroup 6 0x15742b189a8942b06ec4ac4a11801e2d5a2c1c24b1501058e08381628583148c2c18448852b003c0098062841b0a54106408f8582023a505c32f12c928263b98a090edf16ec3b74a098b661dd23b7c5c10f1d1a062d985b90edd18e631c8680853b08bc16982bb0539176e2ed808a93eb009c26a41c5838a101208fc3bb023d2796506804317961be24efc09d160d271e2bb8b8e8c8b102c1d083c70ca2191422745d3885607ca270c0430ba5129e0148a0d05f614a425344db86ba138426d859b09f9264e02380ae93230da4183411b876e0bac08d493580562e7a24dc49b14a124261ab88e780860c2423e806290330e043b344a7894e110a231c35d08c5203620c8b2e8943128447346f9941a2d4437a446782562c92213c17d084e119a13dc0a714a509d628f8bb8819324ac0db893a816b02d4064827b0de209d4379427b850a09ec37c4127907220340938818920b103c20589ec920727d447fc41113c923f65db8a0c91cf0ba419a836080e704ac03948d986de03b405f4683826e1a0a465c04906b60c222a0c3390a8123061a58abe8fcf0d7456947dd80be011a3adc33708760bf2394c40b0e51016e32186410be217ec089405780b6015c00c46fb866e10ec25b461f851209e43ad453586420f2a27ac6410601040619b810081b70cec06d44df8e0209fc37c424d81a6093406c43a7887223f21d2c31704150e3618c89e684d31f4c18a87e6800f001c0058bfc823f02dc134811e857b15ac109c5e70bc614dc2cf823a84170c644dd41e788721bea0f2c30f0fa5062e19583d88307127c5c0410188760be202fc05f09be259a051c1c311b1017e105805f0146137c0f0818b00ce060c15e84f50c3d03c6188895480bf027c051803d0e4a0e9c41e8213014600f43928195074e017c29a890480bf028c0ca8535007a079c5c9821309560e9c051872511ce1f7402f8a1d03ca024409b8141071a03c44608383119503c648185010706271a02fc3a7014600f439280f11726065402f800f1192125c4e08501074a264c4c6899105ce263c08088fe920b06f449d453585b614d230fc03d03ce28740f2861e9207264c59088fe8427028c01e8725074e084c4de48e79042007c45a48e58cce2ed21d3c09f074e20923eec1e10fb922b60f08b7a8c670c5442745938b26019a2c2c123120514d60f08534871b00f40518a2d03c202443ee81570b0a2c5c28585030719187e01e80a30122055410b460d8c3e04a409a88ac874f07841d382bd807a028c04881c311b21c3415e80110c1915be2b7863291572fbc03a458586560c9458b858507ad0dee1bb88d081730dec05c80d2870f14a41c3850d088d21be1bb89e88fc304ac48b457f97da1f8425d40bd87620994150811f0ade15fc00b80bd15c606c23f0c49f0fc11fd658788a88fe31fd43f7840f0fe1210e0e184bc8433065427781cb043120ae0e584b90afa2e32206c56108191fce1a488a48fc3099425e857d10dd0fd605b80d083bf077c23643b987ea0ee410d47df8b020cec25f475982f61eb2303c4ef0c0d0e9e03c896485a30d541d3813b153108460ef82d10421123e13282f703560cc424744638b36078c561432d83c22a920c1c2e1014a00f404881410eb20cb45f281e709be08440df8063002206cc57985091212118c0c147dd85c213cc59e47db828e2dfa3e2c30f13a91ece18789ce8e7f0c5c3f5471f861e2ac2356c3170fc9124624884b28b5f1154081822309ae1e1c523429d854220ac14e44c186a618920eec9fb0fda2f9c4eb4079862a258c187807906be255203cc967098206fc24b81dd0b5e0c5c01083df127e1f044b484c900f222e2260c5af03ba12ac18b84c109ea0c543e280ad0d6119862fb849717ad130618b85af03ba008403a84c112ce25a42fb893f092e19a449a45af862a16bc33089628d23010c1854661862e06d4260c2db0f8202b40ca806714560844082810d0e7e2c7a217c45310850cbe217896282f71304197817a8b5f06f449f459d825e04d4472454586420f1229ac1bf0421140624b80788993041c03440798abe04bc03c41dd83ba0f7a258c14504ca2b62248c021143503960b580e502d10d9614486ac83bb0b8421884f3167a065405681dd00cd07a6279835908aa0d9411181e9031910c618b87c086cb13cc1b2442d861e22321c1c13507050d961ac84550c621244111804d0a6e08ec0f4c1e90b3a13621afc35908aa1c7a182c1b315ae2bc2023c047125d075646285350735053623f85e08203048c08085ae808f011c01082e507be11ac18b830f03aa25940dd828f029a17c43218955085a01241ad830906ca11344b3830512c10756187831708d62e44504414d80420a3c2f885ef00d60b941af8b93029a1fac0ea8aa506922ff40e9839f099110b6180896687bf0c544b143a985ba059a1d2c1310aba01e2182c49700d601d42fb85ef0be219cc5fe8643098a0f7c1b341d580420a3c2f886430bee19cc33485ef037601ac17289050fc20d9c24b8bfd176a10242588545086210b41e087dd07521f7c1ef83a51612131428081d50cc20c121d4c39f092e0d7c0a684c90806074c0ea858f00a613140098305131e19843d983a90a011936522828e84c70d24131463b868e282a049c35b157501fe049807e82030d44473409981720e1a029c35f029a)) (q (ReplayFast.packedGroup 6 0xb0e0218476848f007c12342a780562a52140c36d050101361ac804c82e30a9c0b842bf86b216ba154c32914b1045e19d8116848f06f428041b385ce0d320d6c2e9129505760fd81ac82af032441040fd8a46110206fc0df048e03f4298410d80860c1a07dc029064e0ecc5068a5705f503b626f827305121bf2009c1070026105c0ab82c307de0ca41938325002e19b446c815d080d004e0838105021a00a4009832506ae0d7450682fb07de03b41bf836b017e051408e8a790802155c2a385c7057e176c21080fb133605a402e846f12c5004e083802905d2004c50682fb07de0dfc1b583ab14a2108c3314013802e0ca4009814f0e16057615f81b280270cdc1938013020e04340148a1d0dca0fc41f9815302ba0ffc07688d906de0c24026845915b2117c27b85570a8e16a415482ff0db214942f342a98552148c2f343f3866e004c0838105021a00a4031803f02ea03b45fa80bf0a0e14341b5844305fd0fc6193810d0e160ff40a9890501d90b0e0098107020a0434014841702be018c50c82c307de0c941938407154203b21f7c029141a0bec2948b948587041408680290026057c0318a190832041c1f983f107de2874372803f02ee129c16185a905fe240c28444a7950a136c19484a685870ffc20384170832112c2d441b3858606ca209c3ab05d20dfc1bc890881f3104c2a780f88a33050408c44ff84ca071c5f5409981aa026406843c38f120cdc17e40d783121e3406b439384920e3c1ba842b0ca60f2a046c1bb011a075c000864c8553147458a853e84af1a2c32784110aba15145a74007800e25e207dc5c914d5038e06e82a90bd5030e11e80c30a320a4407d405784ae038c02b810e848b009c52640e181c20f8c2e183c3048a18b433b864b072613fc298491d802e2ae2484c4a915d12416021806317ee05d2481c33705f50a0e2ae84110505128e20884a316b10ebe1d783d891570d2c455428385060a3a309c41b0c251e0e1d284ed0f05150e2a18a2e914f0cd437a837906fe28340218029075e2f2c287481b899e1782408c347081e0a3e5f7828e8adf0cd40148a0d05f610d421e8379160215bc1eb478383ce1272312c2110dc9002e2fd84970c4a002c51b4781893e071c36d4663960224a21d6c663114d0e9e0e3849f147a0e9c3ef4123824623ba17cc3790a1e2c5421742ef866a0eb41d78b1505f20dfc19583311602114c177801506111dc63c087830b821dc2404c4e515590e9e1d6832b074d1e265e28a8487f30274159428187f20a0239bc37901dd132e2c8886d09960c8422683e907221a42335c4e9032a02b4586803e8bf306ec5da86650cd617ec2fc8a3700020a3a38ac40b08b91c4e19a89e48ccf00a4484463f8fea12f230ec0a117e5176e014833512fe163417d836b1629118624f833f0665013602684610611174e1e08a2e8b7b13b45c2456583ae19943358669000e18fc30e864714c2081c2de8300898301b426043c3848a2f8a166c3c30aca0b32290c521049e089a1f2c36901cd0bb654c85e9097901861a4875e80830dd42e9403f80c2010401f899c80c30184031818f14390aae2cd8ad083b710ac5ea408d83ae0d542ed40078692199431f866b0c3a17ec0eb8a61146e023410386550556001c1f281db0a920bb22a1c3490bf6075c5308a37011a081c32a85430556001c1f281db05d912ce2158a30869f00ec1a781d70bb5128e333836687ab17dc15b866906ea0f5425942f58c620034081832909460bec17e836916290ade0108a6f05e901f6012807c856b0adc15a86a7807a0242352c33716711a8e35286a70b661a8a2dfc5bf0b6a1c4a0c5c32503151c2e192832708051c2648e89a08e0f26a420789a08c1b241448145b98b721c522c2c7070e1216cc3854127809a0d644c44125824a049c30681310b09049e09281268e6b0c9418444778d220c1c1ac8a5a88e311c44ca89a488e315842af89c488df11c423784770e6911c63c484710e6d04965548125101204b44084125824a206a554c12f0c192a5e04e854094e30e842058a9693eb041c4fa4a4d80ce28445818a4c921324245384aa78c42136254ec1e315d92a662a985a6952f0ddc5fc4a9382ee07ea52ec66100ed06be24f81ae8ab315644544385870a07ca284c50314b9112628185090891066611a822f03312a1624c835d17012a0619b86f494fb050455d4a75805e1d6a27acbfd09e918465c4861101e523964728300938f06cc00b81208ee70cfc0e78bdc855b092c11d425f855a097a3b7c9c70ee61dbc3bb4a71808600a45b1806314ca11f434849e580522792040c33f0101014e024805291fb0cdc47e4819866a2062534c0291413010c0324187830e258a4e3c58f14111a062dd8680874b0cec4e34269874a09a2108c1bf042104660e3811894c30d545304a6387662eba0c8c0a1032103b60768bb082e308040b84175809605d222bc35108ad29661988bba865b05041964a578a520e2a392c0ad0e4929561d8802f07022af452c8157152929365088b8a9287010c4a14a47892e0d442634433941a0f3c1928b4c874f10cc1d3411789e215dc48889c68103072424f80810666004408b81b0948b18c4006875a947f14342214a31976a29d453f45ab89ae1e1c2d54a2f892e2fea516c50d0a0a0e2a514c3551779088e1118a629437) (ReplayFast.packedGroup 6 0x854213816f0146173426c41f583ea19745488a1715950c461dd83b881070cfc0e48082861f28740344181867607245cf801103010c0e0a7867e85ef02dc00c42e786de26f205fc01906e202fa166c377101d0ad61f9830084db19c40fb421193ce2a0c4dd4121820e04820f9c49f038e0bda0f0c8b9127e05ec477403b862200ea074c3370aee106c48883d10979029645a88eb0e3a253a051c1e3153a1564553407d8a3223aa01dc07d00762092048c1c3012100ee187894b0076258c0518313060603a43e0895f014a065401480ad0366132437289671172007c1c18211127d03a619a87c112c200a4506841705f601a4372837901d2053c58a85a30801028e01d89630626028c052806b05ce1f044af81b308160e8427a89668147028c052c7c117322592051c0a3037a1f0449f8195005202b431240a3866a1f0454181b3141a22e44b3842b0cc22f4204acb6512c9024605280a3115a078400a8215012a024416d8835028215420d9c0290cd5048620a8629017205241ce40e1881627ca01dc30f0075018e1ed8890807700ec497405b8ace177a01dc94b12c609b40908967007625945cc81f28077258c03e830303760c4c01d805b10f20cd425587c100522a0c5c9803d0142283417d88b900c600fc21584870732121415a814b0886239436286bf0d761aa409780e080b7016c0d981f3172625820d9c1f3117e257c1a788b880b721e401dc497037601ac1a2803b14fe075c51885fd0bfe134c02d85f10d1606cc547836700ee25e42a482070caa16d428b82cc83ef158c29a880483e307c40a5845e824304845c881f2824321e44b1826d03ee07cc4a58b9912ca0cd401482fb06f228345418121066a165c4b04121925e06ec45c8b1517a219f42f788ef0bf604820fbc95f03ee24ba1c9c13508190d3e205834508b907de4b181f704da07cc4a58b99069e25921c2c41111550d3e0dd834f03a628842fe85f10cbe01dc45c896102561c74477434f868a06ec12b896909ce258425287e682430eec09042ab92e626a425888f683ef258c13681f312962e644b2840b074200ec1a2836708ba190c320864f0bf607dc5df8b75026e22e449f85dd11dd095e20883670c86128c12b829988560f12136c82500fb01f419e81f386261f0204fc56907ad01f603e85af04f601f418987e280fb01f45a3830f129501f6187807d129502161d0840b0792113a03ec27b071e00b41888313010a01f404f809d16e21f1a04fc79f08761e7203ec07d03e60a64136809f0f2d09b60e2826c85330ffc3c941f380fe1e6a042c38f06220c4c04287e90876258a042c313038a1eec042831300fa07cc136c7d10f6a0e8c09984de83e71e843d283a3025a137a042c07d06261e9c3e58405036a0e3c2158a310fd6021420281b5067214243e887e50266158c1d08392824309b40904181893e1b6c23741638a9a0aaa068c35d0a1a1294253407d80fa0c3c1898a83067a1f4a03ec07d061e0c4439e827b137501f60158b9f00fa259204dc40b112901f60c084c901360604053807d0056041c1a282451422034414c816302d604dc20481ef177d026e255809b0157011c43c409b83022e84192827b0156026c44341e59726221a0c0c181062607920c0c0ab06720c4c1c782490fc610d41ba837d03e615340e287e5127e102c1d0844f0ac60602191c5630a8a24da055c0ab06460e145d0833f13f90c8e01585c701560c8c1c28ba1020e029c03e833f036a0c3c45f806712f60d3c4454385864602ac1898935061e1f5a191c0ab062609ec49a87e8815702ac189802b06460c3c2a087d886470c4c055827b0fd502ae01585c7062602ac259830f0646170c45f81e4864700ac19185410f910c8e0368497068a0b9c53f85fd0bf61a2c2a7864113020d9c1918979070a06d434745c38056170c2a0c107014e11cc12244b3862602ac2d7434f830a0d3a055c54104f62a5c20280ab036a0e3c3cd84b30f95171e0558b488b870c3c18987988b5f0c3c4db4385870a1ec22d4c49f038e1f7a2cbc4a506c104865df8a21026e074c48e8120813f027c3e54385810a1f3a0f9cb1503e60e1459d455986ba14042ac42e9893e0ba22c9c42b0acb0cfc24f8a3a8ab30d7451c83328aaf156c51a42a7854e1c84575454f80de2f4a2a6c35d0951151e2cb85e2874f104444741ad835a0e9a298c1ad1211015e0d680568a4706b45ad4461835a1182040c1ad0101144e0d68bb28a1b06b45604509835a28ca280c1ad0a990d860d68360895306b425444eb835a28f2199c1ad066500660d68018891312242c9446389d6118a27fc6851715137e0dc85630725136e030856108220f22253c559036111de2768b6e88df127c31f4415875610520fbc13503ed11a62b3857088bf0284353444392ca209452e8966844f14b4125822686a704ec1a9812b143d11064868369066e0bf4017838a88431c8c38b82010e35101e294867887ff027452943fd88ba0c745fc43c586ea0f3a0c0c67b078905f60d6817d03020062071c24301c618121f9c06b0ba62ff207dc3ab01f50fc640d85e687df0b742f342eb892e159425741ad85d606b2166c28d05990f061bb88b886df21bc46e436d8cae171206fc51301bd0bae18782eb12a90d36118824b08d10c8e1e08322841b08344164329893e13fa174c1cb0db9)))) (q (q (q (ReplayFast.packedGroup 6 0x36e0ae898300db00e410b806d067a036c0758887062e1e52075c781067a0d1c20781d701c60d9c3238641151e17ec5148b97026e03ac16482070f5a06d424c40eb867a1ebc0e4849881c707bc5a240db82ba21c40ae803900da036c19e83170f75036e0ae85b1007201b419e82170b22103c19f80a30f9203cc47c81c90106036c545815b0b1901b610b8591081e00e42d8815d014601b407580e30b220d1c207833f06ce191c32b88830592155c2e240e3867e0acc0e780e305da1df43aa816103fe1dda075c591068e103c2d881d701c60d9c32386410cae17ec5a2833f01d61b345d087c281d72dcc3de40e3867e0acc0e7877305da1df43aa875702c20a743bb8a9304061cea036c15d007224c4495844f0c8618d42b2842b126a008c458403980da21340ae803900da028c4f98983112a075c4a78781134210341648a4303f1036e3be85e9102d01b6051815d0072038c4978825068e103c1b386430be201b443a81f9093e06d436d83ba80db0d1c20783670c8218f42fd86470ce6190c2f8803b0b2216c405180eb03ae044c43681b5092a1b6c03680da81c7103c49c882f12a221fc01088ab036a06dc3fd89468073028c0bd803912e20d24414896b004210444478363025626840e688f2807305ec1a3840f00721fe443d8021111e0d8c0958873039a21aa01cc15d0b62085c2c88347081e028c075892f03ae0d9c32386410cae17ec5148a37172e000401c80e3104e205436681cd103d038e09e8137081e24bc2c883470b6222ac0da81b704aa1174120810701c62db434386e711d1038e3be86c90dae0584071877684ab0dc40e688f084830d1c207823188ba22e2075c0af0d821b242d68b6d057217a431180eb054a066435d82790d6a1aa4355820104820b2c0ec813d144505ee4a780a3083e05742bb895106ce190431e85fb02f6190a0e6c1c7093e09542bf417b8c9e24ac118887514520b4409b811911d505760e6882502ba258418b80a3042e16440bd87c0842f028c4b3415d9372028c0ae828b0526103c20f89bf0b2224ec43a87bf003a085c1b3429392a216440bd428b8b62160448081cb05b6244c54c853d0edd085e44788ab0c8e0a4c145836c82f702b410b86c882bb05ec051815d042e2134056886710a505760bd80a302ba085c18889a113e60d244a7802112d60d8e20883b8862302b44338966842f02b42d882b90b4e17a43118b3d0a06128c539821682bb05ec2d8821902b903ce079865b05a10956188832882f7028c0bd82550b621cfc1a4839300420c5c3de87f107721f0a12ac17b06c60952211c5b1081e164420e877c86c716c41b18393862e1e421b1c34900420c5c3f887c3111e117409587590f450956051873e82f7028c2bb841f04aa028c2bb841f06ce190c2f8894d10421efc22e8467116a05ec475425586ce190c32782319276253c4a6839310410576051815d0bd20b6c259815d0afa14e20aec15d039e20d4488846082bb028c0ae82b904aa08c428b415d81460574211822f0a121834212422f866e028c251876f015e16b454c85a7046a08bc25b850b0aaa292c0cd8b8106c629a40c98690884b10742724423866e072c3dc415d8146108c0ae84a30572145a211c0a302ba071c25c88890b4e1dbc118c1610c1a137a0aec597038e028c25c851d088e14ec2128423046208bc0ae45978146072c16d84b91112169c524876e8b0b10442c283a784fa0c741d34585803a00843e787b709b61f62259c60d083a12ca2bbc411081e270a100c6ab0d76080435a428985121b1a284c5ad0b4e08bc281853a85131aec14486b6869b0cac2d540d18a120342127c24f0699129e19d85bc86630cc425344cb87662eb2036c3510995002e036800a88270cd420944718b6211c22b8c32f1295148e29181508acf04bc4474559935e231c099898c8a9f29c446a44e382c20f5a1f4c4e307d11526021804d143a019226fc77909be1dea2a2c9fb062a27022a0c7d5164a210229ac40b10c1145e36286c90b661b1a272c77d0ef616dc3b542798d761ae413c86c689bf16cc3be43658d5e0d9435944a38d8e1b142e086ba84ff128c4d4427384e61d943ae827f0ee9012e026804a89b3236400c40ed81da1bc437b82790de513562c285bf0b721c42269c7710d021dfc2db876c80b7016c2b885de84e7187c3b082730ed112f62cd84190bc912ce3be87790b761daa251c59d102604cc42f404b9102012c0f5449995161632237c57d0a1d00ae0158a88888701245bc440d926606dc4d040a381461f0401d8955062e1034213c31912c51056447812b11dd1036522894a8723230443c412d87220fa2067c12d019d08565f382148803013451343ff8012287a17bc02705ed0f6e536892513650f46319883c879322c40db88b2843b103c4e04127804e041c26a83f50f1602dc3468143027e0874486812704750f164a7871511690f0e0e981370d9d028e1a780a317ce0f7c4a543bb90e606dc43843b9826a223a1b8c931036e250206dc92d036e24f2051c0a3069e229c06d40a381460dc41a7439d94ca0e66534819b04660e6a1b8c337141a1bd402181eb086e101c1b4804d00522e64225810714d2066c11983c307350d3e01d8954868b00ec422421596c62ca40268a24814702b40148b990b4a139419b849903c6070c5828b671012) (ReplayFast.packedGroup 6 0xa3a002c825000a018c4b0834703760c5401081f9051e17dc2f7840b151e19cc2fd8047024e224c01b89ea824f2f9c4f3400580720014410406b84ca0a7a002c06312c200e44db81bb00d60d1c20583a1089e11741478643116a00142f884f50c6e01dc4a8893b0256049c475406392c200e41a082051326080c0318826840b00e4410896100720d1c102840b136d0816147801d0f7d018e22786410c7a1a4c1728063092a102c1a38269040e1b041d0835908aa067c26b834d0b1e17542e585cf07d61aec36386c50ac61442101c34700420c5c102828e839f00ec4e941a7866a1bd41bc8a0d0a52229c56f41a388fa2a820afc5e50a960b140b3403980722592024c961081627a201cc03904f601241a7409f8816273202cc03b12ad012601c80490672277c20281b500b20e3c124842b06f204b404f80bf91ca259a04fc42b081202fc175809f140102fe04f889c80b300e402481c5127e1f040e2819d030e10140da838f04922a0c215837f0452073a024c049007225840e280bf071e0924215812d0422016443d896d128206e417540bf8422080c0e28059889e190c327868b008224fa024c03900920d6c0168339013a01fc54b838917ca27840d38147034602fc199404193560104191403992c200e44128059069d047e01d88d080b30d1c021861d00b20a3c00f819317ce048c08f8a8302ab21ec075896c823f0d1c1b38643051e00140dd85f100ee01ac1d08637025613d44a388f50f160bdc08f816f17b5048e43180eb1179016601481bb008600ec02882f10812102c4af83351506279417d846b02aa0164091856f03a1048e3a88741063618e411f40398072215401c803b12c21fb44eb81bb068e2b5400e81230bee0a3c33486730c1a057c44e80eb1402085e17a82be82bf057c5208a0082470c644fd403992c220943e08123037600ec56a85f70bde19a4339821712aa04f40e886b10d3602bc520835b0212057c17788c514a2263c24a8038842f0d1c00e828f0423102c4af4209945e156c56d41238f8206740dd834705e2061c00e872d051e074418c84090816080c10883350af6205c46d81230dc1081e4258853092e018a102c40b0fc5080e1c687e2826704cc322401980860dac1b482c3003107fe19286f4839f1cbc3708287052218620b9c0a702e5064e021802913ca0c941838aa1118a05f40c98369039e0f3a0c9c193073107be20d857b07dd073e2838a3e8303074c182417b85ba15ac2a3417386721bd450682150ccd036629580d8813f0bbc04f8b1482c32a5c089415f86b60bbc52888cb08a611340248bb5148e10ac0e9873708a20aa20aec55b102d043e20d82dd0af603940b585e704b6043a0aac14b14d20554532810d0d220c9423d8a0c82ab00a437a82ff064a2cc4550414b8086121c24187351419016602c822700c9050619789c8827b0cd41778612825b11541ac82230205044e1c78249021210d4225840681e7081430b826281d702340c281d7037617e4215848d089a098c33786750be2180408940dd83ae098a06dc03b0f6626c2049cae714a100de0dd849703ae0d542fc808d146e298453f8a290caa131c0b98373006e0ac4116403180621432048c2ef02020d6c24d406d866e28343338a8080bf2a642d38555066500e647d89188047008c01c805f00da0ec401d84eb06b6273a02fc03900da017c0c0884c80bf01b401180931342017c16481b7129e07e42fb8a8f0412081c0c281d30d5a028422f86bb02aa019a02fc0f3062e024402f8982812302443e640938f0200e6011803900fe01b441480a3004601b401c80db028203744d080eb00760c5c4ec80930fdd03ae01084110ac204d41b1831d04f9037601185190071036e03f8841138607344d080db12ee18dc53b80ea81b7017c19687d5062626c201cc06d0046028c06e80db025a00e442b412d81b625c401c89a10e1220741d184da81e702444bb40db934216c4038870901b60b240db803b00ee17dc2f88a8f0c86081c0e980eb13e60184180831713b21fc40508be481d7107c3af89c281b7268407580db01e602444c340f3869200841b140eb80e21c244d089771386017c2b0858481bb01b401183f9109a008c1fc806d0146037401080eb069223fc44788f3025625aa075c5b10146281449184110256107438240dd9396270c48580610256190c2f8854101421a8206dc091131501b601185b1014601b406e85ad0c46036c0a58aa50e3d03760368217081e1644011877d01ba03ac38f40dd881e01241ad845103a60c041ad8049081e0d442c886470c82115c339863d089a21b41868321025901b601185b1014601b42d6862302962a94061c03b129101b6079806d042e008c20785910efa00ec364816102b6057c3bb872b0dae1c3c16480dd018616041e68ba91319030e2c885b10f1e1dbc29e80c30ec503ce036840f042e0d442c880230b62028c07985ad0c46052c552803b135e1d7c32386570d9a11b44c640f38846085a06dc0a101b503ae05086c881b716b4311814b0d4d01b60118091125d00e604e8082804700e40368023067a00ae356894e804701b444a80db014600e403689f3129e03cc4d082c916e60d2407581d70c8e008c5478985005503ce1a481cf0ee61a3c01180eb8ebe0c5c3f740238c86190431a85fb168a1fbc3d485930045)) (q (ReplayFast.packedGroup 6 0x1c16e8167026e00ec38e8b930013243c09580cd00060024446834b143d001e00389ff00c6001c4d481b9013e041c06083dd13da105c0684063800e27fc1df8589135206e42b18afc800f027c03188190e3a041c5c9803b000e03cc4d289db1242216c4508a69025206dc0a181850916281a079c0070076027c0318819020e2e4c07c88391002211c0dc8357154229a40a1844d030a21740eb80f281f3001c04f806301f220640838a69030a2e4c449808d028627aa07cc09f00c600ec00388191399001e031809f000e269440c84190e3a041c0e7804306ae2a84534830702f20e5c0a18a9b08fa283419386d5032e283c2c58168800f018c04f80f9106e06e42b1834517261ffc0a1800710a503e604f8063020e02e40938a69030a2e4c0a18883011a269a05cc5630c6e04d440285f70bea0c84334865107960a644d54063813e1064083806301f220dc4d280c107ba01440dd80b881f3018c04f816510a206dc07c4175840626da0b2c09f0372018c07cc419020e03041ee80d180a202e60e8874d01f21b42037c805092e26fa031c93f03a20efc1a0803b013e1064083802702f601bc1d180b901a2010c1ab817503a21114031820d0e9e282c4de40d193a605942b18aef0d361a5c4ea40b9883203440b18017017105ee20c871d020e009c0cc818900860d5c0bac10d14122a84342839702f605d20ccc71d122e018e1df857100c5062601d88ec819f1064053810702d60b740674187860e124c26c403f964e00fc550817b8b3e0b5c24185e482bf04340af8aa082d3178c2f38a17031209ca06ac357004e041c0b381491286062406a851f0131057e1cb839502a3114c22c8a9b08d2084a02dc59f00b5004e20c8743028a004c1d441438832050c0268107143a03ec181414b866a104c17d414397ce166c021841914d207ac026851b072e2a6a09fc33508261bd2090c14b0a65037e013812080f7129403d8ac4813f00145b980050146037c04f813f021e006409d8854827f027c1a2410f820e043a04fc0df000a027c09f813b12d104fe5cc80f181e200ec4e8409f800a037c01d809f027e00644e7413f8076028c083810f139d027e01d8347027e006404f83670c8617c44e6865f11a104fe01d80a3020e043c4aa413b914e0e9200cc33700522e6437a8a0d087e00641c5410f866e2e6437a8a0d14d2010c1be8437141e0c2c07382390739037e41280df021e00143c18968821f037c087894a823b0d2c3f9410f800a25a420d83a5093a175c1958b0109c22492085c107004e047206fc9611296001405180df021e00840858107004e27d41fa8143027e065c504824f181104764fa83f5028604fc15640df800a028c4b480df021f257c1a3840b0461037e06f80210217257c072c3470816105206fc107004e030402889f50f1602dc1fa83870d1a062448680e50d7e1a7c36280df0d8503960ac815b02bd035e47281b50809033e05381070489032e192832b0c2502ee01d897c800b001449740b985be2e2a01cc3d503f1001601c8005129502ae22688ca811f2a3c33985fb006d022e0dd8bd0810b221c4df85f9011a03ac23a89ba80ff08942f785d8800b25940028430806700ec43b4005800a0cf4019406b8076256a019c033015501760758a008067258402380050066264c02e807f00d6106c16e816901ca05ac0a8808f0332080203fc99300ba233c087806b862e1fb202ec1d102ca1ac2019c03300fe25a401d841b0af60b740f785e300ba06d40dd82a10546208c5b68be70311017601d834700d60b742bd841b0bc607bc0428521053e06941308b6d00ba29ec0258845121e2c84468405d8d52059c02e8420810b14540f7851f05ba15ec20d85e3004e041c05c816714f60b1429f86df0a4630240b781850906143c5e7869102f6075c4ea407f83a225a40b286b108361d34035871914f6054c0ac86eb0da21d1c042822100fe182c3a0408594f6009c5c58017118a148c3a582c507c21d52035c13b11dd00ce01989690c5e0ec405d857b05ba07bc042852100d502160138107016e042c6048a8701ad00ce0e881650dd61ac4019871902b2054c3a3808513520a3413b82870ea61d140e08740810b07440b287470dd600ec49f8955062a01fc0218963004e02dc27f407f851a0a1c3a987410ae608a2019c1370b1a047403f86210eaa0f9c019407f826e163420d874d07c600ce462874a80172d1432483008003000451b400592ca00e40fa89b712c20e8420581f5007200140058875013a01fc34a869309ea2542005c961007607d401c8005010a25244b0844f0c820e841a3800b0c7a17ec01c808b137e0e842058347094a2c8c22a835903a6135c065858f00660fa2045c44f0c820e841a3800b0bf6102c0ce8951088a129406183590f7e061c01a87330e621a6404584c103a612b426e89530b961ce2042c025014e11cc1d0844f0c82029c1a3800b040a02145f389be810b113c321868b0c9e190401d840b131a158c0678323010a1b1c4838375054e1562102c4450ae21b0a101c31513cd07d64af8431000a25841d0840b0072029c1a7804302822f9c39381a105ca1a4c35e84f515f1049e01d899681fb1624363407f813a01fc0fa8a91001a11ca031c2710372158c3a787530b1603f2002c0050072030c4b08005068a0d1c010803b013e) (ReplayFast.packedGroup 6 0x19a45da897106ae14c2018c95f000e0d3c30e80030376095c1a58878802700a4090400792ca001c0018013067a029c01284730b6211c407e4013867a029c01285b10282004c0218b2717ce1c9c0d086bd05e61b0c22484290582239c251851706ae284a009c473007616c42c480130d8e157c4cc4007925e25944a588250fba001c1a78be710f203ac4b34007800606ec0108811000e0c5410189ef082e0cbc01c400780420a0a001c00304f6000c00380a701060cf4053802508e627b42c489ff0027286c36340078006029c041809f0832000c0538025000e0d5c01f894b013e000c19e80cf014e068435e814106dd001e001833d013e033c05381a100761af44e6837b1359000e4b480030146001c04f833700522e6417e80f106ae2a8409d847d0032041c5344007813e000c1a7803107a20d3c001809f000e004a018c3570832057a009c04306ae10645508307072e0e540a8894b062a236c28981a113ce04c41bb8702800f0d3c08380270086027c1ab8003154201941838179072e0e5454d80071286114c241805a800f027c0218357060e0e5c5508027020e01940bc8a9b0832146c1fd8166800724bc4b280070006027c018834510aa0d5c07d86d500260d5c0218307072e2a8442580770e25004e5c987ff028603ec1ab86d500860c1c1cb8aa1089a00a4429807701ba19bc0c3868b0026260441b4031800e000c04f8b930062227404f8003000e00c45c9803700c60d5c09f889280c70d5c5508043060e0e5c07d86d5172601dc0a180b90052220c0098186806f00ec5c9888c806325a4014803106ae2a84226803700c6022c2fb867302860374035407788b2065c50e8a6880d70d5c0a589ea80c70d5c014814300c617e404680eb085611d44bf88e080c7052c471403786ae2a8422680b9006e197c2fb8673028603741ab8043060e0e541cb8aa1083200a44d3801305ba23640c3817d00ed00de05c804306ae00a446181430026237c0758186806300ec0318031011617dc2f78a8f0ce617ec01d89cd006e0302018c8d3066a00c446b85f9085625fa018c35d0061018e0dd803b0172234432f85f70bde2a3c33985fb132e03ec01b801313aa1a0c044405d874602cc5af811507960314063825f047a189c30480fe80b306ec01d8543133d001e04f800700b226f44ff81cf0832010c1ab89e907560c5436a89f7021a0c241cb839501a1016604f8b9300b200ec0358855113a15145f3805c80b3209401d809f000e000c02c89b7135a07941ab8b931192035404585ef010a17ec4248629078601ea02cc1bb17260c540fc85f70cd201641d580cd06ae1b540318357008610645c98897021a2f9c184839711361164104406387560d5c36a8043037607e42f785fb0bee19cc547831508320c1c1848397072a018c068c45908a62a6c56d804f0ba1018e01b806313f103360dd81f90bde17ec01d83db085a03ac060c9d506ba018e2cd8629094a0f0c26e4059840601645f38154800f000c04f800713fe0efc17381a1137a214420c806305ba073c0218357062a0c1c18480c113ed018e4d281b703a21d22003c003013e2e4c0038855138200ec028831500c6077402e889c800f027c20c8003000e0b74068883d068a0d5c18a80cd109d034616e809f08320d3c06880d586ae010c16e8b9315420c1c042845b072a15ac40640d1869e0d5c03180cd821a2a84060c397072a116403bc4530579018e18a88db0ae21a22003c09f08320efc00181a10682018c1ab8007107a01dc31983b7028a046c1378bf50daa100c2a983971542065c22c84531536287411d8adb0a1e14dc293825c80ef0efc09282cd0e05001e20c83bf172606ec003808500df06ec17281f90bee17bc2fa85f10cd2194432182b511be269c098837703ed018e01d83bf0682265c42281b908320efc4028007092e1f140374009828a0ea2003c35d1092049403b81630bee01ec163861a800724bc04f800700c62064004896f13fe041c060804306ae2a84534830702f20e5c0668855172622740dd82710e3a041c1ee834b0006059c20483670c8617c45a082aa819b0b64169823a80070d2c09b80031235030601d89d68013002401d810708320b740b3814f0292206406089cc8013041c20c82dd02ce053c0a480090182073a004c10708320b740b3814f029204dc38e8b9300120306021835714d2250c18383fb0a35002601d8845007606ec004408980760d2c48780038256033400183fe80d72a344da406392d2001c04f806300d6106416e81cf020e059c0a7814906ae250c0218027018227a2035c06b08320b7408381670112053c0a483571286010c01380c10832041c0b3814f02920d5c4a1883f062a2162044c03b106620ea035c06b08320b740838167029e05241ab89430086009c04480c18a2a07bc3c68064811310640838167029e05241ab894302e901ae01d8b9300d610b4442406b8376041c20c82dd02ce04dc01d834b011219cc4e680df0af6178c2c78a6100d5018e04f800700c60efc083841905ba059c0a780c1039d018e1df809f020e106400382dd02ce053c0a480271726018c1a2804306ae03544a185e70bca12f42ba83fb01320c3414d829714b605fc0d54063877e027c0838419000e0b740b3814f00c60306021835701aa17941fd830680c706ec083809f0832))) (q (q (ReplayFast.packedGroup 6 0x19042f885fb08ce197c55f81d30396077c5bd81af03e6005c008816d02de099c01288ae80a3018417489fa808f0d3c028885100a20b6c1a4801d113200d402d805900c6017420489ff122e13cc0958467143e17bc2f98137027217ec2f68047157d017600e805c80c700741a4841100bb1f84447405b806a0074205844f06a622ac32081b50bf62afc0e9848f122d016602884b113e10146277833702021d6c21d81cb001a181c4c8882a809b028c4b2404b929600dc4b3404782ce03dc02a86d30dfd00f64f989f9020229d41ba872911bd00de18c834f12c600f401b40259592009201fcb47104900f6274835d020611541cb839505ea135c3c385a1031a2c54246403789d207a410b402597b6034a011c4110aba0e9a00fc0a3113100661c7843504920ce4081812d0a9a101a009c01d070624fa000c00100460d3a000c001003e004c01284f70af2000c19b80190c2600ce0e383ac8033000401284f7000600641a740258006004c000801f014603c41ac8aa108b6133c02181eb05ba00a40c986f908320e54193870b0ad60c0c02583f104b21522009c033004600dc009402380062e645f380228027000c0198001002613dc00cc019066e283421b810714d2009408740138002007c0018033002625d405183591542133c01f83591542133c01e8974806702ec009c34f006e000c1a78043002600cc011c0030052000427b84f9004629a4082804508f201dc50682ff064a0c9c08686d514c901160218aa10d220f940ff401380060d3c00080a317ce0d6400f8aa1099e1344022801306b22a8422d85b1008607ac0268be7098605cc10a8193012e074437c83dd083221241cb870b024a2a6c0a986ef0dc61ba436582af0b2a090c31540138086041c5518013009a2f9c3d583591542116c0b981930df2094420c870b07e215445624045807a00fe1ac8aa108b6010c0f5804d17ce05cc014819303a21be420c884901f60e5c38586d5153615241568013016a15441f8403d8086041c5518013009a2f9c3d583591542116c0b9819303a21be4128819b08321c2c1f8824b0aa202d201cc357095100de0018001114e00dc01c801f074a13da01cc3350dea0de44bf8043004611e45348691020a039a01bc1a7000500ce5cc833700322834083810f086e2a8c012c357141e2a82011c481090a2a841928a0c8007000c4974021868e0472003c04315421a441f28b168007001c0f880a1000600041a78be513460d6c0f6801f008a287420d82df02d5001e4a58003000e0cf4412400780060004003834f07be0094000800707be13b4001834f1062018c43c80211156258420789688013103c1128926800f0024001800109ee13e40198043006e032c28a82dd0af60c1c55084810046299c29682a3036a001a01bc00300120cf404b800790f2008403a8967000e2592019c03b0042285403a887712b2001c4ad402780ce0a5440540258b0216a4242843908f2008c3488aa114ce062a004c94b0002000c19e80a3069e2f9c00f80090a2a0dd44b2832f0c6606ec15b400981462594412832f0146025c20d80388007000c053802516e2000c1a780a7004a00040048b2709022a841928ba08013000c1a7800109ee009405380368007000c4a6800300122e4c050800100662f944d189e1007a028c20f8027078a20f201ec35b007a0d0427b84d1099a0c34140819e8067030c001c95f00122e4c05080331346000a013c0a113c2051c01e835b13462f945c98027020e06440bb8583007e0754186403f88ca141404c4033906600245c9802100660d6c53e805a8067000401d8009008e028c5c98659006622fc27688d100760ddc22e87290822278a019c009117e2e4c18a803b0a9e2772004c94b0012257a018c4110a69002641283df00020024276806512d21044018886306ee0ff2018c34b046100261ef802105ca00240188be71132226c0dd8075069217dc2f7828f0cd20fca018c03300130d2c1ef800100ca00245f384f900620b7445c845d0d12197c204840b0856068401f8357021a2a841ca839708fe1164229856b0bc216642cf850f0476087c297403f93e6001c4f8403180de2592004c0210076014450a803103f222ac2fb85ef0be617d4204840b0cd22a3c339860f0c0619444ae84e7023e04c41bb80db007e016402e8189001202c43a1405d86ee04c4010805c807f00ec50a803f12b1016602c89a480cb257c412803b000200841ef89550046063c2408aa106ae258408580e480c706dc49f405b81ca258201fc1350ac618dc13682f3092100de02184008047009c0838a08803f13f405184fa800f17dc04785ee8007011c051892517ca042446589e103da1f6a000c92f069e001c01b8831000616c4000834f000e2e6401b801f15020de445380a300da18740b980230ada23f201bc001069e001c19b8a0d01460064083810f14d20d5c0d14023866e16c4271822e80030d3c003800300460d5c289800716e6000c00380230146259c4128b9310f20f7401b89b706921044030845d0c86190405285f10bf6000403940378692257c010841106c6223c49f812b039a23ba018c34b0076104422e88b6800f001c4b2401f949e004c5344007800e09ec49788250006001c0dd8031066a0d3c30e88a71506283437a89e5085614a41bc8be70246007c5e888110bee) (ReplayFast.packedGroup 6 0x6ec00e8967025a2cfc17a8037085612bc18f8391051e074c30684e71645006e008801a801b10c400980110012017400d81bb12ce007c318800d066a0d8417e849503b5007e22a8ad50bde17ec0dd801d003e0d2c570813710ca257c1c28968803f115444982f50506015444e401b8862004c0048ad50bde00562fd8b4510f1004600d801f1196113452080090862004c56a85f10c8617dc3398669095607f41a48497002a28bc18084c503a6156c204858f0b6a2f94552800502b2004200fc0090862004c02981d3002a006e5208966802b005456a4011829a13e2004c34f0f8200244b2400b805a013a004c0090022002c0e4840504d1002e21880130016028c5d288310392127c253841f10ea253c4a88953081e038a005c43100262e94051801b10ea25344a789510816002a00dc1c9067e127c1ab8039023611841d9821b085e12fc287857d17460cc2008c0590013109c218801303fa007c04380af12ca021c0fe80a3093e252c3ad843b02020cdc0088009038e16a425f870d036215f40194009929600ac412875b087610bc00d83370202127c0518031004a11dc39b837f0a1e15b425f81b511562acc20487070bde27cc40b8008806304041ba8a750062028c235803c806300d40fe8a370bfa17c4559840d06e21ca41e4402b8eb600440068337020229d424f883106ae00e408d8b81060e016c09288a907ee09d427684b50d4625a2012c035146e002c2fe85f1156606d40db84a70e0d007e00f802512ca10c400981fd093e071c01580310eb610ec0808337002210bc2d484bf0e1a06c42be806300670aec220825303f500c62188887086220f41ad81ad005610c401986430be200c2019c43100c900c600e894d00e601f2015c1c7093e0d5c02e843b066e2e042178039097e0ecc2374025804a007e520801e804b00c4024802b1132232c226885106b610c4009803302222acc2fb8673137a0bbc528849513fa2c44012402b809200c443c849f0862004c0fe835b012213ac20f81e702ae11dc4108431156617c43218367043a00aa024c031001e20c407a403180c200c4218801310a200cc0888ab30be2190c024836680630184218801300ce29d408083750062012c40388a310d21ca4452404b82020dd453a804b10061fdc3fe81331001012e0fe83bb156617c43218301013621ea018c43b085e0cdc0808a75093e11ac1ad80630df612fc27681b500be00c4417803d807a25b2018c10906d209d424f835b1702018c1ba806b10960e7c084835b0862004c0fe80310602190c327804b078d01ae55985f10c8618341804067886220f4218801303fa019c0648ab280cf10c42f8864300cb26fc1808431136e102c015404b824a09fc025844280c7149419b835b02122e042808369119a0ef2030c96506ae01740c1875b14ea10ec08083b3076e0ed40068125085e143c18385250a3e016c1f683f709da13544b4405d8862252a02dc49f06ae060c53a81010df60ecc115405586ba015202cc09d07f20d6c04089e080ab166c27384d6804b0cd45f28aa5028e056c01283d2809f0d6c19a82fd05f610f41bc82ef012500de19a8631001a0bec250812c802724bc3e08013168e252a009c037007626b4009803706be082a01bc0370027252c1a78b1d002500ce1a4863a804b0de41cd8108802b17dc33980ab04c5004e1a78013002a257c19a835708261d9a007c33506ae104c25482fb01de003c2658b14802b0d3c009801510f220944af896112ce007419a8497004a0b6c0278a83027a22e43088033036a02f4477404f85b60c6454188db0c2206fc05e8914804b125c00e8335004a24fc0de807f006722ac54f8409081e156c40b891a804b009424b801d066a106c17084f3009e24fc0de8ab317aa2a7c2f7842b0ab617ec17e87370bc623040088b6d030100960128319150627ec46d8247127d009624b801d066a106c18c8a8311b624fc30881bd122a057454f402385de0cd41eb83d30ad20be200bc1bd1281005600b80150046214401289e880472d940df82db071a160415082670b5210dc21f8581066e00cc5ec83d8802b00540df82db017a27a200ac1bf16ca005200bc023104a005c4b240259506245c44c88dd0c2227c200bcb650386005c012805509e203a2012c941004a17bc18c891f1406089444f4025804a2c9200bc1c3003a00844478025002e185449f4025928204a44784017893e0cdc1c08025002e22a43fa83ae8047008c4b281c316ca0e3408b8055863227bc20789fa804724fc011805510a2007443e88bb0696159a011cb65093e008c1c683b114a20d0c412801d111e04bc45c4023866e02dc52a8b7d004a0df45db802280ab29544f44023893e070c011405189522c52025c39b083a08cc17184d2802724bc00987c0802b099424f8329023206c41958281002a2eaa017c49f1085009601786a5049a0362009c94b00960d3c58e8012804712fc25d84f10b0d004e5a38023004a004c412404786fa298a012c095084d008e2138025104a21e400e846b05b60d2401a8047004625a427984b111de04ac2338a1f0bde17cc09c85fb128a17b455f869d03b205c4167824300a9008e00e827106921044011845d02560782023c2710692258401a801d08160d4c22e81e0804b011c41280250632225a012c319069227dc19b80510c86)) (q (ReplayFast.packedGroup 4 0x129401f80170032010c0f58071005202b4372872716c62ca424482d500120044007401980160d640028335114e143200bc93f000a005400580a317ce1c4c01f801717ce1c4c0218029015a1b943938b6316520b5424480090512083c1b24015800a002c0d980f0802706fc1308a9c801f24fc2b1800e80232c6413589c6801f049446c80ed0e021bdc02b81a9050a1bb2004ca5f0b12118c004400b8076002c006c0010009002e4aa800500160cd437a8a0d015a199a005c34f000a010c01480010e4a02b43728727165208dc11a80451496283c51683ce8013010c21940058f820c644b1800d00ba0d3c0078431002600240fe84ab071e0924215843d001604b44b08405036a0044204840f000a008c27c4011817e0022005c249001e04b4005800f12c200444af838f0856002420580d6802300844f580e10022071449f400b80ba005401d800b12a9005602e8161069d003e007800d801a2092007c05d069e003c1a780150032017200ac05d003600b419c82fd038a10ac2188013001200544f58497080a06d425786650bf62d1444940158862004c0048967127e260400a8664803701741a78357005a0ce408982fd008e0142008c0090862004c1b386430c9e1a2c020400d869e0024218801300ba0044006801b15aa17bc2fd85f70cd2) (q (ReplayFast.packedGroup 2 0xec4aa8007093e070c3fa802e801f0f7c005400d8782257a000c965001a00140fe8000801b24bc00680790015001e0348105032a02b401380070f0a1164187400d801a209405480048017252c004c0050002002c026800b0012004c00280290dc9002600580a3002a00141ac8aa108b62f9c37c832703c6) (ReplayFast.packedGroup 1 0x48005000602b4000800f09de001c00584c90342003435e400780120014001800109de02b451582190676))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17881 : (runProg 6 (evenMask 217) (s17881,get4 s17881 0) p17881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h36 h38 h44 h56 h78 h80 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6373 u18 18) u44 44) u82 82) u108 108)
  have u89 := (R (R (R (R Z6374 u18 18) u44 44) u82 82) u108 108)
  have u59 := (R (R (R (R Z6375 u18 18) u44 44) u82 82) u108 108)
  have u123 := (R (R (R (R Z6376 u18 18) u44 44) u82 82) u108 108)
  have u40 := (R (R (R (R (R Z7539 u18 18) u44 44) u82 82) u104 104) u108 108)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s17881 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6895,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1206,(R (R Z7832 u44 44) u108 108),Z1206,Z1206⟩,Z2431,Z3390⟩,⟨⟨(R Z296 u69 69),Z7114,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1508,Z2680,Z3863⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z7346 u44 44) u108 108),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z1763,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z5146 u78 78)⟩,⟨⟨(R u91 Z982 91),Z7657,(R u91 Z982 91),(R u91 Z982 91)⟩,Z2161,Z3204,Z5851⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6949 u18 18) u82 82),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1354 u82 82) u89 89),(R u121 Z2516 121),Z3572⟩,⟨⟨(R u80 Z384 80),Z7160,(R u80 Z384 80),(R u80 Z384 80)⟩,(R Z1550 u78 78),(R u101 Z2738 101),(R (R (R Z4764 u8 8) u56 56) u78 78)⟩,⟨⟨(R Z670 u69 69),Z7385,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u37 Z1885 37),(R u121 Z2976 121),(R Z5254 u56 56)⟩,⟨⟨(R Z1041 u82 82),(R (R Z7713 u44 44) u108 108),(R Z1041 u82 82),(R Z1041 u82 82)⟩,(R u37 Z2278 37),Z3251,Z6748⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6996,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z1399 27),Z2588,Z3689⟩,⟨⟨Z459,Z7238,Z459,Z459⟩,(R u91 Z1596 91),Z2805,(R (R Z4885 u8 8) u56 56)⟩,⟨⟨(R u80 Z752 80),(R (R Z7516 u18 18) u82 82),(R u80 Z752 80),(R u80 Z752 80)⟩,(R Z1957 u104 104),(R (R Z3103 u108 108) u123 123),(R Z5439 u56 56)⟩,⟨⟨(R u85 Z1124 85),(R (R Z7753 u44 44) u108 108),(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2332,Z3277,(R (R (R (R Z6799 u18 18) u44 44) u82 82) u108 108)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z7030,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1475 85),Z2639,Z3786⟩,⟨⟨(R u27 Z531 27),Z7279,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u80 Z1652 80),Z2858,(R (R Z5084 u56 56) u78 78)⟩,⟨⟨(R u80 Z823 80),(R (R (R (R Z7547 u18 18) u44 44) u82 82) u108 108),(R u80 Z823 80),(R u80 Z823 80)⟩,(R u101 Z2000 101),Z3174,(R Z5648 u56 56)⟩,⟨⟨(R u85 Z1177 85),Z7789,(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2388,Z3313,Z6854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6901,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z7843,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2435,Z3434⟩,⟨⟨(R Z322 u8 8),Z7133,(R Z322 u8 8),(R Z322 u8 8)⟩,Z1513,(R Z2694 u100 100),Z3879⟩,⟨⟨(R u80 Z603 80),(R (R Z7355 u44 44) u108 108),(R u80 Z603 80),(R u80 Z603 80)⟩,(R Z1814 u100 100),(R u121 Z2939 121),(R Z5176 u78 78)⟩,⟨⟨(R Z1011 u18 18),Z7678,(R Z1011 u18 18),(R Z1011 u18 18)⟩,(R Z2165 u108 108),Z3208,(R Z5863 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6954 u18 18) u82 82),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1358 u82 82) u89 89),Z2537,Z3613⟩,⟨⟨Z391,Z7177,Z391,Z391⟩,(R u27 Z1559 27),(R u101 (R u85 Z2746 85) 101),(R (R Z4780 u8 8) u56 56)⟩,⟨⟨Z679,(R (R Z7501 u18 18) u82 82),Z679,Z679⟩,(R u101 Z1892 101),(R u121 Z2980 121),(R Z5308 u56 56)⟩,⟨⟨(R u85 Z1073 85),(R (R Z7717 u44 44) u108 108),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u37 Z2294 37),(R Z3259 u123 123),Z6759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7005,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1421 91),(R Z2592 u82 82),Z3696⟩,⟨⟨Z489,(R (R Z7250 u44 44) u108 108),Z489,Z489⟩,Z1621,(R Z2830 u56 56),(R (R Z4900 u8 8) u56 56)⟩,⟨⟨(R u80 Z757 80),(R (R Z7522 u18 18) u82 82),(R u80 Z757 80),(R u80 Z757 80)⟩,(R u40 (R u37 Z1961 37) 40),(R u57 Z3117 57),(R Z5477 u56 56)⟩,⟨⟨(R u85 Z1131 85),Z7759,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R Z2353 u38 38),Z3292,Z6819⟩⟩,⟨⟨⟨(R Z193 u100 100),Z7051,(R Z193 u100 100),(R Z193 u100 100)⟩,Z1483,(R Z2646 u123 123),Z3816⟩,⟨⟨(R u91 Z548 91),(R (R Z7309 u18 18) u82 82),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u101 (R u65 Z1692 65) 101),Z2892,(R Z5091 u78 78)⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R (R (R Z7551 u18 18) u44 44) u82 82) u108 108),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,(R u121 Z2093 121),Z3187,(R Z5703 u56 56)⟩,⟨⟨Z1183,(R (R Z7820 u44 44) u108 108),Z1183,Z1183⟩,Z2403,Z3337,(R (R Z6866 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6911,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1248,(R u40 Z2449 40),Z3443⟩,⟨⟨(R Z347 u69 69),Z7142,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1519,(R Z2698 u100 100),Z3891⟩,⟨⟨Z621,Z7366,Z621,Z621⟩,(R u40 (R u36 Z1824 36) 40),(R u57 Z2947 57),(R Z5190 u78 78)⟩,⟨⟨Z1032,Z7691,Z1032,Z1032⟩,Z2170,Z3219,(R (R Z6717 u18 18) u82 82)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z6971,(R Z87 u82 82),(R Z87 u82 82)⟩,(R u91 Z1380 91),Z2558,Z3620⟩,⟨⟨Z406,(R (R Z7203 u18 18) u82 82),Z406,Z406⟩,(R u27 Z1572 27),(R (R Z2777 u38 38) u56 56),(R (R Z4809 u8 8) u56 56)⟩,⟨⟨Z689,(R (R Z7506 u18 18) u82 82),Z689,Z689⟩,(R u101 Z1901 101),(R (R Z3075 u44 44) u59 59),(R Z5399 u56 56)⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z7736,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u101 Z2311 101),Z3264,Z6769⟩⟩,⟨⟨⟨Z141,(R (R Z7019 u44 44) u108 108),Z141,Z141⟩,(R u91 Z1425 91),Z2621,Z3746⟩,⟨⟨(R Z506 u78 78),(R (R Z7258 u44 44) u108 108),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1634,Z2839,(R Z4962 u56 56)⟩,⟨⟨Z776,(R (R Z7529 u18 18) u82 82),Z776,Z776⟩,(R u37 Z1972 37),(R u121 Z3138 121),(R Z5503 u56 56)⟩,⟨⟨(R Z1147 u82 82),(R (R Z7778 u44 44) u108 108),(R Z1147 u82 82),(R Z1147 u82 82)⟩,Z2376,Z3297,(R (R Z6832 u44 44) u108 108)⟩⟩,⟨⟨⟨Z247,(R (R Z7083 u18 18) u82 82),Z247,Z247⟩,Z1500,(R u36 Z2657 36),Z3823⟩,⟨⟨(R u91 Z557 91),(R (R Z7314 u18 18) u82 82),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1712,Z2900,(R Z5115 u78 78)⟩,⟨⟨(R u27 Z941 27),(R (R Z7559 u18 18) u82 82),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u121 Z2109 121),Z3195,Z5737⟩,⟨⟨(R u85 Z1188 85),(R (R Z7824 u44 44) u108 108),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2414,Z3373,Z6873⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z6921,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1253,(R u80 Z2471 80),Z3546⟩,⟨⟨(R Z352 u69 69),(R (R Z7155 u44 44) u108 108),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1537,(R u101 Z2729 101),(R Z4299 u56 56)⟩,⟨⟨(R (R Z665 u69 69) u78 78),(R (R Z7381 u44 44) u108 108),(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,(R u40 (R u36 Z1837 36) 40),(R u57 Z2953 57),(R Z5218 u56 56)⟩,⟨⟨(R Z1036 u82 82),Z7699,(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R (R Z2217 u108 108) u123 123),Z3240,Z6738⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6986,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u91 Z1390 91),Z2578,Z3658⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z7208 u18 18) u44 44) u82 82) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1586 91),Z2801,(R (R Z4845 u8 8) u56 56)⟩,⟨⟨Z735,(R (R Z7510 u18 18) u82 82),Z735,Z735⟩,(R u101 Z1938 101),(R (R Z3099 u108 108) u123 123),(R Z5413 u56 56)⟩,⟨⟨Z1110,(R (R Z7749 u44 44) u108 108),Z1110,Z1110⟩,(R u101 Z2320 101),Z3270,Z6775⟩⟩,⟨⟨⟨Z179,Z7023,Z179,Z179⟩,(R u91 Z1429 91),Z2630,Z3756⟩,⟨⟨(R Z510 u78 78),(R (R Z7273 u44 44) u108 108),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u80 Z1644 80),Z2854,(R Z5060 u78 78)⟩,⟨⟨(R u80 Z811 80),(R (R Z7536 u18 18) u82 82),(R u80 Z811 80),(R u80 Z811 80)⟩,(R u101 Z1996 101),(R u121 Z3150 121),Z5587⟩,⟨⟨Z1167,Z7782,Z1167,Z1167⟩,(R Z2380 u78 78),Z3305,Z6846⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R (R (R Z7088 u18 18) u44 44) u82 82) u108 108),(R Z272 u38 38),(R Z272 u38 38)⟩,Z1504,Z2674,Z3835⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z7333,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R Z1759 u100 100),(R Z2909 u104 104),(R Z5127 u78 78)⟩,⟨⟨(R u91 Z971 91),Z7648,(R u91 Z971 91),(R u91 Z971 91)⟩,Z2148,Z3199,(R Z5847 u56 56)⟩,⟨⟨Z1194,(R (R Z7828 u44 44) u108 108),Z1194,Z1194⟩,Z2421,Z3380,(R (R Z6887 u18 18) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6896,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1212,Z7833,Z1212,Z1212⟩,Z2432,Z3415⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z7121 u44 44) u108 108),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1510,Z2682,Z3866⟩,⟨⟨(R u80 Z592 80),Z7347,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1765,(R u121 Z2931 121),(R (R Z5161 u56 56) u78 78)⟩,⟨⟨Z985,(R (R Z7668 u44 44) u108 108),Z985,Z985⟩,Z2162,Z3205,Z5852⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6950 u18 18) u82 82),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1355 u82 82) u89 89),(R u121 Z2519 121),Z3575⟩,⟨⟨Z385,Z7161,Z385,Z385⟩,(R Z1552 u78 78),(R u101 Z2740 101),(R (R Z4765 u8 8) u78 78)⟩,⟨⟨Z676,Z7390,Z676,Z676⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z2977 121),(R Z5264 u56 56)⟩,⟨⟨(R u85 Z1069 85),(R (R Z7714 u44 44) u108 108),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 Z2285 37),Z3253,(R (R Z6750 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6997,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u27 Z1400 27),(R Z2589 u82 82),Z3690⟩,⟨⟨Z471,(R (R Z7241 u44 44) u108 108),Z471,Z471⟩,(R u91 Z1597 91),Z2806,(R (R Z4890 u8 8) u56 56)⟩,⟨⟨(R u80 Z753 80),(R (R Z7518 u18 18) u82 82),(R u80 Z753 80),(R u80 Z753 80)⟩,Z1958,(R u57 Z3106 57),Z5443⟩,⟨⟨(R u85 Z1125 85),Z7754,(R u85 Z1125 85),(R u85 Z1125 85)⟩,Z2345,Z3283,(R (R Z6800 u18 18) u82 82)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z7039 u18 18) u82 82),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1476,(R Z2641 u123 123),Z3789⟩,⟨⟨(R u91 Z541 91),Z7281,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1654,Z2887,(R Z5088 u78 78)⟩,⟨⟨(R u80 (R Z824 u78 78) 80),(R (R (R (R Z7548 u18 18) u44 44) u82 82) u108 108),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,(R Z2009 u104 104),Z3178,(R Z5649 u56 56)⟩,⟨⟨(R u85 Z1178 85),Z7790,(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2389,Z3314,(R (R Z6863 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6905,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1232,Z7846,Z1232,Z1232⟩,(R u40 Z2437 40),Z3437⟩,⟨⟨(R Z323 u8 8),Z7134,(R Z323 u8 8),(R Z323 u8 8)⟩,Z1514,Z2695,Z3880⟩,⟨⟨Z605,Z7357,Z605,Z605⟩,(R Z1815 u100 100),(R u121 Z2940 121),(R Z5177 u78 78)⟩,⟨⟨Z1021,Z7680,Z1021,Z1021⟩,(R Z2166 u108 108),Z3209,(R Z5869 u56 56)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6955 u18 18) u82 82),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z1365 27),Z2541,Z3614⟩,⟨⟨(R u80 Z393 80),(R (R Z7181 u44 44) u108 108),(R u80 Z393 80),(R u80 Z393 80)⟩,(R u27 Z1560 27),Z2753,(R (R Z4795 u8 8) u56 56)⟩,⟨⟨Z680,(R (R Z7502 u18 18) u82 82),Z680,Z680⟩,(R u101 Z1895 101),(R u121 Z2981 121),(R Z5309 u56 56)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z7727,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u101 Z2304 101),(R Z3260 u123 123),Z6760⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7016 u44 44) u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1422 91),(R Z2593 u82 82),Z3719⟩,⟨⟨Z500,Z7251,Z500,Z500⟩,(R Z1627 u16 16),(R Z2831 u56 56),(R Z4906 u78 78)⟩,⟨⟨(R u80 Z758 80),(R (R (R (R Z7524 u18 18) u44 44) u82 82) u108 108),(R u80 Z758 80),(R u80 Z758 80)⟩,(R u40 (R u37 Z1962 37) 40),(R u121 Z3132 121),(R Z5484 u56 56)⟩,⟨⟨Z1136,Z7761,Z1136,Z1136⟩,(R Z2354 u38 38),Z3293,(R (R Z6822 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z7054 u18 18) u82 82),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u85 Z1487 85),Z2647,Z3817⟩,⟨⟨(R u91 Z550 91),(R (R Z7310 u18 18) u82 82),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u101 (R u65 Z1698 65) 101),Z2894,(R (R Z5098 u56 56) u78 78)⟩,⟨⟨(R u80 (R Z829 u78 78) 80),(R (R Z7552 u18 18) u82 82),(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,(R u121 Z2100 121),Z3188,(R Z5734 u56 56)⟩,⟨⟨Z1184,(R (R Z7821 u44 44) u108 108),Z1184,Z1184⟩,Z2406,Z3341,(R (R Z6867 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6916,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1250,(R (R Z2458 u16 16) u44 44),Z3508⟩,⟨⟨(R Z348 u69 69),(R (R Z7152 u44 44) u108 108),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1520,(R Z2699 u100 100),(R (R Z4033 u8 8) u56 56)⟩,⟨⟨Z640,Z7367,Z640,Z640⟩,(R u40 (R u36 Z1825 36) 40),(R u57 Z2948 57),(R Z5191 u78 78)⟩,⟨⟨Z1033,Z7692,Z1033,Z1033⟩,(R (R Z2193 u44 44) u59 59),(R Z3234 u59 59),Z6731⟩⟩,⟨⟨⟨Z88,Z6977,Z88,Z88⟩,(R u91 Z1381 91),Z2568,Z3632⟩,⟨⟨(R u1 Z411 1),(R (R Z7204 u18 18) u82 82),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1580 91),(R (R Z2779 u38 38) u56 56),(R Z4811 u8 8)⟩,⟨⟨Z690,(R (R Z7507 u18 18) u82 82),Z690,Z690⟩,(R u101 (R Z1904 u69 69) 101),(R (R Z3076 u44 44) u59 59),(R Z5404 u56 56)⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z7737,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u101 Z2313 101),Z3265,Z6770⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z7020 u44 44) u108 108),(R u36 Z161 36),(R u36 Z161 36)⟩,(R u91 Z1426 91),Z2623,Z3747⟩,⟨⟨(R Z507 u78 78),Z7259,(R Z507 u78 78),(R Z507 u78 78)⟩,(R u80 Z1635 80),Z2841,(R Z4998 u56 56)⟩,⟨⟨(R u80 Z808 80),(R (R Z7530 u18 18) u82 82),(R u80 Z808 80),(R u80 Z808 80)⟩,(R u37 Z1973 37),(R u121 Z3142 121),(R Z5504 u56 56)⟩,⟨⟨Z1148,(R (R Z7779 u44 44) u108 108),Z1148,Z1148⟩,(R Z2377 u78 78),Z3299,(R (R Z6841 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z7084 u18 18) u82 82),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1501,(R u36 Z2661 36),Z3824⟩,⟨⟨(R u91 Z558 91),(R (R Z7315 u18 18) u82 82),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u36 Z1726 36),Z2903,(R Z5116 u78 78)⟩,⟨⟨(R u27 Z945 27),(R (R Z7560 u18 18) u82 82),(R u27 Z945 27),(R u27 Z945 27)⟩,Z2112,Z3196,(R Z5747 u56 56)⟩,⟨⟨(R u85 Z1189 85),(R (R Z7825 u44 44) u108 108),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2416,Z3375,Z6876⟩⟩⟩,⟨⟨⟨⟨Z35,Z6926,Z35,Z35⟩,(R Z1330 u25 25),(R u80 Z2477 80),Z3550⟩,⟨⟨Z380,(R (R Z7156 u44 44) u108 108),Z380,Z380⟩,Z1544,(R u101 Z2732 101),(R Z4355 u56 56)⟩,⟨⟨(R (R Z666 u69 69) u78 78),(R (R Z7382 u44 44) u108 108),(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,(R (R u36 Z1842 36) u44 44),(R u121 Z2973 121),(R Z5231 u56 56)⟩,⟨⟨(R Z1037 u82 82),Z7700,(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R (R Z2219 u108 108) u123 123),Z3245,(R (R Z6741 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6992,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2579,Z3661⟩,⟨⟨(R u65 Z443 65),(R (R Z7212 u18 18) u82 82),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1590 91),Z2802,(R (R Z4855 u8 8) u56 56)⟩,⟨⟨Z739,(R (R Z7512 u18 18) u82 82),Z739,Z739⟩,(R u101 Z1939 101),(R Z3100 u123 123),(R Z5414 u56 56)⟩,⟨⟨Z1111,(R (R Z7750 u44 44) u108 108),Z1111,Z1111⟩,(R u101 Z2322 101),Z3271,(R (R Z6794 u18 18) u82 82)⟩⟩,⟨⟨⟨Z181,Z7024,Z181,Z181⟩,(R u91 Z1430 91),Z2632,Z3757⟩,⟨⟨(R Z511 u78 78),(R (R Z7274 u44 44) u108 108),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u80 Z1646 80),Z2855,(R Z5061 u78 78)⟩,⟨⟨(R u80 Z812 80),(R (R Z7537 u18 18) u82 82),(R u80 Z812 80),(R u80 Z812 80)⟩,(R u101 Z1997 101),Z3158,(R Z5594 u56 56)⟩,⟨⟨(R Z1170 u21 21),Z7784,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R Z2381 u78 78),Z3308,(R (R Z6849 u44 44) u108 108)⟩⟩,⟨⟨⟨Z285,(R (R Z7089 u18 18) u82 82),Z285,Z285⟩,Z1505,Z2675,Z3854⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z7339,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R Z1760 u100 100),(R Z2910 u104 104),(R (R Z5134 u56 56) u78 78)⟩,⟨⟨(R u91 Z973 91),Z7649,(R u91 Z973 91),(R u91 Z973 91)⟩,Z2150,Z3200,(R Z5848 u56 56)⟩,⟨⟨Z1199,(R (R Z7829 u44 44) u108 108),Z1199,Z1199⟩,Z2427,Z3382,Z6889⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6897,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z7835,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2433,Z3432⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z7128,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1511,Z2686,Z3868⟩,⟨⟨(R u80 Z596 80),Z7349,(R u80 Z596 80),(R u80 Z596 80)⟩,(R Z1812 u100 100),(R u121 Z2932 121),(R (R Z5174 u56 56) u78 78)⟩,⟨⟨Z989,(R (R Z7669 u44 44) u108 108),Z989,Z989⟩,Z2163,Z3206,(R Z5857 u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z6952 u18 18) u44 44) u82 82) u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1356 u89 89),(R u121 Z2523 121),Z3577⟩,⟨⟨(R u80 Z387 80),Z7165,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1553,(R u101 (R u85 Z2742 85) 101),(R (R Z4766 u8 8) u78 78)⟩,⟨⟨Z677,Z7392,Z677,Z677⟩,(R u101 Z1889 101),(R u121 Z2978 121),(R Z5299 u56 56)⟩,⟨⟨(R u85 Z1070 85),(R (R Z7715 u44 44) u108 108),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u37 Z2287 37),Z3257,Z6753⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7002 u44 44) u108 108),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u27 Z1401 27),(R Z2590 u82 82),Z3692⟩,⟨⟨Z481,Z7242,Z481,Z481⟩,(R u91 Z1598 91),(R Z2827 u56 56),(R (R Z4898 u8 8) u56 56)⟩,⟨⟨(R u80 Z754 80),(R (R Z7519 u18 18) u82 82),(R u80 Z754 80),(R u80 Z754 80)⟩,(R u40 (R u37 Z1959 37) 40),(R u57 Z3111 57),(R Z5450 u56 56)⟩,⟨⟨(R u85 Z1129 85),Z7756,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R Z2350 u38 38),(R Z3288 u56 56),(R (R Z6802 u18 18) u82 82)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z7046 u44 44) u108 108),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1481 85),(R Z2642 u123 123),Z3810⟩,⟨⟨(R u91 Z544 91),Z7282,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u37 (R u1 Z1666 1) 37),Z2889,(R Z5089 u78 78)⟩,⟨⟨(R u80 (R Z825 u78 78) 80),(R (R (R (R Z7549 u18 18) u44 44) u82 82) u108 108),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,(R u40 (R u36 Z2016 36) 40),Z3181,(R Z5659 u56 56)⟩,⟨⟨Z1180,(R (R Z7818 u44 44) u108 108),Z1180,Z1180⟩,Z2398,Z3315,(R (R Z6864 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6906,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1239,Z2438,Z3439⟩,⟨⟨(R Z324 u8 8),(R (R Z7138 u44 44) u108 108),(R Z324 u8 8),(R Z324 u8 8)⟩,Z1516,(R Z2696 u100 100),Z3881⟩,⟨⟨(R u80 Z608 80),Z7358,(R u80 Z608 80),(R u80 Z608 80)⟩,Z1817,(R u121 Z2942 121),(R (R Z5188 u56 56) u78 78)⟩,⟨⟨Z1022,Z7688,Z1022,Z1022⟩,(R Z2167 u108 108),Z3210,(R Z5870 u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6956 u18 18) u82 82),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),Z2547,Z3616⟩,⟨⟨(R u80 Z396 80),Z7182,(R u80 Z396 80),(R u80 Z396 80)⟩,(R u27 Z1565 27),Z2758,(R Z4800 u8 8)⟩,⟨⟨Z681,(R (R Z7503 u18 18) u82 82),Z681,Z681⟩,(R u101 Z1896 101),(R u121 Z2982 121),(R Z5323 u56 56)⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R (R Z7734 u44 44) u108 108),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u101 Z2307 101),(R Z3262 u123 123),(R (R Z6765 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7017 u44 44) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1423 91),Z2594,Z3742⟩,⟨⟨Z501,Z7252,Z501,Z501⟩,(R Z1629 u16 16),Z2836,(R (R Z4917 u56 56) u78 78)⟩,⟨⟨(R u80 Z759 80),(R (R Z7525 u18 18) u82 82),(R u80 Z759 80),(R u80 Z759 80)⟩,(R u37 Z1970 37),(R u121 Z3136 121),(R Z5490 u56 56)⟩,⟨⟨Z1137,(R (R Z7776 u44 44) u108 108),Z1137,Z1137⟩,Z2358,Z3294,Z6824⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z7064,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u85 Z1493 85),Z2651,Z3818⟩,⟨⟨(R u91 Z554 91),(R (R Z7311 u18 18) u82 82),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u101 (R u65 Z1703 65) 101),Z2896,(R Z5100 u78 78)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z7555 u18 18) u82 82),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u121 Z2102 121),Z3192,Z5735⟩,⟨⟨(R u85 Z1186 85),(R (R Z7822 u44 44) u108 108),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2409,Z3353,(R (R Z6868 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6918 u18 18) u82 82),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1251,Z2464,Z3536⟩,⟨⟨(R Z349 u69 69),(R (R Z7153 u44 44) u108 108),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1528,Z2700,(R (R Z4035 u8 8) u56 56)⟩,⟨⟨Z643,(R (R Z7379 u44 44) u108 108),Z643,Z643⟩,(R u40 (R u36 Z1830 36) 40),(R u57 Z2950 57),(R Z5192 u78 78)⟩,⟨⟨Z1034,Z7696,Z1034,Z1034⟩,Z2207,(R Z3236 u59 59),(R (R Z6734 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6978,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1387 91),Z2570,Z3633⟩,⟨⟨(R u65 Z434 65),(R (R Z7205 u18 18) u82 82),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1584 91),Z2794,(R (R Z4822 u8 8) u56 56)⟩,⟨⟨Z691,(R (R Z7508 u18 18) u82 82),Z691,Z691⟩,(R u101 Z1936 101),Z3089,(R Z5408 u56 56)⟩,⟨⟨Z1095,Z7740,Z1095,Z1095⟩,(R u101 Z2316 101),Z3267,(R (R Z6772 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z7021 u44 44) u108 108),(R Z162 u8 8),(R Z162 u8 8)⟩,(R u91 Z1427 91),Z2626,Z3749⟩,⟨⟨(R Z508 u78 78),Z7261,(R Z508 u78 78),(R Z508 u78 78)⟩,(R u80 Z1640 80),Z2850,(R Z5052 u56 56)⟩,⟨⟨(R u80 Z809 80),(R (R (R (R Z7532 u18 18) u44 44) u82 82) u108 108),(R u80 Z809 80),(R u80 Z809 80)⟩,(R u37 Z1974 37),(R u121 Z3143 121),(R Z5505 u56 56)⟩,⟨⟨Z1155,(R (R Z7780 u44 44) u108 108),Z1155,Z1155⟩,(R Z2378 u78 78),Z3300,Z6843⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z7085 u18 18) u82 82),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1502,(R u36 Z2663 36),Z3825⟩,⟨⟨Z560,(R (R Z7318 u18 18) u82 82),Z560,Z560⟩,(R Z1737 u38 38),(R Z2906 u104 104),(R (R Z5123 u56 56) u78 78)⟩,⟨⟨(R u91 Z964 91),(R (R Z7636 u44 44) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,Z2117,Z3197,(R Z5748 u56 56)⟩,⟨⟨(R u85 Z1190 85),(R (R Z7826 u44 44) u108 108),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2418,Z3376,Z6877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6927,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1345,(R (R Z2482 u104 104) u108 108),Z3551⟩,⟨⟨(R u80 Z381 80),(R (R Z7157 u44 44) u108 108),(R u80 Z381 80),(R u80 Z381 80)⟩,(R Z1547 u78 78),(R u101 Z2734 101),(R Z4539 u56 56)⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z7383,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,(R u37 Z1879 37),(R u121 Z2974 121),Z5241⟩,⟨⟨(R Z1038 u82 82),Z7701,(R Z1038 u82 82),(R Z1038 u82 82)⟩,(R (R Z2220 u108 108) u123 123),Z3246,Z6744⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6994 u44 44) u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u27 Z1397 27),Z2581,Z3663⟩,⟨⟨(R u65 Z450 65),(R (R Z7213 u18 18) u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1591 91),Z2803,(R (R Z4872 u8 8) u56 56)⟩,⟨⟨Z742,(R (R Z7513 u18 18) u82 82),Z742,Z742⟩,(R u101 Z1940 101),(R (R Z3101 u108 108) u123 123),Z5431⟩,⟨⟨Z1115,(R (R Z7751 u44 44) u108 108),Z1115,Z1115⟩,Z2325,Z3274,(R (R Z6795 u18 18) u82 82)⟩⟩,⟨⟨⟨Z184,Z7025,Z184,Z184⟩,Z1446,Z2633,Z3763⟩,⟨⟨(R u27 Z518 27),(R (R Z7275 u44 44) u108 108),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u80 Z1648 80),Z2856,(R Z5067 u78 78)⟩,⟨⟨(R u80 Z820 80),(R (R Z7538 u18 18) u82 82),(R u80 Z820 80),(R u80 Z820 80)⟩,(R u101 Z1998 101),Z3172,(R Z5604 u56 56)⟩,⟨⟨(R u85 Z1175 85),Z7787,(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2382,Z3311,Z6850⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R (R Z7092 u18 18) u82 82),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1506,Z2677,Z3860⟩,⟨⟨(R Z589 u44 44),Z7340,(R Z589 u44 44),(R Z589 u44 44)⟩,(R Z1761 u100 100),(R Z2911 u104 104),(R Z5136 u78 78)⟩,⟨⟨(R u91 Z977 91),(R (R Z7653 u44 44) u108 108),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2152,Z3202,(R Z5849 u56 56)⟩,⟨⟨Z1201,(R (R Z7830 u44 44) u108 108),Z1201,Z1201⟩,Z2429,Z3384,Z6890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6899,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z7840,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2434,Z3433⟩,⟨⟨Z300,(R (R Z7130 u44 44) u108 108),Z300,Z300⟩,Z1512,Z2688,Z3875⟩,⟨⟨(R u80 Z602 80),Z7353,(R u80 Z602 80),(R u80 Z602 80)⟩,(R Z1813 u100 100),(R u121 Z2933 121),(R Z5175 u78 78)⟩,⟨⟨Z1008,Z7673,Z1008,Z1008⟩,(R Z2164 u108 108),Z3207,(R Z5858 u56 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6953 u18 18) u82 82),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1357 u82 82) u89 89),(R u121 Z2529 121),Z3593⟩,⟨⟨(R u80 Z390 80),Z7167,(R u80 Z390 80),(R u80 Z390 80)⟩,(R u27 Z1558 27),(R u101 (R u85 Z2745 85) 101),(R (R Z4767 u8 8) u78 78)⟩,⟨⟨Z678,Z7397,Z678,Z678⟩,(R u101 Z1891 101),(R u121 Z2979 121),Z5301⟩,⟨⟨(R u85 Z1072 85),(R (R Z7716 u44 44) u108 108),(R u85 Z1072 85),(R u85 Z1072 85)⟩,(R u37 Z2291 37),(R Z3258 u123 123),(R (R Z6757 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7003,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u27 Z1404 27),(R Z2591 u82 82),Z3694⟩,⟨⟨Z484,Z7248,Z484,Z484⟩,Z1606,(R Z2829 u56 56),(R (R Z4899 u8 8) u56 56)⟩,⟨⟨(R u80 Z755 80),(R (R Z7520 u18 18) u82 82),(R u80 Z755 80),(R u80 Z755 80)⟩,(R u40 (R u37 Z1960 37) 40),(R u57 Z3112 57),(R Z5460 u56 56)⟩,⟨⟨(R u85 Z1130 85),Z7758,(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R Z2351 u38 38),Z3291,(R (R Z6803 u18 18) u82 82)⟩⟩,⟨⟨⟨(R Z192 u100 100),Z7049,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1482 85),(R Z2644 u123 123),Z3811⟩,⟨⟨(R u91 Z546 91),Z7287,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u37 (R u1 Z1672 1) 37),Z2890,(R Z5090 u78 78)⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R (R (R (R Z7550 u18 18) u44 44) u82 82) u108 108),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),Z3186,(R Z5694 u56 56)⟩,⟨⟨Z1182,(R (R Z7819 u44 44) u108 108),Z1182,Z1182⟩,Z2401,Z3316,(R (R Z6865 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6910 u44 44) u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1240,(R u40 Z2443 40),Z3441⟩,⟨⟨Z331,Z7141,Z331,Z331⟩,Z1517,(R Z2697 u100 100),Z3883⟩,⟨⟨(R Z615 u108 108),(R (R Z7363 u44 44) u108 108),(R Z615 u108 108),(R Z615 u108 108)⟩,(R u40 (R u36 Z1819 36) 40),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z5189 u56 56) u78 78)⟩,⟨⟨Z1025,(R (R Z7690 u44 44) u108 108),Z1025,Z1025⟩,(R Z2169 u108 108),Z3211,(R Z5871 u56 56)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6957 u18 18) u82 82),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z1379 91),Z2553,Z3619⟩,⟨⟨(R Z402 u104 104),Z7184,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u27 Z1571 27),(R (R Z2776 u38 38) u56 56),(R Z4802 u8 8)⟩,⟨⟨Z688,(R (R (R (R Z7505 u18 18) u44 44) u82 82) u108 108),Z688,Z688⟩,(R u101 Z1898 101),Z2998,(R Z5348 u56 56)⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z7735,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u101 Z2310 101),(R Z3263 u123 123),Z6768⟩⟩,⟨⟨⟨Z139,(R (R Z7018 u44 44) u108 108),Z139,Z139⟩,(R u91 Z1424 91),(R Z2618 u59 59),Z3743⟩,⟨⟨Z505,Z7253,Z505,Z505⟩,(R Z1631 u16 16),Z2837,(R Z4933 u56 56)⟩,⟨⟨(R u80 Z760 80),(R (R Z7526 u18 18) u82 82),(R u80 Z760 80),(R u80 Z760 80)⟩,(R u37 Z1971 37),(R u121 Z3137 121),(R Z5495 u56 56)⟩,⟨⟨Z1141,(R (R Z7777 u44 44) u108 108),Z1141,Z1141⟩,Z2361,Z3296,Z6829⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z7065,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R Z1496 u89 89),(R u36 Z2655 36),Z3820⟩,⟨⟨(R u91 Z555 91),(R (R (R (R Z7313 u18 18) u44 44) u82 82) u108 108),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u101 (R u65 Z1704 65) 101),Z2898,(R Z5101 u78 78)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z7556 u18 18) u82 82),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u121 Z2106 121),Z3194,Z5736⟩,⟨⟨(R u85 Z1187 85),(R (R Z7823 u44 44) u108 108),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2411,Z3372,Z6869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6920,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1252,(R u80 Z2465 80),Z3545⟩,⟨⟨(R Z350 u69 69),(R (R Z7154 u44 44) u108 108),(R Z350 u69 69),(R Z350 u69 69)⟩,Z1533,(R u37 Z2703 37),(R Z4239 u56 56)⟩,⟨⟨Z660,(R (R Z7380 u44 44) u108 108),Z660,Z660⟩,(R u40 (R u36 Z1831 36) 40),(R u57 Z2951 57),(R Z5204 u56 56)⟩,⟨⟨Z1035,(R (R Z7698 u44 44) u108 108),Z1035,Z1035⟩,Z2214,Z3239,Z6736⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6985 u44 44) u108 108),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1388 91),Z2573,Z3641⟩,⟨⟨(R u65 Z437 65),(R (R Z7206 u18 18) u82 82),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1585 91),Z2800,(R (R Z4834 u8 8) u56 56)⟩,⟨⟨Z724,(R (R Z7509 u18 18) u82 82),Z724,Z724⟩,(R u101 Z1937 101),Z3096,(R Z5412 u56 56)⟩,⟨⟨Z1109,(R (R Z7748 u44 44) u108 108),Z1109,Z1109⟩,(R u101 Z2317 101),Z3268,Z6774⟩⟩,⟨⟨⟨Z175,Z7022,Z175,Z175⟩,(R u91 Z1428 91),Z2627,Z3750⟩,⟨⟨Z509,Z7263,Z509,Z509⟩,(R u80 Z1642 80),Z2853,(R Z5053 u56 56)⟩,⟨⟨(R u80 Z810 80),(R (R Z7533 u18 18) u82 82),(R u80 Z810 80),(R u80 Z810 80)⟩,(R u101 Z1995 101),(R u121 Z3144 121),(R Z5583 u56 56)⟩,⟨⟨Z1158,(R (R Z7781 u44 44) u108 108),Z1158,Z1158⟩,(R Z2379 u78 78),Z3303,Z6845⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z7086 u18 18) u82 82),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,Z1503,(R u36 Z2667 36),Z3830⟩,⟨⟨Z565,(R (R Z7319 u18 18) u82 82),Z565,Z565⟩,Z1758,(R Z2908 u104 104),(R Z5125 u78 78)⟩,⟨⟨(R u91 Z967 91),Z7647,(R u91 Z967 91),(R u91 Z967 91)⟩,Z2135,Z3198,(R Z5749 u56 56)⟩,⟨⟨Z1193,(R (R Z7827 u44 44) u108 108),Z1193,Z1193⟩,Z2420,Z3378,Z6884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6948 u18 18) u82 82),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1346,(R u57 Z2490 57),Z3564⟩,⟨⟨Z382,Z7159,Z382,Z382⟩,(R Z1549 u78 78),(R u101 (R u85 Z2736 85) 101),(R (R Z4747 u8 8) u56 56)⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z7384,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R u37 Z1880 37),(R u121 Z2975 121),(R Z5243 u56 56)⟩,⟨⟨Z1040,Z7703,Z1040,Z1040⟩,Z2276,Z3247,Z6745⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6995,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u27 Z1398 27),Z2584,Z3668⟩,⟨⟨(R Z455 u89 89),Z7234,(R Z455 u89 89),(R Z455 u89 89)⟩,(R u91 Z1592 91),Z2804,(R (R Z4879 u8 8) u56 56)⟩,⟨⟨(R u80 Z751 80),(R (R (R (R Z7515 u18 18) u44 44) u82 82) u108 108),(R u80 Z751 80),(R u80 Z751 80)⟩,(R u101 Z1941 101),(R (R Z3102 u108 108) u123 123),Z5432⟩,⟨⟨(R u85 Z1123 85),(R (R Z7752 u44 44) u108 108),(R u85 Z1123 85),(R u85 Z1123 85)⟩,Z2329,Z3276,(R (R Z6796 u18 18) u82 82)⟩⟩,⟨⟨⟨Z188,Z7026,Z188,Z188⟩,(R (R Z1469 u21 21) u25 25),Z2636,Z3764⟩,⟨⟨(R u27 Z522 27),(R (R Z7276 u44 44) u108 108),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u80 Z1651 80),Z2857,(R Z5071 u78 78)⟩,⟨⟨(R u80 Z821 80),(R (R (R (R Z7546 u18 18) u44 44) u82 82) u108 108),(R u80 Z821 80),(R u80 Z821 80)⟩,(R u101 Z1999 101),Z3173,(R Z5639 u56 56)⟩,⟨⟨(R u85 Z1176 85),Z7788,(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2385,Z3312,Z6851⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z7093 u18 18) u82 82),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1507,Z2678,Z3861⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z7343,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,(R Z1762 u100 100),(R u57 Z2917 57),(R (R Z5144 u56 56) u78 78)⟩,⟨⟨(R u91 Z980 91),Z7656,(R u91 Z980 91),(R u91 Z980 91)⟩,Z2160,Z3203,Z5850⟩,⟨⟨Z1203,(R (R Z7831 u44 44) u108 108),Z1203,Z1203⟩,Z2430,Z3388,(R (R Z6894 u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17881 ok17881)
