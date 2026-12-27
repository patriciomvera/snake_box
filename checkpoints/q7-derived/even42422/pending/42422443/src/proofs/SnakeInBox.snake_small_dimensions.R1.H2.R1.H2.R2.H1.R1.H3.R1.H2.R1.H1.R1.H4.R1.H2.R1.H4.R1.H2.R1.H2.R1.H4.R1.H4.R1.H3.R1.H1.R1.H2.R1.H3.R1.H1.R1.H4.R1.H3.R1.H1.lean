import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s30833 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 8117459201921619902512) (lf 57349)) (node (lf 15503581351) (lf 8855139800492854706200) (lf 15503581351) (lf 15503581351)) (node (lf 4362592315) (lf 9372063005305799114848) (lf 4362592315) (lf 4362592315)) (node (lf 7584145449) (lf 6936642381429482881036) (lf 7584145449) (lf 7584145449))) (node (node (lf 46732801155093) (lf 3547567) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915460010125) (lf 8486258964412544385052) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794255) (lf 103366105989134) (lf 1794255) (lf 1794255)) (node (lf 9372026984762366017710) (lf 9445723834631716569100) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 33537319477275) (lf 1026904287253135384) (lf 33537319477275) (lf 33537319477275)) (node (lf 483379) (lf 7084387486198430908456) (lf 483379) (lf 483379)) (node (lf 66526963769431) (lf 81373255860236) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443416757) (lf 8117288049742616723476) (lf 16443416757) (lf 16443416757))) (node (node (lf 53328528793625) (lf 1008901983371526190) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638576050203) (lf 9150620984139798331438) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612319) (lf 93469494558756) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457138711704186634616894) (lf 8781713113267584204826) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 729663413244969092) (lf 3227925) (lf 1153030364848652358) (lf 729663413244969092)) (node (lf 10994520702001000833058) (lf 7822194189957278826520) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 17114325151) (lf 16577101844) (lf 17114325151) (lf 17114325151)) (node (lf 16040960235) (lf 8191048000041778364428) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957885309060) (lf 3162463) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 61026049810447) (lf 9297969746852769595420) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101190345) (lf 806241101060374560) (lf 15101190345) (lf 15101190345)) (node (lf 16175194349) (lf 1071941381091704846) (lf 16175194349) (lf 16175194349))) (node (node (lf 51131384569877) (lf 1080949681804935196) (lf 51131384569877) (lf 51131384569877)) (node (lf 103915996881045) (lf 9371954888128416448552) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967087323) (lf 10737680398) (lf 14967087323) (lf 14967087323)) (node (lf 140754200477880) (lf 8117414150532183326740) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 123708011454623) (lf 1144016569262653498) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222026781) (lf 9372026952319524274228) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555800609) (lf 129753781469226) (lf 53332555800609) (lf 53332555800609)) (node (lf 70927023841377) (lf 990879885126467616) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13356032135) (lf 3227941) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350187) (lf 8855337958876459368472) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115557171361) (lf 16577511494) (lf 106115557171361) (lf 106115557171361)) (node (lf 132507057873125) (lf 8191093036038052151308) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 10330573015638421454868) (lf 3244399) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 26941189365801) (lf 8855392004271011168284) (lf 26941189365801) (lf 26941189365801)) (node (lf 981902380739747986) (lf 846775147645337642) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 679987) (lf 990885382684229646) (lf 679987) (lf 679987))) (node (node (lf 121508719730837) (lf 1116979578335592478) (lf 121508719730837) (lf 121508719730837)) (node (lf 1466519) (lf 9371729710346070769708) (lf 1466519) (lf 1466519)) (node (lf 123709890978005) (lf 96766955749396) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889492573) (lf 6493974574551758274586) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15235113123) (lf 1008923973604081750) (lf 15235113123) (lf 15235113123)) (node (lf 68723570745373) (lf 9150666030031676768320) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564941984) (lf 140750105870396) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926620958785) (lf 8781496945983028166692) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1319053) (lf 3408183) (lf 1319053) (lf 1319053)) (node (lf 59927477723173) (lf 9298239960631389061144) (lf 59927477723173) (lf 59927477723173)) (node (lf 15302557896) (lf 1112482575844458508) (lf 15302557896) (lf 15302557896)) (node (lf 69826572574823) (lf 8191147079233580695564) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1270031589472165906) (lf 3359103) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 132503030849709) (lf 8855337962174994251806) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 135802974306374) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056518695862450) (lf 1062970465587003406) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521357615255) (lf 810742500255236140) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120639529) (lf 8412724198492798189612) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 120956614574106) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224653533) (lf 792718202718519322) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125905692565637) (lf 1117024658312331376) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115557138589) (lf 9150666034429723279432) (lf 106115557138589) (lf 106115557138589)) (node (lf 1099008066820260004) (lf 129757271130206) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304224751809) (lf 8117414162626811232298) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 286727) (lf 3178765) (lf 1071953475720118320) (lf 286727)) (node (lf 31339370061861) (lf 6346391613663047041048) (lf 31339370061861) (lf 31339370061861)) (node (lf 4228341791) (lf 9150666049822886068324) (lf 4228341791) (lf 4228341791)) (node (lf 8121098341) (lf 8191020978444014092300) (lf 8121098341) (lf 8121098341))) (node (node (lf 83418980840616371454885892) (lf 3260743) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 6936768500368374268044) (lf 6862963500321660567580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1794187) (lf 120958292295694) (lf 1794187) (lf 1794187)) (node (lf 9372022478413690945710) (lf 9445795892225754628108) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 51129237069845) (lf 711654512359882780) (lf 51129237069845) (lf 51129237069845)) (node (lf 1466531) (lf 8486403086197690269736) (lf 1466531) (lf 1466531)) (node (lf 66526426882073) (lf 93467883945996) (lf 66526426882073) (lf 66526426882073)) (node (lf 2040055) (lf 738671708655091732) (lf 2040055) (lf 2040055))) (node (node (lf 53330676293657) (lf 1135002772938129454) (lf 53330676293657) (lf 53330676293657)) (node (lf 105016045559979) (lf 8855274923874838855732) (lf 105016045559979) (lf 105016045559979)) (node (lf 9371954918371161194654) (lf 11006574628) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358887615) (lf 8707601881097975398432) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 8781650087062056714310) (lf 2483200005)) (node (lf 96218878664867) (lf 9150359763266782461976) (lf 96218878664867) (lf 96218878664867)) (node (lf 35738221944865) (lf 16577200160) (lf 35738221944865) (lf 35738221944865)) (node (lf 16040943843) (lf 6051252709085342334988) (lf 16040943843) (lf 16040943843))) (node (node (lf 10268893331) (lf 3318163) (lf 10268893331) (lf 10268893331)) (node (lf 105015240155307) (lf 9297996768450533867548) (lf 105015240155307) (lf 105015240155307)) (node (lf 1843407) (lf 87968916897824) (lf 1843407) (lf 1843407)) (node (lf 16175194289) (lf 990879885126008846) (lf 16175194289) (lf 16175194289))) (node (node (lf 121506840682651) (lf 756691608145297438) (lf 121506840682651) (lf 121506840682651)) (node (lf 9002857885867424759956) (lf 8855473075661373751336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070931) (lf 12616957966) (lf 14967070931) (lf 14967070931)) (node (lf 8523833403) (lf 990873288056700948) (lf 8523833403) (lf 8523833403))) (node (node (lf 12953329821) (lf 1116998270033264704) (lf 12953329821) (lf 12953329821)) (node (lf 68723570860085) (lf 9298239979323086733370) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450662432) (lf 11811881008) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 70927023808577) (lf 6494019616045590200356) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1400971) (lf 3244331) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 9150539907251877609496) (lf 24741897609229) (lf 24741897609229)) (node (lf 141300197695649) (lf 16577691740) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307900350637) (lf 6494019602851450667020) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10330573028833030774804) (lf 3391859) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 62125695688745) (lf 9150611967044938924060) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762974726248130400632852) (lf 1071955129014272042) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007267) (lf 846773490995822606) (lf 2007267) (lf 2007267))) (node (node (lf 8117414157133615939732) (lf 783718703467708456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1368215) (lf 8264952087519248678956) (lf 1368215) (lf 1368215)) (node (lf 121510733455517) (lf 120956211920916) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658419772) (lf 8707583863400931000346) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 55528357437477) (lf 1144031962425442390) (lf 55528357437477) (lf 55528357437477)) (node (lf 95509714830349899516968988) (lf 9372062987713613070400) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15772475619) (lf 129755660517446) (lf 15772475619) (lf 15772475619)) (node (lf 141304359002361) (lf 1062939679261392932) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1543675923) (lf 3391803) (lf 1543675923) (lf 1543675923)) (node (lf 103915728511147) (lf 6420178592157042720796) (lf 103915728511147) (lf 103915728511147)) (node (lf 1630279) (lf 1112485874379390988) (lf 1630279) (lf 1630279)) (node (lf 1648386740367253550) (lf 8117414146134136815628) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 102815008792731) (lf 3539327) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953460911) (lf 6641602578033813061672) (lf 12953460911) (lf 12953460911)) (node (lf 118211661586583) (lf 122053777408088) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131061) (lf 6272586620770541846548) (lf 8121131061) (lf 8121131061))) (node (node (lf 122608365592731) (lf 954857688331354156) (lf 122608365592731) (lf 122608365592731)) (node (lf 12416622745) (lf 9371954890327439704108) (lf 12416622745) (lf 12416622745)) (node (lf 1576329145255452758) (lf 140747824168986) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 139104664527037) (lf 8117414153830718210074) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8412526037914533249156) (lf 1144050654123114616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139101174472861) (lf 8855446078252865290324) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407143526567) (lf 140753327095916) (lf 131407143526567) (lf 131407143526567)) (node (lf 141303956250817) (lf 990885382684606506) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 891816086218522684) (lf 1138821)) (node (lf 828759099802173604) (lf 8264852997332330070040) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12953575599) (lf 9372063014101892137072) (lf 12953575599) (lf 12953575599)) (node (lf 8120999977) (lf 5903651734897633214476) (lf 8120999977) (lf 8120999977))) (node (node (lf 117108525703317) (lf 3490133) (lf 117108525703317) (lf 117108525703317)) (node (lf 8707709974640019669132) (lf 8264916049926136627228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 761869) (lf 846775146168942612) (lf 761869) (lf 761869)) (node (lf 8657969263) (lf 990873288056143886) (lf 8657969263) (lf 8657969263))) (node (node (lf 18143888187405) (lf 810733704162213916) (lf 18143888187405) (lf 18143888187405)) (node (lf 64324987297813) (lf 8265096200508301541416) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426865737) (lf 9395961868) (lf 66526426865737) (lf 66526426865737)) (node (lf 2039929) (lf 9445498659048394145812) (lf 2039929) (lf 2039929))) (node (node (lf 10625756967207516225560) (lf 1080962875944468532) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 7010609527555859234970) (lf 9298023803242437673012) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 130852890460196) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106334) (lf 6936768493214165762080) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074183301) (lf 3195163) (lf 1062971565098647640) (lf 11074183301)) (node (lf 129205167038635) (lf 8855274908481676066840) (lf 129205167038635) (lf 129205167038635)) (node (lf 96716463925156082222497824) (lf 11811577904) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16846250155) (lf 720652912099065868) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671546515) (lf 3539297) (lf 10671546515) (lf 10671546515)) (node (lf 131404458746027) (lf 8265006121918684200988) (lf 131404458746027) (lf 131404458746027)) (node (lf 1974497) (lf 98417297260580) (lf 1974497) (lf 1974497)) (node (lf 17248952497) (lf 90165859352590) (lf 17248952497) (lf 17248952497))) (node (node (lf 121506572230797) (lf 837756401438113822) (lf 121506572230797) (lf 121506572230797)) (node (lf 93696104730989123072213014) (lf 6862972516317008347180) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846119067) (lf 14898937870) (lf 16846119067) (lf 16846119067)) (node (lf 16980598971) (lf 1153002877057957908) (lf 16980598971) (lf 16980598971))) (node (node (lf 15100813465) (lf 1026930675532202056) (lf 15100813465) (lf 15100813465)) (node (lf 35738221977645) (lf 8265096213702441074752) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025212065) (lf 130853695766576) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926889590897) (lf 8707628904894762926116) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 11610988677) (lf 3244337) (lf 11610988677) (lf 11610988677)) (node (lf 59926403964941) (lf 8412724187497681911832) (lf 59926403964941) (lf 59926403964941)) (node (lf 9445602264933595545760) (lf 16577839214) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139104396091565) (lf 8191120057635816423436) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 87971199107220) (lf 3424633) (lf 87971199107220) (lf 87971199107220)) (node (lf 62126769446957) (lf 9298239962830412316700) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916693) (lf 135801497911344) (lf 14295916693) (lf 14295916693)) (node (lf 2023635) (lf 1071953475719790606) (lf 2023635) (lf 2023635))) (node (node (lf 1302559) (lf 954855489308098600) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 8264979109117012951084) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 140747421515796) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224768237) (lf 738675007189975066) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88255274378863047984037892) (lf 1135030260728823904) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472891) (lf 8486511190180933402696) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693605) (lf 14898937944) (lf 7315693605) (lf 7315693605)) (node (lf 141304358969585) (lf 9445795905419894161444) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 10403094675) (lf 3277117) (lf 10403094675) (lf 10403094675)) (node (lf 103915460059277) (lf 8264852999531353325596) (lf 103915460059277) (lf 103915460059277)) (node (lf 127008023060679) (lf 76973800620044) (lf 127008023060679) (lf 127008023060679)) (node (lf 140203907735783) (lf 9445624755439914237964) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6862900449933387776138) (lf 711652313336627224) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953460909) (lf 9150359772062875484200) (lf 12953460909) (lf 12953460909)) (node (lf 1108003719927611542) (lf 135805658841176) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114405) (lf 8117261028144852451348) (lf 16712114405) (lf 16712114405))) (node (node (lf 999903581619609754) (lf 1080958477897957420) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 16711688377) (lf 8855301942174068244526) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195735) (lf 103364830920736) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445872513900345131196) (lf 999883785980543002) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2751782947) (lf 6346382606463792283672) (lf 2751782947) (lf 2751782947)) (node (lf 139100905906333) (lf 9150593984532266614870) (lf 139100905906333) (lf 139100905906333)) (node (lf 1108012517094375590) (lf 738667307118739468) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 9482770506747171700928) (lf 1153014971685863466) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 1071960072789884988) (lf 1335431)) (node (lf 101166882300068) (lf 8264898033328603856920) (lf 101166882300068) (lf 101166882300068)) (node (lf 12819325087) (lf 16577036300) (lf 12819325087) (lf 12819325087)) (node (lf 7583899689) (lf 6936669403027247153164) (lf 7583899689) (lf 7583899689))) (node (node (lf 7822122132367603810436) (lf 3277145) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 61026184060971) (lf 8855220867485170778140) (lf 61026184060971) (lf 61026184060971)) (node (lf 1958095) (lf 846775146571595802) (lf 1958095) (lf 1958095)) (node (lf 7584194609) (lf 792718200033984526) (lf 7584194609) (lf 7584194609))) (node (node (lf 51129505521677) (lf 954848892238331932) (lf 51129505521677) (lf 51129505521677)) (node (lf 93091568007182266614972436) (lf 8412724196293774934056) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526963769369) (lf 130851279847436) (lf 66526963769369) (lf 66526963769369)) (node (lf 140754200477940) (lf 8191147083631627206676) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10805829785) (lf 1026922978950807610) (lf 10805829785) (lf 10805829785)) (node (lf 9224227823600260169882) (lf 9298167918430513791028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 70925010329689) (lf 108863060230186) (lf 70925010329689) (lf 70925010329689)) (node (lf 9408965512754617893054) (lf 8707655924293503942688) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1543626759) (lf 3178785) (lf 9445804952201567518828) (lf 1543626759)) (node (lf 8633913990596238000266) (lf 9150449835259330035736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 96718788228421268019740704) (lf 12617932860) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129722662957) (lf 6493992581253686394892) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14429642887) (lf 3178861) (lf 14429642887) (lf 14429642887)) (node (lf 1071961176731410602) (lf 9371810766343270563868) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 14295916691) (lf 1062947929356861476) (lf 14295916691) (lf 14295916691)) (node (lf 958515) (lf 1153011673150554126) (lf 958515) (lf 958515))) (node (node (lf 121506840682637) (lf 963857191004717086) (lf 121506840682637) (lf 121506840682637)) (node (lf 1515671) (lf 8486285994806401679404) (lf 1515671) (lf 1515671)) (node (lf 53332555767837) (lf 84672327663636) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250171) (lf 8781650059574266019860) (lf 16846250171) (lf 16846250171))) (node (node (lf 2886000675) (lf 1008922874092453972) (lf 2886000675) (lf 2886000675)) (node (lf 68723839311917) (lf 8855446067257749012544) (lf 68723839311917) (lf 68723839311917)) (node (lf 17248821469) (lf 120958896275516) (lf 17248821469) (lf 17248821469)) (node (lf 70926889525313) (lf 8117360116132747804708) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 148436083138566) (lf 3424565) (lf 148436083138566) (lf 148436083138566)) (node (lf 33538393350157) (lf 8855464059666025971736) (lf 33538393350157) (lf 33538393350157)) (node (lf 15369674953) (lf 98415686041612) (lf 15369674953) (lf 15369674953)) (node (lf 1135039063399415980) (lf 6936768482219049484300) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 101165808427156) (lf 3391869) (lf 101165808427156) (lf 101165808427156)) (node (lf 11216124835161333678124) (lf 8855193846986918133790) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16443416725) (lf 1071955129416925232) (lf 16443416725) (lf 16443416725)) (node (lf 2056371) (lf 1153024867290284046) (lf 2056371) (lf 2056371))) (node (node (lf 17044242358287) (lf 1080956278874701864) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362543145) (lf 8855301941074556616748) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232520860) (lf 96767358402586) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067049149) (lf 8191120065332397817882) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 95119098552453) (lf 1117018061242564708) (lf 95119098552453) (lf 95119098552453)) (node (lf 103916399599773) (lf 8855464086054305038408) (lf 103916399599773) (lf 103916399599773)) (node (lf 16443613413) (lf 122060555403356) (lf 16443613413) (lf 16443613413)) (node (lf 141304358904001) (lf 8117360119431282688042) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 14161240211) (lf 3408193) (lf 14161240211) (lf 14161240211)) (node (lf 97318390243469) (lf 7084306414808068325404) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035941177416278150) (lf 1153019920293822476) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140203773485287) (lf 1071933684510818316) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 8043618172539877081226) (lf 837753102903230488) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16174686377) (lf 8264925063722461151272) (lf 16174686377) (lf 16174686377)) (node (lf 48934106603593) (lf 1062971569863491678) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980549845) (lf 9445426601454356086804) (lf 16980549845) (lf 16980549845))) (node (node (lf 18144022470681) (lf 810743599766863918) (lf 18144022470681) (lf 18144022470681)) (node (lf 9150449853405299277976) (lf 9150485876150976970798) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862863) (lf 122056528871456) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445872510601273245884) (lf 8191345245313766752282) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15503532199) (lf 7379400274593406222360) (lf 15503532199) (lf 15503532199)) (node (lf 9298023808194401632412) (lf 9150666047623862812768) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6913040457) (lf 1152998479010840588) (lf 6913040457) (lf 6913040457)) (node (lf 9482761497348356702400) (lf 8117414165925346115632) (lf 9482761497348356702400) (lf 9482761497348356702400)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 990888681219489840) (lf 155653)) (node (lf 15503515783) (lf 9150287705672744402968) (lf 15503515783) (lf 15503515783)) (node (lf 4362592303) (lf 9372081019704308629600) (lf 4362592303) (lf 4362592303)) (node (lf 8121016393) (lf 7305577262904345001996) (lf 8121016393) (lf 8121016393))) (node (node (lf 83417800140907063963435012) (lf 3162439) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 130304812884133) (lf 8855193845887406506012) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925327) (lf 135802302988302) (lf 1925327) (lf 1925327)) (node (lf 8855513644349823500462) (lf 8707863078881247084556) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 51129505521691) (lf 1080947482781679640) (lf 51129505521691) (lf 51129505521691)) (node (lf 417827) (lf 8265006128515753967656) (lf 417827) (lf 417827)) (node (lf 53332287348761) (lf 84671790792716) (lf 53332287348761) (lf 53332287348761)) (node (lf 991351) (lf 8191075026037589147668) (lf 991351) (lf 991351))) (node (node (lf 53330676293663) (lf 1026916381881040942) (lf 53330676293663) (lf 53330676293663)) (node (lf 94902964506261946789871642) (lf 9371981913024715604014) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 140202699579551) (lf 96768029491236) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358985967) (lf 9445804907121590779930) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1089541) (lf 3277077) (lf 8191345269503022563398) (lf 1089541)) (node (lf 1342097980676988962) (lf 8264916047727113371672) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1581121) (lf 12013748250) (lf 1581121) (lf 1581121)) (node (lf 15906726115) (lf 8707556834106585333772) (lf 15906726115) (lf 15906726115))) (node (node (lf 1237015) (lf 3211615) (lf 1237015) (lf 1237015)) (node (lf 61026049777679) (lf 7084387479601361141788) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174932169) (lf 846775146974248992) (lf 16174932169) (lf 16174932169)) (node (lf 132507192107185) (lf 1153006175592333326) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 51131384569869) (lf 1116978478823964700) (lf 51131384569869) (lf 51131384569869)) (node (lf 134702859460773) (lf 8486529186987256873000) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832853203) (lf 11006148622) (lf 14832853203) (lf 14832853203)) (node (lf 2056315) (lf 8707709960891962720276) (lf 2056315) (lf 2056315))) (node (node (lf 10805813401) (lf 1008911878976176192) (lf 10805813401) (lf 10805813401)) (node (lf 68723839311931) (lf 8855301948771138011194) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010313249) (lf 130853293113386) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841345) (lf 999887084515426336) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 108862792450183) (lf 3309861) (lf 108862792450183) (lf 108862792450183)) (node (lf 26941055131661) (lf 9150485864056349065240) (lf 26941055131661) (lf 26941055131661)) (node (lf 106115557105825) (lf 1466456) (lf 106115557105825) (lf 106115557105825)) (node (lf 139104396091627) (lf 8707601870102859120652) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 84628054252200188107210772) (lf 3260783) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35737416622125) (lf 8855446047466539712540) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 93464394358826) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 1062942977795899406) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121508719730829) (lf 1134993976845107230) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564839) (lf 6862999537914772619308) (lf 1564839) (lf 1564839)) (node (lf 139103322218715) (lf 103364025614356) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889492541) (lf 6936696432321592819738) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8338730055520019054755) (lf 1026938372113596502) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 95507501207548606221221916) (lf 9298239982621621616704) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15504023779) (lf 13288276038) (lf 15504023779) (lf 15504023779)) (node (lf 70926084087873) (lf 8117459195324550135844) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1450125) (lf 3424567) (lf 1450125) (lf 1450125)) (node (lf 59926403915789) (lf 9372026936926361485336) (lf 59926403915789) (lf 59926403915789)) (node (lf 14228717700) (lf 792710503654096908) (lf 14228717700) (lf 14228717700)) (node (lf 69826572574767) (lf 8707655913298387664908) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1270046982769180699) (lf 3383707) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 106114751783081) (lf 8265105202209998159902) (lf 106114751783081) (lf 106114751783081)) (node (lf 103367511432038939215052822) (lf 120958292295768) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007157) (lf 1153042459476590606) (lf 2007157) (lf 2007157))) (node (node (lf 122606352326811) (lf 837764098019508268) (lf 122606352326811) (lf 122606352326811)) (node (lf 8120639513) (lf 8855446056262632734764) (lf 8120639513) (lf 8120639513)) (node (lf 53332690001951) (lf 122056126218266) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224653501) (lf 8117360110635189665818) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6641602578041397330052) (lf 1135039056821846128) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472885) (lf 9372026963314640552008) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892455) (lf 130856782774366) (lf 1892455) (lf 1892455)) (node (lf 141304224686273) (lf 8707709972986590625834) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 286739) (lf 3195149) (lf 1153018270220746800) (lf 286739)) (node (lf 3288670245) (lf 7084261376612771282968) (lf 3288670245) (lf 3288670245)) (node (lf 8523341883) (lf 9150666050922397696102) (lf 8523341883) (lf 8523341883)) (node (lf 7584129097) (lf 8707529812508821061644) (lf 7584129097) (lf 7584129097))) (node (node (lf 83418980840616371656237060) (lf 3293511) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8707709976289488486564) (lf 7084324429206577840156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1925259) (lf 135804450734094) (lf 1925259) (lf 1925259)) (node (lf 1974385) (lf 693635708220506126) (lf 1974385) (lf 1974385))) (node (node (lf 33537051025421) (lf 756690508633669660) (lf 33537051025421) (lf 33537051025421)) (node (lf 1466515) (lf 8855337967672552390696) (lf 1466515) (lf 1466515)) (node (lf 53332287332425) (lf 96766418878476) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089207) (lf 8707601874500905631764) (lf 2089207) (lf 2089207))) (node (node (lf 10625612834976808796184) (lf 1144009972192886830) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399583387) (lf 8265006135112823734324) (lf 103916399583387) (lf 103916399583387)) (node (lf 9371954918371161129118) (lf 120957285662756) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358756543) (lf 6936741471616401489952) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 10000375941) (lf 3490073) (lf 999920069864292440) (lf 10000375941)) (node (lf 102816082665643) (lf 7084333434206809341976) (lf 102816082665643) (lf 102816082665643)) (node (lf 70922862567473) (lf 12013830180) (lf 70922862567473) (lf 70922862567473)) (node (lf 16846282987) (lf 6272613637970259607564) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671562903) (lf 3342687) (lf 10671562903) (lf 10671562903)) (node (lf 131403519221931) (lf 9371783744745506291740) (lf 131403519221931) (lf 131403519221931)) (node (lf 16175079625) (lf 1153057305031344160) (lf 16175079625) (lf 16175079625)) (node (lf 17248952557) (lf 765702099425329166) (lf 17248952557) (lf 17248952557))) (node (node (lf 86322065875085) (lf 774706006654812190) (lf 86322065875085) (lf 86322065875085)) (node (lf 9002839869819446395028) (lf 9150620980841263448104) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16846151899) (lf 13288128526) (lf 16846151899) (lf 16846151899)) (node (lf 17114833147) (lf 999880487445659668) (lf 17114833147) (lf 17114833147))) (node (node (lf 15100813469) (lf 1135012668542779456) (lf 15100813469) (lf 15100813469)) (node (lf 33539064438813) (lf 8265042170506912530496) (lf 33539064438813) (lf 33539064438813)) (node (lf 12987084341976316444704) (lf 120958090969136) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 70927023743073) (lf 6936741473815424745508) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1155085) (lf 3309867) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 8265105198911463276568) (lf 59926403964965) (lf 59926403964965)) (node (lf 141300197630113) (lf 15839158380) (lf 141300197630113) (lf 141300197630113)) (node (lf 139104127639725) (lf 6936741460621285212172) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 88520954929301) (lf 3252619) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446959) (lf 8855473069064303984668) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308438262711230484) (lf 846775148047990832) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2007251) (lf 96762929217550) (lf 2007251) (lf 2007251))) (node (node (lf 8117414157133615939724) (lf 837761898996252712) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2023591) (lf 8486313016404165951532) (lf 2023591) (lf 2023591)) (node (lf 139103053766813) (lf 122055723565076) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658288700) (lf 6272631660065350516762) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 55528894308389) (lf 1026943869671735392) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557187765) (lf 9372081002112122585152) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504007331) (lf 130855172161606) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002353) (lf 1071946878650351652) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1812111379) (lf 3440955) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577771) (lf 6641539521041959993372) (lf 130304007577771) (lf 130304007577771)) (node (lf 1468229559387750471) (lf 846775145632071692) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 13503584177088541540398) (lf 8707709956493916209164) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 120407060603027) (lf 3178881) (lf 120407060603027) (lf 120407060603027)) (node (lf 16174686383) (lf 7084324435803647606824) (lf 16174686383) (lf 16174686383)) (node (lf 122609976533143) (lf 135804584968280) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566549) (lf 6493947549655459119124) (lf 8389566549) (lf 8389566549))) (node (node (lf 855771900802187414) (lf 963864887586111532) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 16711622837) (lf 9150666019036560490540) (lf 16711622837) (lf 16711622837)) (node (lf 1576312652513853470) (lf 90170691190816) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 139104664395965) (lf 8781496940485470027802) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8412526040113556504708) (lf 1144052853146370172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103915996946589) (lf 9150593983432754987092) (lf 103915996946589) (lf 103915996946589)) (node (lf 131407143297191) (lf 140753461313646) (lf 131407143297191) (lf 131407143297191)) (node (lf 141303956119745) (lf 999892582073565226) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 990895278289256508) (lf 1204357)) (node (lf 96768366002340) (lf 8855148807692109463576) (lf 96768366002340) (lf 96768366002340)) (node (lf 12953575583) (lf 9372081028500401651824) (lf 12953575583) (lf 12953575583)) (node (lf 6778593321) (lf 6051225687487578062860) (lf 6778593321) (lf 6778593321))) (node (node (lf 117110136316053) (lf 3424599) (lf 117110136316053) (lf 117110136316053)) (node (lf 8707709976289488437388) (lf 9150359765465805717532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 892941) (lf 98416223518740) (lf 892941) (lf 892941)) (node (lf 7584210993) (lf 1153002877057400846) (lf 7584210993) (lf 7584210993))) (node (node (lf 33537319477269) (lf 837755301926486044) (lf 33537319477269) (lf 33537319477269)) (node (lf 93089501971846011145191444) (lf 9150539916047970631720) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 66526426865689) (lf 120955675049996) (lf 66526426865689) (lf 66526426865689)) (node (lf 8658034777) (lf 6936768486617095995412) (lf 8658034777) (lf 8658034777))) (node (node (lf 10625756967207516209176) (lf 1135006071473012788) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9224227824150620029098) (lf 8265096207105371308084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690051161) (lf 140748495257636) (lf 53332690051161) (lf 53332690051161)) (node (lf 9445881521099734106302) (lf 792721501253402656) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1220741) (lf 3277083) (lf 1071986461069115480) (lf 1220741)) (node (lf 6862972516324592599178) (lf 7822284261949826400280) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 96718788228421268288241712) (lf 12013928496) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9224444023324234498218) (lf 8117288045344570212364) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 14429642899) (lf 3178857) (lf 14429642899) (lf 14429642899)) (node (lf 855780697969082534) (lf 8855301932278463594524) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 131956429406408) (lf 90167940153380) (lf 131956429406408) (lf 131956429406408)) (node (lf 1153054011731837104) (lf 990882084149297166) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 121508719730843) (lf 864777999202385950) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515699) (lf 7084333445201925619756) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675162) (lf 15838576654) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816747) (lf 8781641052375011262484) (lf 17114816747) (lf 17114816747))) (node (node (lf 15101075617) (lf 1035937874786959432) (lf 15101075617) (lf 15101075617)) (node (lf 35738221977629) (lf 9150539929242110165056) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821471) (lf 140749300564016) (lf 17248821471) (lf 17248821471)) (node (lf 70926889590881) (lf 8781415881189735350308) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11611119757) (lf 3309873) (lf 11611119757) (lf 11611119757)) (node (lf 33538393350181) (lf 8486511163792654336024) (lf 33538393350181) (lf 33538393350181)) (node (lf 9445602264933595480224) (lf 17181335680) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104127590573) (lf 8707628891700623392780) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 828750302635278484) (lf 3449251) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 62126769446953) (lf 9372026939125384740892) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443482325) (lf 990888681219186736) (lf 16443482325) (lf 16443482325)) (node (lf 2023603) (lf 103359999082510) (lf 2023603) (lf 2023603))) (node (node (lf 18144022454287) (lf 1008898684836642856) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362543157) (lf 8855274919476792344620) (lf 4362543157) (lf 4362543157)) (node (lf 139103053717661) (lf 87971265249306) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224768221) (lf 8707601877799440515098) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88255274414894044026257412) (lf 1144037459983581280) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103916399665325) (lf 8855446071655795523656) (lf 103916399665325) (lf 103916399665325)) (node (lf 15906676963) (lf 15838576728) (lf 15906676963) (lf 15906676963)) (node (lf 141304358969569) (lf 9445804912619148918820) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 14161191059) (lf 3309885) (lf 14161191059) (lf 14161191059)) (node (lf 130304812884139) (lf 8855148809891132719132) (lf 130304812884139) (lf 130304812884139)) (node (lf 127008023044231) (lf 135799081992204) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507192058031) (lf 990868890010189836) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8043492070650799079562) (lf 756688309610414104) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16174686381) (lf 9297933724652820332584) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553853078) (lf 140749501890648) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114389) (lf 8191048004439824875540) (lf 16712114389) (lf 16712114389))) (node (node (lf 999903581619609750) (lf 1116987274916986924) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12416524441) (lf 9150449847353957941294) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862875) (lf 108862389141536) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513900345000124) (lf 1062934181703254042) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3154452519) (lf 6420169582758764707864) (lf 3154452519) (lf 3154452519)) (node (lf 7084401006900703232156) (lf 9371954913417183887446) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1108016365720617126) (lf 792710503452491788) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 9482770506747171569856) (lf 9445795908718429044778) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1204363) (lf 3293455) (lf 1153024867290513468) (lf 1204363)) (node (lf 1400875) (lf 6420241640352802766872) (lf 1400875) (lf 1400875)) (node (lf 17114325179) (lf 1466382) (lf 17114325179) (lf 17114325179)) (node (lf 8120770601) (lf 7305604284502109274124) (lf 8120770601) (lf 8120770601))) (node (node (lf 7822230220957885309074) (lf 3178845) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 61026184060943) (lf 6862999529118679597084) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966972615) (lf 98416626171930) (lf 14966972615) (lf 14966972615)) (node (lf 70926084186161) (lf 84668301131790) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 51131384602653) (lf 963856091493089308) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916265447589) (lf 8855446054063609479208) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426767385) (lf 140746884644876) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153058410315284664) (lf 8707655917696434176020) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 123705863954585) (lf 1080966174479351866) (lf 123705863954585) (lf 123705863954585)) (node (lf 1548349) (lf 9371954894725486215220) (lf 1548349) (lf 1548349)) (node (lf 53332690018337) (lf 11409227818) (lf 53332690018337) (lf 53332690018337)) (node (lf 2105473) (lf 846764696781946912) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617368583) (lf 3211553) (lf 2617368583) (lf 2617368583)) (node (lf 8633913991695749628042) (lf 7896107267041817853976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 96718788228420168508112928) (lf 13288128563) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 68727060930605) (lf 6936714439023520940044) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7895918115861830975622) (lf 3195245) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1071961176731410598) (lf 8486403079600620503068) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698602707) (lf 1071955128611618852) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 792726996127137806) (lf 974931) (lf 974931))) (node (node (lf 121508719763613) (lf 1008893187278503966) (lf 121508719763613) (lf 121508719763613)) (node (lf 2023609) (lf 8855220876281263800364) (lf 2023609) (lf 2023609)) (node (lf 68725987057693) (lf 87970862596116) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 8781713109969049321492) (lf 16846119099) (lf 16846119099))) (node (node (lf 11476967587) (lf 1026937272601968724) (lf 11476967587) (lf 11476967587)) (node (lf 68723839311901) (lf 9150593972437638709312) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101304993) (lf 122058407919676) (lf 15101304993) (lf 15101304993)) (node (lf 70926889394241) (lf 8707655926492527198244) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 148437156880390) (lf 3506485) (lf 148437156880390) (lf 148437156880390)) (node (lf 59927477755949) (lf 9371972893730832941080) (lf 59927477755949) (lf 59927477755949)) (node (lf 14295834757) (lf 135799081385996) (lf 14295834757) (lf 14295834757)) (node (lf 1135037413930598572) (lf 7305703363693911605260) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 32437673631771) (lf 3416479) (lf 32437673631771) (lf 32437673631771)) (node (lf 11216124835161333661736) (lf 6420241643651337650206) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1098999269653364884) (lf 103366106218556) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1859795) (lf 120952453791758) (lf 1859795) (lf 1859795))) (node (node (lf 34636696870927) (lf 1116985075893731368) (lf 34636696870927) (lf 34636696870927)) (node (lf 4362543129) (lf 9298023798844391161900) (lf 4362543129) (lf 4362543129)) (node (lf 1135028616763703452) (lf 103364428267546) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224719085) (lf 8707628899397204787226) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125905692598437) (lf 1135032459752079460) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021037) (lf 9150611991234194735176) (lf 139100906021037) (lf 139100906021037)) (node (lf 134706081079461) (lf 129757136912476) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304358772929) (lf 8191147095726255112234) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 7748434236364146507923) (lf 3440961) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130304007577765) (lf 7379454319987958022172) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646665) (lf 98416625664014) (lf 1646665) (lf 1646665)) (node (lf 131407411994799) (lf 1152998479011446796) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1286173) (lf 864774700667502616) (lf 1286173) (lf 1286173)) (node (lf 16174817457) (lf 8412499016312405999656) (lf 16174817457) (lf 16174817457)) (node (lf 66526426882133) (lf 1071986465699643500) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549813) (lf 6493974571253223391252) (lf 16980549813) (lf 16980549813))) (node (node (lf 35736342749213) (lf 837765197531136046) (lf 35736342749213) (lf 35736342749213)) (node (lf 1531963) (lf 8486466139891008454702) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 129753110380576) (lf 140202833862815) (lf 140202833862815)) (node (lf 2089087) (lf 9445723842328297963546) (lf 2089087) (lf 2089087))) (node (node (lf 11745419427) (lf 7822122132363240767512) (lf 11745419427) (lf 11745419427)) (node (lf 9298010295745849426076) (lf 9298240000213807661152) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6913040425) (lf 5682263784414951669772) (lf 6913040425) (lf 6913040425)) (node (lf 3219847) (lf 8191201142220318539824) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 999895880608448560) (lf 286725)) (node (lf 8486285992611741450374) (lf 9371648634557661675544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592287) (lf 8855473108646722584676) (lf 4362592287) (lf 4362592287)) (node (lf 8121016361) (lf 666609716570521612) (lf 8121016361) (lf 8121016361))) (node (node (lf 83418980732527781374738436) (lf 3211591) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 130303739076749) (lf 9150341751067296202780) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695883) (lf 12013207566) (lf 1695883) (lf 1695883)) (node (lf 9372026984762365821102) (lf 8781650055176219508748) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 15944730714125) (lf 1116976279800709144) (lf 15944730714125) (lf 15944730714125)) (node (lf 1482931) (lf 8265042157312772997160) (lf 1482931) (lf 1482931)) (node (lf 66526426882121) (lf 87970325725196) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040503) (lf 8707583860102396117012) (lf 1040503) (lf 1040503))) (node (node (lf 35736342732825) (lf 1080959577409585198) (lf 35736342732825) (lf 35736342732825)) (node (lf 94905178124558541550665770) (lf 9298276001523035996206) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9371954918371161194702) (lf 103365099356196) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358985951) (lf 6272631663363885400096) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1409392645) (lf 3375385) (lf 8707854103567829532742) (lf 1409392645)) (node (lf 1342104577880981547) (lf 8486276976612030644248) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 35738356260913) (lf 16577151002) (lf 35738356260913) (lf 35738356260913)) (node (lf 16846266603) (lf 8781343810401557757964) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080579607) (lf 3244383) (lf 2080579607) (lf 2080579607)) (node (lf 61027123585039) (lf 8264979100320919928860) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695945) (lf 87966836219936) (lf 1695945) (lf 1695945)) (node (lf 17248952559) (lf 792721498568917006) (lf 17248952559) (lf 17248952559))) (node (node (lf 88521223397525) (lf 1134992877333479452) (lf 88521223397525) (lf 88521223397525)) (node (lf 134702859460757) (lf 8855464068462118993960) (lf 134702859460757) (lf 134702859460757)) (node (lf 16846135515) (lf 11408850958) (lf 16846135515) (lf 16846135515)) (node (lf 8523849851) (lf 8781496937186935144468) (lf 8523849851) (lf 8523849851))) (node (node (lf 106113677893785) (lf 1026926277485690944) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064504365) (lf 9298023806540972556346) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010280481) (lf 103365904662576) (lf 70925010280481) (lf 70925010280481)) (node (lf 70927023808625) (lf 1062937480238137376) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1155211) (lf 3162411) (lf 1155211) (lf 1155211)) (node (lf 59926672416811) (lf 7896161310237346398232) (lf 59926672416811) (lf 59926672416811)) (node (lf 141300197728433) (lf 2023512) (lf 141300197728433) (lf 141300197728433)) (node (lf 132507057873069) (lf 8781388846397831544844) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10330573028832560988180) (lf 3285391) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 62125695688749) (lf 9150593952646429409308) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327672078421) (lf 93466475036714) (lf 64327672078421) (lf 64327672078421)) (node (lf 2023669) (lf 1071950177184858126) (lf 2023669) (lf 2023669))) (node (node (lf 6936696433977169445004) (lf 1144001176099864606) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564823) (lf 7084360466799689891884) (lf 1564823) (lf 1564823)) (node (lf 123709890977949) (lf 108861583835156) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889361469) (lf 720660608680460314) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1351717) (lf 1117010364661170262) (lf 1351717) (lf 1351717)) (node (lf 95509714830349899919687724) (lf 9372026958916594040896) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15772459235) (lf 120959567364166) (lf 15772459235) (lf 15772459235)) (node (lf 116061638510494949099438144) (lf 990882084149723172) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 1450145) (lf 3506487) (lf 1450145) (lf 1450145)) (node (lf 59927477723149) (lf 9372062965723380514840) (lf 59927477723149) (lf 59927477723149)) (node (lf 15302459524) (lf 806241099718197260) (lf 15302459524) (lf 15302459524)) (node (lf 1648386740367253606) (lf 8781442889593360089100) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 1270046982634954770) (lf 3408255) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 11879702697) (lf 8855446048566051340318) (lf 11879702697) (lf 11879702697)) (node (lf 122609976631495) (lf 135804450734168) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389599349) (lf 1153052355081388046) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606352326807) (lf 864785695783780396) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953526453) (lf 9150593961442522431532) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 129752707727386) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224522429) (lf 8191147086930162090010) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8412526040113757855906) (lf 1144046256076603504) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557073053) (lf 8265105231896812109908) (lf 106115557073053) (lf 106115557073053)) (node (lf 7449927751) (lf 140752387571806) (lf 7449927751) (lf 7449927751)) (node (lf 141304224555201) (lf 8781496949281563050026) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1161947396767268868) (lf 3244301) (lf 8191345257408394657840) (lf 1161947396767268868)) (node (lf 97318121824421) (lf 7379409281792660979736) (lf 97318121824421) (lf 97318121824421)) (node (lf 8523341871) (lf 9372026979807314968678) (lf 8523341871) (lf 8523341871)) (node (lf 7584129065) (lf 8781316788803793485836) (lf 7584129065) (lf 7584129065))) (node (node (lf 117108257235091) (lf 3342663) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707655931444491223180) (lf 7379472334386467536924) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128657491869834) (lf 129754385448974) (lf 128657491869834) (lf 128657491869834)) (node (lf 7584211053) (lf 720657306387382286) (lf 7584211053) (lf 7584211053))) (node (node (lf 51129237069837) (lf 774704907143184412) (lf 51129237069837) (lf 51129237069837)) (node (lf 1482805) (lf 9150485872852442087464) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 103363488743436) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023655) (lf 6936741465019331723284) (lf 2023655) (lf 2023655))) (node (node (lf 10625756950164884652056) (lf 837768496066019380) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 138001394393259) (lf 8486367063997741006900) (lf 138001394393259) (lf 138001394393259)) (node (lf 9371954918370892693662) (lf 122056797306916) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140204578824415) (lf 765699903489130528) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 11074117765) (lf 3522841) (lf 1062970465587003480) (lf 11074117765)) (node (lf 129204361732267) (lf 8264925054926368129048) (lf 129204361732267) (lf 129204361732267)) (node (lf 70922862567457) (lf 12013879338) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040943787) (lf 6493974566855176880140) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268893319) (lf 3490145) (lf 10268893319) (lf 10268893319)) (node (lf 131404458762415) (lf 7379562406379015110684) (lf 131404458762415) (lf 131404458762415)) (node (lf 1843401) (lf 806237802793877540) (lf 1843401) (lf 1843401)) (node (lf 141303419347121) (lf 792723697592205326) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 121506572230805) (lf 783713205909569566) (lf 121506572230805) (lf 121506572230805)) (node (lf 9002857884217955877012) (lf 9150666016837537234984) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967070875) (lf 720910) (lf 14967070875) (lf 14967070875)) (node (lf 16980599019) (lf 1062930883168370708) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454621) (lf 1144019867797536832) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570860077) (lf 8855337980866691924032) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321437) (lf 122057602613296) (lf 15101321437) (lf 15101321437)) (node (lf 70927023743041) (lf 765702102512386084) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1206988891270258692) (lf 3178801) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 33538124898317) (lf 8855401009271242670104) (lf 33538124898317) (lf 33538124898317)) (node (lf 7121298999747529801888) (lf 16577822828) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104396091621) (lf 7305676342096147333132) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 101715631349909) (lf 3375481) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737416605737) (lf 9150620974244193681436) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804051) (lf 1112492473865175088) (lf 14832804051) (lf 14832804051)) (node (lf 2007219) (lf 990888681219162126) (lf 2007219) (lf 2007219))) (node (node (lf 8117414155484147122316) (lf 864783496760524840) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2023575) (lf 9150395803058917769260) (lf 2023575) (lf 2023575)) (node (lf 139103322218709) (lf 129752305074196) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672121417788) (lf 6493992588950267789338) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 55528894341157) (lf 1080987065200279648) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187757) (lf 8265105225299742343240) (lf 106115557187757) (lf 106115557187757)) (node (lf 1053968771944571042) (lf 140750776959046) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141304359002337) (lf 1153011673150980132) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1812127763) (lf 3522875) (lf 1812127763) (lf 1812127763)) (node (lf 95119232770189) (lf 6862900449926877265948) (lf 95119232770189) (lf 95119232770189)) (node (lf 1468220762355195910) (lf 76971719942156) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 132507192090855) (lf 8781496932788888633356) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 120409073885339) (lf 3309953) (lf 120409073885339) (lf 120409073885339)) (node (lf 11879686313) (lf 8264916056523206393896) (lf 11879686313) (lf 11879686313)) (node (lf 1108007568553951430) (lf 129754385449048) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566517) (lf 6936669407425293664276) (lf 8389566517) (lf 8389566517))) (node (node (lf 999887088878043286) (lf 1008900883859898412) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12953526441) (lf 9372026947921477763116) (lf 12953526441) (lf 12953526441)) (node (lf 1576329145255452702) (lf 93469226123296) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 139104127525053) (lf 9445579727140221845530) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8412526040113757855876) (lf 5829873772398985314328) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100905971885) (lf 8855473099850629562452) (lf 139100905971885) (lf 139100905971885)) (node (lf 1108016365720846534) (lf 693631310173945868) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 141303419248833) (lf 1062942977796276266) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 999902477678215228) (lf 1335429)) (node (lf 101166412513444) (lf 9150296712871999160344) (lf 101166412513444) (lf 101166412513444)) (node (lf 17114341567) (lf 9372081032898448162936) (lf 17114341567) (lf 17114341567)) (node (lf 8121098313) (lf 6272586616372495335436) (lf 8121098313) (lf 8121098313))) (node (node (lf 117110136348821) (lf 3490135) (lf 117110136348821) (lf 117110136348821)) (node (lf 1433647) (lf 6862972507520915324956) (lf 1433647) (lf 1433647)) (node (lf 1695943) (lf 135799618863124) (lf 1695943) (lf 1695943)) (node (lf 70926084202545) (lf 738675003700232206) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 51129505521685) (lf 864776899690758172) (lf 51129505521685) (lf 51129505521685)) (node (lf 93091568025198314593337380) (lf 8265105207707556298792) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769417) (lf 122055186694156) (lf 66526963769417) (lf 66526963769417)) (node (lf 8120901689) (lf 792714904183635988) (lf 8120901689) (lf 8120901689))) (node (node (lf 10805829789) (lf 864793392365174842) (lf 10805829789) (lf 10805829789)) (node (lf 9224227824150620029082) (lf 8855446060660679245876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010329693) (lf 96768432144426) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099733975230) (lf 8117360113933724549152) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1351813) (lf 3293467) (lf 1153051255569743960) (lf 1351813)) (node (lf 8633859947400709554314) (lf 8265006119719660945432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 96718788228421268288241696) (lf 11812134960) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941613) (lf 8191075021639542636556) (lf 1941613) (lf 1941613))) (node (node (lf 10671546503) (lf 3228009) (lf 10671546503) (lf 10671546503)) (node (lf 8781505959783715651750) (lf 9150449837458353291292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 135800692604964) (lf 14430150867) (lf 14430150867)) (node (lf 974965) (lf 999889283538255886) (lf 974965) (lf 974965))) (node (node (lf 103914654638229) (lf 900806796221415454) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564857) (lf 7379481350381815316524) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 15972810766) (lf 1810525) (lf 1810525)) (node (lf 17114816731) (lf 9445723839029763080212) (lf 17114816731) (lf 17114816731))) (node (node (lf 8265006124671624773784) (lf 1080973871060746312) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723839311925) (lf 9371909865326282195008) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101321377) (lf 108864268189756) (lf 15101321377) (lf 15101321377)) (node (lf 70926889590849) (lf 9445498667844487168036) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 774704907278172292) (lf 3375413) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055082509) (lf 8855446045267516456984) (lf 26941055082509) (lf 26941055082509)) (node (lf 9445602264933327044768) (lf 17180917879) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1135039063399416036) (lf 8781415867995595816972) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 101165338640532) (lf 3187075) (lf 101165338640532) (lf 101165338640532)) (node (lf 11215908654132681343016) (lf 6641584558137745408030) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832803989) (lf 990888683031461936) (lf 14832803989) (lf 14832803989)) (node (lf 2056419) (lf 990895278289027086) (lf 2056419) (lf 2056419))) (node (node (lf 52229017165851) (lf 1026913083346157608) (lf 52229017165851) (lf 52229017165851)) (node (lf 3825639449) (lf 9297996777246626889772) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232520916) (lf 90170288537626) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067180253) (lf 6494019610548032061466) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 99517413499043) (lf 1035953267949748324) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399665309) (lf 9150593976835685220424) (lf 103916399665309) (lf 103916399665309)) (node (lf 130307497681061) (lf 15972810840) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358969537) (lf 6936768498711723900970) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 130303739125901) (lf 6346436651858344083484) (lf 130303739125901) (lf 130303739125901)) (node (lf 1035945575865450695) (lf 1062947927746248716) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 140203907735759) (lf 999876089399148556) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 8043618172539944263818) (lf 774702708119928856) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953460905) (lf 6641611585233067819048) (lf 12953460905) (lf 12953460905)) (node (lf 9076798001593970114710) (lf 140746079264856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114357) (lf 8707556838504631844884) (lf 16712114357) (lf 16712114357))) (node (node (lf 999903581552459926) (lf 1135001673426501676) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16711622825) (lf 8412616113201252728878) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 10738139168) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513899808129212) (lf 1071941381092212762) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3154436131) (lf 6641530511643681980440) (lf 3154436131) (lf 3154436131)) (node (lf 9298023808194401697964) (lf 8855473100950141190230) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7584145509) (lf 76971719639052) (lf 7584145509) (lf 7584145509)) (node (lf 9482770506746634698944) (lf 9445804915917683802154) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1335435) (lf 3326223) (lf 990900775847395398) (lf 1335435)) (node (lf 32438747504683) (lf 6641602569237720039448) (lf 32438747504683) (lf 32438747504683)) (node (lf 12819226783) (lf 2023438) (lf 12819226783) (lf 12819226783)) (node (lf 13282196226605658701896) (lf 693631314334793740) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 7822230218758660702340) (lf 3195229) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 25841409253391) (lf 7084360458003596869660) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040714439) (lf 84670382014490) (lf 16040714439) (lf 16040714439)) (node (lf 8657969201) (lf 990876586591076366) (lf 8657969201) (lf 8657969201))) (node (node (lf 33537050976269) (lf 1008892087766876188) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916265447573) (lf 9150593959243499175976) (lf 103916265447573) (lf 103916265447573)) (node (lf 103971162662587912732344344) (lf 9932275726) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1153058410315284664) (lf 7305757411287486660628) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12953329823) (lf 1116994971498381370) (lf 12953329823) (lf 12953329823)) (node (lf 35738222026805) (lf 9150666023434607001652) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329633) (lf 120957688315946) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841401) (lf 8117414157129253093408) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4764852231) (lf 3277089) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 8265042148516679974936) (lf 1417261) (lf 1417261)) (node (lf 106115691421857) (lf 13289021510) (lf 106115691421857) (lf 106115691421857)) (node (lf 68726792429613) (lf 7305649320498383061004) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1253401) (lf 3162479) (lf 1253401) (lf 1253401)) (node (lf 1071961176664260774) (lf 8855337961075482624028) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 1153019921904435236) (lf 14430134419) (lf 14430134419)) (node (lf 1007699) (lf 846770192460890126) (lf 1007699) (lf 1007699))) (node (node (lf 103914386137229) (lf 1026907585788018718) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564851) (lf 9150368781461153497132) (lf 1564851) (lf 1564851)) (node (lf 68725718556701) (lf 90169885884436) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 9445804903823055896596) (lf 2072701) (lf 2072701))) (node (node (lf 15235063971) (lf 1117009265149542484) (lf 15235063971) (lf 15235063971)) (node (lf 33538661785629) (lf 9298167925027583557696) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345474209) (lf 129754989428796) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926621089889) (lf 846766895805202468) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 148437157003279) (lf 3522869) (lf 148437157003279) (lf 148437157003279)) (node (lf 59926672416781) (lf 8855473066865280729112) (lf 59926672416781) (lf 59926672416781)) (node (lf 15369576581) (lf 806234502648332300) (lf 15369576581) (lf 15369576581)) (node (lf 1135039063399366828) (lf 792710506137124876) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 32437673615379) (lf 3441021) (lf 32437673615379) (lf 32437673615379)) (node (lf 106114751783085) (lf 8264979101420431556638) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 103362079686716) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 122052099637262) (lf 1859763) (lf 1859763))) (node (node (lf 52228882915343) (lf 1134999474403246120) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120705081) (lf 8265096202707324796972) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232471708) (lf 108861986488346) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224719069) (lf 9445498662346929029146) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 125906229469349) (lf 1144039659006836836) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100906021021) (lf 8855473093253559795784) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676901) (lf 130856648556636) (lf 15906676901) (lf 15906676901)) (node (lf 141304224751857) (lf 8707655929791062081578) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1220629) (lf 3506497) (lf 1220629) (lf 1220629)) (node (lf 130304812916909) (lf 7895963154052764991516) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973286983) (lf 98417699536910) (lf 5973286983) (lf 5973286983)) (node (lf 140203773452463) (lf 8191345237617185357836) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888236565) (lf 954846693215076376) (lf 18143888236565) (lf 18143888236565)) (node (lf 8855301943827497320616) (lf 9150368779262130241576) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 48934106603545) (lf 1112519965682810988) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443547861) (lf 6936696429023057936404) (lf 16443547861) (lf 16443547861))) (node (node (lf 53328528793629) (lf 864786795295408174) (lf 53328528793629) (lf 53328528793629)) (node (lf 34638710399003) (lf 8486529190285791756334) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699612375) (lf 130852622024736) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023726687) (lf 8707863086577828479002) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15503515811) (lf 7895909108658213191704) (lf 15503515811) (lf 15503515811)) (node (lf 9298023808193998979228) (lf 9372026976508780085344) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8121098343) (lf 5903624713299868942348) (lf 8121098343) (lf 8121098343)) (node (lf 3227907) (lf 8707709976285125509168) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 1062946276331159600) (lf 155655)) (node (lf 1384489) (lf 6198817661073102192664) (lf 1384489) (lf 1384489)) (node (lf 8523358271) (lf 9150621013826612281444) (lf 8523358271) (lf 8523358271)) (node (lf 6912811049) (lf 8117234002149041668108) (lf 6912811049) (lf 6912811049))) (node (node (lf 83418980840616371656237074) (lf 3227975) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 130304812884109) (lf 6641602571436743295004) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925339) (lf 16576610318) (lf 1925339) (lf 1925339)) (node (lf 9372026984762097385646) (lf 9445732841830971326476) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 33537051025429) (lf 1134990678310223896) (lf 33537051025429) (lf 33537051025429)) (node (lf 1532083) (lf 8412616109902717845544) (lf 1532083) (lf 1532083)) (node (lf 48934106505241) (lf 90169349013516) (lf 48934106505241) (lf 48934106505241)) (node (lf 974935) (lf 7305649324896429572116) (lf 974935) (lf 974935))) (node (node (lf 53330676293661) (lf 1116988374428614702) (lf 53330676293661) (lf 53330676293661)) (node (lf 94905178124558541550665754) (lf 7084387492795500675124) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265145767599913156766) (lf 108862657576996) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358887647) (lf 738678305724858400) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2483134469) (lf 3408153) (lf 8781641079862801956934) (lf 2483134469)) (node (lf 1342104577746755618) (lf 8855211858086892765208) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 35738222010417) (lf 12013797408) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906726059) (lf 9445426597056309575692) (lf 15906726059) (lf 15906726059))) (node (node (lf 5838675991) (lf 3277151) (lf 5838675991) (lf 5838675991)) (node (lf 97318524510375) (lf 9150422815860589019164) (lf 97318524510375) (lf 97318524510375)) (node (lf 16175079631) (lf 98417028825120) (lf 16175079631) (lf 16175079631)) (node (lf 141303419363505) (lf 87966836064270) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 103914654638235) (lf 1144000076588236828) (lf 103914654638235) (lf 103914654638235)) (node (lf 9002857885867424759972) (lf 9150611973642008690728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853147) (lf 11811553294) (lf 14832853147) (lf 14832853147)) (node (lf 8389615675) (lf 8781541973183208931348) (lf 8389615675) (lf 8389615675))) (node (node (lf 123705863938201) (lf 1080969473014235200) (lf 123705863938201) (lf 123705863938201)) (node (lf 33539064504349) (lf 8855446063959214129210) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095537184) (lf 108863462883376) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 70927023808609) (lf 1153009474127724576) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1269899) (lf 3195179) (lf 1269899) (lf 1269899)) (node (lf 33538124898341) (lf 8265096191712208519192) (lf 33538124898341) (lf 33538124898341)) (node (lf 141300197728417) (lf 14765416540) (lf 141300197728417) (lf 141300197728417)) (node (lf 139104127639781) (lf 9445471633052583362572) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10330573028833030774806) (lf 3309935) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 35737416622121) (lf 8855464061865049227292) (lf 35737416622121) (lf 35737416622121)) (node (lf 51133264076821) (lf 1062947929759514666) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056437) (lf 1153014971685486606) (lf 2056437) (lf 2056437))) (node (node (lf 8117288054694580748428) (lf 774711504212951080) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2023615) (lf 7822230229749414133804) (lf 2023615) (lf 2023615)) (node (lf 139103053766869) (lf 9932832788) (lf 139103053766869) (lf 139103053766869)) (node (lf 68726792364093) (lf 8117288053041151606810) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 29140078370853) (lf 1135024763170685014) (lf 29140078370853) (lf 29140078370853)) (node (lf 95509714816837451367415836) (lf 9298276011418640646208) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15369789603) (lf 122059079008326) (lf 15369789603) (lf 15369789603)) (node (lf 116061638501487749844697152) (lf 999889283538681892) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 11812470924) (lf 3359035) (lf 11812470924) (lf 11812470924)) (node (lf 97318390292645) (lf 6198817663272125448220) (lf 97318390292645) (lf 97318390292645)) (node (lf 15302557828) (lf 792710508217499660) (lf 15302557828) (lf 15302557828)) (node (lf 1648379043718676526) (lf 846753701665669132) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 1270046982769172498) (lf 3441023) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 132503030849705) (lf 9150593953745941037086) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976631447) (lf 122057803939928) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131109) (lf 5903651739295679725588) (lf 8121131109) (lf 8121131109))) (node (node (lf 122608365609119) (lf 900814492802809900) (lf 122608365609119) (lf 122608365609119)) (node (lf 12416622761) (lf 9298167914032467279916) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 130852219371546) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664527069) (lf 846761398247063578) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8412490009117514285188) (lf 1135043454868357240) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139101174472877) (lf 9150548947436481200212) (lf 139101174472877) (lf 139101174472877)) (node (lf 131407143526599) (lf 130857722298476) (lf 131407143526599) (lf 131407143526599)) (node (lf 141303956250849) (lf 9445579735936314867754) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1106053) (lf 3260685) (lf 8707854091473201627184) (lf 1106053)) (node (lf 101716705222821) (lf 7822131139562495524888) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953575611) (lf 9298276037806919712880) (lf 12953575611) (lf 12953575611)) (node (lf 8121000009) (lf 9445399575458545303564) (lf 8121000009) (lf 8121000009))) (node (node (lf 99516339658901) (lf 3391829) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488486540) (lf 7822194192156302082076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 893021) (lf 130853897093134) (lf 893021) (lf 893021)) (node (lf 62129856946225) (lf 81369766199310) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 51131384569883) (lf 783712106397941788) (lf 51131384569883) (lf 51131384569883)) (node (lf 33538661720085) (lf 7896161319033439420456) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287332377) (lf 108861046964236) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023639) (lf 765693306419363860) (lf 2023639) (lf 2023639))) (node (node (lf 10625756967207516225564) (lf 1026919680415924276) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 105015911211163) (lf 8855301945472603127860) (lf 105015911211163) (lf 105015911211163)) (node (lf 9371950412022486253726) (lf 129753378816036) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140203773386943) (lf 8707628902695739670560) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1155205) (lf 3162395) (lf 1153042459476590680) (lf 1155205)) (node (lf 102815948431523) (lf 8264952076524132401176) (lf 102815948431523) (lf 102815948431523)) (node (lf 70922862469153) (lf 16577282090) (lf 70922862469153) (lf 70922862469153)) (node (lf 15772442795) (lf 6936696424625011425292) (lf 15772442795) (lf 15772442795))) (node (node (lf 14429659287) (lf 3514795) (lf 14429659287) (lf 14429659287)) (node (lf 131403384971431) (lf 7822284264148849655836) (lf 131403384971431) (lf 131403384971431)) (node (lf 1974473) (lf 806241101328810020) (lf 1974473) (lf 1974473)) (node (lf 16175177905) (lf 846766893925957646) (lf 16175177905) (lf 16175177905))) (node (node (lf 103914386186381) (lf 810734803673841694) (lf 103914386186381) (lf 103914386186381)) (node (lf 466967) (lf 9372026945722454507560) (lf 466967) (lf 466967)) (node (lf 14698569883) (lf 14764703758) (lf 14698569883) (lf 14698569883)) (node (lf 16980599003) (lf 1071938082557329428) (lf 16980599003) (lf 16980599003))) (node (node (lf 12953329817) (lf 963880280748900424) (lf 12953329817) (lf 12953329817)) (node (lf 68723570860061) (lf 9371846814931498893376) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490653) (lf 129754184122416) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023611969) (lf 8117333094534983532580) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10537246853) (lf 3211569) (lf 10537246853) (lf 10537246853)) (node (lf 59927477723179) (lf 9150548914451132366872) (lf 59927477723179) (lf 59927477723179)) (node (lf 9445602264933595545776) (lf 15973376110) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507057823917) (lf 765688908372852748) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 828750302635278484) (lf 3408249) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 62125695672361) (lf 9150666010240467468316) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510330785941) (lf 98418102566960) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056439) (lf 1062946276330831886) (lf 2056439) (lf 2056439))) (node (node (lf 8117414157133615890572) (lf 900812293779554344) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9076653869361316282518) (lf 7084387488397454164012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890928797) (lf 130851816718356) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792886373586534460) (lf 6936714446720102334490) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 88253503491431971867082756) (lf 1117015862219309152) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557187741) (lf 9150548940839411433544) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 14764703832) (lf 1876069) (lf 1876069)) (node (lf 141304359002305) (lf 8781650068370359042084) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 5570256915) (lf 3178813) (lf 5570256915) (lf 5570256915)) (node (lf 130303739125925) (lf 7379409283991684235292) (lf 130303739125925) (lf 130303739125925)) (node (lf 1468229558448218118) (lf 98415686647820) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 140203907735787) (lf 8191246158425383026700) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 120409073901723) (lf 702645114081869848) (lf 120409073901723) (lf 120409073901723)) (node (lf 132503030833321) (lf 8855211866882985787432) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108007568553951382) (lf 130849870561368) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980582645) (lf 693635712381304852) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843104918) (lf 1026915282369413164) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526425) (lf 9372062976718496792620) (lf 12953526425) (lf 12953526425)) (node (lf 12913288357932668993566) (lf 96767761055776) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 9445872513900345131228) (lf 990876586591584282) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368103) (lf 6198808653873847435288) (lf 1368103) (lf 1368103)) (node (lf 139100905971869) (lf 8855446079352376918102) (lf 139100905971869) (lf 139100905971869)) (node (lf 1108016365720846502) (lf 720652908340822028) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 9482770506747171700960) (lf 1071950177185234986) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 1062952873400926268) (lf 1138823)) (node (lf 101166882300070) (lf 6346436649659320827928) (lf 101166882300070) (lf 101166882300070)) (node (lf 12819325103) (lf 12013633548) (lf 12819325103) (lf 12819325103)) (node (lf 8121098281) (lf 6493947545257412608012) (lf 8121098281) (lf 8121098281))) (node (node (lf 6641530511650192507012) (lf 3227993) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 26941189349391) (lf 7084333436405832597532) (lf 26941189349391) (lf 26941189349391)) (node (lf 1827023) (lf 806241100657721370) (lf 1827023) (lf 1827023)) (node (lf 8657969261) (lf 765696601867108366) (lf 8657969261) (lf 8657969261))) (node (node (lf 33537319477261) (lf 900805696709787676) (lf 33537319477261) (lf 33537319477261)) (node (lf 93091568025198314593337364) (lf 9150548923247225389096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287234073) (lf 129751768203276) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643749955258445950812216) (lf 8117360107336654782484) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 106113677910173) (lf 1008908580441292858) (lf 106113677910173) (lf 106113677910173)) (node (lf 9224218816401005428890) (lf 9150593965840568942644) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690051105) (lf 103365502009386) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445881518900173848766) (lf 8191147090228696973344) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1105927) (lf 3326235) (lf 8781650099156684619868) (lf 1105927)) (node (lf 8633913991695816810634) (lf 8855301930079440338968) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 96718788228421268288176160) (lf 16577331248) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 68727060930661) (lf 8707583855704349605900) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429708439) (lf 3309929) (lf 14429708439) (lf 14429708439)) (node (lf 1071953480082866342) (lf 9298023790048298139676) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14698586323) (lf 999897534573559844) (lf 14698586323) (lf 14698586323)) (node (lf 1007733) (lf 1062939679260966926) (lf 1007733) (lf 1007733))) (node (node (lf 121506840682645) (lf 954849991749959710) (lf 121506840682645) (lf 121506840682645)) (node (lf 1515687) (lf 8264925065921484406828) (lf 1515687) (lf 1515687)) (node (lf 68725987057749) (lf 17180917774) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816699) (lf 8707863083279293595668) (lf 17114816699) (lf 17114816699))) (node (node (lf 2885984291) (lf 1117002668079775816) (lf 2885984291) (lf 2885984291)) (node (lf 35738221912093) (lf 8412724209487914467392) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345490593) (lf 12617187388) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889525345) (lf 792723700276658212) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1215997190170861574) (lf 3391797) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 59926672416805) (lf 9150593950447406153752) (lf 59926672416805) (lf 59926672416805)) (node (lf 9445602263833815416992) (lf 17181892736) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1080994218402152620) (lf 9445498654650347634700) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 101165808427158) (lf 3219847) (lf 101165808427158) (lf 101165808427158)) (node (lf 11216124826914795126824) (lf 8264898036627138740254) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134705007206549) (lf 1062947930162167856) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056403) (lf 1071960072789655566) (lf 2056403) (lf 2056403))) (node (node (lf 52229017165839) (lf 1035920282600914984) (lf 52229017165839) (lf 52229017165839)) (node (lf 8120639541) (lf 8265006130714777223212) (lf 8120639541) (lf 8120639541)) (node (lf 1008927827197329564) (lf 93468823470106) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139105067180221) (lf 765696604954247194) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 99517413531813) (lf 1080989264223535204) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021045) (lf 8486529204579442917448) (lf 139100906021045) (lf 139100906021045)) (node (lf 15369789605) (lf 17180917848) (lf 15369789605) (lf 15369789605)) (node (lf 141304358904033) (lf 792726998811541546) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 14161207443) (lf 3375425) (lf 14161207443) (lf 14161207443)) (node (lf 103915728511141) (lf 6420223628153316507676) (lf 103915728511141) (lf 103915728511141)) (node (lf 963883583378350214) (lf 1071955127001006092) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 140203907735727) (lf 1062926485121859596) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8043618171440365453450) (lf 783709907374686232) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 132504104607913) (lf 7379481348182792060968) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332287348821) (lf 1062970470351863900) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549861) (lf 8781343814799604269076) (lf 16980549861) (lf 16980549861))) (node (node (lf 1318945) (lf 1144008872681259052) (lf 1318945) (lf 1318945)) (node (lf 16711622809) (lf 8486403089496225153070) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162911) (lf 120957017227296) (lf 123710025162911) (lf 123710025162911)) (node (lf 9335178535360133824700) (lf 1153006175592841242) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745435815) (lf 7084252369413516525592) (lf 11745435815) (lf 11745435815)) (node (lf 9298023808194401697948) (lf 8855473106447699329120) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8121016421) (lf 999876089398542348) (lf 8121016421) (lf 8121016421)) (node (lf 9482770504547611443392) (lf 846773492874969136) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1335443) (lf 3195157) (lf 1062958370959065158) (lf 1335443)) (node (lf 32438747488291) (lf 7379472332187444281368) (lf 32438747488291) (lf 32438747488291)) (node (lf 17114325167) (lf 12013699092) (lf 17114325167) (lf 17114325167)) (node (lf 13282160192310947151912) (lf 8117261023746805940236) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 7822230220957683957892) (lf 3244381) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34637770743823) (lf 8264952078723155656732) (lf 34637770743823) (lf 34637770743823)) (node (lf 16040845519) (lf 135800021516314) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363565) (lf 1062934181702746126) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 51129237020685) (lf 1026906486276390940) (lf 51129237020685) (lf 51129237020685)) (node (lf 101716973625493) (lf 9298167911833444024360) (lf 101716973625493) (lf 101716973625493)) (node (lf 103972048137830297449857048) (lf 10334978062) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905708437688) (lf 846758099712180244) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 15100813471) (lf 1135009370007896122) (lf 15100813471) (lf 15100813471)) (node (lf 35738222026797) (lf 9298239976024551850036) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010313305) (lf 122057199960106) (lf 70925010313305) (lf 70925010313305)) (node (lf 70927023841393) (lf 8707709967489032486944) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13355901063) (lf 3195173) (lf 13355901063) (lf 13355901063)) (node (lf 26941055131685) (lf 8486403077401597247512) (lf 26941055131685) (lf 26941055131685)) (node (lf 141300197744801) (lf 13288529990) (lf 141300197744801) (lf 141300197744801)) (node (lf 13429788193594314358828) (lf 738667310608580620) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 48930482233365) (lf 3211631) (lf 48930482233365) (lf 48930482233365)) (node (lf 1450033) (lf 9150485866255372320796) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 806241101731463210) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 93464394285070) (lf 811091) (lf 811091))) (node (node (lf 121506572181645) (lf 1080950781316562974) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466535) (lf 9297942734051098345516) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441811996) (lf 93468420816916) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889558109) (lf 6051252716781923729434) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 11476983971) (lf 1135023663659057236) (lf 11476983971) (lf 11476983971)) (node (lf 68723570810925) (lf 9371954901322555981888) (lf 68723570810925) (lf 68723570810925)) (node (lf 17248821409) (lf 130854501072956) (lf 17248821409) (lf 17248821409)) (node (lf 70926621089857) (lf 8707709969688055742500) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1215997190170861574) (lf 3359031) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 33538124849165) (lf 9150666008041444212760) (lf 33538124849165) (lf 33538124849165)) (node (lf 15369674885) (lf 806237801183264780) (lf 15369674885) (lf 15369674885)) (node (lf 1957999) (lf 8117360102938608271372) (lf 1957999) (lf 1957999))) (node (node (lf 10404224882845128286226) (lf 3539325) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11879702701) (lf 8265006123018195828766) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721031) (lf 135802303217724) (lf 52232775721031) (lf 52232775721031)) (node (lf 1728691) (lf 140746079010830) (lf 1728691) (lf 1728691))) (node (node (lf 52231030431759) (lf 783720902490964012) (lf 52231030431759) (lf 52231030431759)) (node (lf 3825541145) (lf 9150539918246993887276) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 10335485978) (lf 1826911) (lf 1826911)) (node (lf 141304224719037) (lf 6936768489915630878746) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125906229502117) (lf 1080990363735162982) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557138605) (lf 9150620998433449492552) (lf 106115557138605) (lf 106115557138605)) (node (lf 16443547813) (lf 140752253354076) (lf 16443547813) (lf 16443547813)) (node (lf 141304224751841) (lf 846770194340085802) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 29139004497941) (lf 3522881) (lf 29139004497941) (lf 29139004497941)) (node (lf 130304007577741) (lf 8412471988117571960860) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646791) (lf 98418102239246) (lf 1646791) (lf 1646791)) (node (lf 9372026984762366017742) (lf 8781641047976964751372) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 18143888236557) (lf 1008889888743620632) (lf 18143888236557) (lf 18143888236557)) (node (lf 434227) (lf 9297942731852075089960) (lf 434227) (lf 434227)) (node (lf 53332287348809) (lf 9395355660) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443547829) (lf 720657310145576980) (lf 16443547829) (lf 16443547829))) (node (node (lf 35736342749209) (lf 963865987097739310) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064422427) (lf 9150611976940543574062) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245099679) (lf 140748226822176) (lf 122610245099679) (lf 122610245099679)) (node (lf 115457138711704186634747966) (lf 8781650062872800903194) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11745419399) (lf 8264843990133075312664) (lf 11745419399) (lf 11745419399)) (node (lf 1564735) (lf 9298276029010826690656) (lf 1564735) (lf 1564735)) (node (lf 7584145481) (lf 6493920523659648335884) (lf 7584145481) (lf 7584145481)) (node (lf 3318163) (lf 891809489148756016) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p30833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1004203893110ba25128aac87722a7238c470515182ee44ea58ac7091629453e42d89a88e371c241ba871aa29b0574070514b868a11528a4c71d2121451e0d48452a28b1f0c3dd899b0ca2267a8a1c76d0ab145062098455067205aa89fc0b7227b12d4278513b808a019a89cc41d056644de1a4816aa26b221c4658816a267016400380e0a263206c02e512f9d460a5c7ae50e38092438a896c87f1102237a895c8d310b1434637886f321a144a6040831690cf238c4335127830623c2892c17f031224ea891c9d10312241a890c401080625ea88fc1f70566447619a8210a22b10741594e35a22a25da6f7c047008a38d4708815d1bdd446e024804707ae429a88cc10d1aa5445e20e90f0a22b25943d48972a227077432b511190f210c2171c41105c5443e49187a5124d215e70680ff1ded20064008857062d0b8e0fb82e3056544363de8922a2171c2438d51098e124182883c9e113d21eac4e750f183ee0aca874c41f0d0542ee85d89cd13c21f044d350bba17643a43de89a2a1d31efc3e089cca1bf012402290dea1cb247448a87c1124542468729090a18b43a43de87a713c942ce86290b313c9439687290f0a20b048470f4205840a0d3a87bc91d0f662492779c7b513113a363d8897090bb106c87b4805900a217218bc2ff062d3a2e385872b0f21382602380451d1a3a2c70480ff1de53a2e023815702aa3a2a447c8db111d440e48a87bf12413c0e2a881ad1e05440603f892ea1870c141f183650df60ca2781c047008a430a773c047008a006c0088099013a0fbc0a54e8d808e3a34781815d1dcd43fe87f87b50f62269a87fc9e30f7e26aa87ec17702fe43e44a150fb88aa0cdc15950f9808e15ec0b650f78092011c1838737073143d649287b1124143ce05380a51271271e05380a5138e072c4a150f1935a1f044e950ef90f6234646988d0a1db43b44e9879d13a143b63d987a713d5081600e80170ce219dc10250eb8dee1dca874c9cd0f4a274a873c18112650cb6182832ca1cb1e9c3d489a2a1c719dc15b50d78092011c18390d6a1c31cac3b850dd860a0d941944803a1ba200a86fc651051d43763de87a70f8226b44b289a70e5619443b8489187c60fb44b287c112d9216e40189d10f6a268a401c7b30f8226aa265c96d0f6625d20b8c85b10062244265416d82da0d140b850db821238420e5c42103953bb6776810d1e414366402887e9053234c41450d7881e0e420e5c047016e072a86ac7090dea434e1b5871aa1a3004423350cf8b8617c2866c8792197236c42b50c98e6e1e52403c80710be0cc282fc33120be2092863c1191dcd43163e187ab1359430e1f4814aa1831cac37050bf8dfe0caa85ec72b0ede09f43b950bb93521f0c4e750b9a1721ee43cf89aca17326ac3d689ea92c3043407f8f009057200c41541cb8b0605d20e3c1cb0392071c4c741cb92de072c4b050b7860a0c9a195c30506553f760248045003a00440f481e707da0a3a4aec95d129a1eec4a94e398092011471c90b71fba098c72450b78492092c7314fd593ce27a43d189a89f5309947ea438586020e1271cc049008a3eec71c82511f5142d63dd89e6a1671ebc4d350b18e561e4a857c26304923682856c049008a341c6c082511b1d0ae60088464856f0adc1a182b8a157189c854c049037608d2510ca290a1a288231cca2314aa18e45284823918a208a3bcc52701e51dd63bc86c70ee9429e1838731072d429638780af096a13ba851c7090de24222850c6d50bc1427e1838390a1371c2484d495b8df21dda4a8c95312b614344a8509d880610e4198905f10ed2c463848b1088af1c340fe85cb0bdd036636386d709b5034606c833901a1114e22b833508a5426e1ba86f30e3d42665df8bfd0f7e3002607c3350686085245bcbc1181e1e8c60847ff826e13542ab437386e6085a383c7ff116d138e38384e2a12f0dc43905095805e1192849c70906ea1c82848c9e9139e1ebc4d4421984320d143cb466f8e1e19bc24684bb0afa1cd427783450f29423e1b9908d815e035a845c7870b661a14243858484331c2c27786d70f2107e60fc85f28427084c19b8218a1130dd438f5087815602a42c38b1789120082524d0871492293c27b8a56962b1bcc38c4b1386ee1c82588c3770e3d2c3e5878b17163a13dc5894b0f961e2c5427d8b10961f14042868b0ea10f291452584fb148d2916280850d1489255e301861b12ad421610085c30bdd420e3788718a103253c30289b2a0ff0b5c83ec80b11ae213a83dc8d51089211e15586828ff71fec4238222a0f30d94228507782a641d601e8058a0e712dc370484b8ffe212a838c01d0932188424648439152210a837c6a10c42195a836c8d7108d41ae01e90698536016a833c05b20a7414c42350658a5a1232831c29904454186377871c9193236c464488391aa220a82fc8e310bd417642288d51011416e01e805aa0971084395904aa0b32024409c8d51025415e46a882ea0ab20c4829c8d7102921064658840a0a314dc375874aa09f16a443e88ad915e22b2826c401060208741cf8384a0971c2c2bd87cd0f29412620d87370729411e1b99045815e0352821c36f035e035a2fac5f51816183459545f58bea17ec596504183f217ba81fc053052540f605784ee976728e45d9850f177540ee1a9839d0865) (ReplayFast.packedGroup 6 0x124631871d0f3610ec2ca89331286455c4a0843710ee238c47087110fce1f5c49f89450e0a1c943bf865f0cc645ba388cc630b2a250c07d84890ab224ec29d8daa8b2b10ec38e8c63122216541dd80fb0812122424280db18d21564388858b13251c46385885d07ee2674192871e88771c74631859508121c4442c843b1266036c634874f1329216638e8c630b2a10244a180db18d2267c3a7c85d0fe510ee38e879b07760e6c8a8835d087621fc44088df10f6234c42c871118c6244403e859508121b9418b874f10ba1fcc634892f128a0c841e9872512561d2431a8e3898d345440228c691d4a38b40ae85af1f2d31a62db85bd1327264c0868ecd02ba40324c9c0451be60574730474f8e3a1e6c63189110b2a0eec1cd80fb08124544022804907f20fdc190828d0c6a1d3c3a48535021a14ec3938e2d1be6265c498815d0b6e398238ecc630b2a10246d9871d1326036c4d6885d132a319e4cf87b5133926b67ea8cd513561e744d6471d92220eec07d801100361c2438e83250de6027a631c3bb1222102407d804522a216546348e2d1e323d046318421068e0c94633871f0812067c3f94c6788120eec07d8c63122201148a8859518d238b478c8f4108420d1c192815118cd33563d487b513d5318e1dd8911081203ec02291510b2a31a47168f191e820c940a88c631b66442c7644cd3a1fe26a44f387b913c1333626886e098c701241dd8911081203ec02291510b2a31a47168f191e820c8463183f9051a011c0ba86ab069a0c9438f85bf0ff1318e0248f19008e05d41a482b3008a45442ca8c691c5a244406580a30776102407d8f410642122c242885d07a6318c34286591c7225dc4b8895f0cc642e46698e6498c7102407d83bb122201148a8859518d238b478c8f41008e21740ba834d064a05446318c679b66442c666914898c7102407d83bb122201148a8859518d238b478c8f410092011c1e9817501960d2415980a306421e6c6698c6718c637cc7248f550d5638e2669d151009204347668cd51fb2334c7dc82491eab259447a895f06b63d3614e909c9e83011c008801b07ee025c20c80cb02e93c6602291510b2a31a47168911077603ec20480470092059c78c86cd0d8e0c941cc83f69e3301148a8859518d238b448883bb01f610240088049003606640cf809706423c4c42d8db30ff21fcc42e83f90d560a32789c7090e3d3b26666885ba29e216c85a89ce9c5b38b40868f9498d303ec24485590b5a122407d8559008e067c0b649118b2a03ec2049151091201144888e2d18d237cc6ff81091cbe15642ad85b10b7a39846d9815d1d92333277dc339066a05d2764c0470de61c7419c833506d605d41bb9100999b067c4c9c93312861ed44a049118b2a03ec8a88489021a041478b885f1df523362d885588b2b03ec02380451c2e16542488f628b2b011c8a88f410912217a1ddc0fb22a2122402383bb1e82165442fc5bb0ab10eee8a88045077638b40858f90887b10641c843bb808a217c07d84890ab216c48ba8409033e10f40858df31cc2057449983bb128510f624485590362067c2de8db30b62156c204801100363b246668ffb1e26057404b84d71266250c3da90d3128110262448045227606cc0d48559087a10242ca885f90be043c0868e5890bf397c0858ff88b2b011c0228f5e881310f486b913b033a06bc0d481b30092247449288ef1212244c0528301081216546d9843f089224443ea89230e061b941b185190e2e2334471885f066207bc159890f03e6085c4854911921224742448047090a01242c589270aca3fec7b2837f1fb51656492879b22e2439c1b88441882a113a21ed13b036612240d48559035e004400d8447088236cc21e891d124a43dc477892322161bcc37a80991232244429b80811e2d10f621e913b088e36cc0d98489035215640ce81af008e16544c9859f0a76250c4cf80db1ec1264e02380450022012400d8e5f1ec63f640828f17012e0c841ef8fb90492258c06d892a8b2b011c02280110092006c49d899701b63d5470b8f63023e3bac04b832107be3d34124896c887b44ec2238db3087a11040d98489035215640ce81af008e0044242804900360c1c42e83990796162c87686cf0d8e025c8bc917b13a2249448389930b2a01fc78c517b9b66439c29d871d139d45e602380451d9a397c7b1900d1e2e05740828908a2ef0dfc0858912a2eb04140838e58a20344044785167a2ce24b2171c04905c545ce8718986a2e343dc49150978e12425a8b7c2b7125945b635082b69ebf3d7c70b81231ec50f061e08913075a24321e0c3af0782258a8b5c2b3040219fa8b4c4c30aa9459e495821d1261459624484850b1644942c248bb91ae22ea89cc047009244e28b1cfd704a2401a891d123135541861bb9060a24f01247eb8ecb05424022892c047082602dc0b550e7923a1e8449349a3a1ce268c89288fea1cf439c89388faa1cf062487347d9882a1f6422a5087803a004400b8485015e421a8b0c79d0f6227924f4c9e90f3e27828afc5dd0cb543ee024841121f50e1e18083868e431c24390515d808e456e19c833502d545060239140a2b31bd458847d7a2ae1e6c022804910ba1f5c3e98931127e250439383a306ba1b94219887f1102237c3a486170c1218d431d8929127a24ac0ed828ca2af)) (q (ReplayFast.packedGroup 6 0x1b84312848ca3fb0d1485851fb80e613028fcc5dd232147de23780a1a26a416a04dc0a10026026a8fac5d30bb211648ca855b23e7191c24651f18a5e1b828e7c767239d47be08291aaa393188413d91c8a3db057402c51eb914615aa8f4d07f009946ee13791baa3cf002423751e58ec2195282ec027036e013482e9062800b0a5c8e98815101641b4002804ca3c7202402651e186ce1c0419451df8d161cf432a51dd806a17742335059a0b201328edc7f90fee47663958798a3af106c39b8798a3ab170c2f751d3852e416a8e8c7c90ee5473e8ca848ca39b12d427751cb8c4247263518656a37700d42ee84670c4e06ec8de81eb03ce0d9c8dd51c7837608e28e2c4172311470e2b591c1914e22228dfc0ed0a5e14c411c81c10dc146f62ec865b0df2119a8ddc095065146e637c8772a36f148424d88daa36b00ac04f4005800a088a8d9c7870b0946c639d8394a35f02c405a8020a35b20cc40c8058a35701ac07051a9836e088a10fc21f00b5469e24f9064a0cf1bf42f04a45852e419c52251a5890e19fa8d1c2a1044521b643688e8a34300cc2334fd5824a3f528cfc5d70bbe1b8218fc031063d458603580e4a293179423750f788de199c845c8c71115420603880f2a07700cc26a8466a01b032c066834e9fb7127423b4fd580e202627cac5230a4a175c3704e2d8002016a488c62d10c2244411b4a45852e08924f4c15d229a001c02c49618012017a4abc49f201919d63cd91488cdf19d433748038f36200a476c79b2215238624f908a91b701242c648d9893e3f5246bc49f11c1235624f8fda91a745844f448cb820a258210cc70b0431231628c8a448f03255c840438386020e0a38bc7030e2d1c1638287808eff1c143bf431385fe0c4a18ac2ff06290c6617f8318917b100481d48af860e3e52440c04921ed21d624f8e2c90db2204436482d910220b23fec8d30ff920de43a8836903b21d440e483f91ae20fa44ac8af112922d646d88d890d3236c43448a9915223b2439c8a910e522664628898801b232c00648a1919622d244bc8cb112d221e465888690cb235445e486391aa2282198c86506611ff64318330801b1ff400650cf808e05b2830c70920c11c4620687108e9f12f43a750b18e1642c2844c70d219d1de6023877896271c2458950838e12420a842c70921114106386908483f31c340fc40f5808e03d2078c04701e103de02380f681f3011c07c4239809208e2119c04904651e46385879087330c1c1cc4397860e0e5a3ccc70b0f311e4e385879287270c1c1c94237809208da11dc049047508d6024823481e7011c0794055808a015238cc7090e311e5e385879680f70c2c03d4329860a0ca22f8c70d0be117b638685eca07b1c3482045ef8e1a17ba2f9c70d0be5070e18481c29ff31c3c81e44ed8e1e13b227ac70f09e913be38784ee89e71c3c279492f80923fe2369c6d3125d455e2029156a15709bc85548c39186229e46288a6a33b011c00f822f01ed42a613390a8863f0d3c066831f012d466e01a84d30bbe119a8ccc49d09194656292919498d312042ab48c79152231a464c77d0cd121860248c688c3b179430e46c38dee1dc20f6c3310d86232443041e583da00540f25197896e14ca8cac5230dc1464e42588348eef1fd43bb87f69063235c4184ff98c5e3fe27b5cf6b01fa3c927a1cf431c5e38640818e689e873d0c07f81191ed13d0e7ce810d1e85202e46b880a83b7076c1095191806a1192824c3072091463e29085569e33012478c4e7da31e39f40878e20a31f042c0918f78a31b1cd41c851878826461c0b94395860e10641ca518ba316045c080811b1c3d462e8c58123021e38428c5ce3302163d1a89ec70f227946261838394a30f0ce422644f18e1e13c28c2c42905b1460e022826d037608e28c0c4b50dc12d6e5ad8ab6a2ff18b4342517d805604ac038809ea2f702ac20e816aa2f316440c74bad896212b45d6481f91ae207a8bac3450899453e8a78554a2df134c26690c8a29f134c89fc4cd21a54406387913ea1ff161438780b709e1208646588209127234c44950f78c5e1232873c6310c5e1b82870c1c1004120be41788d51071233629088cca1a71234864c62b0c521b8285ccb4f00a62a8a85ac429031d40362908e2d21c2162a7fdc04709193fe60e0823a91c316dc4704fdb8f1e162a7eac6a51f731e1c34247778dde1dda7cbc045005a09b402a4f958e620e4a7c8c62d04da42a27b2c1bb03c53d7e26a80989eab0db42274f41805a06ec13681e290e32314438483d918a20f2422c84511aa213244ec8d711393c66316848c9d4b14842c54e2d8a421e1c7164e658a4238b62d7858a9be71be43b84cd5808e01c43bc4c698c5a08ea5adc05316b5318e387870b0b1d264e387870b0b0924be19f86dd0bdd20ce4628832922306ec14948e38d4e1a12470c7870b1521fe1858309004121663fc86770fe5214e45488528faf00cc26a84628b1b189c24645898b1a12042c447958906121c2c3474f816613ba38fc70b083643221c8c70b0f290c9e1ed87310ee1075618383d306520c9c1c8803103aa1c7603880208e231c94382879f0cc61dfa2cac305011e0da4194443d808e0124183843c887704ec09a84da87770114008801b01f60eec488843b063a025c066806688770eec1cd840922a2) (ReplayFast.packedGroup 6 0x28ee290852700a23bec2438015147608e452191b0947700540288527147609a415592d49477014429085271df628ec521c4470eca157435287f90de63c4a51dc02f14761a9495b930a9477117498444ff89fe28ec5258a3d0a02290a525c5090a062f5251dc4ff179a28ec28c8bce89ff13fc5f88a4b0a2a293a5f8c51b0a2e2fc227fc4ff0a0a141c52b5315868e10745ed5313858e07cc84e53118ff21fd47898789067205d2987c4870d3e195466787f924de2f661998f12949300f402f40519492157426980508c17182c5ec530d8416363a8a6c25d04ae096c71d5055890e1a7c32a405194920144243869f19ce1952565c60515952f7e30b860117bd17fe2ff86150c322caa667c487090229ce386870b0cfd014635280508fd300f46d340bb890e015400a8238807f00fc23c4051836a29cc3f48a490a4e149422392e7089610fc224848709021fbc341870b055e014405d8239199e339c2e69195060a00d410b81e899cf157422c9308999f06d4223844b00c20a4a64dc48906820786021887e80a31fa43f7870b0a4e149422392e70896148c29084870912326c27a8341017202cc8ca81c10472173401081e100a1326e3f487ef0e1615742918521090e120427783410172465423c81c108b21732028c05105251fa624384810faa1fa433f4a73836a111c22485270a4a4b9c5248a72992701ac5f24a738e1a2f6c7898a72990b01ac0838be497cf0b64955905a97cb485c82a914c97b721844978309232929ce33e86730fdd29260da85270a4a111c973844b0a42121c24087610a8e1d743f087cf0fc619fc386930d17b6179c8ca8305013623146768cdb199e339c64d8c8519261a640ae810714e5231652488c517ca140c27e8bea97cb2f9c2878bf0918b144c462850917c902ee244801f0032005405d92f28c174c3c98886190c162c9a988d30f165a184c604530f8c2a186c3078b2497b706d42a3844708961d843ae87e3090e12043e7867f0d0a0abc21f8449211206d4293852525ce4c3438685f10dba0d3c987846697b34c445ed8bd90c222f825edc60d0c2e2f6a988cb0b161a1824583530f8026003c05d530d8e1a148c2908487091213bc1a080b9016646540e0823900420144985c03505254c2624c86a509654c1e0a88586a50b111c0da446f807a11ba4b0c245052e0b64427884d20da204c4b09284a60b121c077823aa6071df42b6530189be11b601e846ca5ff14b40b18586a5fb00bc23152fb8c4e08e297cc7970f220cd4363910aa5ef031c2d4882d11614bd60de84150f26113c17482fb05ea1a0c2e181e6a5e7008443f81fb069d1cbe0528181018d1cb6396872f09191036206877ea5e30a6411252ef8fee1fd43779084a5db18b485452eb8e561f343b752e98e520e1a973c40f23114b96392877ea2531bac1ad83b522514b8e3e5841f0cee42c2970c6fb0e6246248538335082e42ac85b4405880a10d22cac6fb0b292f5e5eb8b0d161217dc5834bd7a5c218443028bd6a5c32f7c2fd8bdaa5bf1014877c7b506ba1c5c8778434a5bb188432c52db8e560e4296cc52125af127c24652d5a362218293cc73104711e5624187950b0a10843c95081a4f24202969c0f301ee156c968c419115d4b3e3c387f6a59b121c32b52cb82524b262938556a58f121c2ab52c58b5e46ca961c02b027e0152960c4d919994afe29692bd825642028d9c49f23654aee09281632101483e32e86570e5a483a95cc2631fc54ade3b085bd0ab2121c32a52b58c4a188c26992b3899a1b82958c7610aa94abe0db81d0a55b0b5c02e92ab90262132954c5af0ab14a9e14b881320f641a40049284a54b126c23c52a38a5a05ca522c2451489496e92d848ca5431884342529f899a13ba94ec3930e72123294dc8dd0e914a663989188a52f170c37052958a5618c424652938a5614a493752918a561232947c59b02ae00f426f856b11564a3640e9238a5171274869528985360172943c29704414a161228222a34f18b48d35283852e088a940c37b044d49fe150905aa35b054c01e806b235949f62ac85570df21cb4370473780d6494a20dc73708361e4a93dc15101c149e620c80f6a4ef218c2b55275896a136a921c1570b2e490a939c48d24e314c4297926f8ba61764370526d8cce49ae463881aa3d720c48f55269a47e0172933c0b709e5499637b85e0a4c7133c908526189fa063225ec4bd09e1497e096925d80e203da92dc0f70e720e4a92cc5210aa9139e27384c0a4af01cc27284c0a4ab1484246525382aa0382928d2110919493e20d8737072549360a980e1105e06328d6d1ad01c1492e86491a6a4930a849039247a0a60172922c1570b36490e91c9241831a48fe41e8818a47b054c02c523b80d6021291cc15700b148de0dd826703cd48d63b384d70ab548ce31091a7808e469a918c15300ad48be023849b091948b60e085cca45747ec37051c98bba4722914c5dd2075489e1b480d6a44b00bc02a5223852e016a910c285005a015290fc621233148761b5910aa437137c2355219854e08d290bc15d00b9485604b87010131484e2de855888d7179423552118c4a483e31186e0a41b025c04c8701216d482e37f832ca41311bc14a85e30d05481e12491a2a40b2214124906d2345480e02385270919480626f846ca34706dc8d151ffa32a))) (q (q (ReplayFast.packedGroup 6 0x14842d792b08193148446d40c181920cbc060435586ae1c5a117c1312591008e01187671ba507960cc858680471d9c3b580231b7905be03280d0804708bc0118bf1170e1bec3b386f90dee1bbc0b781e5076e0c64721830f0e262e5a0f2c5a500ca0c6471b416f80fa0474543816f05e20bd40f28a2f0b4a28cc187825f06aa292a517c07d145e0c3c6c74a87823a01f45438a2f07622a3c5f58ac501020a4c52b4a8f8f7e2a3c2898b4705262a441798ac2951f2d741798be8945f2e4c54f8b970a260a4c5174a87885a1f0c3e083b714660c3c12f8b4d05e62e72519c0651f1105be03e816f05260ac65578a33156105be5d9816f17162ec40408a348527068c068422f845e1dac37b86f90ece2fc40118dbd05260ac408383190aae149c71142938ed61bdc37c876700462e1c37d875d228e466c6de83191cc6390c149842b061e094c5a242b18ed61bdc37c8767004636f437d919b0632398c7218293061e094c543422f8ed61bdc37c876717e2008c5c386fb0eba1bbc6de811d009636bc1db842b04b2363c149822f061e451c5a2422f809608bc14982b1151d0d560d780d082e30bd47aa4023970e1d9c37c86f70ed61bbc011835502e12a4e08589e89467143455a4355a076012c79183b71e16097c78580651e360a4c10582131e5a1c4c57841718ece1be437b8171063300bc2334171a076382a011c6f70ece2e1c0118e490b4a40ec796416f8a32143451940238ece1bdc3b58aad0dde1dac3ae86f70df21d9c37d8b8717e205bc01186e30a6a2a4c7828b6108a62e2c5dd8bb106aa144c0b88319038a3c3481f8b5682e31b8c0b84b618dde1dac37b8767170e2fc43ae8f0516c22d0c1768bbb176e18445814b618dde1bdc3b386fb170e2fc40b78f0516c240ec77a825f1e16079417a82f917762edc3048bb89deb3bd47054f0d971607345db4b6196ae2d945b082f50c222bb2782c42d1c9340ec7824a9394a2295c5178a93146a39243df83b1168f29541798a229527451c17a86111431008e07d80bd155a2d1c098812d1e0a382c21681931076202c1db84671e16008c5494b47968e40ec0a24ef5827e3532556d03b1e4505be5f88b870ece1be437b875d0ed6155c81d816e951b2ab45a18a8c9c9310b47244e6b882a0dba0b7cf051e4610b429085271e6e3bd42ce810102aa2ac4538841302de0ce42284e4988563e625f8c6f90dee12b423049f5861e27d21b7c36f08a12f7e05784f097b70d1419a80d6970f1d9c3ae8de8968f013c2334b4385e2114a584c11d1527097c026409b8282026a545c54d0df21dba51dc14300a9244627892a509dd0ef68cf83b7806a119a1d5c3b7077a0eac5c3437786ee238c543839d1515238e1bb83a1074e2d120d2c265034919c65ef8b0d0bfa2c221fcc24d04ca3d6a1d9cf2304a23c321bbca8916860ecc5a740b186ee39ac058437786ee04e472c824f1c910dde1178e6285632a442868a9283b3098c1288faa834b093412f8fb0827309447d4407b81260fe2028c13900a2116c984405182721354269854706ee014403d8859089203541a68bcf056101ee82a813909a60ddc2a384d50a42014485285230a4a149c2438489090228ec5ed8bcf232a2fc4158844701aa01ec3fc87f3066e0084338922d08b211d4021413983b2157409c81a483b301840ec42b1891202a605680a90041076682a875d0ec233ac29185250a4e121c24081d908ce24448cf86a5199d07663ae87610a4a149c2438481002a00d40ec870d05622f6c11a904911c60a4a158c2ab05620a4c8c48238922317840e085c303b3244433f868320920762488c6a70f960a4c3448239056246220d2cceb06ee014429285270aba2d1c5f881a50ff2216434f8910a0ab014419f833306824c2423f80d50066326a7ddc493182d3bee182830b236933ae09d87650ab90dde1bb8b1100a10dde02883770eba1bcc378855d20aa04ec09b813919d539ae12e822e99d7149429384872336119c00a80d5068a462443081d984720aac14940518a4e121c02885490276152c09c81d90d4a01940d487f90fea1bc4824905523360a4c11c801508cd27a682b881313d12fc682492e70fe52d1e22586a70ff1293e34f92dc949728742878b4683b3149c028813b026e04e42a485211496293c1558bf103b2152c291852503524c3a64ad21717ca20540018c87901601325f8c70f0e12231464f8c8719be33446398c9519d6057412c8833804a20ca5ecc03d1a1d07665258a4f0556014409c813b090e2f3c11c829303b214942a58523035221645ec919e979b02cc01041d99496293c1558051027204ec2438bcf04720a4c2a58137179a15240ec803503d107660ec8466979f0c240e09194979b4374194836b10b1293e51d8bda9497149c29280510276152c824918925ce1fcc521c3351e2520ce8f781051066203c0264a3b890e12041fec70d0e161a221fcc701065508be1178ffd04be3eea117c25904aa3efa058d14d1cd6094c721405180a2149c290848914760fe40588419045e46bc0ba40b187f228ec02883fd0a4e1484244931502ea0d3405a80b117b608a401043f9947601442938521090e0fe48d88239046e0c240e082b102ea0d348ca83fd8eba134c2ae43f98a4e148424484470eca0ff41fc855d060a1c0420c8175069a02d405890e12329) (ReplayFast.packedGroup 6 0xcb299ac5cf00221c04233533386d61bd485b5331838a122c0248045052201344088843061a074c2e7828905e6195437d832d039e0044992932e83db07b401c905f018907b6006806d00de07b2997c60d12414cb62a68098973b0dfc0268b9d10214cae1f783ed12194ca61f6855aa64f0fac1ea8962a64b025423344cb899625ca991c48b0d56208a438c10b06fe01341e38871101d440e8818922a643077432d531f89263fb298ec48b008a01241b381d705120a4485b82ef0dfe1bec32a531b81ba016298cc493202d4c5e14b8f4ca62b1c0404a90dca61f011c0d3530ba6163d140868fa0a61703fc08c8f6ea5bf3e1c7b380ff1f353e1e08581171e890f2e1e590d693a3274407f81051dfd274677781111e891f5602380491e1e04147ab453d8faa274429e89b89dbf122c76dc6ad10471d8c32c473f9242242c30c8916864b09241268f5106423d9a0b7c36902de02ac41180d682df05bc047809309120114024930b0e7e0c947278df502a6242408081031cce39cc190855b1c7e1db41f68e77049624aa192c73f10464c2c987816f011e0da496a80ff2562242475385ad0b663b6c76f8f87124a1d1476983250642442c758892304921ed498c4f8782de023c88d891306fe3b4c19083ed262a3ac239fc82326164c3c0b7808f0126122402280491c623e3439f810b021a3e6c7d083210b5a156c7c38ea707da0924495473f8092208c7c680451c624c2c987816f011e0da44848ea70b5a16cc7d08fa7262e24943a2873f1f360c94190910b1f0e248c12492df263324341ef8914a62f01247c680451c6205bc0479316a61f05bc0478093091201140248557261e38c47c68fa1021a24743ea9317a236244c1bf8f9b06420fb47c3931584922432987c4890aae01149878df51ce6054c0818908a61f12242ab848501fe4ac448e89091db6060c2d187d51d4e24549878edea617208c0b7808f012612240238045090a38747a2930b0aae3dbc08c891d1212165c0c185a30faa3dc448a8f77261f1f3c2c5530b808e3a6c0228e1d10463d140248f5702de023c9858f67049a045c484890d02ae3dc42d98f77168610b448a530b808e011470e81a70092011c7ab80451c3a05bc1908f510492208c7a28e9b011e024c24485ad0ab63dc41f6815712553afe0248ebf02ba3faa983c249049a4c1c1908ed302ba4052983ceb102ba3f1a8d5d0131fd20c84822c2491f893c5624485bb0aad208e0b780650912023c04981b10aae01144118e5d0922400a411c16f0912023c04981b10aae011402488231c9e3b762488fe8904701144118d109d97244c4878e8f882e427a411c16f00ca122404780930362155c41181af0486373c1b4810d123a24548d587d50df60fb486f90b71242075c169890a9047011c0228e1d034f12447b7416f86d2011c02480d102de3a6c7ab81a70362019482280d5210e3d841a283491ee20a5c159897f125a158c4c041a7833203420b7c0d1034e02f4186804902de3a3c75f802500d604140418823101e019402682431d9505be1b4816f068a03520b7c36902de0352149c105021a3ca20b7c0d10526069c0248349015605bc1598edd1212243c0ae81b1210e401414b8fea9dbb02ac0248105021a3c3c78a8f29052e3b74496815d1e554b560248f8d1d7e4ac607f815312114a9614b890e9f47435442d4edd8b5a421a753cfa31d4e055476e4fa382ba054c7d1493984ba3fb20d3c0d1034e01140238e1d1c0a0da4244893901f6042473985bb0ab2446c86183ed0eca442473d90bb21224b8c8b3908701a9459e02280471c3a37d40248e4f1cea4b6c0ae842122cd24e602280471c3a37d40d189390b6a066c73a815d121124e60d18045008e38746fa8369091212140cc90451212161c94641a7808a011c70e80491c9e38141b483291cce1b1c1bf8107072e244c0a281a712720532946c15d1ce949a60ca88d6a4131db432c51c7912225ca8dac2972446017400480db044146ae0d1890ca28712242d8813b228526fe12180049273023c244836902760ca42ca87010aa91b9e491891f0dce24544928913080243ba3eac7d50a7214ec4df47d5923214dc49245618ac2159449c444186e21f54220514d85b241f40264e2d9c5a0132870c78b02ce162a461d06b007a44d48a4466b8cd6230c2b44bb7976e15aa852c81d1155415602e92ab05b140fe0a18f0a9f6306dc8314fa9a08211e27ccc76b0dc13d5629084971ea93cde29381331e6d01b603680a501c13d562d6858a9e6f0e2c07a4f23a5560b5a785c02d1e153c6e86492d89e1b0a5c16b4f0b85020152782c4dd0ad53bd607e91aa9cc704f402a47fb836e0b5c3fd884e8cd319a402d4e49802603da711c37f044d382e01e91488cd3206c46386688033006422b847897e31df46004beb8bda17cc36a892f11020d0c296918897d3170c2f64bb79156207402c4bb3a47216743be81571032229c2b64bb181f2007c1194b9d9096089a5cbc37f021e03925c9c15324d2063a03ac07502c203ca54fc2830c4e2a7a5c3c5db0baa1b825b0c38b046d2d3613791c6968f00f440988832412016a5a2d301007a4a344464aaf88fe1182556c883102600f4236805909ba4c1a54fc1bb071608e2548c15312c12a3e0dd8232950f11fc2314a4b8b661aac2594a338cb628be37c84da865f)) (q (ReplayFast.packedGroup 6 0x1be486835b1a5a0134404806d1026415c0348009001603840a98303009201bc0d5896d018e073c21a843906fe4a94834900b1fdd073e181800910f61ff410f8cc4818f1e6c3dd87c112ea25cc37d921c80df0d6c02280491f1a32a43fe887b00ce0dfc15f843080d30134406880920ae204c696816f039e109447a890d00de0e6c99583e1264e25d44b2830108021c9c1ad806900da0e04003803d00760cc418d8323018e054c93d892a818f25941ad80c7104a20ac403887d0e0610d44768972866301b44f4835b008e32cc99c88070662209444a80c709c6054c0c4896b125615dc4b64381a64e34b498d800c86fb3eb41908f0e80d30c041cd8d2d008e01247ab8c9d070e3d4443583211dde037400680690ffa0a7402d40dd807200ec3fe406f884a24340b788f5009a34b41868047008a0df406e8145029602544b4838100de3d9c7a284c9085a05fc0c48f77125625b42d7816c8993011c7a2880f107a20444398d2d061a12241e4873d0aaa16440c781570b5a3dc2037c04d101201b4037438186be0d8c4a3897303db1bd4842406da0ae01b2037c04d1022212c0f68047121a01140a58535028a01f403780c4853f104c22841ed853e0e04110406f904e223c412804d1012415c409880d00de1ad435c86eb100e21c414e803b24623e6a037c4c90d7e1aec35e86c100de07b401d800c81bb0df4212890d02de23d4026880920ae204c6968177035206ac0ca896512da24ac8ab835b014a03743dd8b9d13d2031c416882b116221f42d3843508722e5c0039222973b204442580471ece0e8c11340dd82de23d41ad8177101a34b4186804712ea446c4b18d5f0602029443880dd19ba3f2a1bec425121a05bc47a804d101a20246968047009233146618f571fbe27a47f58b9d12ca0d6c7ba896306fa0e8c4ba8f9302ee065449580a501ba3f2e8ef800c9f27011c02280491f1a052c0c4855112d93dd602480471eae1224242885d087a162c49581ab02a63e325cec0491fbe011c7ab880f107a20444398d2d061a1224022842303524c541e48f8d02961cf40a991790aa91096026881110e634b4186848b008a01247e5842508460bc41ef828903be2e747ef8fd70792451439e829b0caa3fbc34f914708a63fc486a81b322e12e76696804d039e3f2c21283df200a0bc418690fd08123fdc39e8870884b3f2c0e7804d1022212c6968049084a0a0c13e8fad25063eda4d4d05f018d109621289151f96073c024931d121626a47ef8fad04f63f5c21582c705a63fc448789210d3e0ada4d4cd2d009a073c7e5900521fa2e747de827b1fed10967e581cf009a20444258d2d00920fac7ba9005084a3eb47118fbc884b0fac98e880910262044696816f061a01240ef827b1f2633146618fdf1fae26a48a28427085210948058f8d056e3fbc0ca88f7125a41a405291df818e00ec82f514590e6214c24582d923be0f224d4cd2d00920a6c7f7900b129a269416489a70d3e435430889a8a0171224024842908563e349348ff09f270fac4088873109634b41868489090a43f48a88f931fee06540d5837f0b160f0c110885d224e265c46b9145201543f6408884b25054016408884b008e01247ab8f5104f64a0c7b04f7587d620444258853101234b4023804921fa4ce40ef827b26621a2c8028f571ec2418c14b8f7505b21a7c2158f76a00b2044425880913d24a947f5928720094ce67a889e91f8d4cc60238d2d10120fac87e881110e6212c186848b0092195439e9331078e0a5495282231ead4cc640888730916195439e830d008e34b440490fd0792446c98e804926824a947ab8f5104f63d8414b894905a62612952c9e906fe3faa87ecf6713d240527e5c045002201247e58291051e4c740ef82f105be0bcc95290fd2662119a992c047032a05b2940c177219e268a87ec485091634b4026881110964a9498f933b0d0a4a040b78489008e0114992933d02ee051404a855521f24cfc819934321fa4ce44d553439202240c31b8906a1fb05dc87c90fd02fe24fc31b893ca67f265447c817f12614cf6026880d10420c3499f933d2683266c4a5860d13314cfe24480471e8a06ac09b85550e020ca41b58cd30ff23dda99ec48906fe3e6c0d581370aaa3c7c261806b01114cee023822704460a8480c837f1ee94c96023804500224c940a65339934a26544d3863720654cde1b58328a63f012498f5331812a154c06c895aa65f0dac78952a592164cbc48f5033808e012480b8fed06fe3dca7e5c1cf009a2024696804500920e6c99583df07d60f4c48a89251f960a340ef831b0646454478986e69f97122c0238485009209dc16f82f31ea23eb4487892113d20a843dc8fc71f963ee47e641cf809a20444258843101234b4186848b008e01142428049038a073c0e985cf26624cac99b83df07d62454492933926764a941468f7320660b7c17989e90d0a248481887b90f0e40d2952c3eb1a5a012413e933d267e402415b92a4a67f122c3508654a67b082c7eb533b8092197c9038fed04fa3f5c15b82c7121d4ce602280490c6a18dc14682f312414cde186804d1022210c0e781d30c2225cc186804d1022210c0e781d3121a4cdc2e781c500220dac992832aa66f1bd43088972a66b051c29a874aa663013418688111086074c99881c5121a173c0089335264a) (ReplayFast.packedGroup 6 0x52c04a855489c709447d243f981ca34b40b7848b008e04d432c83f907360f841ea800509c64c9498f824904a23f247d28f7320620c8499f8f2d043a324a271c38101ca011c022804909c60944131837d1fe201f42d7814689c70e040728047008a01247f69035049216bc7e48321028d03163948704800b0e040728d2d02de011c47a897512ca258c1ad84010e4e0314495816d0aee43e42af896b12ee029c38288e511ce23a4434889321b20e142718005086503164b2816f11ea0d6c1c080e5008e02940bf8f45086a1bac43d8025105203121fcc48b01ca04d432c83811a5a011c022814b0b560d941e586bb07f224ac35c8f771e8a16bc35ac1571ee10fe61fc86b90d691aee023816d082616bc22846b99d4e054c2d78fa68d6b24fc4a189310c7640ca2d5c04701ca01140a5848b026a19640b785ab0b5e4c942fd83f91d4e24cc49f8943077218ec80b43f9808e01241fc8f668bf7011c47a892b12ca3a9c0bf8f448b570e042499034826b011c02281348703039402380450f3643541c085ab03e2334c881813587de04d22d5c0e502de0c041c0879b21aa0124258885b21221bec88d92e30e5643941f787710bf616ac4b989cf130e24144ce8189043a3e322fdc04912ca1abc26445ab80921f044b68981132e0e7c10e8fde87031e6c86a836507020f841f1892322e212c487a43818f36114c22882fb082a234c1b383811e06279c4f187a513d50e06887892086cf431488343018f360c041ef8b4286030c04198c2f322750c063cd90d5008e01140f88cd307da440c09ac5510295039607281350702242c0d581a907d60c040f8895d05e6437a180c17701ca04d41c0890b0356254c0d4894d032a05bc479835b12520294696830102ba4bda180c0471abd04d6180816f0b5617ec19883670022006c37f81dd216e04d448b8459013116ae18080e502ee05bc4a3890b11e6253c0d581a9032a254c4a6915706b61ad435d887d115a124435c85aa8d7710d435cc4af03e11ad61cd824d0d7117ee2d3833189260c0424580490d6a245c4868331095e195c2fd46b58602122c35a8967095e195c6e946b580ca1ad2198c3010916245c257865700ca401a180c30106621afc486824904861aec373832100ca3eda373c6bf01ca242c23d80110b4e119235fc6bb027610c62488dce86031aec024830102763b72180c049008e3d5c198830101ca242c4848ebf00ca16d421846bb8662012435f86bb12191afe198830101ca01240d586bf0dce366a375c16f11ea01b44b246e78d8224ac6968489008e12146db8d5f02ba0dfc6e8896310ba162a360c48b009213241288249049a0be480b91131f791afe02489470d77019426446b992521224023848500923d5c7ef8ebf073e162c42e894a8663039402486b9263a242c0d58d9b263a11ec35f89491a5a011402486bb06620bcc14786a1224d1afe022848500920b7c15b828f0d7b1a8425946bb808a121402482bf052e0a3c4a4916d09651ae607283eb0702242a35ac48b009213241f781350b4e196c8b185fb848624e22d3c3670dfe077419544c98992090c1268ff689933f5c12c8fde886305bc2458049036a24341e582e31226243c10e8fd704b2097412a8fdf1fda3eb41f19320860303940ca890b06020e060eb82ed04250c060ca819f01ca242c180890d070201940248fd70586445c4874381921a090c124824d06620be47db8ff703ba0c8c842891f0c1e248a198c47b090a12ca181c91512421efc86a8922843f073c4b941f58bba195a072c0651b5234b402482bf01ca0c0c1c0821f03ea090c166825d037245b47f6421f852e366a0fac0e506060e0415f8d2d008e01142428049043e07d419882b712be243c0dc83eb051e37446db8a4b0856375a198c04500920cc435081a9121a10961ef828e8703121449081ab09650cc6022804909621a8435290d50662257c48783eb051d0cc600b84850cee19cc848847920410c0e07282bf02de012425789210352269c16382cd130a0adc15f848b008a01244b8892112060fac0d581a9032a0d7c144828f139a269c49f81df0e5e0b1c8ab865513ae20944c2911b22a6266c2fd89df0cfa279485987290aca1c12034c009000201a2072c2d301ca0c060ca819d122907d60028d9a81cb011c69682cf0592087c15f804905a606e415b865f01ca07d46af421f992a357a0fac1b91a5a325415f830d008a01241cd81f512ca0a2414781df228a204440d8e2c83eb0e6c02482b709120d941e581a90822244c227837f11ae3faa0dcc97d0352243a072cdd10912012403788d7056e4064223897c80df1a746eb406d9a5a0134404881300d2002403681f500b501b66968069009a202440990570012002c070835b00da054c0a889e9060606e46968069009a202482b800b01c2056c03780e506f6108c0a980490f36087c66281b706fe32cc66e81df06360c8c99583eb22161b9a10fc069060634b4026880920ae002c070815300da056c1ad89a883e342ec0e7c6f5265d0396026880920ae002c07241b980b6122402481b9213a33146748ca919ea0a8446b8cee83731224024906924463fbc7f58f8d11ae3fc2037c069009a202469689e920ae002c070815102a624340dc806f01c906e6244804903de07c40fa81b9128e257c7f58f8d05ca0acc15b81ab11a9)))) (q (q (q (ReplayFast.packedGroup 6 0x674401896c80db43540608069000a03ec6968489008e01247ab806d1eee067c0ce855903e2424434584210e561e4c96d84931ee6450c3518f671ec21324215829720a903060348005008e012406090d503023d5c0368f6f1eee067c0ce811f02463b247778f6707da0c948e341818182435403480050092042c0868293202640bc19081df075e3b241f6892b12e6067c44840c1800a03ec0b7801100361e6c987810b021a0a4c8099215088e124c060902d07da16fc355932f0ff101a600280fb1a5a05bc0a88069021604340ae832903020f0481590130b6e4a121e0c489090a16f40da8559088e1f3c732901483030ca40028069021a042c0a880fb02de01240c08fdf1d7e3fa446683ed099506061948d2d00d20574002810d021604140a880fb02de01240c0823d0782132c8d58292899712142448c63060a122c008801b0b6223340da858b0b0e155c37d836507c6430c39584b5241a4bd437043c1a60e3caa0c0d0d5065234b4034815d000a042c082815101f605bc0c082931e3e3cc479583af070316c40da41819a5a001403490d506520574086810b02a203ec0b78381205640bc0c09012875f06cc0724381803600440b78f5e8653001407d816f008e004400d81a793a23d7c985406982a200140b7804700923d5c034806d13a24b7c7a2832502f205ec47a83df11f501b6032806d21aa011c7bb80491eae34b47b08243052e069c194838107da257c71a841f25b50e0666989ad21c625f477989868653011c00280fb02de004400d8f67023a048c7778f5f1edd069e02480471eae34b47b08297048643547bb800501f612241b281b301ca3d9c2278123082a10447b7836712be437c2ac406da1aa011c7bb80491eae001407d816f00da01947b08243030316d40da80e587be0f8c265406d808e327c00280fb02de0c1424584890022121400d8f67023a048c7778f6f242a026426785b1119a06d42c58365082a1cac906844f0ee20bc417d8b870cad01a602480471eae054400280fb1a5a05bc244848500d201b47b0829701ca3dc42db88d7036a162c15b83cb088e1f3c4bd8f67075e2622072c049008e3d5c0368f61048634b4002806902a203ec0b78489008a03947b381231ede16f40da85590ec21f3c14789770aca25b2072c00501f605bc22385bf036901b6696800500ca01a607d804725be4c2c7a284e30d690016696816f008e03941c0800511de01a47bb8f4500da055c0c08f710b662472036c04700d20394002816f11de0e047bb8f451212069c023816d091216bc48e855903121ae448a4069800a0124034806d065210f4489849120260dfc7f4432982de0014477806d0652243498e890b06be0e040728d2d008e012448492d5256202946528ca91f360dfc48983cb213e245420b9313121d0ca6036800501ca34b419492d5256209347cd4329847a00141c0848b009210f448983290d7e24941e08fdf0bf6094432c90168d7f0e04002843d12260ca40728049047a1bec35c8915073e3f7c2fd86c112424cbc485861712451ae6023816d0912121489287e50f9e1612194c6eb203501b6034838100da03020efd0451fd103062498491205a4c8c817406d80d205bc00288ef047a0f7c48a806d004a03042488f28818308f40b7800511de0f7c48a806d004e01a419084911f8901a60028069121a0e040728d2d02de122402481df01821b9c2ac855b0d721c04484915d06510306486848b008e0124060890902da138c7f8824904a23f3481a876d22bd138e244876525510306244804701821ae41fcc7650ab1077e008801b1ebd01a611e816f000a23bc07280450022006c03382f1122a01b40128f5f1a8d00161c080e5008e011400283eb028a052c03480271aea357c0ef816f07d60cc4023804502960124999829105123ef47d68fcd0ec20bc41bf85ab0fe2217487c933e83bf077c81d4069800a08f4034804701ca01141f5814b070234b40b7830d00920134404881300b20544060913b05e20fe42d785ab13461cf47a28f8d10e23e6a1fcc0471d4e3d1491c8f7081833e9c0a98f76800b0e04072848b00920fe400280c109c6406c7f883ef049209447e6915f2069138e02485fb2646012427186b122a117ee7ef84c904a21ab480b40c18736093413284c91fe21ab47f6400587f20e040728d2d008e0114002839b029603042fd89630d7e25941d1870312e91afe3f187ed0b5517ee0b7848510ba0f2c21e8e650bf503061cd80471f4e3ddc375815312c610f449540058702039469686bf100e1cbc80d83e1000a0302403c04707aa3e6c7b3843d02a624aa397c6bf07f2039439780c107c216aa397c7ed00091afe1fc838101ca446c1f7813520361f8c06043f9870203940b78047008a01241fc86bf22360fbc0a586e711ea25b44b1870320363e6c06081810f9e24ac8b2816c8e07011c022814b0dd61d8424990328dd7011c0248ff106fe3dda373c6e7049a09947f887611fd91b9e80d8fdf0ec2094480b46bf87f203940b7848b009219642d5839b07c20f5406084e322461afc7f6863b134e240c0c489cc8d7f03940b780490916196427189a322ba0e0412482511f9240d419186bb9e261fe2271c4e31f1903061c080e502de011c47a896d12ca258c1ad818908023d1421a86eb10f6009441480c08b5712240238045028a) (ReplayFast.packedGroup 6 0x4040878e051c621ffc73940a3a23601a40228047000a38740b78e6707da23d44b6896512c60d6c0c380c701b6100473d843512561d9443d88771ce620a48a981090a72030c4b480a3014e25ac0e584b512ee13bc0c0c55f018903060368069000a05bc02280c10372399c0c083ed1c6223d40c28964837301b40228047000a38740b780110036041c0878e05265a39ca0c0d11b00d2011402380051c3a399c1f6896301b624ac82580e50b7e39ea072c79b21aa38d2060c06d008a011c0028e1d02de004400d83e32186399c04c810f0a9a39ca036c0c1096201b2060c06d008a011c0028e1d1bea05bc0608e7b01ca399c0c081b90b7a16dc7398e75021205740ee819f11e1077602280051bea011c70e80c11cf616dc73a815d0b2231b4638819f02ee24cc8ab835b086a21ec41480dd0186029c5db41b9808a011c0028e1d1bea05bc718810302a639cc27190cf126606144784181808a00140238e1d1cf60394733806902de0f2c3f583df088e25d447a897312c638c41b186e50e4e040c38b874b116a233a072c101021e38c42de8e72818301a40228047000a38740248e4f0f36435466983cb01820f7c733837f133626743d8899e818325d4746897280db01a40228047000a387424485591ce6042408781030a7a38147338e310e020c74190806d018239ec86a80e503e103060228005008e387424485591ce6043c73381031c6214f438081091c0a0c74190806d088e1aea036c005008a38fc0348df50092393c0b7806d018239ec22381b502a2060473c81a7a48e468a0c0c04500921a7c353828d265e21644af40c191da039442d406d808a00146fa80491c9e0a5c1508e5d1cf2110c3538fa31cf501a602280050092393c0608e77048a39740c0806d008a00140248e4f018239dc1228e5d03020bec034879b21aa12c442d406d8d6239ea034c181000a01140248e4f018239dc1228e5d00da446c1f7806912260874175890e80d301b41f780692186446c0c08005008a012472780c11cee092c71f831b0646091472e8e05047a011c70e8c7302de0c1407e81091c6239cc3b28e7b034e19d40da82eb05f210848b390b102ca08120d3c045000a01a47028047037238720c0c005008a01b40348e05008e38740c08e7b21aa069c86183ef03e2440c0dcc0fd021238c42dd8e72834f060486a8005008a39ec0248e4f018239dc1228e5d00da01a470280471c3a334c1f08443034e03f47184181800a01140348e05008e38742448181037203ec07e81091c62484c73941b9830201b402280050092393c0608e77048a3974222879b0736011c70e80691c0a01ac6fa8c6d18e205bc0d383d50372240c4d3899b06b6100410e843310f621dc06e915317ca39d406289e50f0e19a473c41b980da011400280c11cee06040d383d50092393c1228e5d088a1e6c1cd80471c3a01a4702806b1bea31b4638816f0c7626ac483899f06b6100410e8433131221ec43b915317ca39d406289eb0f0e107c4e382bd03de1ff20d3c9210c7624920c0c06d008a00140248e4f018239dc1228e5d088a1e6c1cd80471c3a01a4702806b1bea05bc88d83ef0eca39cc0848913122a23bc200821d06b610cc43b887d22a622b45f280c5124e1f3448e81890b510306036823d0916060432c8763018106060368005008a012472781811cba08fc71f831b06463c4c0228049000a393c6fa81811cba0a5c03680691c0a011c70e81a721860fbc3b1876d1cf639cc08489151246243c3d490e3124d069e00280450092393c0c08e5d047e38fc11e848b22bd0606036823d1dbe1abc060d0d5000a011473d806d00d2381411e80471c3a122c32c90c307de1db488181091ce501b6034823d008a011c0028e1d0092393c2458e670482093c1bf8e5d1cee01b432c86570df6446c2d3932f0302266a036c0450092001472780471c3a399c1bf8e05020e37d43518e7905423b2c02280051bea012472786a31cf20a8435690d51cf638140238e1d1cce041c0a282eb035606e44c387c1130101a602280050092393c0608e5d00da39dc3578045000a0124727806d1cee030472e8069047a122c32c81a71cce3b7c1f783e3060639ea0d3c48b047a011400280491c9e01b473b865922361bec32b80471c3a091c1bf8e3f1336077499781819296185c4ce406d849e092c03640c1847e0904036ce3f0642399a034c045008e001470e816f0022006c07d809900da399c087806880db0014022806d1c62012472783211c7e08fc0328e5c80db006c008816f01f602640228047000a3874081806989aa39ca002c01b000a03ec008816f008e069c00280fb0912030403485bd0ab21d943b080472632042c2498f7280d30304034800501f605bc182801d0022012400d90d500da04140858293030208f41928099099e0ca47ef8cdf0d8209241288fbd202e079c3aa8b8686531db4190832906fa098c7f64329849209447e443258faa3c7c128876d1e590a4e0bb84890ab2067c0d98943126625048ab81df8dca43ba0c0c00501f6030403681050216060424981de83031bec002806d0216041486a80c100d203ec0b7801100361db40c0901b1e3e02642a681f106ce0d940ce8415216e24ac13d844e83bf43540b780110036405c81a8f2d07da1d6404c8973151622420c0c76d0ca2406c4958973033e)) (q (ReplayFast.packedGroup 6 0x26ec4808093208d06e602280491c720a344b7416f8dd20c54866843482b7105c3424159808a0124146828f003a00440f48fdd07d60eec48f40e5803a004486a909303d1037602280491cf63fc41289034818f007400880a704ee07aa053c045003a004402481eb03d20bb4147406d8bba07aa034c04700920f6c853400d89160114242800d1cba01a43ef87c90fba029c73c8685052a01b2053c0690fbe01140068e5d1bea012472782a1014e01b603687630eca39dc2478e7280db01140238e1d0092393c0028e6700da0dfc4ca898d07620b7c4b140a7808a37d40248e4f05421f743ef80471c3a26143468e770ec6399c036837f12f501a6022800d1cba011c70e8df50092393c3cd8005014e037407287e70d4e1f443568e791cee0a84034897d12f226244c0898b12be0d4c37680c704960c52072c0dd014e01140068e5d05fa0dd48688f1281bb01140068e5d05e6029c0068045008e38746fa80491c9e1e6c002848901ba05440a9815b02ba05bc7188e7511ae39e4150806912fa2604827843681bb08f40538045001a39740238e1d1bea012472780050916121406e80691cce09dc71f81b70446212c0d3881b1cf2485c34287871ce9037686880a7001a01146fa80491c9e31b4638848b0022121414e82a11cf21a143c386830fa63c4c06e833909e611c48e6846281bb1e6c0238b111e264c449408351126623c4879909c814f01140068e5d008e38740248e4f000a0a540348e67014e0b7c02280050092393c0238e1d052a01a4733848b0cb20fd420b83990d8e1b5484280451cee01247278005003a00440f18e3f0496251c2f081c6814f011c02486a705c20fd420b8399057a1b1c19b8f1280d30dfc03440a382062e4a006c045008e38746fa80491c9e1e6c002848b090a0afc14b80a31cce029c072800d0fce037415b865f0cfe0804159911507fe105c1fb8159126605be0a9815d1c6216dc73a4159808a011c70e8df5000a05644f1899113ca24fc1a992e502a6455420241598916011416981592146195434c8e7682b301140238e1d1bea24a40d581531c61039602280050092393c0238e1d1bea0a5c0518e67014e0afc3e880dd056e107c3c382b31cea0d240fb815d02ea24cc49482d3127d037602280491c9e37d414b848b12fa26144c482d31292428c32a89830c6e39da006c0450092393c6fa8297057e011c70e8c6d18e21e6c00287f50d4a39e415b897d131626044bc8989080e1c941a986ed018e0c5418b802900d608fc0db81c5008a01244af91a3051a2124006863501ba4a6a063c725080e2154865880522a621e446f8705086a165c3a540a7808a01247278df5052e0afc0238e1d091612143b187c90fba39dc122869912e226141ed83f1056e266c490867f01b6080488a893e8147011c024839b06fe01a485387df0f921f744ca899b05a64bbc4a540698736011c0248069213e105c4be8979076a2622034c069132901b602280471c3a37d424484850092217484f843d0b16105c73a815d125901a64c683b5133d0016023804500920c340028e4f1bea3874034806d01f6028c1bf80a7057e0a5c060886f07860f1c211842b0e7a39ec06381cf0fe61fe442e90e312f5031e0028045014e028c034830d00da03ec0248e4f008e38741bf8df5052e030443783c3085206ac71840a7808a01240028e4f008e3874051837f00da01a472e80a71cf6435406380e510ba446c4d640e592c626544ce8c670f521f0437d89a1132e154485e40c7808a01240028e4f008e3874051837f00d20f2c1788962814f01140028e5d0092393c0238e1d01460dfc1cd806d01f601a46fa830d0916121405383c310de030414a82a11cf21a9c342885d132a112c3e787db0b55030683d8224814f1e6c02280051cba012472780471c3a028c1bf839b00d237d46368c7102de029c06380c105be100c0ad80e4818f028c1cd80450092001472780471c3a0dfc6fa8153018e0b7c072c97b087a24b2063c0450092001472780471c3a028c1bf806d1bea122c2428295054239e4353868510ba1e1c99289308183028c1cd816f008a00146388c6d0092393c6fa80471c3a01a41bf879b014e3974036848b090a38c416f80c1054239e43538685032a21743c3928d1261030647b80c106b623a486c84388183011c024897b10ba0e5c21e898b0e4624b40ae8704814f011c02488f512c60d6c84f843d082e24ac4af815302b23d32051c06d01f601a400280451cce0fac99583e1264e25d44b284010146077c10f40a382de01a40368045000a399c1f588f507c225940238e1d1bea05dc0a98189125625b40b690f901ca031a036c069008a011c0028e1d1bea01247278c6d18e205bc036890d11de028c49280a71cce0f7c48a80c102ee054c0c48909123a05b418080c78b6639ea060c06d00d22434022800518e231b40248e4f1bea011c70e816f11de028c49280a71cce0f7c48a83d3122610040ef81cf1245029e023804907360dfc98e8913121621741e5909f087a0d7c4938915082e24243d1890f02a6056498b40a380da01a40228047000a38740248e4f22364cac489837f1ccd01b60348045008e001470e8df50092393c186806d0e7a446c051842307c6399c1bf83c512c621bc409907b05e246d472e40a3818201b40228047000a387424480a3020e) (ReplayFast.packedGroup 6 0x263c1a9879b02ee10d443d88d12256007400881eb120206d40c4800d062e0c4c37186e9038e27648428954801b263c3cd80811376072c0e3831112aa0774006835513b1077628c909b13b1072e00e801103d6011471d8e3f07ea1d7c21d8503096a270a0c4d0ad009242ba0c1c87710ce21ec895831706261adc12483848303263c4b780450022012400d8199032a240448f83f3012e01fc1d98e00826b01ec4c7815912de030c3cd80d30306062449e80c51201034e4b7804906360c0a062c353073e100402390cf22ba157c18680ab1306034c0b582c300fa108445e832513b901ee0ac896f073e1004061879b008e001410281dd12aa0d6416684331c7221dc43c886722a622d409a89cb00f624f40c090cf0abe03144ee81cb0842270c0b58503210e24020c0c199120214641f5407b93960e7c2008423057201ec48f81a303022404999829d8a32276203dc151139603ec06d81b525d20e1c1b489dd0e4e01ec4ed89bb0f920a7215cc9cb03060e7c023804506a2060448f80db1c223d241318f3e8303272c1cf84230f360fbc4ed872720a241344dd89830e020254175832b06d61fe209ac39f08021e6c02380450572060449e80db123e06ac09a89db0e4e41344c182eb13ae18ec1af85350e92051c2628095137506060cf90f9219e06044ee42b9a5d2138c1c341dd83ba272c25682b883bb07740024205800a056400e801103ce081417c84af086e26c418089ca840b0564008801d03ce0d6c4b7839f08021e6c4eb82d1086621dc4339153075a10dc1728983040a4134271c9dd0e4e1f344ed4437808a16fc03343ad800a07744e5435b86ba0d6c4ec91591201056620080c30f36011402483ad13ae0bcc147828d0736056443d8443086a0d4c1ac843688870bcc8a8432382ee019a0acc04501860124179828d038a0a3c1cd912b064627641ae83c5131e075c4aa8159058e260c30282b70ce62752191c04501860124179828d038a0a3c1cd87dd13b60c8c4aa81d708850c8e02280c300920bcc146828f003a004410381e906464cba1d6c0c3008a01241d68291014e14e41f5c1cf13b10eb606183ad0a160fac43d912b0aca276c3938879116a108c1bd879b008e011427182ed12aa0d6430b89d90fa6272c82889bb0de64cbc4c783f70dda0c5c3a5807d0a6a01940a344e3808a0124271828c8acb011402487c913b20d7429c83ed131e1ba418a8617038a2554176828c8a730114024828f05da185c4aa450b87360e8c1ce83a113b6263c48f87cd0f9200142ca89cb13b210e628c890087d710041bd879b008a0074008804909960a3c146850b08720fac4c781e9117a0b2c4c1841f21e1142e02280490f36132c14783ed2276263c0bb83530869138e0e284c907da1f244c789d906a60f12264c1c513b610e41f58443931e0d4c37683148873108c48f83bb07ee0b4c0eb8954875b1a2c200879b008a277421c88e511d2432c45a90d9075a110c48f83a10996019a221c40108460dec061879b008a012426489cb0886276c1d184cb051e0fac194898f00fa0d4c376831689970afc176843306b22552221c3f10aa2110a264c4230186011402485910fea0fc41488443014e154c00285951376143c48043ad8f36277421c88e921b22394434868b0846132448f81ab13961fd41f883ac899305dc20083a10991030e3cd848b008e012435589d70caa195c3b190a70ec2266406189d9075e1f243ef89a513ba272c200844302ee0eb448f83a108722394474886921b21326974843501b60d6c49e8199120110e63948401009208143bf89830cbe0b7c15b43ad82ee011c02490a713321ca420081a3032a240449e835b0aca1c1447490d9087210d4169839d075a10de4aa81d7131d030e023804909161aac32a8763214e26643b0865713ae1e6c0228437134a0d7422181770992247c0d581a3032a05344e58901127a01f428c80a5000a030c4c78827073a1ba440044c9888605dc200835d008e01141d0843510f621dc895886709923da470c8387023e1adc18b898f0c2e4c744aa44c9808a036c49e819f0332272c48085191cce04348094443808e01140a5891f07423d0a21bc0470092122c35586550ec6429c4cc865705e21f943e7913b080b27744e58489008e12140d781a9033a240448f893d0b16146406d85651ee10ffe1ae86e507461c9c21a912d0e910f1e0238049213e0e5c19a86c71e250d861b0898f038e0f16374831487871e8c3da89dd13b21c6439086c7066a1e4a1e0c3650df642da1d7c7e106e244221d6c39d131e1bec99989d9073a0e844c7891f000a0cb42ca80951202144c4dd4303808a007400881eb060638a21bec3b5133201a44ed4303803a0044024896f03d60c0a1b3c98f008a0074008804912de07ac10e83a51f564ae4725436393b618ec1d68fe286bf18ec3dc874c86a301140248e2f1f3e09447c5432993320e6c4c78047008a276c1fb86ed0e4e4cd2192c87b10ee44ac8a98317018a1ba43cd872113b10c766f881531c250c6e18d826304923e3a18dc045009238ac1258e36861b011c8bd43039f1209447c243018a2a142c4ec909b13750a7628689d8852704ec1fc421f8dde1c62102c6630f5a1ca420641f1a2560c5a0f7c04700923a3a0f6c41f0f2d077e392870483bb07740f689d883bb140428685191386))) (q (q (ReplayFast.packedGroup 6 0xadc32f816f11ce21ec972843513ba110c20f89d7056604d40fb895482df01ec024813902e226940c089d900d2276c3da800d1b660114053828f051a03144cc840102b2260c15b81c506ba44ac26483c513ae263c33981d7095e1e020acc1c506ba0b1c165895513ae075c221816f131d029e034848b00221954257846480d305c44d2818113b201ec006804500920614034828d0ca2275c3df8db305960562034c00d00f605c44d2818113b20614034899908020d7409c8047038a075c4c783c5219621e405382830ca2275c3df8db31db23db421a82cb02ee054c0f840a7827206044ec8171134a0d740e2800d00f606140eb898f078a432c43c80691332100405383f1123e07bc4eb87bf1b6610d4165817702f607c64c19139127907be006807b02e226940c089d9030a075c09c835d038a263c1e290cb10f201a44cc8401088610d40eec7c1039712c44e54185808a01244aa813513ae19447ee828c830305c44d2807b001a011c022801d0022012400d90d5131e06040c2910920c20fc419b833506ea240448f8097056625540f4807f13060a34163876d1e2e0626775810d1bfd06160b889a5001a43544c78353027201ec023804913b6061484989550e322c4c39086c70de624041988337066a26ec0bb8399056644a4890898321960b1c8884185801a01ec245804500921954072828c8303011402480e5051105c60068171212e27620b8c181131e04e403d800d008e01240b883e7079a0f944ed84091332247c39381830366450487d84b1127a260c4eb80db0f6244ba0c1c91f13b61ba41ab8489008e01144e585590f6614ec7408f7b0e9604140f888dc82e3060403d800d008a0074008804905122d0c86b81e9036626640b884150809060603d800d21aa0f2c1b283df13b226642278b43082a06cc202413980f600341cd8139134a2d0c8a390d7036606bc48f8999139624041d3898f000a435414e4139873601ec0068181131e435498e89d9027225520c0c39d06f904e6024804507360a3c09a89d70ca2276c1d187b5133236cc0f782c7130504d616987bf1b65030e30b89d880f701ec4ed82f313ae0bb44aa861713b20296006821e80f70bc44d282df1306100c176895503e60d6417989d7057e0034245804500921cf43dc865500f610cc43d887710f244ac8a988b50c2e1c444ec89dd21aa21744c780c705fe1bb4148831707ee01f419481a3032a240449e80a518aa1ff203dc48b05e61cf432a82f1134a275c006839b076a263c86a853913b100363cd80c3001a266442e89dd00f601a44ed80c505e20b7c17989a51306275c3f884070e2223a486c84cb07360f1a062c85d13ba01a44ed8725008a0124147828d07360f341ec83d3038a269448f898f080e0eec1a986ed062a2154865880522a621e446f92e5086a1d24221868f13ad01ee00689990186011c022804912de01ec86b90a703de26944ed898307720b0c0628e5902723ff2062c00d133201ec86b89a512de07bc4c182c3008e012485389db077210f48ab885d13ba1e6c09a898f018a0d4c17c843313ae21dc8a98710826b00344cc8047009201ec1cb86c7213e0cd486b801d002206040f390b680f700344cc885d13ba030c3cd8049073601ec15f8445134a101c09a911b13b606044aa8359086621dc8a992e50cbe060c175841713ae0af4330820113a9060e09a800d1332030c03d844503021ac417e4181801a266488d885d05f2073c3f84135801a266442e89dd018601ec22289a5080e0afc1cd879b008e01244c78353086621ec43b912b22a6031417c82e513ae260c388866313b6103439883dd0d6e0e6448f8317068a0cd403f807d01aa2402062c2bf134a21744ee84070f36263c1a9843310f644ac023804912aa071c1b0831513b21bb44ed87310fba0e6420b82fc80f725bc00e801100f607ac0dc80c512aa0b3416089a5026a260a062c01d002225bc03d81eb037201140c080c51349060602482c302b3447c4c1407b8092446c1e583d5134a247c1dd82cd058625544c181f7082e0aca006c045001a269403d844702b101ee061800d134a01ec0c0896f003a0044024818305ea0bec17481e713ae260c1e0821d06c5060e061800d134a01ec0c0896f008a007400880490162079c21b83ac8303011402482f1084901ee00689a501860114024807b05e20a3c062c44700cd01ee00689a50186011400e801112de07ac03d80c502b31114033413580920b8c15b89550d4a0b3c4eb40c5803a00440f5896f008a0124058836705d2260a03dc0450092112c22380b0801b0dec061879b008e0114211840102b225bc1cf807b131e0d4c00680c5120204d40bb81ab033e10d448f83f3127a01fc06d81831c3104d6069818502fe247c49e85b326490316006801d0022056403d81eb131e25bc061879b008a01240d880c501a624f40bd891f010204d40e38955086e423c06882e5095a270c0488983136226ec10e84f91c9d04d60238045063902060238081026a09447a981531d6d04d602380491d56054c7a54081808e012413182491d86054c7ad400d80f6263c1a9801d002205640f5896f073e1004211837b01861e6c0238045139604d40bb843510ee219c0c0893d001a068c48f83f301b60e0c70c82491e9d0036061837b084605644b7839f00f6272c09a81810802) (ReplayFast.packedGroup 6 0x3c6a2a1c739072d14f618a86e08a7704041d9c37f076514e609f85568a2b00ac1388e628a170c4404f809906d2423227cc1bd0b99138e1bf80e28997178c23c44c9827e156a262c12b24b912161ea8558889b1e1c2d787f688970c1418481e888071794201444389be103221dc25b230910e60aa8432886f05042ab4435849646a2219c101216906e68be812b0a4e4b0c99481b88817102c31f432186420fd2212c131082f149c2ad440d82aa15aa205c40b05b502ee138838b025e02ec7248054881722ec42744098262101e29380f486eb14b41ba4405a4fa1232201c2990ccd0ffe209844c87f704ac05343eb90ca21321f2c52724bd0f8646583e10222047c7a343e19196431c77843db860a0c240f543d9890e19621e9c3d30246047c77e43d39f3a047478043cb8216047469c43c7878e3f041268fb2878f097c1248fe4878b09f43b6865c8787189c1358656878309f490443bb8caa121c2aa43b382aa038a1d6c305060e0fea1d5c30b060e03da1ccc59122d10e1e0dd8382870b14c48f843838472471411a431d83d60c7432d437d890e196a1bdc7130a3d0dd603880f886d71bfc85b43678e1e02dc1a743658eda04ec46643638bca1a443be8c0c86c3121c8df435f820649320d3c2a1034d0d763da83fe86b70eac4714359807a29121abc24320b90d5607d853c81cb420c07243538b6e43821a8c5ff0ce1076613281d886630cfc64d40518b7a0142195c6a511c107ce13981f28653125c52543258b7a33aa18ec3d725c10c6e1f09314862f189c5a643158c5e48b2189c0af22790c46387874e861b120c32c43038a4e04a42ac430188220aea17fc76d04090b8e3478666858743a433f42c180924a5215ec5c320790ae6290829d8b62155a146c12d19a908762dc84b2840f149493742058a4e04cc2ad41f38c4e0e2411b4085800e20ec40f808483e3166c26f856a83df02fc0c641dd84ea01520ebc8411091072e2a1848c838f220437041b9a58604fc01580710a4e4af48be80f70132156c37d8419115e0da413690b6830b03f439b4183850a196a0c0c62d046d05ee07e923a82e313342a090d282df173c23041598a5a4aea09cc5e30ccd04d623f84b281df03bc8d840dd82ae165c5db40db80560152069c4b509d903161ed822b082e22ba061c40b0e520e14436877e81631a1c2418680814f01c407840a585564bb2040c047008a01ee8c58f4280d3122c242804922d60ada006c48b008a00740088485001a01a44b7807b01022764052895505ea0be417289a513ae195c4c187bf014e08740628999016221740f589dd0d0a446c33189db0c7640e2053c08113b201ec052895505ea269417c89d70f7e122c034865712de00340238045003a00440248e571eba3fcc132863b04c63f9c4ed80b103d60c841f78f11020a247a052c06912de003424580450092029406180a70cae031472b82631fe50316124824b1d11029e03480c3014e071a061c0a500d2004400e820703ce01ec4b7800d091601240588fb51d72472c32b8fd305d60a844c140a58102276403d80a513ae0bec0ee89a4814b030c040c06912de0034245801d002243540f5808113ae195c05289db075e1bbc88489a506ea25540e380b10f5a1f0c4ee89cb10ba1cac97587710aa20fca058c04500923f447da82511c8d0296034896f0102275c31d848b0cae0074008800d21aa07ac849909712aa26940e387b91fa1020600690d5131e01ec15f806912de0be417d82eb12aa26944c18359038e0ec420180a513b61bb418a90cb10f210cc35483c280f701a4006848b00f6196c040821f13b10206245806900f6195c0e5800d00d225bc00e8011016207ac04080c5091601ec32d86570f821e9c4d289dd082a1a8485840c5808a36cc7e682551cf50206245806900f6020432b40b180d2122c03d8657014f003400290d513b2020625884af139614544d8407b80d2011400e801100f6269405389d9010207ac00280c500cd020605389d900f62694034896f001a011c02280490162020400283cb06ca0f8c1f0899913b6247c062914121f6115449e8983082a036c10e89dd0f3a3d72062c1b3035e10e44e54081814e276403d89a500d20034008801b131e02044c190fb05c606cc0d781a912aa272c4808097123e071c28c807f1e1102060dc8049008a01a44b780b100f6269400682c513ae02041e883e91332247c10e80c52282034c258893d02fa272a062c91f131e011c0088049003606bc0ce8901012e24f403f80db1dd1020603d89a5037201a44b782c112aa0db44c78049008a02c41cd80a713b200340238081079e103c1cc84550e4606cc0c1408180f626940dc806912de0b044aa836d058a275c02480450162029c4ec800d13320fec10e81a92282034c25887d9127a02048768e56814f01ec4d2806912de0034022801d002201241d7837121aa102488581eb0d8e02c406289830582029a062c047009243ec20881a907320fea03dc06912de003400e801100f6276486a81eb03720b34053d09312a901ee03d87bf0f82072c4eb407b80d225bc0068017090a01246d980dd059a0b44161895513ae260c25781f7056e26c415986730a0a14441a28479138644f44dd4069801a0114024807b027205c44d2818113b20d7403489db0f6a36cc053828d018a266420081591306)) (q (ReplayFast.packedGroup 6 0x467a5f8c00124452f9636d85e097c30a1432b41d184ae0742422c69310892f7633f82c323192f1e2df9308976f10bc6e04bb5890619525d7c6db0d92136a5ced083162a46825cbc4d5171300cc543487190e220525a6c47f23f12c463269264961702dc07c4ae988ea00fc8e64ac789323c622bbc57723992ade55685058f3e28f45e4850517692ab63cf8a3d175d2a8e89a846c9517382c845871694d3164c0ae89828cef19dc525c41f0f2528f64f388b713d7279c51e479f8f3e22dc4f389ea8f3f1e943d6879f178d28f63dc8c1493cf1efc3d489e693d71e943ce8bc293cf1ed460949e38f3a1e9c5de49df86821b7c27749dd9e46016a484c2971212488a0f7c59b03dd276e08a924293b313540dc49d78a4e04b42ab467b8cf6080444941f1a40247040f849d5885241523c0c781040927463b09212939b0c6491286530ab5272e2e285e0938f14b491749c3850e28ea4ddd2b5091926c642982d8886f16b421b49ad8dc21344260429d89aa0a724d5c00f0082475423249a58a5214ac243849f0f0e1a7c52786570cfe1d6c94b49a1a2de4b624ccc2870ec6293a4c8c5b32611263e2d685210eda05042ac498d825e3c2a4c5c1fd0b9617c23c0c14100e21e041f2498389be470c236439f8de649d21bbc7190e421b2419b85ee86b70ddc1ad898315360e7c54e498387620e94551497792ee260c5dd87ad1801260e3d587c3179125de3df87bd0f4a2efa4bace691c02042470c496f8c4617324b5c349066e03522bcc5212366440443a45738af215cc246496782160964026495d86120c1c133823292ab414c8d44949867e0ccc10b8948924f14b4183830b124d253e24f8fb892971db431d494986120c14016828503c5250e1508cbe875704a41d5493f8c424b6249ec49119ed24e610582d6925b0cfc199806d125209ec10b492b847e20ba48fc23d11d2247a494c309060a17740f4492782c603e2492c30f15d121168318299108a0b5a48fc91f195e092465f491f84aa090c656491398ea090c66348f591ea0a6414d8c7c92170cf41594909a5560b52480c307060a22d454e48f5991e0a5c66448f398ba00d4141806c91db09cc474c309060e4bea472c253047e3302471c26d11bd23860298a68886b414c21a48df867e0cf41848307046608e431682ba91a3189c46848dda55610ea468c309060e234246bc3b507462e22469c02f050a01b2468c275047122f626a88bc919f0114017887e8ce30c1c185867083a700a40e9472586120c1c39243ad82820eb2466c62125ad01b6184830500d9232e26a8ce2875b1db41d648c182620eaa45ec13f1df522d655b83a9154522c609983aa915f035c04b48ad850e01521d5c5270755026604c8369013d22ae90787670cb9229641c818c864309dc1904895816e13ba448c5971121224e2e485ee9123063493b883883f307e45f4845703cd223e0a0876d0fae135481d91f50902156a43ec47b0fad20b6356882c840f148c103482d8ec219720c2c155105a061243dc889114e15a243cc2470fc121de37d832c8447199c45f88c120da221c8f3822290e320c477a486fa4221dfa436d1eb23dd21ae3be859909be15ba434c5c50c661b1c2f048678e262fc241bc8371155211e23e884690b311f490d485590962044026484789be07c48e0846a90831b5c3b848018052044c1878082815f02bc27941d3861e074a206c59b08191c5e2f2868d0ccd103626f8155081a040445188a51062221c40080e0849f093c38b40dfa326037a417cc6118be0d3a416c831114615b2415c1051ed120a6055920c904f33ec67e834e904b3bb408581231de1203e85f83f4824f03e4079812707251b063b686c0900f1d9436047598eb23e620ecc269046906960ec81a48c8f191c2aa475f8ebe046407f8d60900b0d445f08bdd0c0a2c2a1e5c3cb1ab604146a14803885a16940c7420fa54603da0d2c1a51fc609247df420d841e08341a747c7885a1c4c34887c680eb04a403a4801800e48023f6d2f303fe0d3a3e9c7d3049a097c6c047eba4f20e0a271c15309c51f9e289850f16c91c0e24b85ad0e051f9691a855b0eaa48aa3f0c1b71c451f7e13e865d0ed2483a14ec521026e0a723eec5990efa2fca3edc4870ab51f660df823a87871abc1e147d58b5a463a3e9cd850492365a3c0c3d7013d1dfe3b6865a8ebf44646bb475d82ba4c0a3a7c4150d091d36182830903c51d2e0a890748e9318b442347378222045c6a1472f823204446a44729a212442c379855a8e4f0a341f292d1082d1c9615588608e470aac8bf471786fe089c00580de888b111417e41d7886a075c95747118e1602c21f9c305060e0fca382c11d02463cd2381c52115591bb623888c48dd70e1407c431f902e221c980416182c20c7a374c2ad0f1202c2373c26705f91b962dc93088dc729042588a3c8d83149c0998558882f04b420b46bf8b5a49622d5c5ab09dd13de27b926081830dfc06046bb8b623a9235cc1410ab91ade1c583e4880f04a42034687826e15720dec1bd00411a060a2855c8ceb18445634673840217ca338c52701f119861d182d88c7704ec2ae46318c6208d231bc5b10a4223522ffc37f25e117ee1478b348b5712d404c44398f9e42c21d9c101076620bc21c45a9827a3c2a2d3c83124a516563f684528acb10543cb45518eba) (ReplayFast.packedGroup 6 0x237c663424b841e035411e824b04ae09e646f8cbe841f0ccc36686b122161aa436986af01aa08f436e82f9095e078c2f0861283c70c24182803503c505d619986cd22162bec5bf860516f9035613c85830d5e1ac406a803502ea0f6c2e7844b06661b34885833d0db2083c3c986d30c1e160c19f830906820c1c62c8c7905c21d3417382f7046620bc1508b3316821ea459e42e18c1e31e419e86d9041e1e4c2c1868b0d9a0cfc199834105c20bbc13b82670ee220bc63582a10e8617dc5c2860515fd112e24981758896160a06ac33f0b060ccc10a86af0d9a1b742f086b122160cf436c820f0f261b4c0ba861300660ccc36f8341095611fc22d84f101aa128e4628c4282eb1b3436e85e1067e0cf41a0846508ce12ac251847f227a010c198858510fe011c00681750ac233e42e88cb684f3160c36e86cd067e0d0401788cf008609e423f90950d5e1782225c6af18950f6e01a844b05de0f6a307c20f0b060cf41a0833f06661abc41380631201160e2c18c328bef199c5c18b81117e1e7445d45839836160c307833f067a083c15d86cd0666313c625829b0d56442c25785f68b073eec1078a910d16193c2c188e3005a173c2fc874d119e0a0401b8c1b189e30b461c92a7148a22e442686610c7d193e31a86cd0dba178425790948c1f083c36945f991ea33644a18c7e8bef183c2fc8b3516f2193c2fb8b748bf317e43018b3d0c9e2dfa307cb7716722e04327860f16f92a46199833f042d24062498c76874f0a6c4ee420f8d422b44354820e84f309e417c874c841f2c8c34586dd0d9a1a9403084af164e2c94199833d08aa0cfc10b86d90d9a0c2418281c5005a238c2c181e300a60a043b88c5306820c2c183833d041e0c145958a910e8624045d283a717212a4636c86df19822fcc6518a9119312cae215842f19452c9e199833d08aa1b3419f82170db20c241a08307060a0c2c6d98ca1164e00b40f180530502083c6d28771192e04042168900965311fc84a4b278dba1b34592c5e121292c8e7dd8ad0889700d42254ad18d42312a55fc20b1855160e016844a886b0a5c21a91d289eb160c21080b707221b5c27a4a7b8bb232ca4b6c96d150a2afc30c8ace92db25b453d8615150525b630d8617157925a64b4896d0a1a25ca4e5c64113952b363ed9208959710541c84ac198ce161229bcac1158614dc56843e187c22b2c70f8e0701fa38ca368c6d109b52b2e56590db1bf92b2e08a81031bf504260848e168f431ecc3d08b6e957712242ad4aab99861152553caa7021a04247074aa79d02041479a4aa5922e0082547cabb154d023e047814892eb09741228e4a90573694091810f1c2d209673e8dba900b2a944028825023e20aa402caa512e91cfe1338a8e8103020439f4351955620141a886030c362ca2540cacd15962a042fe8a829597185c5654acd950a2b3c3008acc95772aec301861b15012aee53d860515752aae40283511816181c5964aa7957e2a143038acc819f023c0674aa5954a2a9c6fd810f1c0d2a9e0839104954b0474412461397ae2a942fc86130c1e2caa552caa50c06181c5934aa59646186c6034611954a2a9c3d38aaa841f083c07845f58c2217d46048b25180d33ee23884f0961b1c4c5864cf781fa22960a989e911492736315848c8c8f11d423b85c304061b848ea85310c564662264d2b50c8e0c620f7c521008a04fc81d84d5139a155c26485af0e5a1b0a042c157248a02140f747eb88da315426e8487236514e626a85388bb70124313826f062e06ec32b86590bb617543f587310dc214bc2464cf58a4e33220f8c59b03e1305601e8c1499df1c6484186ef0ca933ae0ab928883030aac0c04193832620ec44e853e8e671ccc3c84ce988fe370a66fc5bd0ec2157235acea71e8a1ad474d472986e21ca2451c627046d0e0e39d8382906b362c3f0c20b1b5514ee29d883510961f822d3cf7d02ae3a7a221c2a1151507c60aa847d088607c445180070b4d337626c831899ab1b1c8504c058db61b542994b258c022c9a308ccd50c222c942fb8b288c2318443028c0499ab185c2fe86091645332624a848c998b0c440108473017213ca2e5c1fd0b96070a06dc13d01b5330e1a1911c92ab0a5c911823f12a932ce949925082d304ac29692bd098a05a44c68f97253932a68fc82850bba47742578ca589a213649074c9fa5264b3245dc8bb0c7d279e94986490919190e321848c93a71a1433f82010be1272626a903b027e17642e9919513992716019926f08c921b60ae886c9383055c0f749af8b5a251624b84b282f702fc0bd47d1897212dc07b40db850e036a33bc4710be60d2489e41a1882606840b9441f883e47622b3c7d10ced158e2dd84b28a37146c4db8509135d146e28d8507138915862b089d31382159c49d45618ac227242b18944916f1e7c45b89e7178906966de81a51c76092c7254c9d8ba647fa64dc20b1b09278e08c81111e411e7e3bd879e925b1ea44f14401806a24b21aec40106b9320e11f8fb098eb01c48404929806a24a2036c03500d918de29492568aef059c31b44bd816e15da059c0b3097931c6023925a98db121c93e4c678e661232630c47d1185317614b91a88337149c01984d5051a1ffc0cd8fd498ab00f43c3849f182b1a1433f82950bc647da609c5b31b752fce7578c831902))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15e62d785788df705746a9444f8672113a22ac1b308a90f5e37d873107ae1dc21f1c3e320f11046208874e91eb1084858424f906241b412748f3a26a41da474c36d15552396380832c8d131c341a3834b0e160acc34448cf892637a2465c52b139922fe19c914a916b22d41ce83b5155122ee29084d3099a071a420c6cb10810bde310849905ed22e691f90b4912b13bc4e384f08ebf223c2f643d387a61d7c08b811b0226381a447c4990f570804844867e8f4b223c3d58b690f4a2d923d5c7ab0f7a2dba447cb6b16da1e9c5b1487f8bee11922f9c7130b4a2f522e4c5f10be617243c7849f0d09154e1f8855290df0a243138654821304140848e5e8aa7154c8dc43d387a61d7c6fe81211c65219e510850f0a322d7a3afc86713c61d7c734486787a638ba379c6f30de21182417cbaf20cd09462a9895a81d303a420c8250904f14842ac47fb8ab203623dac48f1ba51e7613982b68f031a84030828e87ff456c1ff42018cfe0804342477797a62c143008bd08ebf045408d8e00838f0b040e34743899e135c86946f5868605ca31fc10501f634e431f86f50922358238dc2830cb91bd66128c23092635942dd903b09aa1ffc2ec8f1518d2148c64e46d9a0761ffc8cd8f948c7f041407d8d530ebe045c31f43218eda0c82333c28310dd18fe69c8d5b184a308c31f866189263592327c5250e5a156a31fc76d09aa2aec4474321a4120c84566463b97f22fec3da8bb887f316f41fc411fa1062c542334105820a047c6b084930c7e04440828d530b7601f407d8c23079630946b2876d06ca217c31d8d630902122424385250c9e1aac3508d69162a1e446b3859910cd193e25991f50ca918fe0828d5e8c67189c13992088c27095414b87fa880b4654202437d8e1e1c3423a4207840e0df2307c5230a4a49bc32a46079802300c3da8bbe8c0b179c27c4603a32a44fa1b4c339066a05ca067c369019d17f601984d50f0117e63b18273149d17de94988cc8bd709c451d45838a4216bc2bc85548aff1cb46f9457b86860cd410b45618afe225228fc41302e5141631086a119dd0a4e2908292894709fc02a444b817e147a0b7c4c302dd0fd60968527051a31d40b94215825608521edc0d906310be60fb82f9042d038e41880e286eb125c294848c86bf13942e0431d953e0c72190c487246a498a18ec627062e06ec2ee803506390c262668c9c85f30cd415d4041808217ac23c42f78d421a12111c5e50532088a177c6210d460f020b8c4d302e10b86543800f08ed0ad601984670c6e29ea14fc49f0d3e3ee207ac451053e103c07a425d84ba00c499942798692085a12ec6f5266d02e605c8bcc84a30f7494c424b8e663a2c32c4183a44217748ee92b50aa6060a10ac02b03b9084632f879b0d221df47458be3181a180c3038c110e362cba107c06b06bd078e3c3877681af30cc063c1cd00da1b7419f80c70be2125423f80d7002e11dc4ef89af03c5035e03686dd067e031c2f8849508fe12cc36986cd06663c4c06b847710fe277c2b88035243e08542f0860a81af01b436e833f018e17c424a847f09661b4c0e686cd001e2a1c23280d70bc2487c2a081e38922311a06bc6dd067e031c2f8800f150e11cc036849508fe12cc36986cd06663c4c0e6840101ae078c1788211135e1b942a68c430db20cf41c8806d0495035e20086dd067e031c2f8800f150e11cc036849508fe12cc3698065039a1b6419e82f505da035c10783910b720842107c06d09661b341998f13060e0c1412882110dca153c2a683f306b6083c66d4251842201b418383050dca153c2a683f306b62ab46e04211892624f206bc40106820ccc06b86cd1e260734025806d0db21b7c1838305061626bc2d984db0ede025c190814b06ea15ec108824b956e314a108c06d19da232c679874102e9083e036850518a5031e36683331e2601b436e86d9067e031c24a847f06a211d423c84b305ca08544ef80170ae225742008575091a02c431940c78d9a0ccc789820f0682019406b806d067e0cf436f830509e2010c43f804702d6084410a82f50802031c128824b187a11f46214251895a116446289a3194d092e4da89b70bfa26ca108c6cd06663c4c1a080d700da17d41a88459095a128a107c06d067e0ccc01a80d5042a0d4206ac33f066600d422e821501a907360318c16830b1df40c241c981fa054c4f641758f3e28f45e540d580da1b74366833f066611fc78985f10be901b606a823d0392083c0ba806d123d07260ba820f01aa08f40e48cd704a209e20e4c1750096083c06a823d04ba237c489417582ea07240e680d5041e08f419f8333042e078c46f8cac839b084410780d5047a0cfc1998245039a32ba108c20f01aa08f419f83331972073610b81e2839305d406a8211049609040e681c918d5092e06a823d11d2083c656894918bd08461078c65129232ba0e6c17511e6072619986cd0d56442c19e86a1041e035411e88e9067e0ad410b8949197632f455f829915fa1c4c658417581aa08f412588e902ea083c06a88e51996091c65f417581aa08f412588e9039201840ba41c9841e035419f833d06660d044958c6482eb0ccc12586ab067a1a8410780d5047a23a419f82b50da607141088307060a11541fa864d0bf20c140ba81c9039a2bd2125c20f01aa08f41258cd7047e) (ReplayFast.packedGroup 6 0x191a108c55f042119ce3398bea8643170c3af414182820c822e4c6a90f01088e34782228993121c26444e7868617220b4c04702d10d2e1a5834705661c3203bc07709cd1b2636486d50ee5085e19d834b042d130658b84c08f7b1cec25f86e08f732edc51087aa8f6f06a40d985588f63042c3a74685808a012472b82971bf1104620886848f53288c3f38b5c8f471e8c3d48acf0f822aca3d4c7c30f791e8e5628ac30f7e2ac23cfcaa70e9f389c0828ef88a27248c48c851311dd0e1e548873b070d0ed61da8dc08a1314245d18b8f07522f0a1cecb5116920e745ab42cb8a5a163a163c2cb15662a0c1638a9885971d3c16582c914f11d3e53b82d3152d056e927815b213d18ee31d874f17fe1efc5de474f8f721edc3d88bba874722d454d8aa107462a72382c9b9139e144c47f43b18762181e303892d17fe1e8c5dd43b187623702304c99b0c122672342c20105661a12284c8d7173e0e745d4442191de248c284891a877f108420e86848247048c1df8e808247048c0858f7a8df31be48604675870a03ca30bc7870b6e1fda306c97721322fe43d48bb8877f043c71343b994fe0ee430b867487732b3c3068ac8876b1c1470781211d0105d63cf8175116e1d3c3d88bc887630ed41dc8b9907622ef21dcc3bf07722e2a1dacb4916ce0ed45ab48bd917a2722629c02f12b9039e12080e6987b1cec1c940a38852028a61cd24f02b60e4a58fc1670f1e1622581cb1f1605247e015812b00a9081e11e891f040d2c7e58f87a3164130b60128f068a77091c29d49e98206054c2cb89e8985720ec41c8831102644ca4f4c9e9107210ca28ec0bf0a3930962d080bf041d303614b815720a9302e3788f129813097c12a8da495a708fc786492b8b4224aa55ac7a915a522be26a84168f7b1ef455a4767865a1c043b3855a86170c2c1828341066622ba603c28724111bee0ab86fa980711f4398c03d0e6115ae852856a97f700f48f648d5817213ca2d1c16711a9063e21785a3031d2f5651783188e630c7c8f6469f804a044482c92388caf127c5ea43178c4217748ee831d062e09bc32b865b0e621a7c8dc49b19362488a5f9c297047e27725f1c33505652f5e23e8d1097ab18842fb833109192f4e1058d0697a3422416147cd8f1a1e0c2e0407380e601c42994081808e052c040471d8e561f343b94601808e1c72237c60108dd0b0e34182c305652ec61428bb0979b011c939441f8d3a107a542cc9b1b4929fe5418a7f0c122a125dfcbbf1a452f2e0fe86828e9b0ccc19f82170e992efe1298d28976f0d0c84482c297631774837464f8c9e0ef2141c621050607d238dc5dd0e350436086863e974b493c3fb41e9a4fe3652049c09303d12e4695a91e51b652e0e08b8b82823304640888f32970b04740828f371b792e0e0888f24970309641218fe48e371db438d4b7f816623125bec4d724c52cbe34f8b2e89f3466c01a846709f24aca5bcc78d18292dde26691dc96eb18949484b6f8c4613e25b6c4bb09d9112e263844a96c3189c1398b6096d72ebc2334b6988b21552551c875098a054426e8aa320e92d962938f1896c7081c2ad4b259b4236f46b28de10a5a2c92001c30f023a000a131c26304be36f214fc621053d26c640d829713612d7e2f28ab683c7232c0f146ff8dfe0c625a0c20b1a792ce609f802b03ba30bc4e44a45893e2912465c49f11950d361a6834702d6318a3bfc62704e61dfa59ac49f0a42264c02292d9027e1d0c9634b2f8c424792595c99325692c9e55f8db3085a3692592c26907162ec2591c0631b492556316849f058241cc24641d3807a2552005c00b03a52bfe68f8d290176349257ec07115f731d46384af5893e333c4c948dda0d60a6c46e4ad186323374666417b805205ea566c62704ea195a55fc429176d0f26129830f0e8a0f2255dc11b0206356a351c26b0cb10e36351838c956f00f455b427784ee11121c6c27d0eae4b7211bc38d046d2ade15090f6955b091c8d14aab83fa17c2073c29701cd2aa62478d7a80f304c403c92d2844315e42ab40e786fe057490b8815106241b4073800b04410e0e20e91370575089e1c1823881bf037c1134a918e760e5a388c8210005160e3b285828e1b1c343884a4f882a1f3c96d4a458f0e1eaa2ffc0230ee1131629092c4883f10ac16d43eba2c2464c2ff43698bba1972171c2e307d60b5a0eac67d083d02d6311848c8157011c298928a81171bf48c04087827e4b0c022852700e200ac26280f318ea05cc1b480ab235e02d490a8097233a0752001c08b0006021a414c369105205ca20bc7270eda105a51ec41b127e1c7a0fec1fd040600823ccc34300821e62510d18d18ce0e424f5c20b1b21278e02484970b5a1234440899318d927362498dae9357125423f8477135611d24e3c7d5092e22ea223c4470ff107965ef81e4936f137c01e80dc936b0ce48ba49b39dfe3bbc0808f1e93070bd410b497582023bda4aec12f1159256e2478dc88ddf1cac37791d092871f3c735493d878e39141238e54881f103c1c94279867209e2495c15713051e5624387948bff09042ff43f982760fe2469c27d1db50a4e2d782928307234c0c14913808a1632480c25b12e91d3e3d6874e886f148421b431d85060c7235ec4990d79158625d8560808312740204439882a10e23a7c68b13d5)) (q (ReplayFast.packedGroup 6 0x1d468282930cbe106c1a98d72883711f46ba42938526341432f835380c60b8e24a8045165200bc4d5847f150e1bf43878019099a02e427785ad093626bc32089cb0b8a01b4359903f233e31b43c2875302623d548ad83ff1e261fca149cd051a42018c6b988c31add01d6030807510fa01945cb81d0847f1aac3f3407580ca33fc688807508f616ec5eb8d0b1a1e0a6c24a84b3047e47e4355841b1a0e346c68181b71a1246dc2fd423f8b761254259865f1356342c14d8c171832345c359829305c6341c8cd803523222a1c2eb808b232a1d4c1fc8303047d0b8e349829b0416095c1d384cb05c50a4e68b8c191a16148414987cb06a6343448082b7051e342415a8b31080e0dfc681407599fe01d468843c78efa0f1a2fdcd15020f16643d4407583a212542dd847f0966342c03a91f90d56084c6838d1b041606dc5828d090b3246dc68a40758536074424a85bb08fe12cc036868b0cbe26ac38786b31a2e17ec68a8ab5233600d48c885d7232a2a1c1fc84cd020e01d42774ab58536197c1098d070416095c2e883a715ee2c1c01b8fa88bf7345c2dd84b30526343412d87cb056e17ea3e5c06d0b761f2c0ca89c68f9701b475288bb0f961afa0e8ccff1a1e230c72e8c611a1500261d382d7001207444274ab39802273c399449b8936495235dcb29135600bc54380d9975e036220dc0470a4e190c181439588360e5435d48f591ea161250ec4970191253e70588591bed23862f2861d17da14345fb483f8b5a125c2908f550b0a059489e84f1152e210435f44439a12110c67f46e9854228f22acc8e115b5139e293855883a320fc0e842ad855a139c37445598262156228ec04514390e26263851c830309a41c481809123055c44848e78606109a422c0271859077e47381de836f082c0db445788ae48648ea436b86d6022a048c0330122118a335cd29053636fa285d03f03de142a11fc1071a2906de0db823f108911c63c3894f0162121c23891b28ac315840da44cb806e132a2f1c5e30cd5041e6808d0d1a06041c6494aa7885629e2353c62704ea196a2a8c64b16b1038e293812d15f9037e0a980e3102a037c91e44138a42127c1a685af098a21d4353878709d613940b5855108252a862498d7a81bf002400380de953b207491e4a9b82aa35e46b181531a61043e0878db91aee04046b0410f821e2aec6b84a99891e373a4ddc4911bb518fe085863e8d5b1d8435686a2820f0f2c68181071a01104e20987f485f300bc4e1862704ea0be446d91bd179e089a103c2071376156a54bc13b05712a4695a92ca84cb09946c247e58ba602648ca83110fc9008e26980230ab52876465863703111bfe19684d30dfd169e0a985a691db0c3c50e46f38de61c6246ec27d0eda04ec5b148b986222c2c277440782c6101a2dec5bd0ec21a1a35cc4d50d71181626a89d686c312446854189877a467c26c86052581042629a81090311043e08d810f1aa50be601781dd04ea189c48991bd06c109be18884ef0a5e03ca0f3c0352156177413781bb05f2079a451c48f1bcd203e2498dc88e731244375c48f1a2d055637d81548d47189c351436b89360b0204fc37d0725026601991a101320dac04f454385da0bc41bc43938bb21baa15ac3930e72150a05acb75056a02d496047118a5a2bea11ac1c1046918de268863685cf09ac31380350bba42ac0fa82e7246d1bae9088bcc866b1c4442443018026119215dd1dd0bba32920dfc26b1145007e47682730c4e2d841c58239003e06fc0e082bb06020d1c19a841d0dd61da4407865a8b2f2ccc0298a9683af046c2cb81d6906f1a3c46e440b8416174420541d782ae22e467540298416174401481d68ebb124c807468789aa1a1a3a5c81d0e950386083815d00d61d7441b80e0950712d42aa4083861e047404149c99392383a53fc49320491ea63d4921694f30964012811d229914263ab8658884f1fd43fc9049039e1422104c42704120b5251ec47d151527d65f48b6b0bd9278e2f284df17e91f9e3b087e713a127266428e2682ab34840aa8d1e80b31bec02c440f8202103a219c1010b36103e6158432867f103c5d241e186820cfc0f045ab88ea00fc18885aa8a17135428549b99a9a374c05f8d7a8da31b14368499d8ba2348a0e8c20b0ba207424c1c345072525de6438884888f16f43b284468c9f1b2c5f2450ba3360c642eb9195005e011409f850b23f6193a49ec11313e924b62478dd88c0b432430248ff84b636ea06cc0d9011501460288f1890df0afc06b827b233621ba46bd2b5077522de34883c690df17745bb920e90cf21bc32e463b8bb219521b5c5dd06d50f1e3cd8bfd0aca3a2c97c863a875b0eb41e38e6c8f8312446ee47338e661e4439a848c8f5f114c5938bb8828309f40a047a9a14a1d723d3c8670f510e965d383a5172918364bb860d0f4e1f043d78c108f4f18344bb8bc50f4e2f0245acacf156a2aca3f3c4870a4a148c5c38654835b15540d6855a86d309ec1b44543987a3fec84f415b8a86056a3dfc48117b9112e2d0844a88071a4c20140798a4601e23dec52113c50eb61cd893c82830eb40a04223848a088a3c0c3070f790e1e24383868df31c2c37c408b8e1e022a113c487044d0db61b689828dd31a9c374475f90ba28f2386c31d237501de29480768bab17545b74647808e) (ReplayFast.packedGroup 6 0x20a25ec0651ad512162498d8e84cb09946c7444392ee216216ac42904a60b5221dc075005a017a1c1c0b909dd0b6e0bb815301fa27b41c189f2844702fc69e41f9817e24f20c1c39b02ee054c080855907fe165a016c2db081a34b432f806302ee0b8c0168223050a060c8fc85dd03f21c2410b84af0be9088e21d865f00c605dc20682e3088634ac69982231a49110e21d865f00c605dc20682e3207e00b47cb826d027e07e4068836b1a5634a469985e504b6289221dc063081a349a111c47d0445038e043849701c510360bb865f081a0afc171843b188a060c6e987171b8510ee349829b207e31846208db503063724221843b026221347cb92a71b31110e6e48d5d1b6a096c0a989d4881b05dc32f806305c636a403182f502623e5c91083d79b4e36bc3748d9485d3166c45242db80c60ba416d436b817e347216dcd2d0cbe05dc1718d231a4e082c0db8693005e01146958d250bca11f42f58d29177e10a416d884d10a2220c45088590c3e34c44ce8521092e163469942e980c601140bb865f005e0ba417181e106d6270c6c48da905361a4c6db8dc30852094c5f3436b85520dac0db8c61005e270c0bb8d99167236d46a2827501a21bfc129827685d300bc02281770cbe0b8c0f082e907ae36a40048dd287af0ba41b5800906f731846e4436b85ea04c46d3832388fa2d143d48c371b5a271c6ca42f58fd2369c1308d59153a2232174cd890553360c6308d86854f23cc1304277817e23b2133c88704c1017e02f8d1283a3125423c8ae9001e2a1a02fc075097a0c8c0e88c5b00be1abc43741d18646074402f86af04ce31cc43742678cbe073c43541d180be1abc29084970b5a264c437405f80be33fa0e3c5a506f5017e1918d11038e017c32f81cf892a11fc8c8803513562a1c2eb84b509de0d242f7803e838f017c2d682bf02ee197c23f9191006a2e5c4d58a8701ae26bc2eb80d106d61ac41758d011a12346c05f82a101d3169451640a99a2a34342068d0280bf017c15f8d111396074202fc1771a22019c0548bd91396071c0e782a91396071c5ec81770cbe464401a87d708c603a45f480d101a6017c13b84ff0d62166c8518776839f02a40e38267039d09de3f38e6e839f06ec02481772336464401a87d708c6035c46a80d1099a073c27f85410952123460c90e6839f073c8518f64838f26bc03689cb02ee197c06782a6815305dc06b80671a2211ec0bb81c7015209da154c5b900be0a847268b451ca109de074827680bf017c348868d1d11017e02f85e5147a2adc729427797b2016c40b8887129e343a054c0350cbe01240dd88d5095a00d413b82a9023e0b940dd8267009200d491b8f6508b22314054922685530aa413386b105ca0ba47b281cf23b509de0dd826723361cfc854863123ae121c13b82f507ae11642aa855707ba1dc21ebc03520760edc0f591e107ae121217ac267006a48dc7b2845907ae155213bc6b104ee0bd497742778376099c318873f006a466c91b8f6505fa09dc22c90dd13ae4b9a0e3c1770cbe033c0e342a79a2e110c68741c788f616b4074849717b2016c40b8887038e13742368d0e838f14842c2877b038d08364bf89810a0623da0e3c8b30cd103a61508d08819f16b424b8521132600d48cd804904ce06ec0e388bb138e01dc1db86bf01d20aa4153820d00863d9401081cf019e2dfa074c497058216b429089930e7e03a41ee8ea50d861e2c21c86b1041a1b9a3cbc5b9100d0fbe2d684970a4201240dd82c1091a1e5405c84f1227a1b2c35f87d50ee20fbc1f88f648e2f0a6c835861da4d61c5a2e7c1570b9d017e7268e6f1ce20a840ab88c924d6017a25ec07502ee019c67f84bd1a21173e0a98e20897b18744358a4d092a1abc0bb84bd08f612cc5cb85b91a0202fc2e744bd90d6293468a815714a212f22e7cd150cbe346c34887130efa1c0c5ed8b130f2e304225ec4950d5e05dc32f847f172e26ac48084b301a2173c50684bd155d294605f8b971a0129363578a4988fe26ba435cd0f17b2272c8a48889111a229c40e8a4d1a2a055c4358a491a360a843568d08949b125c06487a91a11187630e8cfe8e07240c3998a628c3b344430e87031a2e341c2e88901892a05dc32f847f172e26ac0688d01017e240410ec6b10439240668a865f1a360864389877d14ca420c52d461d8e061872470ca4d24ce284a30ecd11139623844e58bd91a1e22cc68a84df0c3a055c2cd86b10b722b949338bee91c3240471e47038e0616b423f8b97128a1ac46888d0702ee034468b8d1b1a0217442d28713017e295c8418a508e0734443818d07139622cc47049cb88fa343a470cbd91a1e187668b8d1b22921744389861c8e071c0c459c68d1a2d1c0e0e686b11a1e125c2d689af08f6341c38188b311c2110c68b48e18a42264c32f8881117617b468b85d111c10026105869304ae002400083a68013082c14d869304ae0022383c5ad104d187644587070c3924065a28e4084231284108426188fa382a0d2c261034923d635786328fcf28f4741433582260c3c19a8aac8f9711f43d4ce0b226a49fa2bfc5ad0faa15fc41341079aea35fc0838d7881c336cc6d28d591a8236a46d6859901c117ee47a8586899706547aa431f863e41aa1a9c13b0eda217a03ac0751aee01d40308d12852736ac4618d2e80eb))) (q (q (ReplayFast.packedGroup 6 0x1d5c68644ab80c630640e6865f0092123c68b8627078607b419a8d1502ae211c0e88d0e866b125c1ba8a7a8273002c32f8139099e14d403180d11a0a34042d08035017e0c7c19a88b305ce05ea18fc31f039d0cd632f8d0f139627d42f28a5d147e12ac5294139899e018c00580d11a0e340437586af0016341408a80bf098e30640e6865f0272342419a8d0d02f611fc24a89ab09ba224468a832909ca346c3ef8691120629ea0bdcd091a1e272c3d441398d5e002c6828115098e168460c81cd0092189c1e186a30e7a14fc44d889f11062084130817b1a1e04e468144cf80c6017a25ece4d14d23852005c06102ee002a205c4970afd007e54f801e84af095c205447382ee1eba1c4c5a107110be646882f88413094c104421988560862055c6d70155074623f81d08807121c3df43bd8d9a0ef2141c6a105050fbe24c92a087af382402381051bde011407e8e2102ae37b21e4c37d0c8d0ec63f983b086c7134c301421982420f22055c6cf0155057634984028017038432f836300ca08641eb81cf0016079c914815d18c208fa0aed1f908f648a41f7400b8cbe073c00580d702ba16ec61b86d887af086432f829d07ae47e40f3847b08fe111e2488d9d0f5237121f7c4911fb21ea480043d7853a0a4e24989ba847f12446e24219806a197c10c81cf07ae17748fc91dd03ce100423d82b707de08fc2488292847f197c0e784010bba466c5bb829b18c21a4c6a28c411b8e199c6da8c8514f235742158129047e37321f7c0d30cbe36546d38dad07de0a842f284df13ea2dea1f7c3ef186e1a2c3488b9087af273432f81cf0015086624885b504320f5c8fc847f08f60a4c8fc840123ba177424b865f233614845bb8993242212bc32a87550bf619dc27c43ef9b2a100c6d343d787de197c2da84970d6612cc23f800b07ad0fbe2da84970cbe1acc259847f08f600d416084fd107e0fbc2bd87928433125c2da82190bba47e48ee84010d5611ec23f844705270a4c6e244478a422cac8f24219892e16d401a84cf08e60ccc366806d0e9a3c4c259828f08f611fc223821888e716d401a865f097a464423185d708e626ac18f808b0a421d4c3c284cb0ff5133e24b85b5006a0124267806d026a078227ec29314fd133e24b82c1006a197c25e919108c6175c04589ab08e512f623f8473801627321dec6c50d961b1c26c83bc876f2c5484183b688af2314059809c8847124c6d0421984320a846ce440388fa2d7a1b1c0e105ae47e423f8d0f05ae197c03281e704c2222c4638d0b0806342216bc2d71a2d0c7e01a847f13562a1c8c884e50bbe136a16bc48f00bd07b631383c304d6115a09cd271199103860f6813901c2081e2488d7683db04e4682415d89221d7209cc0e100ca05740f6820705ae125418f84910fc204e218fc4911b150b5e16b849104960c7c6e242d789223184811420781c201940ae81ed092236aa0f6cd0700be084c32f8d151a16164c14d820b0d26123c68b81ed0b7e346c3be82071a1e11fc4d581d109ba178a0f6cd150cbe2c6c57c86ab03da346c3be8b2082bb019416b84910426057468384970b6a342c14d820b18c2343c23f83290966346c2cf8713163a254c57c821f212e2dd42b38b0282bb057468580091a2d0b5e24b80e100be20d46c581399b560a6c12a869318c20b5c4ee81391b890aa62ec84d923410976125825d1b8a3674902826084bb3f0c3d48fae849711f46e242199b8a2a2c6ed420784c2137c43d415d891e390a083c7d5099e1ef2070c0e1020e05745cb816f9ade31846b9415d82ba14d403a86af0cbe40ec5cb8be91ad635cc130888520da481c6b68a1d04d61ab46bc824b06c635fa0aec535154201d2083c0e10a6a01d40328033172e16ec3ff8331026e13549638c691e2a1a1c14e903b0fae197c15481070b7a252c326865323ea33bc3998c090f4a315a083cb97053a066c1d3800b89260dea001c25f0aae204440688431042000c0b7800a81071df4381400b8016020a044c30f010613f404440e1820e14d403a80e11a7a350414d869318c2082c12a8d4513ba0b5c24a813881c314d403a81070432097403382130cbe16ec070813b0eda0d94360885f020a1204244815d0536082c12a8a750f3a29da0aecc33186e36b46ac815d040e20ca1d3cda71b5a300c6ac40e18cbe30242118473092a03846d2866b150a1a4c1d382d7027300dc426847f08f2219409c40e1884611cc60485571022214c425920701c20a6c349893881c312546ca847f143a236c25985270d560382239cc091b4e36d414d8693041641fc2ab442398c209846d288851016155a12ecd831ad60a6c34985bb04ba0d943608d8d020a324c6aa425d8b76361453c84230856364c3b086ab11cd08660128485092636bc14d8693041609540db92ad05ae36840a8884f170a321a083c10700ca34ea083c5030d5e12f415f80d70a6a01d40328c2904321db447a827d078235b418682a1240e212444382611ae64ad423f82ff0d7e08740838d5284331abc32f8d71061e156423f89ab092a26bc1888019043a35e40e88d7f04321df423986910e2627940108ba104ba30422accd7104be197c6b982610bca22142ac906d240e35b22c6c65f1b8e37343be8599116d156613583c317d2482c5a54557804e2c22281c53500ea01945504083804e) (ReplayFast.packedGroup 6 0x36ba0f6c1ed007e30cc6d58b971b4e0bd4096832283db00fc1b041d1892e41920dfc6b7051a0f94038812d071e041c4144019805e0114594849508fe2a1c4d5801909a202e453d84ee827300fc005806681d314d421d40cf8096019a01fc139007e0afc00580d7019e09ec2ee91dd16ee1abc38d81f506d220b445586230a9a1be41db8c5706760d1c2bd40cf81d2002c281803f0272133c06781bf01a236844dc87a91b92125423f821d04c637a2074c00b0a0600fc09c84cf019e06fc068865f08f611f48fc8dc91b4226e424a81cf054208742d689af1bd20bac07441bfa4521f5c5cb82110ab23682067c4cf007e0afc06b81390a06002c32f82e70ace3724067928f1bc104e601f8139037e074426781ed03a206fc01f81390cbe0c7c22341ed857e035c0f682110f5230bc15d8da084230afc06b8c41057637220f6c47f23f226ea0e8c03f02720b9c11841bf807e04e423d91f9052505fe0018dba816b012424a847f13562a1c1be801908ca02e425a86fd0581027e13482368107073c2b3847f1356069c2728c4905ad020608891ac807f00fc281813900960afc005865f01ae1abc0bf849508fe26ac1be8083013e00cc1548a8708ca134490889c5037e02040e884ef06924752040c03308ca0df494980b509d6005c04082bd122106fe13e8508813f1abc24a847f096626ac15f80d700960364397800f08f208e455785d9057a475482083371e2625b40a7814704fa027c222835e810700fc357817f092a11fc25985910cbe26ac26e837d057e035c09c850300162e5c10e89af01a207440f68083037e174c2ec82bd23aa41048ca8349066e0d0c8e68463002233248f986490fb60bf422881330422055c9248d3f10da355a108cd9f1ac6054c92441bf88fe12541be846108ca4ad42a080111991020e32f82231b1a364c348808282ff04e40bf825d02fe04e40df803e82ff04e4281803f02fe0afc06b84d520761f5c2e9847b0422105c13382a724921ea40a98d5c84231abc0248627143a1ab447a86a30e7a0844620858d0942473a108c50304c24a3c4458dbb1bca22a42d287c682ff04e40bf821104bb124412e4211827200fc0bf81bf8092189c1e1823f057e035c09c8503251e12446ec8c49066905fe01f81390a0606fc1088267004e09ac6a28d99022205fa135c1390a0611f4130928f0f5222146cf8d3f101616b42ab86c11b2d099e6c387cb1b0108460df8527001600fc06886af0272140c32f826b078607b450e86ad11ea1a8c46d85d9065a0994133928f1b9a08442c642679a9636ec12f827684cb361c9478d8c837f00fc09c85030016197c13281bf054e492490381531092099c6ae42a78a0636641538d56837f1abc02583c303da1ab447a86a321061cdc0a287551502303c8c482e5037d09962818d87054e3552119c71315cd05fe903824910a900fe0bf81390a06197c0198233092a11fc5cb89ab150e119437e84d119aa419c2e185c508f200fc00b84ef199215c42be84b30d620bec5ce88cf0ede1694303423382fe04e4281880f054e0984446881d20ea0544330828d0463133c4dd417f8272140c15f800b0cbe035c0bf8231092a11fc4d580d10b2e08cc06c800f002211e417984b304722abc327886919aa475466483490ae22254299423988be2ebc1cf903d0c1508ce10e88cf0b4a1a4438986f314ae12c452f423182fe04e4407847d0f52108a0bfc2bf01ae04e4281804b0016197c132849508fe26ac06880190b2e05fc11883770e5e0364007847905e612cc119838b028e121450085b30d22233a119c2390cf608ca242c14702da28044f6868d0b4d0bce32f86b1119e169438982f281b311fc54380d908c90dde32f849508fe00644d582bf01ae087424288cf001e1694348871308f20bcc3798a5e85e70ddc2588a5684c7169434886e28463125423f801901a226ac15f80d700961cdc1318a1f13e2053c0a2821d090a149c007888108f217bc81e8337142e1c8430d8a2882ff0344025865f04d21cdc0bf8231029e0bb417989ef0c322802118c2690cbe125423f801906fa26ac02482bf01ae08742428013001e11e42cf82310289167e02482bf01ae197c4e3873305e60b7c5028a010cc627ca0bfc26908fe05fc0a789f88b2f124c4dc417f84d208f424a847f00320df44d58049057e035c10e84850026003c23c817f0463149c440848d0bde08c41a4834301f205cc17989ae82ff05144e38a8d13f205b40bf8a6e890b11fc24a837d00922a1c05c88bb253d099610d81390a0609941cd880f054e11f41308b45111a207482d9075052a05442498b2484cb04e42818737101e1214131c26304c9121609c8261110a202c02680270909028605082608aff0da42ee91dd04f621bc1e2882d0a9a0cec1a387090e1632ac2bdc4510c19159e01a849508fe073c543837d1175156623d87a88a0704e424881390096038400585030d5e30a44378d768a0704e427ec00b1541133e24981388957482c196870106310b5e8cf91908583439c44a4247848e29042568a54848f1a2c25786e282f7304c6e0413982f6018c09c81cd1832091c15dc6af04f60aea123c06305ad069e24b82c082f704e4267806301c200cc0e68d07183212ac68486eb0d5e05ec154847f092a2a1c23284d1072627149088d0302a6069c11e82470cb2)) (q (ReplayFast.packedGroup 6 0x98696c86291196127c2908261134216b44c940e98b5a2cd203cc0ff03ea01e404380a9172e0e9a03cc0a901fe07d407480d100f205b4135816d01a203a46d6827782ae099c2dc8b2708a6282a135d151186600bc2f582051b5a099e2cd81571421081624c84ad09624bf41a5817080f302a407f849903ea08142938f190262454461992250516466c61b8527091a18a478c836300f24322102d1510932149c2468629207e0814133847b25fa09a6833909484cf36b45a28da684c7050c81f92650ab5098618c8131045e10942d792651e161b0a07fc0670153018c05480ff038d069624f84c510ea02dc0b583bf055a122c20940a980c607d4054887d015207d45cb81a501fe34540e6cb451a1d006626a84990a4e00620d2c1f5015204e629085ad0d52126426a903b0c0a10dc35f86f712ae04e426285850f1a1b0a09cc0b702d613c41568840815303fc68b80a908f603fc11180d103ea126435486e5096626bc2c881a502da173c09c847b06fa23c40e6817108c207a650790830a22285209cc5cf044603445ec8d1500b2491440c883d114e064409c8e1b01fa380a0d2c1f5015211ec35489af01fe272c10282628273345426f8d1b0ade1eb447040a981fe088c06881f50d5204e4054847f135e05b42e78a0c81531aa407f80d103ea343c0d28145015212642d687d5104e134c2bc81e90ee1088e05f8d00834b088c23485831a02346c05f826082731aa409c81a51a1e2924131c499008e149c246862b1e321aa40e6847f09660df40b88a87155e003c01a864f08ee22e44c184ee84c3169434b8246834b011c2938223093212343158f190d5216b457a81cd13422a8c8a78771043e466c14887a7034a341a09cc1391a1e08164588499008e149c246862908fe0df41b18205150e11843ac80350c9d04e6354813904472d1468a4139916204e20ecc2ab0c5a07644c5874883eb088c6d5822303e9097624c802f165211fc1be8a870c9e1bf4833928b180a170c09583c91ff216aa11bc02f165220bc5434231a48241d2111c063044603fc68b422380c6123c07f8d1283db31543f58487111a1d2c2c541e98c562de20efc7470e8205ea06ecbd91a1e137c06e41c7801234620dfc49f0a5a04ac8d38afc810b044404240ff819e0a4c24981df01fe054c0f48189037e372483b928f102e20646f08887112e20f4551846d1bd213dc40181c71b7a26e426a843683d3077c1498493092a03fc5cb847f137206fc35489af096616444528de083bf0a4c0ef8493031206fc354849901ae35946268dc9008e149c947848d1bc218ac2d68aa3027217fc8a741df852612542498b9708fe26e40df86a9135e12cc2c88d4d1bc204440ab89c1248a20e401b88631e0a3f6a0dfc0091bcd062623e8dc882ff00245a28dca82df00240aec491206d04e602381330b5a1f5457a89a081d302fc6a040e19e7205fc7e740b5817e353a055c3bd093211fc5c480ab06fa13440c440a1806613542fe81bf0e4d00fe23d87d7049500662fe8f190e4d002e100834e8013002400580a1003201d402580e1007e47e423f816e8143002400c84fd00e900660058009007e35bc14d813901d2006429a865f04ba028200cc0e90272077c05a8009001635b400580091852309c32f801902ba35ca0efc0e9016a0a6c09c88d100160024614865f003202860508d72827300240058aa881d3002400584911a0902d6004803f001635ba051c4970445002600480a3027200fc32f80b5005a07a412e80e8816b002c06881390cbe14d42d081df046e02fc12e8001016a125c0f6909508f61a4c12341ed805e01140f081ed0bba4a4c48982308003131c08a80bf13b60004042425d805e2ca435d8a870bb209720efc5a10a6a002c0688139005e00fc32f8c331a82077c05f8da713ea11f42f28a3f095a294a12ec6df09b5028e00480a30272197c130802d04ba03a2130c0090272028c32f853504ba123c1bd425d805e2ca435d831f150e08e636e9066846f00fc005865f183e31840ef8d44814700fc61981390016197c6d78c31186a350434681df1b4e11f413085e5147a2214445888905460a9444e88c7113207a449586650712112c2d08115098e028a0f4c02d1b55077e17186ba8147138438987150a7e1ff40ef4085817e0212004c1e90012028c09c422381b604ac03882150e21028e32f823702d2028c11180e8846f0aa406d802b008a00fc32f81cf03c207b41088ca9046331846c381b71b31084624b8b750c4e19cc1ba83350a7907b66308c40839f011424b8b7500562ca423f8a87135617742e983290116084c5ce806d0da60d42051c0db0cbe05a42d080b503ae028c26f8db482d3125423f89ab06fa277c00c40e998c2371205acc611b8d028e0ab856b19d5017e02486271991002602f81e9053600242d4840d0146376c6de85a10852075c08d8b931bc2359424b8168814710342d4829b0cbe1a3c2478db9085220dc12d90551b8a05440a981cf257e3582004c05f009607a407480a31bb607a402f80a3009603a40048d8a81471684247802b0536197c6258d8f18c206dc6e48da1016a14546b280a31b79017e0f4873900be124c6ed8b9706f507a60f68211007e30cc32f8c370032369c130888d103a07a401f821505e908460f68211007e36ac111c04b0875084601f81f5891e) (ReplayFast.packedGroup 6 0x6405a8079057e1e5c6f5842f0b4a02ec2d68a35117e024205dc797051a050c03c82bf017622fc28f84090ef20f340098a3a817701e40048019051a02d43cb8deb085e0344017811f057e02ec15b8797001228e451582970e263fd2073c5210b5a125c2fd827b23fa44f204ac7650b721ae2048c7970266149c4588047092e16b40e887070faa264c2fd876b07a212d489e840501ee11fc2e2830080ab002401880bf1c4a0ba4742403782a6055c7bf4031822203f471240198032015424c803700f20afc1468045037e04bc0f78193157e1dd4087803101ce2ac4029817b212a4bf44a280912106025427f866f076105ee15f84af015611ca073c49903de01140c987750056157c25684b125fa136426880e7173a05d4385857301de078486440e78eea37a40bd80e704b62d6a0c9c6a50b66078a097c49908a626d41ff86a50f0e16cc4c885890b1612ec67d91a481df15cc2ba867908e9039e6f481df1bbd02ae34c80ee806316942d08dde8033015401b807900620a3400c8dbb1bc23634214892d0fae135409f84ad0aba1cf40974019806e00c414680ab00f200640c889b712b502ae5c48b290472072200cc1570b360afc29a87d72076006496181c3095a076c0b6820b15ad00c602a803700f200c46de8de11896166c0ab840f251e35940558dc8806300dc0188055093201e415f828d008a064c07381e103a6123c0c841d3808a126426a813f040a142c963868881cf00dc24c8055051a064c03c848f172e37646238db91b3a02ac0738d60832709b40dd8f971e3204ac113413d82a610ca02ac28d006e04f403c82bf0b5200ac18581930426015413881f703a603a46ed8c4d008a232c5c4847f165218dc26c92c11322492c38c85c31aca040c54741f7851a00dc09e802b0616064c074805504e207dc2478d9c83ef0a3401b813d00f216a4015830b032603a402a823d091e0a5c15f88351b1646a434c907b109a2b4a0c9c28d006e04f4015805504e20c2c2d480790392074c2d4813d0056015411e8271091e070c0c98d9d1b3e36643eb847b168907260228b9704b9070e6c58b9704c9064e14b84352352371c4258157226106466ec803f031b2d146e240dd81ba34520bec4ad095e2b92097c69904ad03fe29085af0441030e0228087037214b43a1403780f20afc01b828d018603cc1308d4c81e700bc02284990a4216b44c980d104c5030e01b8d4d018600dc13040c3851a01e401b80d1057e0a8c0b6802f008a126407981e1018611ec97e80d31842352c6a281710b36055c26f8ae281e700bc022849908fe2ca41be8a870dca420c6a885a5183e352c0b881570465030e6a58b451a8902a60238cf480af12645b2403780f202fc0e480f3006e0a3402b85a1022a131c10780d101862ebc05480ff212a37a421781930e8a36f4833898d1ac903fe23d824701df1a746f440a98d4a16cc52a89ff00a6288c16282cf05a228b450c8a3503ee0db202bc0370392376a01bc0f3039202fc03c828d01a200dc2d08115098e083c07f8057018602a46e080ef13fe04bc6b440ef975e03bc256826881df37044c68d6881874bf42568a4680af1a942d9899113fe291c02984590c7100de01b80bf00ae0a442d28dde80af00dc02288cb017e00243cd86a50f0e26441258699048e298c02b92251402044c0be8187142628dc4b080c314620f340778ac71fc1015e3c3869914c61e6c0298a2704b609140618a3100ae116452c863d14c20f741284057863229143168d9c806f00bc022849f017e11fc594837d150e264437e8baf09b61b7c25b84b506ea255423a8fdb046e420c33c803709fe163c2c88151031a123c02b418d831a064407d8f0b157d015e41c881300ae0a5c6ce40f3839203cc6f080011bb503ce0e480bf00f203441458045005e070c13581e11bb2168408a84c7041e03fc6dd8d63005e01144c6812f13f627fc3688baf095a425437e80f309b509ae24c802f008a02fc23f8b29150e1bf42618baf09b6178425b84b5158e123423a866d096616446ec8115041e03fc6dd898d05023d6434c8245144d070e03c80bf03920344145800104d60a92079c4b9070a1f4456380f3083205cc1a481c3235d0a962cd829184960a42135c001005e02fc23f8b29150e1bf45d784db0bc212d47ed8037248a03ec0898f0b1b71072603c82bf01a212640e4828d008a09ac03c82bf054602fc6f08d650b3633da0e4c49901a201e415f828d008a0724135c5210b5a264c017826385460a4c4d0914f06321bdc02292d90c52232c2d6852104c6255c1358770852701b452481e08437014c50d41c980f20afc151816d005e02fc15f81c9054a086c14942a5822603f46ad85eb1aad0a4e4f6815302ae358a0e4c16d017e0afc0e4821b82860a4c13b81531ac507260b680bf0392086c0b680bf057e01146b18c23040a099a151c0450932149c4608f19091a0814314822f06c61c3c384834b095e13fa149c2bf0286014c13b88ff14110a4634c8246851b01e4145c2bf00cd09ee2d6852121fe3d52014c245005109862478d4883eb09144d841d39b4237240e98d8e81ff10a43a38192815310bc3a0819280f302a403c80091b6101e60fa80a901fe01e48a892d90c52232c24f8521186609841a683630b5a0c6435f82630d861bdc4ab826b8d4a0ffc8ad8f130899)))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c23f80670cfe0c8416f906e817f00040b6802307c2051c06880f713da02fc11184911a91043e1d18dc0820f188435086550fea1fbc1b88c0a81ef054c0ab85cf09223de2011c0190c4212643508a73000218d406881110a0a03dc290893f0b5a0374838847f00ce0afc1e091c901ae05143b388270faa008c3aa84cd08b209ec370906f0f1e25bc5a185430bd2268c85d8367021d03de00c8001022203440b68119028a019c24c86a10c42141407b875501f20044098813320de119c083854d250104ce3d58bb725b504c623f8a870a9a1af207cc4990c4212340e580f90a46151c27688c481ef0afc06b862109321a8453992dd0caa1a8c2e985d902b64654246855b08b22d0c176933f01ee334c6e083a112d9046600c82ef00cd04463508621165e1d842dc86e500ce11641e08680821f10846e081010e9d041e3508acb05ba0fba07cc4990d42188424681cb0806151c37686bc80bb01743d540f7922a0f5c49940a9860a0c1c199833d08aa0fda051c91707ae24d202ec39108060d0c844400180320174054800113b2028c07b809b813600246e589b71bc5000600c80a9005e257402e800901f2034405a8063000214b424b88db01fb0adc6a78ddd1b6236fc6d1811504820a5c10d89f281f30064054802f12ba01740048527026248843b380d11a9e36fc0fc8d90800300246a78de300023772054c05d0152039e0e380d580121f02054c0a90032035450e88ae81ab02a4296800900ba006402380d103a216b436080dd08fe038c06a81e081c7125c2d68993143a4ad407186bf065e0eb4325821f0f4d03764d786af00cd02a6004805d003202a40e380e701ee05bc06e8b45136e00fa07bc033092a11fc5c4837d1356119426889df0725039e02e80a9038e002405a811901ce037401e924502b9039e02e80a9003226ac4ef847f092a0df44d580d9001e11e407384870a5e49c444a8aaf06922ebc2f740e7892a11fc4d580d9001e11e4188837d008e3324312862311260d2419b83430f3213bc0b986cb096a19d407c8f13155e053c1e783dd0c821fc42e084b28153006407b80a924520282054c0f700ba071c0048019016a02a40048c5101cd03de1a0833d02e619c2073c0e1007a03dc07384a90d81039e00480e681ef038401e85270012011c24692b505fe039e5c192451bc5038e8ee91f9256a129424640e18012372a054c01900ba11fc8fc80a90c4a12541be852700be002405a80d1038e26ac4ef92b508c60bfc230800f01c20eb4937864908f2055c2748a090dea224a06ec491204d021694780091e4e2114042406b8a4e011c46d848d16fa105a02ec04700321884350849914e61234297852700d60e6c02e802f1762024405d8467150e07841c940bb945e18ec26d40918c42011c24c848d0a6248cc3508071042a04ac61c80e280bb01742488019246618840238499091a14c4297805d1a2a0064248800101ba340423f80c680bb01ac1cd80190c42011c24c848d0a4e14bc29892331bb200642cd815701760174063883907a627046a4405d8d42204c431805d0ada0a543bd83ee80d7006431080470932123429892330d4201ac038809101b60854015812b18722ec4071c3fb077e20a2048c06b003218840238499091a14bc298923301c600cc063847b08fe07840738dbb0122019a073c4910399038e03580190c42011c24c848d0a4e14bc2989233018e11fc0c840c78c4212643508a73138a031c03340bb88f611fc0c640918c4212643508a7311a609f43ef840325ba1bdc94b406b8032188424c86a114e648cc048806b005e25746dd89b700023c746488bcd1651024600c8621008e1264246852700d600bc4ae8db880d70a2c00c806b18a62c8a035c019246601ac0488dbb0002350a048c0190c42011c24c848d0a5e1a8453980d7179a1f7c033406b803218840238499091a149c6dc80190c42011c24c848d0a4e14bc3508a7301ae2f343ef8daa803301ac00c8009017501ae146809101ce125c0f7806a80f30afc15b84291ace368c14b818280d701e400c809101c6041c2148535001202d40354083822625d2035c009189e379c6b38d4f02a60404035818b107620e440f824f102620046d190771b22020c6e540e781c6006403c80e70012359c09e8de281c70a340228091003201e415f80090a4e04c407b87070816038c05a80d1020e10a408780fd13ed043e3ea85ad092e26d43e787e30b0a26bc23f913c820f00246df40e38262230408380e281ef0a34048801900f20afc0048087016a0344073842901ee03f60898d4e81ef04c44fb8453136a461c2dc826f09ce27fc4fe83af0a02280a073c009003202446df40558012015470640918032002404880bb9146026e0048ddc812b00246ee8c251acd02461468091012a14842d68538812b0a3404880bb003201e415f92c3001205b401b809501ee039c45f83df2086135404d40f7801237aa073c42f0b4a2b7c25687d681774b0c0a181b907ca021c3cb84d7064e1c1a048c28d0286006403c82bf0122125c29085ad0e0e1f543b285fb096a0b8c073409181220a340a180d10012006405a903f00f20afc0b6803713da03dc50580fd11d2281c05d85a5142212c4509869b05923cec16d8f8081fb00242dc82671bc503de2178187142216e405dcf3d01fa3e0a048c0d10012) (ReplayFast.packedGroup 6 0x29cc23f8b29150e12cc43f8bcd012a04f205ec62d008a00bc0f0826d1f2206ec8c18f97055e1cec076838707aa3d040f58279042e175c2ef919f00861e0425b84bb098102163528084813700046828079040d021e23e8d72810b12643c385b303d901ee03d8001155101ee03c80011aed01e603c8001010901e603c807b010e04fc015830b01d1021e03c804500f624fc03180f280f701e4000809b0fae021c23d8d53172e01ea04dc0790002026c6138c291af203441518d53017a35cc20d8730817b1264017804508fe2ca454386e5210613341b1817109fe171c1c1409b80c601e60008079010b00246be407980ce026c24f85211e32000403c85ad00ee1aa423d847f1ae62a8c6bf8713154224fc2bf82ef0a0a42ec3e98084813701e40008d790d52026c6a9816d017a35ec2bf82ef1ad635c4013825f0c7e031e54991e2817b026c37d80011aa61aa424c80bd08f61f5c37284b301a234ec6bf85910d2e21b42838a12817b000435487311ae611fc3728ae10d2e35fa04dc0010932480c3108aa0811f02f4261850f0e090216178897280f735cc3988d7880f300046824077935e014e354806680470bc44ca4019a2ca4242000c0190002008c029807700f6021403180db008a0aa40048c4f18a201e40e78210810b05a404d407b80a6039c03bc02300321f5c81d84d500ee04fc96184ad0ca6157203bc023003248a426a903b00a6002403b85210d7e10dc24b832f143a16b432991f3043e0eb44b440778046014c3eb847b172e00240bf8de280a7008c00080190c421a8424c8a7300a601ec35e82a9006611fc03b85210a5214ac198926f0dc2195404280db00c62b343b9812f053e1e1c10087f714860aca042c6a10c42195424c8a7300ce04443ef86c880ef006401182a900a61a8431088cd008a019c088807720de40ec32a82df217a0fba03bc01900f6014c466804500ce0afc06b80230222141400d86bd08fe00cc154862109321a8453985d308b2223c5db878d24de26b403b8085011e0bc48218ee725b9023e177855506de0f8c22b40858032014c022811100f61af423f85050d42000485d808502a635a2042c4f5134624ec4a083130a1a24da03dc0530032188424c86a114e6008c2d685b3055201ec02280db00c6232c2b9877307de080496e865504ea242c4f3407b8032014c011800100f614a429584ad018d01ee2d98505006601ec256846480f7233400b801b20e200cc2d6862109321a8453985d300ce12b415f846301ae4b041c6814b00f6248449186151549014e00c862109321a84539802300020214022802b01b6018c2468bb1117a084c60280950d7a11fc0f089d30e6a41242998073258212ec04c805325ba1bbc5278b0f118a20d4542808f0b420e741d282cf074d025624c8621008a12343508a73117a3014154806301b600ac06a81e113a61f3438e807315a24b7413a809503fa422206ac62109321a8453988bd0b820aa4022848d00c611fc5c4804109a214cc3e6875107de4b7413a82b3148610443f840958cfe1a0c16187cd03fe07ec0398020810b006424c86a10c42008c04a86bd00ce11fc15f80d7016a0214469827d02ba41ba05ac6bd08fe0aa431084990d4229cc81d84d50ba646542aa87610265025603380230066006431084990d4229cc15f80d7095a1f5c23284630b82174c96087cd0ea20fbc16f92dc810b00040b680f700f6052c538859b0b423762041c06907dd01764a689a7059e259201bc919123613ec49140318d42188483783f10ca9008e0008009004600c404a8d4e806300040118037008a0064017806305c600c40f0805c80f336c46df8da3048201e2018c031006e050c0008023001202d4068816d00c609dc6f140378062000400c8147028a1db401b80dd0d7e116403380558d5e0f1201bc001004600c407d8009016a034400c8147028a1db40b6803700ce1abc1e08369078a120c24386250c46020c0708055073208c2041c2bf01ae11fc4d58a0d043a022c0f44055801201540428f7f1e72020481440318046000400c8009006200bc25188ad03ba020c06a80d1016a03f2041c0831ed5035600c8031005e011401180010012034405a816f0526017624b85210b5a0d34264848c8063002401180010062038c06a805c806300c442b40e38012008c05a80d10032000403388ef057e035c0b784970a421c1c246876d01c505be0b6803713d901760048e251c1a309473f40238002006431086a10932008c022848d005e04c402e80bf029204f4143899906322a1c0aec13325b904c601786210932011424686a114e6148409e8319150e0cc42fb405d805e07740688bb10c421264022848d0d4204c420185050b96331402e813d0b82231202ec505005e188424c8045091a1a8429280f90caa017423f8a870a821af2098d22501a2188424c8045091a1a8408c813d0262194c18c4131805e2a1c0ee88ad00c6126435086210caa1764098814f9e260cdc5e8413d896e02ea098c02f25fa2a1c25687f9118a26d42794119965e1d842dc8ce6817f188424c8045091a1a842a5805325b9008e00c80010046051c1f080bf01a20444282813100ce141408c41318d42188405d84b508420dd208cc2bf01ae188424c86a114e6144c24685f7193e118416f84ad07de15f4462411189321a84310829f0652)) (q (ReplayFast.packedGroup 6 0x468423388c501fa004c0cc85f101e2301200ec0290932017435e847f001a1a84310848d0806262c007813320de031423d800100ca1db42a380f923ba06bc144823b0cfa183460a8dcc801b00a402e86bd08fe000424c8065001e1a8431087630ec200349198617148a1e1c14f843f0352067483782010822274c11480690b120db436d84f1017200cc00bc8050771003600780290ea21d843b1805d0d7a11fc23d800109320194350862114e600740d181a90fee00dc8388ac7091a0cfc00b8011008e023c075845901a641bc006828908024b042e681d5041a01e414b8d9d0922051a03cc0471b4a182403c8491014d00de5b688c5027a04948cb401d801e00a43a887610ec6017435e847f08f6000424c80650d421884539807b0092004400e8047067e05743fb803708b2034c837800d051210040458805104a4b0430485cd028a07542f48093041a0a5c07b408b82b2247201bc01b011e0264057803680f7003c01487510ec21d8c02e86bd08fe000424c80650d421884539848d00f6022c09e919708b601cc0f080f32582112421f81af015a4832079c7510ec2188424c848d00e61af422d9197096e41bc3b180650d4229cc3fb87890df202b41448315038207f40ea900d260a06d2056c6a10c4212645398317037a175419f820302c203c2045c029001e0174000849900ca01ec35e847f0c4212345b687610ec61a848d091dd04262c3c41a8a8506c20ee40908b4080f71af423f8621093212345b6875b0ea21d8c3508a730bba174c329845d08b21eac5db821303c22c3c527838524de2a148c484bf06b60264905405d801e00a424c86a10c4200042dd85b50b7e01ec00d8017002212b48fc846508c601940d981ab0362174c32981330426017423b80d701b2473404583390eae4832053ce171cb629a4730407b8b7e16d42dd84990d421884246872d095a06cc0d5807b0152029c23040a989321a8431087b880f71a842018621093229cc2f3807b155e029e2328033027901ee2ec865321d60fcc1c2926f232e12ec1704041827a46e48cb845b00e60fb430081fd012e02b4021400f80521a84310849914e6000496e86550bba003c03286bd08fe117422c81db0f562edc0208489011e25442aa81a3035e20d43fc810e808312340f0873513ce0e445b680f30ff1003e01486a10c42195496e84990c6a00040bb85bb0b6a16fc007801101c212b423181b3035606c40ed8cd31a3601040a587aa8083334c6d98047002e012424c804108ee47341a282b3058e04346ef4037808e0074008801701d6201401b400f805200042df85b50b761a8431086550ba6177496e849914e612343dc847f036606ac0cf800f00ca076c0548289014e288439a833d00f5029e35092dd05ee05d41158dc1014e048c4b640a980521884350849914e600042dd85b50b7e123432a87b9036606ac0078b8909a2019423f80a9138a1cd40ba80ff9a3612446ef400f88fe19542ee813d150e003c23b89df097613bc93783390e6a1cec85f83f701fd05a6073850480bb0174093894705a22562047c705011e26f428c88fc811f023c286890482bb293c20841599246140448d414b8e3e034c28d890511f623e41ae8906818b031438f82f6828f12f472841459b4a20ac03c409386e6024a09fc5611189049e02e82d3059a25c2087c3550f4614dc6d982d3056103fe0ba83b5021d03f61a4896b09e62312079c1af118903ae0a68047091a03ac01040e78eb6126435086210f923c4c17b820117c5038e34289c91d0d02ae58a9083063100a6014808780c2000203ccf6306fe3f62014c0e3000200a403c80e71b92345c4dd80651b5e0a742908d4d158e04144df8da080f3038c00085b5005211fc4c880ed093e12cc0368d1706fa01040738de90e2626ec0328daf053a14842bb8d4d158e0acc0828da101fa090c14b828f167900a624980790926038c0798001010e20fc24f85b50a42264c563829d01ce019460b8d0b1a0234246818d0f0156346c14b87130052341c1db835906fe343454b89a122e62782079c49301e503f654b813b12462682079c0e3000215dc2908ac700ca11fc02082b3132203b44d7806d093e16d44c98d0b1a3634243898245052e261c59e92d9229e26842e483f1258d039e2da849f008e05640b189270a5a469c97f88cb18c6168c09380d50026036405940e381ce378407380e11a2e038c6e489bb093200042dd8c4d031203cc3988d6481c7000423f8c4b1b5e2f1c6f485990e2626ec23f8bc701da16ec071930d04262c72073c49301cd03de6cc87311aad035624c85bb01a9038e24e847f06fa16ec07140e7891e345407080e681e70eac06a40ed962a420c55740e7893200046898c19182e16ec06a8d0301ce272c3988d0e81cf16ec6858c17183211fc3728d1b0b321c4c0718d07042617441058b1d21062c62071c47f0dca126401a9191076e175c54389cf06c50386032800081ab011c965809ba40618a41b1408790ea065407f4079891e344a000c009000201e46be407ba5822e2203cc07b0c4212643508a7300f20004613809b008a123406a80871ae603846b68275159a327c5e68d790e62354a070c09b000201ec5d88d6b00c635bc1058079184e03540438d73007a474c5f988170d3a221c6bf9301010a35e206ac62109320114246802f0d42) (ReplayFast.packedGroup 6 0x36a46eb829b010f1a4c553406f800202146218c4500de021c357843101174ad41e04087800236a40438d9b04860a5c2188085000216ec1b286c11ba2357c0828c94810f00046d4806f188a310c042807d0092189c18e82731b1209540438dd5003e0a6c6af8105192a374424b836506ea29ec51940878c4e1a845638633027901be042800123ba36240438d9b04e601946d482130416095404586a10bf201bc577408b800236a4012807d1baa007c349829b020a47a2043c085000247746c480871b52082c309869d1bae0c9421840878002311462188dd08610216000800880ff000421840578086015c000849900da18841779203002a36dc7c3807b800236246e88d5f0fa6009c063406d806a01a60008dd280af000401a91c91ba5005e0008dd11b862fec6af401589321aa439187490c5a0aac1fe87250092015c00b9049125e1f6443083630be2005454340178d52126431681d9002e11fc37240358926002e247800b006a18b402492d900bb00046e7403580da00d4021806900ba084c0308001006a002c5638031005e17ac02b816d0d6a01ec257869915b101ee97e87d70a9203442558a67140e2b5403f89b280d3010c03c40358926002c0008d11158e126405280350c5a238c8c180bd0e7611fc1be8a87096e0b5a005c4930016017400080691b3501b60008a9880d301a412280011b12317483d8031109a1a64569406980c601e2029c0011bae264423d808519d1002e247800b00c20172005c00b00ba018c0438078801701a4005849f006a0004259846508c601b42eb807b0016127c0348053096501a6005849f006a00042d985ad205e39cc7d08ce519c63fa434b804500c6400c1228297085e25845f3815102a640747b7847f0a3a036407782ca801701a4021800b00f20174043c0011b9e33a46ba8d9b207e00f434c8db7085207d202ec0011a21002e0218499006a0004259846508c64c24345806d0bae0174005807b808a373c6228362801700047278e311cea39ec122800a80d312b40344079800236a2034c0350002118c03484d51b9d01a600080350932118c03480451b9e310c622817080d3000401a84990086118c23285d700ba31cc6378e4f1c6239d47398363048a0a5c0ab85b90a9e1a6486780e501464ab430d894080bb035c72e900319a201141b140438002018c68840418c4229cc5e6403f8292299a01bc397057e310c6af8db71b3600a4214837f042600c45804033800237446af8db713d2373a018c20b1b1100ae248902c801b18b435088d104ea29cc4d2800c80532e1c5f040178e460aac0c0809f0721003e06d802b123e0a14048400d8d4241bc87592dc801710bc60640098926374a000c017001600243e08029001e000429a829d033600fc0064029801e005c0058009172e1f0200ec5b51289003e00b800b00121f0400480e1001636c40078d4f003a372c0148da303ce27ac109847d002e00042dd8a1d1bc6003426f81292592007c0698dbf023a29f2014c017001e002c0008009137e124408e81051bba36fc2dd876d06050076004800b1b62005c007800108fe12548fc82131b2227ac12a80211bd603b400e869d0e26184c5968af11b4612c41398b1d1b7e145c00140218d5616fc259401d88fe37ac0768b0c802f002c000800900c23462009c2a9053a135481d813711ba1f92007c0870012002c6f384930016071a006c00b0012372c6b387311bc5002e00080610052126435086210002002c00680650d7a11fc282800f0092039c32a85d9029d003e014800b09320004006850500ca003c3e486a10d7a11fc310847b182a1d8411f8d0e801f188424c848d0a0a1af423f86a114e64b7432a81070bb211743c18f1303c20ce419b926f0086422425f80210d0608a4161400d8d4218842df8cee801700a424c86a10c420004007805d00ca1af423f800d0066004c0058011003a41bc233855300221a8424c80650d7a0074233906f0912006c919862108fe00cc00b91b907ce0fb485d803109a2079404b403181761e7c25a808a803b177432984590426023c4a881af024e42ec6d940178912168c02492330d7a11fc24c80650d421884539836505720a74266845904f641bc144840109f219f400b831309ea13c42278380802f12242c3808b033a066485d820d1b6637043a7810b0d09002e91986210d42126435e847f00664b6400e906f001600c42a991a10299002e35e801d20de188496c8499091a1a8423f803300ca005c09e845b2372078414183e707da084c0058345227a2c7a005ca73006e06d41bc858102ca002a01bca73011a032c066900d0fda2f2a00bc6bd003a41bc31092d906ea1264246923308fe019435091a123ba084c00b8065042648cc35083e704e604fc4b58bdf163e2c3c1598835006e0b1c0868bd2806f36cc08487a2803b11fc3508621093229cc22e8656802700a431086a10932003c02e86bd08fe00cc00680010266004c00e906f0346154c04740338daa1cac4e9401d80520174000801303461af423f800f09321a84310848d0e5a007401b40138052003424c86a100ba1af423f800f0c4204cc000806500260124008815d08ce42ec0698db3011603fc023876d207637043d880e2802700a4007800d09321a8402e86bd08fe1884099906f018a0004246872d08062db44c5801d0082))) (q (q (ReplayFast.packedGroup 6 0x474e40cd80023b3a065c0011a4d031e0008e92818b000474840c180023b5a05ec0011d2d02e60008ea0816b000474c40af8002347a056c00118f5029e0008e94814b000476a40a380023af2050c0011d81027e0008d2a813b00047564097800234a2049c001183902460008eaa811f0004757408d8002348a043c0011d6102160008d208103000467f407f80023b8a03dc0011da101e60008ee480ef0004762406f80023b4a036c0011d5101a60008eba80bf0004698405d8002347202dc0011d8d01660008d2480af00047594053800234da021c0011a5901060008eb4807f000464040398002306a01bc001191500d60008c88806700046474031800231f200fc59b0765006e2a2848c80270004766400b8cbe157c2ce83c680130004215841f05b2082c14a90ab1d6500160008d2e800700242464001800a00046e78005000610ec00580350071002e00f801b00c601040bb800b00d2011400080bf093218843508a730232489424682f92406301c29285231686004a00fc00b000a000c21d8038803b1884350865516d21af2005c00500b900265608794800b00040048dd500360014031804102ee011429a8001093201b400786210d42036c539848d0016232c1ba812f001a004e01b8da88017006c002806d01b601040bb800f00c614d400080331b5100160018013001601a400d8013005e1264002804102ee011429a80010c4204c4350806314e61234109813d150e0c640f080a924e201e44cc86b502da00c4021803e802700e4004c01b00c600046d480130082054c0818c2b000a006c02280012512063c40a8831001200744f484e3003e32d46588fcd1f5a3f1c3558627066a2b3200fc041003a0004002801302a64a2440d8853053600c416a401d8002006c00280410026040c0a98c2b031e4a2440a906d10623bd40048db701b63c247988c8300563c3a009c01d00f2002400980011abe366c15f865f0082006c0228001042a007c3138db703a2075c6e84013800a00040db8d88800b000429a801b008205dc00280130f6a0a149108bb123f217748ee8149095a129425792cd07b6197451783e90ec612d405585fb1bae1e4430640138036018c000800912922ec45a691f9195211ec6788cd111863382004c48f00d1001600d8001091e001409592211ba50016247801b131a018c0008053000a2ec47f68009200d001600d898d00a6123c00980090009014e00d8f9700021c343da40138002366a002c0010036018c29a831f20123ffc002855923f1001600d8063000214d418f8fff2012001480340098a6a0004029831f0026406480886930011004e02080010026407c67491f880a7006c0008bb11ba5010e08d81151e3d01060008d7500c2006a01ec69508562dc2004c5e5001100ae355862704e6208a00ec0030085006e00080031a21006687382350dc1004e14b905b102e221c01e8241085224245f3861908dd0026150926d24fd0016150861d24fd000e03f80850012125c00280030002148406485ad1326351c6218d9b131e01ac1508db71abe18fc126837f01820894404884b1036004c03280df1ae9004e0008da917e20132002c0090006000401c8035003a0194002801300562e5c09c40058072002400e8065057e035c354800300021884919807f127e16b41e081a500360044002811f1a8e014c26a90bb00321afc4a1809c803b012c0338009000600046a3829d0861004e0008f2f006a3cb2004c009000237442188001188a310c0018d470fae11ec674803d1c16223440e906b1b52124c6e980132452028402c4009809600e4004804100fd00262498069007200040018d47188610c42dd80b4800700040018008802f012424a847f06fa22ec24d8567135e2abc35f862f1621000e02b80011baa310c00b849508fe0df400e91f91b12000c6e881572492366c02f807f0a4e14942918d5f24de20cc3bf83c31811000e0008003009603742184057802e000c025800108fe10c403b804180ae019a01dc59d0309005e00b801d800600046ba40178002005c01e8dc2802f124c00e8017000236dc020807f007637440008bb30d3e097c02d8dd30d5a0b9c7e6405b849a366a00bc07f002e00ec000879700b62ecc6eb405b808200046e84017802e00046af404180fe007401d80011b8601044d7847b09261ea46e98a1d1b35010600086af001100ee03f8001007601040408dd5000200d403492331abd01060008dc2807700740018057007300046ea401d8006033a00bc15310e248f2001c08500de000c00b8039023a012c000803900ca00ec67491f90512310c6ea86a1093241bc00e804100f500ee0008da9137e366a00bc00300de021403280011b6e36a46cd811d137e0d5c67491f91b11000e032803b00de000c01c811d009202140128001188631146d48dd504b201343508499102220242ed88731026362410c8dcf01aa24fc2b1847f002d00ee0378003007204740428627004a00046d48dd71baa096402686ab178e1264404847b168e33a201cc0011b6d000e0378001011a021c6db808502ee0094000811d00f2096414d804d10222024429881320d64a2402d8ce9187e30ec6e6803b007247e41948d871b8e000c104815f1351021e0008087053636a2043c06f000236dc00080871b5102360378085000211fc24a80211b6e) (ReplayFast.packedGroup 6 0x94008803522ee038401bc29d023e0f2c3898922806b16c435081a901da42ea012c07900f602e4215917706fe451c4ca401980120d94009840700ca3d540b380190066009406040338d42020a012c07900f602e4215917706fe065c4ca401980120d9400984070b620194290893f00f201ec0608b8101720dfc085802f03521ca43084013892e1d7c15a84191ea900261b2849700ca197c15b801316ea0064004875f072a058c7aa4019892e1484009848d06ca16c40328da51b821a54121829900322cec59b86430e0e2cfc07681a90f661eec5b94019807e148424b89930c8a192432588d68013101c032865f056e006406f8db306fe042c14c802500122a5200cc24d080e125c29080650cbe0adc009848d00320dfc085802f0352217c3258a88805f14842d88497005e2d445a787c30f762d4c3218b54805f125c5ba85b10a4212344c986450c92192c1dd8707032a3d543c9833d2569006612684970a42123432f8065016a0a642158019007a19145994019892e148424685b10032190c21c864b075e1e9200cc0ad0a4216c424b8993002f4ad435f401386ca16c40328521008e004c00b824d005e00cc05a8695053210ac00c898512be25f486f81ad0e0e262418d83a912f100ce126806506fe45dc4b18997006606a44ca40338f861eec4cd90df133d00be21e885d1ea9006614c842b12f6435c4be40179b4a01bc14c80ed0e26261a009c04701be37046d9810b053200944878009826e031a001c009002601d42498a1d01c6000a009c4970a423c640198003809216d424b85211e32000c0d38993143a271c09d8017005e13c413d83450f250026004805101a900260d385b500760124032862706ea074406780132156015c105807f0d3a00340408255004e189c01b803504260024052827303e600645778aed0ed21a8432d8af30f261bc43d040098d3a0034040896720fa002201dc03b00090146249804180c2020201dc1a70b6a125c0248521143a3c642468003045a019446f8a4b007612d454b802e8077132c3de402f90822a0a010c05300be1df406c401d803a03c406c401d801a0372007c0290056003c02f8065019616d424b8029012600e414e852106ca032402e809700b20084057837f004a036446686a1003a056c3b0899b0d3a014a012c37f023a0faa010c047004a0742007c55f004200bc2408499092a036404f800f000a16ec09483032596010c4e88e8b01a6137c3ee8052805f00a4010802f0a4e00aa017c09300720084023848d005a00962dd8a908043003c00285bb015e008404b80290c7e01940658093007200bc35585bd00ba00944b388090076415c349916101b20dfc24c805100b100ee3b0842703521edc4908cdf256e1204075402f8086014c21585990e261a7401780d90efa1f14475888310c621642b4809f09ba26aa017c6a10a0a2fe2010c02101ae003c0658093000a1abc04588dc804300841a9802d801e0012015c4910009008601680d900421aac029877d0902157c006808100861c4c2cc8491000a16ec4a58b151565008600680810126121c016855f005614d40868c050902010c06c84870912157c349802108fe2db404f85ed13c500862598021035606cc029873319de22d2016c02f005a00a2017c2830c421a8424c82bf091a0234109820b12b21a7402985bf07f2254c0028593008500b624c86a10c4229cc248802b807200143b6860e80530034040401f89260202007c00d09220202006c02b09320114310848d001e14bc90186a1001a01f405d802f005612640228621091a003c29785310d4229cc18c8a8703c249ba007c00f0056003403e8130801f00a4006807d005a05dc01d800f2442482c046817702da025c089830f153629aa007c02d02ee00ec014802b0d421884006807d20de2b345f0827f001e034400f809702ee05b4089830f03f21ad4535403b805200ac006807d017e052200fc091014e010404e808f003e021a014cc530056003403e813100561a8414392dd0eae18846038499008a12348cb802b050e41bc4cc8045005e2a1c054400f8d421884143828510ee482c32a400d807600ac24c80450c4212343508a73001e4b645ba923306ea0184062806d006a033c01480db00c6015c052800d0026094c21481010142056c1bf812f217100ee01d800f801e017a01dc02b00c248cc022849916ea14d4310848d00c604c406d82a9001a04bc01c86a10c420dd424c8b7514e617dc37086550d9205a42d992ce801f00ac016805d02ee003c06d8621008a126424686a114e6157c45e8095180a1af423f89d30e6a01cc8cb809901f6010c05781f1013d00b603080848057036403180cb01ee0114049803900c21a4c042802d0a6a03e402e80ef011a039c0db839b00b20394313802b00a600ec02f833506ea2f5435340e781ce03f2077c08523f2010c068847b01dd03f604b805d04260234255820b124903e603080850072024c06d8ca901ce025c109808d008610a410585a115d62bbc2ca8aec81ef032c07b8275036e016207bc285011901d60bb807481e7018c06540f1891e012c03a802d805a0012077c5a10002091a076c21f162a1afa075c6fd06110006000836a81cf00045df40e580022bfa071c001191903860008e9a81bf000475140dd800234ca06cc0011a6903560008ee0819f)) (q (ReplayFast.packedGroup 5 0x125404f8481073605dc08b842d002600541fa83e5025a0ce48eb80f515710056029800b092e017c2ce842d09320044248800501b2125404f85e50d220084240839b038a017418780150036239490588770aaa129c5da401b9736129c5d040158f22159436386d5065a17b45c6401380be02bc0f880428017014c008825f00161a843108019001e021408b842d0922001490180af0026017c0b6859d02aa0054901839b00b2056c1bf8add14da24c400d401380320e6c49f80c9002601641bf802312c5002e00c805301b21a4400886af003a017c2488005001e0214005802500b2012431381cb0d4500960088053003a017c2488005004203643488039012605dc29d80af0086011c035873301a20004531401d80a6036434880110086000c04285a50e26124400285ad01da2fe200cc00f002f0024033401180120202006c00f01090026079800900c2007401c8093008a009425684af003200c400692d9098a21d43148011016e05ac20e804f08e2005a006c04300c2021402f859b00c2024c01c801d004a12b4018800d01ba1a6401740318932011404d822e805f017c0b6815502f9006601284af095a010c00c8061010a007424c80390126003406e82bf00a61a6c21785a5177211cc45f814320862b0c123800102f2030c074816d02f90096021801900c2021400e800d01ba0afc37280530d3610bc2d280251756425c2f9402580c212c42d68bad08a622fc0a181a120862af45708179048d006623d8093007200740308499003201140b892fc803311ec00e86e500a6021402185a50e261f5c05580d10002295a004c005001a0022001c0030081005e3c386a511b20cac058848b0c5202cc5554009891e0372001c4910082124c004804b00ca000c06640098012124c06e4009857e012c001c005000614844e8876106ca0cbc2db849706521aac4c981a90ff2426c22c91e510ce24a495a4003800a010400184930011004629084971326005a004c0dd0b62148403283650026101c004805b017a01a4051842b0216004400c80770b461a8401a80331242247448a84412219006600883650012028c2d8806500d209640098407017a042c02d842b0a421a5400c81a912ca269c86f80ed10b5006642f89210ca22432008c3650012028c24b85b100ca01a412c805b085600c42908993091a24fc5ba87950c4601dc34a80110352005e3ea84b518d9004624b8521091a00c44c980170c861542004c3650026101c24b806500120064008893f16ea01e403d80c1170202e43c9837f082a00ba008c00906ca004c2038011004a37040608035006e01ba012c05300ca0d9400984070012) (q (ReplayFast.packedGroup 3 0xa40078085002e1abc47a805504fa0f040a0830d00b20f642458249008603440008a270d2203ac02985b90aa9000e0088009000a000c24c801900ca021408b811100be010c00380af03e2027c23f821d0055001e24c8621240600aa001c0050d5600e4049801104be009c1cd80d9001a000c24b80850b660ca408b847b009a2044404880d0016212c44188210086027c235914909ba001c044805d0552004c02c8879015e011c0e8852d00e22dd431189ac80270124108400d800a004412f8027001e021408b802b00be036435585b90016027c22180428017125409a4005801a002c24c801100a6125c24880050042) (ReplayFast.packedGroup 1 0x24000801f01b9000601680190d5e0004049886f0119000600480810056000c04b800101b20bbc00c40018006025c3b680390126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30833 : (runProg 6 (evenMask 217) (s30833,get4 s30833 0) p30833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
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
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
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
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h38 h52 h68 h71 h72 h98 h104 h108 h116
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s30833 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3331,Z7654,(R u1 Z3 1)⟩,⟨(R u91 Z980 91),Z4917,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1554 27),Z5851,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2654 52),Z6906,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z475,Z3620,Z475,Z475⟩,⟨Z1138,Z5083,Z1138,Z1138⟩,⟨(R u101 Z1895 101),(R Z6126 u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2854,Z7026,Z2854,Z2854⟩⟩,⟨⟨Z674,Z4098,Z674,Z674⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5352,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2229,(R (R Z6714 u4 4) u68 68),Z2229,Z2229⟩,⟨(R u121 Z2982 121),Z7196,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z784,Z4394,Z784,Z784⟩,⟨Z1461,Z5578,Z1461,Z1461⟩,⟨Z2424,(R (R Z6793 u4 4) u68 68),Z2424,Z2424⟩,⟨Z3234,Z7395,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3415,(R Z7781 u108 108),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1063 u5 5),Z4957,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u91 Z1598 91),(R (R Z5964 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2729 101),Z6927,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z511,Z3750,Z511,Z511⟩,⟨Z1164,Z5125,Z1164,Z1164⟩,⟨(R u104 Z2042 104),Z6302,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u104 Z2888 104),(R Z7066 u71 71),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z690,Z4174,Z690,Z690⟩,⟨Z1350,Z5402,Z1350,Z1350⟩,⟨(R u101 Z2304 101),(R (R (R Z6733 u4 4) u68 68) u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7242,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z813,Z4510,Z813,Z813⟩,⟨Z1503,Z5649,Z1503,Z1503⟩,⟨Z2448,(R (R Z6815 u4 4) u68 68),Z2448,Z2448⟩,⟨Z3267,(R Z7468 u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1097,Z5017,Z1097,Z1097⟩,⟨Z1644,(R (R Z5996 u4 4) u68 68),Z1644,Z1644⟩,⟨Z2780,Z6954,Z2780,Z2780⟩⟩,⟨⟨(R Z587 u4 4),Z3821,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1202,Z5161,Z1202,Z1202⟩,⟨(R Z2112 u97 97),Z6406,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2928 57),(R Z7101 u71 71),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z716,Z4242,Z716,Z716⟩,⟨(R u91 Z1385 91),Z5430,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2356,(R (R Z6752 u4 4) u68 68),Z2356,Z2356⟩,⟨Z3172,Z7295,Z3172,Z3172⟩⟩,⟨⟨(R u65 Z875 65),Z4622,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1520,Z5747,Z1520,Z1520⟩,⟨(R Z2484 u108 108),(R (R Z6838 u4 4) u68 68),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3283,Z7520,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u104 (R u72 Z394 72) 104),Z3574,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1113,Z5052,Z1113,Z1113⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6052,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2811,Z6977,Z2811,Z2811⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3880,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1231,Z5273,Z1231,Z1231⟩,⟨Z2179,(R Z6576 u108 108),Z2179,Z2179⟩,⟨(R u121 Z2945 121),(R Z7160 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z751,Z4318,Z751,Z751⟩,⟨(R u27 Z1403 27),Z5488,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2388,(R (R Z6773 u4 4) u68 68),Z2388,Z2388⟩,⟨Z3198,(R Z7336 u108 108),Z3198,Z3198⟩⟩,⟨⟨Z928,Z4710,Z928,Z928⟩,⟨Z1538,Z5783,Z1538,Z1538⟩,⟨(R Z2589 u116 116),(R (R Z6875 u4 4) u68 68),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3303,Z7582,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3372,(R Z7671 u108 108),(R u1 Z10 1)⟩,⟨Z1000,Z4922,Z1000,Z1000⟩,⟨(R u27 Z1565 27),Z5857,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2658 52),Z6912,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨Z484,Z3647,Z484,Z484⟩,⟨Z1142,Z5090,Z1142,Z1142⟩,⟨(R u101 Z1902 101),(R Z6146 u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2858,Z7035,Z2858,Z2858⟩⟩,⟨⟨Z678,Z4122,Z678,Z678⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5377,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2233,(R (R Z6718 u4 4) u68 68),Z2233,Z2233⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7208 u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z796,Z4414,Z796,Z796⟩,⟨Z1475,Z5594,Z1475,Z1475⟩,⟨Z2431,(R (R (R Z6799 u4 4) u68 68) u108 108),Z2431,Z2431⟩,⟨Z3246,Z7408,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,Z7789,(R u1 Z43 1)⟩,⟨Z1069,Z4963,Z1069,Z1069⟩,⟨Z1620,(R (R Z5972 u4 4) u68 68),Z1620,Z1620⟩,⟨(R u101 Z2738 101),Z6932,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3756,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1176,Z5136,Z1176,Z1176⟩,⟨(R u104 (R u72 Z2046 72) 104),(R Z6323 u108 108),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R u104 Z2895 104),(R Z7076 u71 71),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z701,Z4190,Z701,Z701⟩,⟨Z1356,Z5408,Z1356,Z1356⟩,⟨(R u101 Z2313 101),(R (R (R Z6737 u4 4) u68 68) u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3118 57),(R Z7272 u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u72 Z817 72),Z4542,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1507,Z5703,Z1507,Z1507⟩,⟨(R Z2460 u40 40),(R (R (R Z6822 u4 4) u68 68) u108 108),(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3271,Z7489,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z3521,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1101,Z5026,Z1101,Z1101⟩,⟨Z1651,(R (R Z6008 u4 4) u68 68),Z1651,Z1651⟩,⟨Z2786,Z6959,Z2786,Z2786⟩⟩,⟨⟨(R Z591 u4 4),Z3835,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1208,Z5180,Z1208,Z1208⟩,⟨Z2140,Z6442,Z2140,Z2140⟩,⟨(R u121 Z2932 121),(R Z7107 u71 71),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z720,Z4258,Z720,Z720⟩,⟨(R u91 Z1390 91),Z5436,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2362,(R (R Z6758 u4 4) u68 68),Z2362,Z2362⟩,⟨Z3180,Z7304,Z3180,Z3180⟩⟩,⟨⟨Z896,Z4646,Z896,Z896⟩,⟨Z1526,Z5751,Z1526,Z1526⟩,⟨(R u121 Z2525 121),(R (R Z6853 u4 4) u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3291,(R Z7549 u108 108),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z3591,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1123,Z5059,Z1123,Z1123⟩,⟨Z1765,Z6056,Z1765,Z1765⟩,⟨(R (R Z2830 u39 39) u53 53),Z6986,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z647,Z3886,Z647,Z647⟩,⟨(R u72 Z1235 72),Z5314,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2211,(R Z6635 u108 108),Z2211,Z2211⟩,⟨(R u57 Z2950 57),Z7175,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z766,Z4334,Z766,Z766⟩,⟨(R u91 Z1423 91),Z5493,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2403 u39 39) u45 45),(R (R Z6778 u4 4) u68 68),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3202,Z7347,Z3202,Z3202⟩⟩,⟨⟨Z933,Z4726,Z933,Z933⟩,⟨Z1542,Z5798,Z1542,Z1542⟩,⟨Z2633,(R (R Z6882 u4 4) u68 68),Z2633,Z2633⟩,⟨Z3308,(R Z7612 u108 108),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R Z7698 u108 108),(R u65 Z20 65)⟩,⟨(R Z1037 u116 116),Z4930,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u91 Z1584 91),Z5870,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2662 52),Z6917,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z498,Z3713,Z498,Z498⟩,⟨Z1146,Z5095,Z1146,Z1146⟩,⟨(R u38 (R u37 Z1914 37) 38),Z6190,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u52 Z2864 52),(R Z7047 u71 71),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z682,Z4138,Z682,Z682⟩,⟨Z1327,Z5383,Z1327,Z1327⟩,⟨Z2237,(R (R (R Z6724 u4 4) u68 68) u108 108),Z2237,Z2237⟩,⟨Z3052,Z7226,Z3052,Z3052⟩⟩,⟨⟨(R Z802 u8 8),Z4454,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1494,Z5606,Z1494,Z1494⟩,⟨Z2435,(R (R Z6804 u4 4) u68 68),Z2435,Z2435⟩,⟨Z3258,Z7423,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3443,(R Z7824 u108 108),(R u65 Z69 65)⟩,⟨Z1077,Z4998,Z1077,Z1077⟩,⟨Z1627,(R (R Z5981 u4 4) u68 68),Z1627,Z1627⟩,⟨(R u101 Z2746 101),(R Z6939 u108 108),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3764,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1189,Z5141,Z1189,Z1189⟩,⟨(R u104 (R u72 Z2057 72) 104),(R Z6374 u108 108),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨(R u104 Z2905 104),(R (R Z7088 u71 71) u108 108),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z706,Z4206,Z706,Z706⟩,⟨(R u27 Z1377 27),Z5419,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2322 101),(R (R (R Z6743 u4 4) u68 68) u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3138 121),(R Z7277 u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u72 Z821 72),Z4566,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1511,Z5718,Z1511,Z1511⟩,⟨Z2465,(R (R Z6827 u4 4) u68 68),Z2465,Z2465⟩,⟨Z3275,Z7498,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u72 Z285 72),Z3547,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1105,Z5036,Z1105,Z1105⟩,⟨Z1655,(R (R Z6024 u4 4) u68 68),Z1655,Z1655⟩,⟨Z2794,Z6966,Z2794,Z2794⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3860,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1216,Z5188,Z1216,Z1216⟩,⟨(R u98 Z2152 98),(R Z6468 u108 108),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2937 121),(R Z7116 u71 71),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z724,Z4278,Z724,Z724⟩,⟨Z1394,Z5447,Z1394,Z1394⟩,⟨Z2371,(R (R Z6763 u4 4) u68 68),Z2371,Z2371⟩,⟨Z3186,(R Z7313 u108 108),Z3186,Z3186⟩⟩,⟨⟨Z906,Z4666,Z906,Z906⟩,⟨Z1530,Z5769,Z1530,Z1530⟩,⟨(R u52 Z2554 52),(R (R (R Z6864 u4 4) u68 68) u108 108),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3295,Z7565,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3602,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1129,Z5066,Z1129,Z1129⟩,⟨Z1799,(R Z6075 u108 108),Z1799,Z1799⟩,⟨Z2837,Z7008,Z2837,Z2837⟩⟩,⟨⟨Z665,Z4054,Z665,Z665⟩,⟨(R u72 Z1241 72),Z5324,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2220 u108 108),(R Z6648 u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2974 121),Z7182,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z774 u71 71),Z4354,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u91 Z1427 91),Z5538,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2409,(R (R Z6782 u4 4) u68 68),Z2409,Z2409⟩,⟨Z3206,(R Z7378 u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u27 Z938 27),Z4906,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1546,Z5820,Z1546,Z1546⟩,⟨(R Z2644 u116 116),(R Z6887 u71 71),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3312,(R Z7617 u108 108),Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,(R Z7716 u108 108),(R u65 Z26 65)⟩,⟨(R (R Z1041 u68 68) u116 116),Z4945,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u91 Z1591 91),(R (R Z5956 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2666 52),Z6921,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z507,Z3729,Z507,Z507⟩,⟨Z1152,Z5111,Z1152,Z1152⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6250,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u52 Z2872 52),(R Z7056 u71 71),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z686,Z4154,Z686,Z686⟩,⟨Z1331,Z5397,Z1331,Z1331⟩,⟨Z2242,(R (R Z6729 u4 4) u68 68),Z2242,Z2242⟩,⟨(R (R Z3099 u108 108) u116 116),Z7233,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u72 Z808 72),Z4490,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1499,Z5636,Z1499,Z1499⟩,⟨Z2441,(R (R Z6809 u4 4) u68 68),Z2441,Z2441⟩,⟨Z3263,Z7431,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3469,Z7852,(R u1 Z99 1)⟩,⟨Z1093,Z5009,Z1093,Z1093⟩,⟨Z1631,(R (R Z5986 u4 4) u68 68),Z1631,Z1631⟩,⟨Z2766,Z6947,Z2766,Z2766⟩⟩,⟨⟨(R u91 Z558 91),Z3810,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1198 u71 71),Z5147,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R u121 Z2100 121),Z6390,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2918 57),(R Z7094 u71 71),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z712,Z4222,Z712,Z712⟩,⟨(R u91 Z1381 91),Z5426,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2342,(R (R Z6748 u4 4) u68 68),Z2342,Z2342⟩,⟨(R u121 Z3149 121),Z7285,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u1 Z842 1),Z4594,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1515,Z5734,Z1515,Z1515⟩,⟨(R u104 Z2475 104),(R (R Z6833 u4 4) u68 68),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3279,Z7506,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3566,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1109,Z5043,Z1109,Z1109⟩,⟨(R u98 Z1752 98),(R Z6030 u71 71),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2803 u102 102),Z6971,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3874,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R Z1225 u8 8),Z5204,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u98 Z2163 98),Z6486,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2941 121),(R Z7127 u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z735,Z4298,Z735,Z735⟩,⟨(R u27 Z1399 27),Z5460,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2379 u102 102),(R (R Z6767 u4 4) u68 68),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3194,Z7327,Z3194,Z3194⟩⟩,⟨⟨Z921,Z4682,Z921,Z921⟩,⟨Z1534,Z5775,Z1534,Z1534⟩,⟨(R u98 Z2584 98),(R (R Z6869 u4 4) u68 68),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3299,Z7572,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z450 65),Z3615,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1133,Z5077,Z1133,Z1133⟩,⟨(R Z1814 u97 97),Z6098,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2843,(R Z7020 u108 108),Z2843,Z2843⟩⟩,⟨⟨Z670,Z4074,Z670,Z670⟩,⟨(R u72 Z1246 72),Z5333,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2225,Z6678,Z2225,Z2225⟩,⟨(R u121 Z2978 121),Z7187,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z778,Z4370,Z778,Z778⟩,⟨Z1446,Z5548,Z1446,Z1446⟩,⟨Z2416,(R (R Z6788 u4 4) u68 68),Z2416,Z2416⟩,⟨Z3210,Z7383,Z3210,Z3210⟩⟩,⟨⟨(R u91 Z971 91),Z4911,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1550,Z5847,Z1550,Z1550⟩,⟨(R u52 Z2650 52),(R Z6900 u71 71),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3316,Z7637,Z3316,Z3316⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R Z7667 u108 108),(R u1 Z5 1)⟩,⟨(R u91 Z982 91),Z4918,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1558 27),Z5852,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2655 52),Z6908,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z480,Z3642,Z480,Z480⟩,⟨Z1139,Z5084,Z1139,Z1139⟩,⟨(R u101 Z1896 101),(R Z6128 u71 71),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2855,Z7028,Z2855,Z2855⟩⟩,⟨⟨Z675,Z4106,Z675,Z675⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5366,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2230,(R (R Z6715 u4 4) u68 68),Z2230,Z2230⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7197,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z787,Z4398,Z787,Z787⟩,⟨Z1468,Z5580,Z1468,Z1468⟩,⟨Z2427,(R (R Z6794 u4 4) u68 68),Z2427,Z2427⟩,⟨Z3239,Z7397,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z35,Z3417,Z7782,Z35⟩,⟨(R (R Z1065 u5 5) u53 53),Z4959,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1606,(R (R Z5966 u4 4) u68 68),Z1606,Z1606⟩,⟨(R u101 Z2732 101),Z6929,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z512,Z3752,Z512,Z512⟩,⟨Z1167,Z5127,Z1167,Z1167⟩,⟨(R u104 Z2043 104),Z6306,(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨Z2889,(R Z7067 u71 71),Z2889,Z2889⟩⟩,⟨⟨Z691,Z4178,Z691,Z691⟩,⟨Z1351,Z5403,Z1351,Z1351⟩,⟨(R u101 Z2307 101),(R (R (R Z6734 u4 4) u68 68) u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3105,Z7245,Z3105,Z3105⟩⟩,⟨⟨(R u72 Z814 72),Z4526,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1504,Z5659,Z1504,Z1504⟩,⟨Z2451,(R (R Z6816 u4 4) u68 68),Z2451,Z2451⟩,⟨Z3268,(R Z7469 u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3495,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1098,Z5018,Z1098,Z1098⟩,⟨Z1646,(R (R (R Z6002 u4 4) u68 68) u108 108),Z1646,Z1646⟩,⟨Z2781,Z6956,Z2781,Z2781⟩⟩,⟨⟨Z588,Z3822,Z588,Z588⟩,⟨Z1203,Z5174,Z1203,Z1203⟩,⟨Z2117,(R Z6421 u108 108),Z2117,Z2117⟩,⟨(R u57 Z2929 57),(R Z7104 u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z717,Z4246,Z717,Z717⟩,⟨(R u91 Z1387 91),Z5431,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2358,(R (R Z6753 u4 4) u68 68),Z2358,Z2358⟩,⟨Z3173,Z7296,Z3173,Z3173⟩⟩,⟨⟨Z878,Z4626,Z878,Z878⟩,⟨Z1521,Z5748,Z1521,Z1521⟩,⟨(R u121 Z2516 121),(R (R (R Z6849 u4 4) u68 68) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3284,Z7533,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u104 (R u72 Z395 72) 104),Z3575,(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1114,Z5053,Z1114,Z1114⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6053,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2815,Z6979,Z2815,Z2815⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3881,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1232,Z5285,Z1232,Z1232⟩,⟨Z2195,(R Z6630 u108 108),Z2195,Z2195⟩,⟨Z2946,(R Z7162 u71 71),Z2946,Z2946⟩⟩,⟨⟨Z754,Z4322,Z754,Z754⟩,⟨(R u27 Z1404 27),Z5490,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2389,(R (R Z6774 u4 4) u68 68),Z2389,Z2389⟩,⟨Z3199,Z7337,Z3199,Z3199⟩⟩,⟨⟨Z930,Z4714,Z930,Z930⟩,⟨Z1539,Z5785,Z1539,Z1539⟩,⟨Z2594,(R (R Z6876 u4 4) u68 68),Z2594,Z2594⟩,⟨Z3305,Z7585,Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3373,(R Z7672 u108 108),(R u1 Z15 1)⟩,⟨(R u52 Z1002 52),Z4926,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u27 Z1566 27),Z5863,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2659 52),Z6914,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z485,Z3649,Z485,Z485⟩,⟨Z1143,Z5091,Z1143,Z1143⟩,⟨(R u101 Z1903 101),(R Z6148 u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2859,(R Z7037 u71 71),Z2859,Z2859⟩⟩,⟨⟨Z679,Z4126,Z679,Z679⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5378,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2234,(R (R Z6719 u4 4) u68 68),Z2234,Z2234⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7212,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4418,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1481,Z5601,Z1481,Z1481⟩,⟨Z2432,(R (R Z6800 u4 4) u68 68),Z2432,Z2432⟩,⟨Z3247,Z7412,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3437,(R Z7818 u108 108),(R u65 Z66 65)⟩,⟨Z1070,Z4968,Z1070,Z1070⟩,⟨Z1621,(R (R Z5974 u4 4) u68 68),Z1621,Z1621⟩,⟨(R u101 Z2740 101),Z6933,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3757,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1178,Z5137,Z1178,Z1178⟩,⟨(R u104 Z2054 104),Z6348,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u104 Z2899 104),(R Z7082 u71 71),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z702,Z4194,Z702,Z702⟩,⟨Z1357,Z5409,Z1357,Z1357⟩,⟨(R u101 Z2316 101),(R (R (R Z6739 u4 4) u68 68) u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3132 121),(R Z7273 u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u72 Z818 72),Z4546,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1508,Z5710,Z1508,Z1508⟩,⟨(R Z2461 u40 40),(R (R Z6823 u4 4) u68 68),(R Z2461 u40 40),(R Z2461 u40 40)⟩,⟨Z3272,Z7490,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z247,Z3524,Z247,Z247⟩,⟨Z1102,Z5029,Z1102,Z1102⟩,⟨Z1652,(R (R Z6018 u4 4) u68 68),Z1652,Z1652⟩,⟨Z2788,Z6960,Z2788,Z2788⟩⟩,⟨⟨Z592,Z3854,Z592,Z592⟩,⟨Z1210,Z5183,Z1210,Z1210⟩,⟨(R Z2143 u34 34),Z6450,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R u121 Z2933 121),(R (R Z7111 u71 71) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z721,Z4266,Z721,Z721⟩,⟨(R u91 Z1391 91),Z5438,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2365,(R (R Z6759 u4 4) u68 68),Z2365,Z2365⟩,⟨Z3181,Z7307,Z3181,Z3181⟩⟩,⟨⟨Z898,Z4650,Z898,Z898⟩,⟨Z1527,Z5752,Z1527,Z1527⟩,⟨(R u121 Z2529 121),(R (R Z6854 u4 4) u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3292,(R Z7550 u108 108),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3593,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1125,Z5060,Z1125,Z1125⟩,⟨(R (R Z1786 u33 33) u39 39),Z6058,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R Z2831 u39 39),Z6989,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z651,Z3887,Z651,Z651⟩,⟨(R u72 Z1237 72),Z5316,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2214,(R Z6636 u108 108),Z2214,Z2214⟩,⟨(R u57 Z2952 57),Z7176,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z771 u71 71),Z4338,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u91 Z1424 91),Z5503,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z6779 u4 4) u68 68),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3203,Z7351,Z3203,Z3203⟩⟩,⟨⟨Z934,Z4730,Z934,Z934⟩,⟨Z1543,Z5799,Z1543,Z1543⟩,⟨Z2639,(R (R Z6883 u4 4) u68 68),Z2639,Z2639⟩,⟨Z3309,(R Z7613 u108 108),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R Z7712 u108 108),(R u65 Z21 65)⟩,⟨(R (R Z1038 u68 68) u116 116),Z4933,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R u91 Z1585 91),Z5871,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2663 52),Z6918,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z501,Z3719,Z501,Z501⟩,⟨Z1147,Z5099,Z1147,Z1147⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z6206 u108 108),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u52 Z2866 52),(R Z7052 u71 71),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z683,Z4142,Z683,Z683⟩,⟨Z1328,Z5387,Z1328,Z1328⟩,⟨Z2239,(R (R Z6725 u4 4) u68 68),Z2239,Z2239⟩,⟨(R u52 Z3069 52),Z7227,(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩,⟨⟨(R Z803 u8 8),Z4462,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1495,Z5618,Z1495,Z1495⟩,⟨Z2436,(R (R Z6805 u4 4) u68 68),Z2436,Z2436⟩,⟨Z3259,(R Z7427 u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3446,(R Z7830 u108 108),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1089,Z5003,Z1089,Z1089⟩,⟨Z1628,(R (R Z5982 u4 4) u68 68),Z1628,Z1628⟩,⟨Z2748,Z6940,Z2748,Z2748⟩⟩,⟨⟨(R u91 Z554 91),Z3793,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1195 u71 71),Z5144,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨(R u104 (R Z2058 u102 102) 104),(R Z6375 u108 108),(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R Z2907 u116 116),(R Z7089 u71 71),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z707,Z4210,Z707,Z707⟩,⟨(R u91 Z1378 91),Z5420,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2325,(R (R (R Z6745 u4 4) u68 68) u71 71),Z2325,Z2325⟩,⟨(R u121 Z3142 121),Z7281,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u72 Z823 72),Z4570,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1512,Z5722,Z1512,Z1512⟩,⟨(R u104 Z2469 104),(R (R Z6828 u4 4) u68 68),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3276,Z7499,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z3550,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1106,Z5037,Z1106,Z1106⟩,⟨Z1656,(R (R Z6026 u4 4) u68 68),Z1656,Z1656⟩,⟨Z2797,Z6968,Z2797,Z2797⟩⟩,⟨⟨(R Z614 u108 108),Z3861,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1219,Z5189,Z1219,Z1219⟩,⟨(R u98 Z2160 98),Z6469,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2938 121),(R (R Z7121 u71 71) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z726,Z4286,Z726,Z726⟩,⟨(R u27 Z1395 27),Z5450,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2374,(R (R Z6764 u4 4) u68 68),Z2374,Z2374⟩,⟨Z3187,Z7317,Z3187,Z3187⟩⟩,⟨⟨Z908,Z4670,Z908,Z908⟩,⟨Z1531,Z5770,Z1531,Z1531⟩,⟨(R u98 Z2573 98),(R (R (R Z6866 u4 4) u68 68) u108 108),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3296,Z7566,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3603,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1130,Z5069,Z1130,Z1130⟩,⟨Z1811,(R Z6076 u108 108),Z1811,Z1811⟩,⟨Z2839,(R Z7016 u108 108),Z2839,Z2839⟩⟩,⟨⟨Z666,Z4058,Z666,Z666⟩,⟨(R u72 Z1243 72),Z5325,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R Z2221 u108 108),(R Z6650 u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2975 121),Z7183,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z775 u71 71),Z4358,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1428 91),Z5539,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2411,(R (R Z6784 u4 4) u68 68),Z2411,Z2411⟩,⟨Z3207,(R Z7380 u108 108),Z3207,Z3207⟩⟩,⟨⟨(R u27 Z941 27),Z4907,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1547,Z5822,Z1547,Z1547⟩,⟨(R Z2645 u116 116),(R Z6889 u71 71),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3313,Z7631,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3388,(R Z7717 u108 108),(R u65 Z28 65)⟩,⟨Z1042,Z4952,Z1042,Z1042⟩,⟨(R u91 Z1592 91),(R (R (R Z5958 u4 4) u68 68) u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2667 52),Z6923,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z508,Z3742,Z508,Z508⟩,⟨Z1158,Z5115,Z1158,Z1158⟩,⟨(R u101 Z1995 101),(R Z6266 u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2874,(R (R Z7061 u71 71) u108 108),Z2874,Z2874⟩⟩,⟨⟨Z687,Z4158,Z687,Z687⟩,⟨Z1344,Z5399,Z1344,Z1344⟩,⟨Z2243,(R (R Z6730 u4 4) u68 68),Z2243,Z2243⟩,⟨(R Z3100 u116 116),Z7235,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z810,Z4498,Z810,Z810⟩,⟨Z1500,Z5637,Z1500,Z1500⟩,⟨Z2442,(R (R (R Z6811 u4 4) u68 68) u108 108),Z2442,Z2442⟩,⟨Z3264,(R Z7437 u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3470,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1094,Z5013,Z1094,Z1094⟩,⟨Z1632,(R (R Z5993 u4 4) u68 68),Z1632,Z1632⟩,⟨Z2768,Z6948,Z2768,Z2768⟩⟩,⟨⟨Z560,Z3811,Z560,Z560⟩,⟨(R Z1199 u71 71),Z5152,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u121 Z2102 121),Z6394,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2921 57),(R Z7095 u71 71),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z713,Z4226,Z713,Z713⟩,⟨(R u91 Z1382 91),Z5427,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2345,(R (R Z6749 u4 4) u68 68),Z2345,Z2345⟩,⟨(R u121 Z3150 121),Z7290,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u65 Z862 65),Z4598,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1516,Z5735,Z1516,Z1516⟩,⟨(R u104 Z2476 104),(R (R Z6834 u4 4) u68 68),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3280,Z7509,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3569,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1110,Z5046,Z1110,Z1110⟩,⟨(R u98 Z1753 98),(R Z6032 u71 71),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2804 u102 102),Z6973,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z621,Z3875,Z621,Z621⟩,⟨(R Z1227 u8 8),Z5208,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2166 u108 108),(R Z6506 u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2942 121),(R (R Z7152 u71 71) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z738,Z4302,Z738,Z738⟩,⟨(R u27 Z1400 27),Z5462,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2380 u102 102),(R (R Z6768 u4 4) u68 68),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3195,Z7329,Z3195,Z3195⟩⟩,⟨⟨Z922,Z4686,Z922,Z922⟩,⟨Z1535,Z5776,Z1535,Z1535⟩,⟨Z2585,(R (R Z6871 u4 4) u68 68),Z2585,Z2585⟩,⟨Z3300,Z7573,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z455,Z3616,Z455,Z455⟩,⟨Z1134,Z5078,Z1134,Z1134⟩,⟨Z1818,(R Z6106 u71 71),Z1818,Z1818⟩,⟨Z2845,(R Z7021 u108 108),Z2845,Z2845⟩⟩,⟨⟨Z671,Z4078,Z671,Z671⟩,⟨(R u72 Z1247 72),Z5334,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2226,Z6702,Z2226,Z2226⟩,⟨(R u121 Z2979 121),Z7190,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z780,Z4374,Z780,Z780⟩,⟨Z1447,Z5561,Z1447,Z1447⟩,⟨Z2418,(R (R Z6790 u4 4) u68 68),Z2418,Z2418⟩,⟨Z3211,Z7387,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z973 91),Z4912,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1551,Z5848,Z1551,Z1551⟩,⟨(R u52 Z2651 52),Z6901,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3320,Z7638,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3339,(R Z7668 u108 108),(R u1 Z6 1)⟩,⟨Z985,Z4920,Z985,Z985⟩,⟨(R u27 Z1559 27),Z5853,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2656 52),(R Z6910 u108 108),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z481,Z3644,Z481,Z481⟩,⟨Z1140,Z5085,Z1140,Z1140⟩,⟨(R u101 Z1897 101),(R (R Z6142 u71 71) u108 108),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2856,Z7029,Z2856,Z2856⟩⟩,⟨⟨Z676,Z4110,Z676,Z676⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5375,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2231,(R (R Z6716 u4 4) u68 68),Z2231,Z2231⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7199,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z789,Z4406,Z789,Z789⟩,⟨Z1469,Z5584,Z1469,Z1469⟩,⟨Z2429,(R (R Z6795 u4 4) u68 68),Z2429,Z2429⟩,⟨Z3240,Z7398,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3432,Z7784,(R u1 Z40 1)⟩,⟨(R (R Z1066 u5 5) u53 53),Z4961,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1608,(R (R Z5968 u4 4) u68 68),Z1608,Z1608⟩,⟨(R u101 Z2734 101),Z6930,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3753,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1168,Z5131,Z1168,Z1168⟩,⟨(R u104 (R u72 Z2044 72) 104),(R Z6321 u108 108),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R u104 Z2893 104),(R Z7070 u71 71),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z698,Z4182,Z698,Z698⟩,⟨Z1352,Z5404,Z1352,Z1352⟩,⟨(R u101 Z2310 101),(R (R (R Z6735 u4 4) u68 68) u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3106 57),Z7246,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z815,Z4530,Z815,Z815⟩,⟨Z1505,Z5661,Z1505,Z1505⟩,⟨Z2454,(R (R Z6818 u4 4) u68 68),Z2454,Z2454⟩,⟨Z3269,(R Z7471 u108 108),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3517,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1099,Z5021,Z1099,Z1099⟩,⟨Z1647,(R (R (R Z6004 u4 4) u68 68) u108 108),Z1647,Z1647⟩,⟨Z2783,Z6957,Z2783,Z2783⟩⟩,⟨⟨(R Z589 u4 4),Z3823,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1205,Z5175,Z1205,Z1205⟩,⟨Z2129,(R Z6423 u108 108),Z2129,Z2129⟩,⟨(R u121 Z2930 121),(R Z7105 u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z718,Z4250,Z718,Z718⟩,⟨(R u91 Z1388 91),Z5432,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2359,(R (R Z6755 u4 4) u68 68),Z2359,Z2359⟩,⟨Z3174,(R Z7300 u108 108),Z3174,Z3174⟩⟩,⟨⟨Z883,Z4638,Z883,Z883⟩,⟨Z1522,Z5749,Z1522,Z1522⟩,⟨(R u121 Z2519 121),(R (R Z6850 u4 4) u68 68),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3289,(R Z7546 u108 108),Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u104 (R u72 Z399 72) 104),Z3578,(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,⟨Z1115,Z5055,Z1115,Z1115⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6054,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R (R Z2827 u39 39) u53 53),Z6980,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3882,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u72 Z1233 72),Z5294,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2207,(R Z6632 u108 108),Z2207,Z2207⟩,⟨(R u57 Z2947 57),(R Z7172 u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z757,Z4326,Z757,Z757⟩,⟨(R u91 Z1421 91),Z5491,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,(R (R Z6776 u4 4) u68 68),Z2392,Z2392⟩,⟨Z3200,Z7338,Z3200,Z3200⟩⟩,⟨⟨Z931,Z4718,Z931,Z931⟩,⟨Z1540,Z5789,Z1540,Z1540⟩,⟨(R u52 Z2600 52),(R (R Z6877 u4 4) u68 68),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3306,Z7586,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3375,Z7673,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1016,Z4927,Z1016,Z1016⟩,⟨(R u27 Z1571 27),Z5865,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2660 52),Z6915,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z489,Z3651,Z489,Z489⟩,⟨Z1144,Z5092,Z1144,Z1144⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z6158 u71 71),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R u52 Z2860 52),(R Z7038 u71 71),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z680,Z4130,Z680,Z680⟩,⟨Z1307,Z5379,Z1307,Z1307⟩,⟨Z2235,(R (R Z6720 u4 4) u68 68),Z2235,Z2235⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7216,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4422,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1482,Z5603,Z1482,Z1482⟩,⟨Z2433,(R (R Z6801 u4 4) u68 68),Z2433,Z2433⟩,⟨Z3251,(R Z7416 u108 108),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3439,(R Z7820 u108 108),(R u65 Z67 65)⟩,⟨Z1072,Z4972,Z1072,Z1072⟩,⟨Z1622,(R (R Z5978 u4 4) u68 68),Z1622,Z1622⟩,⟨(R u101 Z2742 101),Z6934,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3762,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1183,Z5138,Z1183,Z1183⟩,⟨(R u104 (R u72 Z2055 72) 104),Z6350,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2900,(R Z7083 u71 71),Z2900,Z2900⟩⟩,⟨⟨Z704,Z4198,Z704,Z704⟩,⟨Z1358,Z5412,Z1358,Z1358⟩,⟨(R u101 Z2317 101),(R (R (R (R Z6741 u4 4) u68 68) u71 71) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3136 121),(R Z7275 u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z819,Z4550,Z819,Z819⟩,⟨Z1509,Z5713,Z1509,Z1509⟩,⟨(R u104 Z2463 104),(R (R Z6824 u4 4) u68 68),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3273,(R Z7494 u108 108),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z3545,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1103,Z5032,Z1103,Z1103⟩,⟨Z1653,(R (R Z6020 u4 4) u68 68),Z1653,Z1653⟩,⟨Z2790,Z6962,Z2790,Z2790⟩⟩,⟨⟨Z603,Z3858,Z603,Z603⟩,⟨Z1212,Z5184,Z1212,Z1212⟩,⟨(R u98 Z2148 98),Z6452,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2934 121),(R Z7112 u71 71),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z722,Z4270,Z722,Z722⟩,⟨(R u91 Z1392 91),Z5440,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2367,(R (R Z6761 u4 4) u68 68),Z2367,Z2367⟩,⟨Z3182,Z7308,Z3182,Z3182⟩⟩,⟨⟨Z901,Z4658,Z901,Z901⟩,⟨Z1528,Z5761,Z1528,Z1528⟩,⟨(R Z2537 u97 97),(R (R Z6855 u4 4) u68 68),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3293,(R Z7551 u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z417 1),Z3596,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1127,Z5061,Z1127,Z1127⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6073 u108 108),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2833,Z6990,Z2833,Z2833⟩⟩,⟨⟨Z654,Z3891,Z654,Z654⟩,⟨(R u72 Z1239 72),Z5320,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2217 u108 108),(R Z6642 u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2953 57),Z7177,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z772 u71 71),Z4342,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u91 Z1425 91),Z5505,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6780 u4 4) u68 68),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3204,Z7352,Z3204,Z3204⟩⟩,⟨⟨Z935,Z4904,Z935,Z935⟩,⟨Z1544,Z5807,Z1544,Z1544⟩,⟨(R Z2641 u116 116),(R Z6885 u71 71),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3310,(R Z7615 u108 108),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R Z7713 u108 108),(R u65 Z22 65)⟩,⟨(R (R Z1039 u68 68) u116 116),Z4934,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u91 Z1586 91),Z5872,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2664 52),Z6919,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z504,Z3722,Z504,Z504⟩,⟨Z1148,Z5103,Z1148,Z1148⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z6208 u108 108),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2868,(R Z7054 u71 71),Z2868,Z2868⟩⟩,⟨⟨Z684,Z4146,Z684,Z684⟩,⟨Z1329,Z5390,Z1329,Z1329⟩,⟨Z2240,(R (R Z6726 u4 4) u68 68),Z2240,Z2240⟩,⟨(R u52 Z3072 52),(R Z7231 u108 108),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R u72 Z805 72),Z4470,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1496,Z5634,Z1496,Z1496⟩,⟨Z2438,(R (R Z6806 u4 4) u68 68),Z2438,Z2438⟩,⟨Z3260,Z7428,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3447,(R Z7831 u108 108),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1091,Z5005,Z1091,Z1091⟩,⟨Z1629,(R (R Z5983 u4 4) u68 68),Z1629,Z1629⟩,⟨Z2753,Z6941,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z555 91),Z3795,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1196,Z5145,Z1196,Z1196⟩,⟨(R u121 Z2093 121),(R Z6376 u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2914 57),(R Z7090 u71 71),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z709,Z4214,Z709,Z709⟩,⟨(R u91 Z1379 91),Z5421,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2329,(R (R (R Z6746 u4 4) u68 68) u71 71),Z2329,Z2329⟩,⟨(R u121 Z3143 121),Z7282,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z826,Z4574,Z826,Z826⟩,⟨Z1513,Z5731,Z1513,Z1513⟩,⟨(R u104 Z2470 104),(R (R Z6830 u4 4) u68 68),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3277,Z7500,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z298 u102 102),Z3563,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1107,Z5038,Z1107,Z1107⟩,⟨Z1657,(R (R Z6027 u4 4) u68 68),Z1657,Z1657⟩,⟨(R Z2800 u102 102),Z6969,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3866,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R Z1222 u8 8),Z5195,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u98 Z2161 98),Z6471,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2939 121),(R Z7122 u71 71),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z728,Z4290,Z728,Z728⟩,⟨(R u27 Z1397 27),Z5452,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2376 u102 102),(R (R Z6765 u4 4) u68 68),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3192,Z7320,Z3192,Z3192⟩⟩,⟨⟨Z914,Z4674,Z914,Z914⟩,⟨Z1532,Z5771,Z1532,Z1532⟩,⟨Z2574,(R (R (R Z6867 u4 4) u68 68) u108 108),Z2574,Z2574⟩,⟨Z3297,Z7567,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z443 65),Z3613,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1131,Z5073,Z1131,Z1131⟩,⟨(R Z1812 u97 97),Z6090,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2840,(R Z7017 u108 108),Z2840,Z2840⟩⟩,⟨⟨Z668,Z4062,Z668,Z668⟩,⟨(R u72 Z1244 72),Z5327,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2222,(R Z6651 u108 108),Z2222,Z2222⟩,⟨(R u121 Z2976 121),Z7185,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4362,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1429 91),Z5545,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2414,(R (R (R Z6786 u4 4) u68 68) u108 108),Z2414,Z2414⟩,⟨Z3208,(R Z7381 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u27 Z947 27),Z4908,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1548,Z5828,Z1548,Z1548⟩,⟨(R u52 Z2648 52),(R (R Z6894 u71 71) u108 108),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3314,Z7632,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3390,(R Z7776 u108 108),(R u65 Z29 65)⟩,⟨Z1044,Z4953,Z1044,Z1044⟩,⟨(R u91 Z1596 91),(R (R (R Z5960 u4 4) u68 68) u71 71),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2668 52),(R Z6925 u108 108),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z509,Z3743,Z509,Z509⟩,⟨Z1160,Z5116,Z1160,Z1160⟩,⟨(R u101 Z1996 101),(R Z6267 u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u52 Z2877 52),(R Z7062 u71 71),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z688,Z4162,Z688,Z688⟩,⟨Z1345,Z5400,Z1345,Z1345⟩,⟨Z2245,(R (R (R Z6731 u4 4) u68 68) u71 71),Z2245,Z2245⟩,⟨(R Z3101 u108 108),Z7239,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u72 Z811 72),Z4502,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1501,Z5647,Z1501,Z1501⟩,⟨Z2445,(R (R Z6812 u4 4) u68 68),Z2445,Z2445⟩,⟨Z3265,Z7438,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3472,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,Z5014,Z1095,Z1095⟩,⟨Z1635,(R (R Z5994 u4 4) u68 68),Z1635,Z1635⟩,⟨Z2771,Z6950,Z2771,Z2771⟩⟩,⟨⟨Z565,Z3818,Z565,Z565⟩,⟨(R Z1200 u71 71),Z5153,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u121 Z2106 121),Z6398,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2924 57),(R Z7096 u71 71),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z714,Z4230,Z714,Z714⟩,⟨(R u91 Z1383 91),Z5428,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2348,(R (R Z6750 u4 4) u68 68),Z2348,Z2348⟩,⟨Z3158,Z7292,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z866 65),Z4610,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1517,Z5736,Z1517,Z1517⟩,⟨Z2477,(R (R Z6836 u4 4) u68 68),Z2477,Z2477⟩,⟨Z3281,(R Z7515 u108 108),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3570,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1111,Z5047,Z1111,Z1111⟩,⟨(R u98 Z1754 98),Z6046,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2805 u102 102),(R Z6975 u108 108),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z630,Z3876,Z630,Z630⟩,⟨Z1229,Z5251,Z1229,Z1229⟩,⟨Z2170,(R Z6507 u108 108),Z2170,Z2170⟩,⟨(R u121 Z2943 121),(R (R Z7153 u71 71) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z739,Z4306,Z739,Z739⟩,⟨(R u27 Z1401 27),Z5474,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2381 u102 102),(R (R Z6770 u4 4) u68 68),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3196,Z7331,Z3196,Z3196⟩⟩,⟨⟨Z924,Z4690,Z924,Z924⟩,⟨Z1536,Z5779,Z1536,Z1536⟩,⟨(R u98 Z2586 98),(R (R Z6872 u4 4) u68 68),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3301,Z7575,Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z459,Z3618,Z459,Z459⟩,⟨Z1136,Z5080,Z1136,Z1136⟩,⟨(R u52 Z1826 52),(R Z6118 u71 71),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2850,Z7022,Z2850,Z2850⟩⟩,⟨⟨Z672,Z4086,Z672,Z672⟩,⟨Z1249,Z5337,Z1249,Z1249⟩,⟨Z2227,Z6704,Z2227,Z2227⟩,⟨(R u121 Z2980 121),Z7191,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z781,Z4378,Z781,Z781⟩,⟨Z1450,Z5572,Z1450,Z1450⟩,⟨Z2420,(R (R Z6791 u4 4) u68 68),Z2420,Z2420⟩,⟨Z3219,Z7389,Z3219,Z3219⟩⟩,⟨⟨(R u91 Z977 91),Z4913,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1552,Z5849,Z1552,Z1552⟩,⟨(R u52 Z2652 52),Z6902,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3321,Z7640,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R Z7670 u108 108),(R u1 Z9 1)⟩,⟨Z989,Z4921,Z989,Z989⟩,⟨(R u27 Z1560 27),Z5854,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2657 52),Z6911,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z482,Z3645,Z482,Z482⟩,⟨Z1141,Z5089,Z1141,Z1141⟩,⟨(R u101 Z1901 101),(R (R Z6144 u71 71) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2857,Z7030,Z2857,Z2857⟩⟩,⟨⟨Z677,Z4114,Z677,Z677⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5376,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2232,(R (R Z6717 u4 4) u68 68),Z2232,Z2232⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7206,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z793,Z4410,Z793,Z793⟩,⟨Z1470,Z5587,Z1470,Z1470⟩,⟨Z2430,(R (R Z6797 u4 4) u68 68),Z2430,Z2430⟩,⟨Z3245,(R Z7404 u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3433,Z7785,(R u1 Z41 1)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4962,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1617,(R (R Z5970 u4 4) u68 68),Z1617,Z1617⟩,⟨(R u101 Z2736 101),Z6931,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3754,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1175,Z5135,Z1175,Z1175⟩,⟨(R u104 Z2045 104),(R Z6322 u108 108),(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨Z2894,(R (R Z7075 u71 71) u108 108),Z2894,Z2894⟩⟩,⟨⟨Z700,Z4186,Z700,Z700⟩,⟨Z1355,Z5405,Z1355,Z1355⟩,⟨(R u101 Z2311 101),(R (R (R Z6736 u4 4) u68 68) u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3112 57),Z7263,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z816,Z4538,Z816,Z816⟩,⟨Z1506,Z5689,Z1506,Z1506⟩,⟨Z2458,(R (R Z6820 u4 4) u68 68),Z2458,Z2458⟩,⟨Z3270,(R Z7473 u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3519,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1100,Z5022,Z1100,Z1100⟩,⟨Z1648,(R (R Z6006 u4 4) u68 68),Z1648,Z1648⟩,⟨Z2784,Z6958,Z2784,Z2784⟩⟩,⟨⟨(R Z590 u4 4),Z3824,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1206,Z5179,Z1206,Z1206⟩,⟨Z2130,Z6438,Z2130,Z2130⟩,⟨(R u121 Z2931 121),(R Z7106 u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z719,Z4254,Z719,Z719⟩,⟨(R u91 Z1389 91),Z5434,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2361,(R (R (R Z6757 u4 4) u68 68) u108 108),Z2361,Z2361⟩,⟨Z3178,Z7301,Z3178,Z3178⟩⟩,⟨⟨Z894,Z4642,Z894,Z894⟩,⟨Z1525,Z5750,Z1525,Z1525⟩,⟨(R u121 Z2523 121),(R (R Z6851 u4 4) u68 68),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3290,(R Z7547 u108 108),Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u72 (R (R Z400 u68 68) u71 71) 72),Z3589,(R u72 (R (R Z400 u68 68) u71 71) 72),(R u72 (R (R Z400 u68 68) u71 71) 72)⟩,⟨Z1122,Z5057,Z1122,Z1122⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6055,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6985 u108 108),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3883,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨Z1234,Z5295,Z1234,Z1234⟩,⟨Z2209,(R Z6634 u108 108),Z2209,Z2209⟩,⟨(R u57 Z2948 57),Z7173,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z760,Z4330,Z760,Z760⟩,⟨(R u91 Z1422 91),Z5492,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,(R (R Z6777 u4 4) u68 68),Z2401,Z2401⟩,⟨Z3201,(R Z7346 u108 108),Z3201,Z3201⟩⟩,⟨⟨Z932,Z4722,Z932,Z932⟩,⟨Z1541,Z5793,Z1541,Z1541⟩,⟨Z2632,(R (R Z6881 u4 4) u68 68),Z2632,Z2632⟩,⟨Z3307,Z7587,Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3376,Z7675,(R u65 Z19 65)⟩,⟨Z1026,Z4928,Z1026,Z1026⟩,⟨(R u91 Z1580 91),Z5869,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2661 52),Z6916,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z497,Z3708,Z497,Z497⟩,⟨Z1145,Z5093,Z1145,Z1145⟩,⟨(R u38 (R u37 Z1913 37) 38),(R Z6162 u71 71),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2863,(R (R Z7046 u71 71) u108 108),Z2863,Z2863⟩⟩,⟨⟨Z681,Z4134,Z681,Z681⟩,⟨Z1324,Z5382,Z1324,Z1324⟩,⟨Z2236,(R (R Z6722 u4 4) u68 68),Z2236,Z2236⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7220 u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4446,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1487,Z5604,Z1487,Z1487⟩,⟨Z2434,(R (R Z6803 u4 4) u68 68),Z2434,Z2434⟩,⟨Z3257,Z7420,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3441,(R Z7822 u108 108),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1073,Z4984,Z1073,Z1073⟩,⟨Z1626,(R (R Z5980 u4 4) u68 68),Z1626,Z1626⟩,⟨(R u101 Z2745 101),Z6935,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3763,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1187,Z5139,Z1187,Z1187⟩,⟨(R u104 (R u72 Z2056 72) 104),Z6354,(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨(R u104 Z2901 104),(R Z7084 u71 71),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z705,Z4202,Z705,Z705⟩,⟨(R u27 Z1365 27),Z5414,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2320 101),(R (R (R Z6742 u4 4) u68 68) u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3137 121),(R Z7276 u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u72 Z820 72),Z4558,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1510,Z5716,Z1510,Z1510⟩,⟨Z2464,(R (R Z6826 u4 4) u68 68),Z2464,Z2464⟩,⟨Z3274,Z7495,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u72 Z284 72),Z3546,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1104,Z5033,Z1104,Z1104⟩,⟨Z1654,(R (R Z6022 u4 4) u68 68),Z1654,Z1654⟩,⟨Z2792,(R Z6964 u108 108),Z2792,Z2792⟩⟩,⟨⟨(R Z612 u68 68),Z3859,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1214,Z5187,Z1214,Z1214⟩,⟨Z2150,(R Z6466 u108 108),Z2150,Z2150⟩,⟨(R u121 Z2935 121),(R Z7115 u71 71),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z723,Z4274,Z723,Z723⟩,⟨(R u91 Z1393 91),Z5443,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2368,(R (R Z6762 u4 4) u68 68),Z2368,Z2368⟩,⟨Z3184,Z7309,Z3184,Z3184⟩⟩,⟨⟨Z904,Z4662,Z904,Z904⟩,⟨Z1529,Z5765,Z1529,Z1529⟩,⟨Z2541,(R (R (R Z6863 u4 4) u68 68) u108 108),Z2541,Z2541⟩,⟨Z3294,Z7559,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z424 1),Z3598,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1128,Z5063,Z1128,Z1128⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6074 u108 108),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2834,Z7004,Z2834,Z2834⟩⟩,⟨⟨Z660,Z4050,Z660,Z660⟩,⟨Z1240,Z5323,Z1240,Z1240⟩,⟨(R Z2219 u108 108),(R Z6647 u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2973 121),(R Z7181 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z773,Z4346,Z773,Z773⟩,⟨(R u91 Z1426 91),Z5507,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2407 u39 39),(R (R Z6781 u4 4) u68 68),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3205,(R Z7377 u108 108),Z3205,Z3205⟩⟩,⟨⟨Z936,Z4905,Z936,Z936⟩,⟨Z1545,Z5819,Z1545,Z1545⟩,⟨(R Z2642 u116 116),(R Z6886 u71 71),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3311,(R Z7616 u108 108),Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,(R Z7715 u108 108),(R u65 Z24 65)⟩,⟨(R (R Z1040 u68 68) u116 116),Z4937,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u91 Z1590 91),(R (R Z5954 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2665 52),Z6920,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z506,Z3727,Z506,Z506⟩,⟨Z1151,Z5104,Z1151,Z1151⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6246,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u52 Z2870 52),(R Z7055 u71 71),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z685,Z4150,Z685,Z685⟩,⟨Z1330,Z5394,Z1330,Z1330⟩,⟨Z2241,(R (R Z6728 u4 4) u68 68),Z2241,Z2241⟩,⟨Z3075,Z7232,Z3075,Z3075⟩⟩,⟨⟨Z806,Z4486,Z806,Z806⟩,⟨Z1498,Z5635,Z1498,Z1498⟩,⟨Z2439,(R (R Z6807 u4 4) u68 68),Z2439,Z2439⟩,⟨Z3262,Z7429,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z88,Z3449,Z7835,Z88⟩,⟨Z1092,Z5008,Z1092,Z1092⟩,⟨Z1630,(R (R Z5984 u4 4) u68 68),Z1630,Z1630⟩,⟨Z2764,Z6943,Z2764,Z2764⟩⟩,⟨⟨(R u91 Z557 91),Z3799,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1197 u71 71),Z5146,(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨(R u121 Z2096 121),Z6382,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2915 57),(R Z7092 u71 71),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z710,Z4218,Z710,Z710⟩,⟨(R u91 Z1380 91),Z5424,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2341,(R (R (R Z6747 u4 4) u68 68) u71 71),Z2341,Z2341⟩,⟨(R u121 Z3144 121),Z7284,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4578,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1514,Z5732,Z1514,Z1514⟩,⟨Z2471,(R (R (R Z6832 u4 4) u68 68) u108 108),Z2471,Z2471⟩,⟨Z3278,(R Z7505 u108 108),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3564,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1108,Z5039,Z1108,Z1108⟩,⟨Z1658,(R (R Z6028 u4 4) u68 68),Z1658,Z1658⟩,⟨(R Z2802 u102 102),Z6970,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3868,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R Z1224 u8 8),Z5201,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2162,Z6482,Z2162,Z2162⟩,⟨(R u121 Z2940 121),(R Z7126 u71 71),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z733,Z4294,Z733,Z733⟩,⟨(R u27 Z1398 27),Z5457,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2377 u102 102),(R (R Z6766 u4 4) u68 68),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3193,(R Z7325 u108 108),Z3193,Z3193⟩⟩,⟨⟨Z920,Z4678,Z920,Z920⟩,⟨Z1533,Z5774,Z1533,Z1533⟩,⟨(R u98 Z2577 98),(R (R (R Z6868 u4 4) u68 68) u108 108),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3298,(R Z7571 u108 108),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z447 65),Z3614,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1132,Z5074,Z1132,Z1132⟩,⟨(R Z1813 u97 97),Z6094,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2841,(R Z7019 u108 108),Z2841,Z2841⟩⟩,⟨⟨Z669,Z4066,Z669,Z669⟩,⟨Z1245,Z5330,Z1245,Z1245⟩,⟨Z2224,Z6662,Z2224,Z2224⟩,⟨(R u121 Z2977 121),Z7186,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z777,Z4366,Z777,Z777⟩,⟨(R u91 Z1430 91),Z5546,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2415,(R (R Z6787 u4 4) u68 68),Z2415,Z2415⟩,⟨Z3209,(R Z7382 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u91 Z967 91),Z4910,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1549,Z5843,Z1549,Z1549⟩,⟨(R u52 Z2649 52),(R Z6896 u71 71),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3315,(R Z7636 u108 108),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3413,(R Z7779 u108 108),(R u65 Z31 65)⟩,⟨Z1053,Z4956,Z1053,Z1053⟩,⟨(R u91 Z1597 91),(R (R Z5962 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2670 52),Z6926,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z510,Z3745,Z510,Z510⟩,⟨Z1162,Z5120,Z1162,Z1162⟩,⟨(R u101 Z1998 101),(R Z6268 u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2887,(R Z7065 u71 71),Z2887,Z2887⟩⟩,⟨⟨Z689,Z4166,Z689,Z689⟩,⟨Z1347,Z5401,Z1347,Z1347⟩,⟨Z2249,(R (R (R Z6732 u4 4) u68 68) u71 71),Z2249,Z2249⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7241 u108 108),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u72 Z812 72),Z4506,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1502,Z5648,Z1502,Z1502⟩,⟨Z2447,(R (R Z6813 u4 4) u68 68),Z2447,Z2447⟩,⟨Z3266,Z7441,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3489,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1096,Z5016,Z1096,Z1096⟩,⟨Z1642,(R (R Z5995 u4 4) u68 68),Z1642,Z1642⟩,⟨(R Z2775 u53 53),(R Z6952 u108 108),(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨Z578,Z3820,Z578,Z578⟩,⟨Z1201,Z5154,Z1201,Z1201⟩,⟨(R u121 Z2109 121),Z6402,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2926 57),(R (R Z7100 u71 71) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z715,Z4238,Z715,Z715⟩,⟨(R u91 Z1384 91),Z5429,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2352 u45 45),(R (R Z6751 u4 4) u68 68),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3170,Z7293,Z3170,Z3170⟩⟩,⟨⟨(R u65 Z868 65),Z4614,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1518,Z5737,Z1518,Z1518⟩,⟨(R u104 Z2481 104),(R (R Z6837 u4 4) u68 68),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3282,Z7519,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z3572,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1112,Z5051,Z1112,Z1112⟩,⟨(R u98 Z1758 98),Z6050,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2806,Z6976,Z2806,Z2806⟩⟩,⟨⟨(R Z639 u5 5),Z3879,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u72 Z1230 72),Z5261,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2175,(R Z6508 u108 108),Z2175,Z2175⟩,⟨(R u121 Z2944 121),(R (R Z7157 u71 71) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z744,Z4314,Z744,Z744⟩,⟨(R u27 Z1402 27),Z5478,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2382,(R (R (R Z6772 u4 4) u68 68) u108 108),Z2382,Z2382⟩,⟨Z3197,Z7332,Z3197,Z3197⟩⟩,⟨⟨Z927,Z4694,Z927,Z927⟩,⟨Z1537,Z5780,Z1537,Z1537⟩,⟨(R u98 Z2587 98),(R (R Z6873 u4 4) u68 68),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3302,(R Z7581 u108 108),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z471,Z3619,Z471,Z471⟩,⟨Z1137,Z5082,Z1137,Z1137⟩,⟨(R u104 (R u98 Z1845 98) 104),(R Z6122 u71 71),(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨Z2853,Z7025,Z2853,Z2853⟩⟩,⟨⟨Z673,Z4094,Z673,Z673⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5338,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2228,(R (R (R Z6713 u4 4) u68 68) u71 71),Z2228,Z2228⟩,⟨(R u121 Z2981 121),(R Z7195 u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z783,Z4390,Z783,Z783⟩,⟨Z1455,Z5574,Z1455,Z1455⟩,⟨Z2421,(R (R Z6792 u4 4) u68 68),Z2421,Z2421⟩,⟨Z3233,Z7390,Z3233,Z3233⟩⟩,⟨⟨(R u91 Z979 91),Z4914,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1553,Z5850,Z1553,Z1553⟩,⟨(R u52 Z2653 52),Z6905,(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3326,(R Z7653 u108 108),Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30833 ok30833)
