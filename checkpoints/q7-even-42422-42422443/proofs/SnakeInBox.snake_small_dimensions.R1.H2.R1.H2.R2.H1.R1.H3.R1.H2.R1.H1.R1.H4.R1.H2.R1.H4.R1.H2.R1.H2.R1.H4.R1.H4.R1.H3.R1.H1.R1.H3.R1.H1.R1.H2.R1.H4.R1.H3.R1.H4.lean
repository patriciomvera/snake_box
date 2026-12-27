import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s18385 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008898685977034780) (lf 155653) (lf 155653)) (node (lf 11879653543) (lf 8781370839695903424538) (lf 11879653543) (lf 11879653543)) (lf 991319) (lf 70927023808577)) (node (node (lf 927837191354310794) (lf 1080980470479093806) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3288719401) (lf 127558248611934) (lf 3288719401) (lf 3288719401)) (lf 8634112179769926238370) (lf 3293515)) (node (node (lf 102815008776339) (lf 1112485875721568288) (lf 102815008776339) (lf 102815008776339)) (lf 12953526425) (lf 9298226494919463764140) (lf 837756401438113822)) (node (node (lf 2214846493) (lf 122055186694156) (lf 2214846493) (lf 2214846493)) (lf 1153027620231119008) (lf 1040503) (lf 1144021520219095098))) (node (node (node (lf 1597579) (lf 7822230220953321111580) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 96767761055776) (lf 1417261) (lf 1417261)) (lf 14967070875) (lf 141303956119745)) (node (node (lf 14161240211) (lf 1080969476167958586) (lf 14161240211) (lf 14161240211)) (lf 8855301943827497320616) (lf 1612353544697692198) (lf 3309935)) (node (node (lf 2214830101) (lf 16577822828) (lf 2214830101) (lf 2214830101)) (lf 3959857181) (lf 132507192107241) (lf 1135014319756378152)) (node (node (lf 1008894837821505688) (lf 8117261024846317568014) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1679555) (lf 8389615675) (lf 1026937276360065108))) (node (node (node (lf 1237127) (lf 131956428996636) (lf 1237127) (lf 1237127)) (node (lf 3020201997) (lf 13288898596) (lf 3020201997) (lf 3020201997)) (lf 9298167940976811344028) (lf 3227925)) (node (node (lf 117110136348821) (lf 1117015867118256212) (lf 117110136348821) (lf 117110136348821)) (lf 828761849185206420) (lf 132506789388457) (lf 878296495538143256)) (node (node (lf 121506572181645) (lf 5903624713299868942348) (lf 121506572181645) (lf 121506572181645)) (lf 11658900736126495326236) (lf 2007251) (lf 864786795295408174)) (node (node (lf 99517413531813) (lf 13288718350) (lf 99517413531813) (lf 99517413531813)) (lf 14966972615) (lf 141304224768237) (lf 138553499082876))) (node (node (node (lf 1155211) (lf 1135030262674980904) (lf 1155211) (lf 1155211)) (node (lf 7449468943) (lf 1900742) (lf 7449468943) (lf 7449468943)) (lf 9371954918370892693662) (lf 3309867)) (node (node (lf 7895918115861830975622) (lf 1112485874379390988) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 2023615) (lf 1941613) (lf 878304192388087836)) (node (node (lf 88521357582479) (lf 1044923083875680268) (lf 88521357582479) (lf 88521357582479)) (lf 17114325167) (lf 8121131061) (lf 123158390014004)) (node (node (lf 6912548903) (lf 8191075026037589147668) (lf 6912548903) (lf 6912548903)) (lf 120960574963860) (lf 115457138711704186634616894) (lf 1135043458626453624)))) (node (node (node (node (lf 548899) (lf 7084324429206577840156) (lf 548899) (lf 548899)) (node (lf 128104984289445) (lf 13288816666) (lf 128104984289445) (lf 128104984289445)) (lf 696345) (lf 141304358969585)) (node (node (lf 122893) (lf 1008908583192444980) (lf 122893) (lf 122893)) (lf 4362477609) (lf 130307497681061) (lf 3293533)) (node (node (lf 8043618171440365453450) (lf 135805256597536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 16711622809) (lf 1648378493627318318) (lf 131954482855966)) (node (node (lf 4362346525) (lf 140746884644876) (lf 4362346525) (lf 4362346525)) (lf 1630403) (lf 2023655) (lf 123158390112320))) (node (node (node (lf 7158066364012550996100) (lf 7822257242551085383708) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315267629) (lf 8707655924293503942688) (lf 7315267629) (lf 7315267629)) (lf 68725718556701) (lf 9482770506746634698944)) (node (node (lf 46732801155093) (lf 1035951072080609338) (lf 46732801155093) (lf 46732801155093)) (lf 1080969475564863656) (lf 128108608413863) (lf 3375481)) (node (node (lf 51129237020685) (lf 5460875833932270125068) (lf 51129237020685) (lf 51129237020685)) (lf 8389091357) (lf 132507192074417) (lf 837764098019508268)) (node (node (lf 303139) (lf 87970459942926) (lf 303139) (lf 303139)) (lf 1695939) (lf 16980598971) (lf 1135023667417153620))) (node (node (node (lf 11208351879) (lf 9150611967044938924060) (lf 11208351879) (lf 11208351879)) (node (lf 97318390243469) (lf 129753378816036) (lf 97318390243469) (lf 97318390243469)) (lf 1826911) (lf 3244315)) (node (node (lf 7822230218758660702340) (lf 1135033564967960678) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1098977826827436180) (lf 1080992019110461608) (lf 123158389784600)) (node (node (lf 990878240020267148) (lf 5903651734897633214476) (lf 990878240020267148) (lf 990878240020267148)) (lf 4362592315) (lf 2023603) (lf 131953072824366)) (node (node (lf 125905424130181) (lf 129751902421006) (lf 125905424130181) (lf 125905424130181)) (lf 14966972559) (lf 141304224719069) (lf 1117018065000661092))) (node (node (node (lf 1206988891270258692) (lf 9297969755648862617644) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 131404458762415) (lf 122060555403356) (lf 131404458762415) (lf 131404458762415)) (lf 141302345490593) (lf 3424567)) (node (node (lf 10805780631) (lf 135805256433676) (lf 10805780631) (lf 10805780631)) (lf 9076653869361316282518) (lf 139104396091627) (lf 963877533110681628)) (node (node (lf 122608365609119) (lf 6493992581253686394892) (lf 122608365609119) (lf 122608365609119)) (lf 8657575985) (lf 16980582645) (lf 1135014320561684532)) (node (node (lf 11745419427) (lf 1044931880505704468) (lf 11745419427) (lf 11745419427)) (lf 1761367) (lf 140204578824415) (lf 1144052856904466556)))) (node (node (node (node (lf 1335429) (lf 9150359765465805717532) (lf 1335429) (lf 1335429)) (node (lf 15637815465) (lf 130852219371546) (lf 15637815465) (lf 15637815465)) (lf 6241869851) (lf 141304358772929)) (node (node (lf 270349) (lf 9298023803242437673012) (lf 270349) (lf 270349)) (lf 106114751783081) (lf 134706081079461) (lf 3539301)) (node (node (lf 18143888236557) (lf 1622195) (lf 18143888236557) (lf 18143888236557)) (lf 137451705688242) (lf 132507192058031) (lf 878300894658461736)) (node (node (lf 106113677910169) (lf 6493920524759159963662) (lf 106113677910169) (lf 106113677910169)) (lf 1035941177349128326) (lf 141303956283625) (lf 131954483134528))) (node (node (node (lf 2483200005) (lf 9297996768450533867548) (lf 2483200005) (lf 2483200005)) (node (lf 368653) (lf 130852622024736) (lf 368653) (lf 368653)) (lf 1567320846287667228) (lf 3547567)) (node (node (lf 83418980840616371454885892) (lf 1080980471687053376) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1532083) (lf 9076843046387410583718) (lf 3539321)) (node (node (lf 88521223397517) (lf 78074720927756) (lf 88521223397517) (lf 88521223397517)) (lf 4362444829) (lf 141303419314353) (lf 123158389948460)) (node (node (lf 1351717) (lf 6493992582353198022670) (lf 1351717) (lf 1351717)) (lf 1925315) (lf 16846250171) (lf 1117010368419266646))) (node (node (node (lf 11342651527) (lf 9298275991627431346204) (lf 11342651527) (lf 11342651527)) (node (lf 96768634421388) (lf 122057602613296) (lf 96768634421388) (lf 96768634421388)) (lf 140202833862871) (lf 3227941)) (node (node (lf 10268893331) (lf 1135043460572610680) (lf 10268893331) (lf 10268893331)) (lf 1515687) (lf 1925227) (lf 1135014318682636312)) (node (node (lf 52229017165847) (lf 8191048000041778364428) (lf 52229017165847) (lf 52229017165847)) (lf 12953575611) (lf 1859795) (lf 1135002772938129454)) (node (node (lf 6641602578041397330052) (lf 8191345238716696985614) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14698602707) (lf 1153060609606975724) (lf 1135033563021803622))) (node (node (node (lf 7527046286980775231620) (lf 9150422824656682041388) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 855780697969049742) (lf 140752253354076) (lf 855780697969049742) (lf 855780697969049742)) (lf 1153045214564941984) (lf 3309885)) (node (node (lf 828750302635278484) (lf 108863664799758) (lf 828750302635278484) (lf 828750302635278484)) (lf 8120705081) (lf 139104396091565) (lf 131954482839580)) (node (node (lf 122606218043535) (lf 891809492638236684) (lf 122606218043535) (lf 122606218043535)) (lf 106115691323553) (lf 16980549861) (lf 954870335869190202)) (node (node (lf 15503515783) (lf 15570468884) (lf 15503515783) (lf 15503515783)) (lf 1108007568553951430) (lf 9445881521099734106334) (lf 6198817663272125448220)))) (node (node (node (node (lf 1335431) (lf 1080959578549895196) (lf 1335431) (lf 1335431)) (node (lf 1342104577880981538) (lf 1153049058291482650) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 16846135515) (lf 141304224686305)) (node (node (lf 1812111379) (lf 1135030263480287284) (lf 1812111379) (lf 1812111379)) (lf 132503030833321) (lf 1099008066820260004) (lf 3260781)) (node (node (lf 51129237069845) (lf 16577708126) (lf 51129237069845) (lf 51129237069845)) (lf 4362559533) (lf 9372026984762366017742) (lf 1026927928699289640)) (node (node (lf 123705863938201) (lf 5903651735997144842254) (lf 123705863938201) (lf 123705863938201)) (lf 876611) (lf 1121531563521933496) (lf 1135014321366990912))) (node (node (node (lf 10000375941) (lf 8412670146501176623132) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416805) (lf 8781650066171335786528) (lf 59926672416805) (lf 59926672416805)) (lf 139103322218653) (lf 3260685)) (node (node (lf 99516339658901) (lf 1135039060378615872) (lf 99516339658901) (lf 99516339658901)) (lf 3557072917) (lf 136905372803303) (lf 3383707)) (node (node (lf 121506572230797) (lf 8707502790911056789516) (lf 121506572230797) (lf 121506572230797)) (lf 8389042221) (lf 1153054011597586608) (lf 1135001673426501676)) (node (node (lf 95119098552483) (lf 96766553096206) (lf 95119098552483) (lf 95119098552483)) (lf 8634058124478226382986) (lf 70926889492573) (lf 16107962563))) (node (node (node (lf 11275387012) (lf 1135030262003892254) (lf 11275387012) (lf 11275387012)) (node (lf 1062946280693858444) (lf 140749300564016) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 9371954918371161194702) (lf 3162411)) (node (node (lf 10671546515) (lf 806222408020246540) (lf 10671546515) (lf 10671546515)) (lf 1466535) (lf 16040960235) (lf 878297595318222876)) (node (node (lf 88521357615255) (lf 6493974566855176880140) (lf 88521357615255) (lf 88521357615255)) (lf 12819325103) (lf 2007157) (lf 878304193998700596)) (node (node (lf 8412526040113556504708) (lf 84672327663636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1744981) (lf 1153060609204256988) (lf 138554572824700))) (node (node (node (lf 113811198697607) (lf 1144046258291195948) (lf 113811198697607) (lf 113811198697607)) (node (lf 8781505959783715618958) (lf 15973810286) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 6913040483) (lf 3522881)) (node (node (lf 10404368998033204142098) (lf 12013748250) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416622761) (lf 9298240007368016167116) (lf 1144021518205829148)) (node (node (lf 8191210140627843104918) (lf 8707655913298387664908) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197695649) (lf 16443547829) (lf 131954483085370)) (node (node (lf 1333096278779019300) (lf 8117288053041151606810) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 9076798001593970114710) (lf 9408965512754617893054) (lf 1080950782456741916))))) (node (node (node (node (node (lf 548871) (lf 1080956280014962716) (lf 548871) (lf 548871)) (node (lf 15637749927) (lf 90170288537626) (lf 15637749927) (lf 15637749927)) (lf 712729) (lf 70926889590849)) (node (node (lf 7600842271574514024582) (lf 131956429144110) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362477615) (lf 129757942956140) (lf 4362477615) (lf 4362477615)) (lf 1876069) (lf 3342667)) (node (node (lf 6862900449933387776138) (lf 12013797408) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 16711688377) (lf 9298240007367613317292) (lf 878307491057238046)) (node (node (lf 2214846489) (lf 15570403340) (lf 2214846489) (lf 2214846489)) (lf 1153027620231053472) (lf 974951) (lf 954870336271843392))) (node (node (node (lf 1335443) (lf 1008905283046899740) (lf 1335443) (lf 1335443)) (node (lf 3288703013) (lf 8117360113933724549152) (lf 3288703013) (lf 3288703013)) (lf 14698569883) (lf 141303419248833)) (node (node (lf 7748434236364146507923) (lf 9298023806540972556346) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1080961229026328744) (lf 131407277777123) (lf 3342703)) (node (node (lf 2214830093) (lf 15972810803) (lf 2214830093) (lf 2214830093)) (lf 8389091381) (lf 141303419363565) (lf 1144021519011135528)) (node (node (lf 1008911880453079196) (lf 8191048001141289992206) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1794253) (lf 8523833403) (lf 131955623100483))) (node (node (node (lf 1368199) (lf 1117015863360159772) (lf 1368199) (lf 1368199)) (node (lf 7315234853) (lf 120957285662756) (lf 7315234853) (lf 7315234853)) (lf 9298167940976811278492) (lf 3326229)) (node (node (lf 6641530511650192507012) (lf 1135030265627770964) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1098979476296319140) (lf 136904835899561) (lf 878307490654584856)) (node (node (lf 720662262378037388) (lf 6493920523659648335884) (lf 720662262378037388) (lf 720662262378037388)) (lf 11658900732827557789724) (lf 2007219) (lf 878307492130979886)) (node (node (lf 95119098552453) (lf 120955809267726) (lf 95119098552453) (lf 95119098552453)) (lf 16040714439) (lf 141304224768221) (lf 139653010251902))) (node (node (node (lf 1171595) (lf 1080959579623637036) (lf 1171595) (lf 1171595)) (node (lf 97318524477583) (lf 15839314028) (lf 97318524477583) (lf 97318524477583)) (lf 9371950412022486253726) (lf 3326251)) (node (node (lf 1253401) (lf 12013633548) (lf 1253401) (lf 1253401)) (lf 1368215) (lf 68726792429613) (lf 864776899690758172)) (node (node (lf 122606352326807) (lf 8707583855704349605900) (lf 122606352326807) (lf 122606352326807)) (lf 17114325151) (lf 8389566565) (lf 1026927929504596020)) (node (node (lf 6912598055) (lf 90169885884436) (lf 6912598055) (lf 6912598055)) (lf 134154714497172) (lf 141304358887647) (lf 1144050654123114616)))) (node (node (node (node (lf 1106053) (lf 7822194192156302082076) (lf 1106053) (lf 1106053)) (node (lf 12416524453) (lf 120956614574106) (lf 12416524453) (lf 12416524453)) (lf 8120868889) (lf 141304358969537)) (node (node (lf 270351) (lf 9297996781644673400884) (lf 270351) (lf 270351)) (lf 97318524526761) (lf 134706081112293) (lf 3342685)) (node (node (lf 8043618172539877081226) (lf 12013830180) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1531963) (lf 1648386740300103726) (lf 1135014319085289502)) (node (node (lf 4362346521) (lf 8191345237617185357836) (lf 4362346521) (lf 4362346521)) (lf 1728707) (lf 2023639) (lf 1026927930309902400))) (node (node (node (lf 1089541) (lf 1008908581581832220) (lf 1089541) (lf 1089541)) (node (lf 368677) (lf 13288865824) (lf 368677) (lf 368677)) (lf 1567320846287716436) (lf 9482770504547611443392)) (node (node (lf 46732801187861) (lf 1117015865373425722) (lf 46732801187861) (lf 46732801187861)) (lf 434227) (lf 131407143526599) (lf 3424633)) (node (node (lf 6241361941) (lf 5682236762817187397644) (lf 6241361941) (lf 6241361941)) (lf 4362510381) (lf 141303419347177) (lf 878304193461829676)) (node (node (lf 11208532131) (lf 8117288046444081840142) (lf 11208532131) (lf 11208532131)) (lf 1794255) (lf 17114816747) (lf 1144030866671910996))) (node (node (node (lf 13355835527) (lf 1117024659453181980) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577765) (lf 130852890460196) (lf 130304007577765) (lf 130304007577765)) (lf 69825364418591) (lf 3277083)) (node (node (lf 7822230220957683957892) (lf 136355549806712) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 93696104730989123072213014) (lf 1117020816129425576) (lf 1026927927625547800)) (node (node (lf 990879889489035404) (lf 6493947545257412608012) (lf 990879889489035404) (lf 990879889489035404)) (lf 8523358271) (lf 2056419) (lf 131954482987054)) (node (node (lf 99517413499013) (lf 130851414065166) (lf 99517413499013) (lf 99517413499013)) (lf 16040714383) (lf 141304224653533) (lf 1135032463510175844))) (node (node (node (lf 774704907278172292) (lf 7084387488397454164012) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403519221903) (lf 15571058780) (lf 131403519221903) (lf 131403519221903)) (lf 141302345474209) (lf 3178813)) (node (node (lf 10805780629) (lf 806232303759261710) (lf 10805780629) (lf 10805780629)) (lf 4362543157) (lf 130307900350637) (lf 123155772432412)) (node (node (lf 122606218076311) (lf 90169349013516) (lf 122606218076311) (lf 122606218076311)) (lf 8657575969) (lf 16712114405) (lf 1144021519816441908)) (node (node (lf 15503515811) (lf 13288767508) (lf 15503515811) (lf 15503515811)) (lf 122609976631495) (lf 140204578824383) (lf 1008922874964770840)))) (node (node (node (node (lf 1597573) (lf 9297933718055750565916) (lf 1597573) (lf 1597573)) (node (lf 15637881001) (lf 8191345245313766752282) (lf 15637881001) (lf 15637881001)) (lf 6376087579) (lf 141304224751857)) (node (node (lf 401421) (lf 1008922876843819060) (lf 401421) (lf 401421)) (lf 132503030849705) (lf 1099008067021611234) (lf 3359079)) (node (node (lf 2214830107) (lf 2023622) (lf 2214830107) (lf 2214830107)) (lf 1126004372998078618) (lf 140203907735727) (lf 878307491728326696)) (node (node (lf 123705863954585) (lf 81373390077966) (lf 123705863954585) (lf 123705863954585)) (lf 1035945575395639430) (lf 1153058410315284712) (lf 1116998270033264704))) (node (node (node (lf 1155205) (lf 1008911880116764700) (lf 1155205) (lf 1155205)) (node (lf 892973) (lf 140748226822176) (lf 892973) (lf 892973)) (lf 123709890978005) (lf 3383707)) (node (node (lf 83418980840616371656237060) (lf 131956429291584) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 1466531) (lf 9076870067985174806694) (lf 3187075)) (node (node (lf 121506840682651) (lf 891790800940285964) (lf 121506840682651) (lf 121506840682651)) (lf 8389140525) (lf 1085498367919587504) (lf 1035935128222482476)) (node (node (lf 55528894308389) (lf 90169483231246) (lf 55528894308389) (lf 55528894308389)) (lf 1925339) (lf 16846119099) (lf 1135024766928781398))) (node (node (node (lf 11342651525) (lf 1008908581716049950) (lf 11342651525) (lf 11342651525)) (node (lf 129754184655012) (lf 15570698288) (lf 129754184655012) (lf 129754184655012)) (lf 140202833862815) (lf 3309861)) (node (node (lf 10671562903) (lf 1135043461646352504) (lf 10671562903) (lf 10671562903)) (lf 1515671) (lf 7449976939) (lf 711654512359882780)) (node (node (lf 52229017165839) (lf 1044919785340747788) (lf 52229017165839) (lf 52229017165839)) (lf 12953575599) (lf 1859763) (lf 1135014320159031342)) (node (node (lf 8412526040113757855906) (lf 8781641049076476379150) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14430134419) (lf 1153060609606975708) (lf 136355549110392))) (node (node (node (lf 1171471) (lf 9297996777246626889772) (lf 1171471) (lf 1171471)) (node (lf 1071961176731410598) (lf 15571075166) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1153045214564941984) (lf 3326269)) (node (node (lf 1269787) (lf 135802974748686) (lf 1269787) (lf 1269787)) (lf 8120639529) (lf 139104127590605) (lf 1116999920441557020)) (node (node (lf 122608365592719) (lf 8117360102938608271372) (lf 122608365592719) (lf 122608365592719)) (lf 141300197744817) (lf 16980549845) (lf 123157785698362)) (node (node (lf 8486285992611741450374) (lf 130851816718356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1108007568553951382) (lf 9445881521099734106302) (lf 6862900449926877265948)))) (node (node (node (node (lf 1597575) (lf 9297942725255005323292) (lf 1597575) (lf 1597575)) (node (lf 1342130966160048162) (lf 6493992592248802672672) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 14832853147) (lf 141304224686273)) (node (node (lf 10134659219) (lf 1135039059573309492) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 1099008067021611172) (lf 3309933)) (node (node (lf 1946378253) (lf 1900723) (lf 1946378253) (lf 1946378253)) (lf 4362559517) (lf 8855513644349823500462) (lf 1035935127954047016)) (node (node (lf 123708011454621) (lf 6493947546356924235790) (lf 123708011454621) (lf 123708011454621)) (lf 876635) (lf 1153058410315186360) (lf 1144019867797536832))) (node (node (node (lf 11074117765) (lf 1080980469271134236) (lf 11074117765) (lf 11074117765)) (node (lf 3288702989) (lf 96768029491236) (lf 3288702989) (lf 3288702989)) (lf 139103053717661) (lf 3293453)) (node (node (lf 117108525703317) (lf 1144046259633373248) (lf 117108525703317) (lf 117108525703317)) (lf 93091568007182266614972436) (lf 132506789404841) (lf 3441023)) (node (node (lf 88521223348365) (lf 8781289767206029213708) (lf 88521223348365) (lf 88521223348365)) (lf 8389042205) (lf 2023669) (lf 1135014320024813612)) (node (node (lf 125905424130211) (lf 891809492772454414) (lf 125905424130211) (lf 125905424130211)) (lf 15906611405) (lf 8658067565) (lf 136354475368568))) (node (node (node (lf 92369178378372) (lf 1135039058096914462) (lf 92369178378372) (lf 92369178378372)) (node (lf 1433647) (lf 8781650074967428808752) (lf 1433647) (lf 1433647)) (lf 8265145767599913156766) (lf 3195179)) (node (node (lf 14429642899) (lf 1112467182681440268) (lf 14429642899) (lf 14429642899)) (lf 1466519) (lf 15906726115) (lf 810733704162213916)) (node (node (lf 88521357615247) (lf 87970325725196) (lf 88521357615247) (lf 88521357615247)) (lf 12819325087) (lf 8389599349) (lf 864790093830291508)) (node (node (lf 8412526040113757855876) (lf 8117261028144852451348) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6241820693) (lf 2089087) (lf 139654083887171))) (node (node (node (lf 783713206178758790) (lf 1008908582789791790) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176664227982) (lf 17181769856) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15504023779) (lf 3547567)) (node (node (lf 10404369013426366930962) (lf 16577151002) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12416622745) (lf 9298240007368016167084) (lf 774706006654812190)) (node (node (lf 8191210140627843104910) (lf 8781442889593360089100) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 141300197630113) (lf 16443416757) (lf 1116999922454822970)) (node (node (lf 1333096279248805926) (lf 8191075029336124031002) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 712789) (lf 2105473) (lf 9150296715071022415900))))) (node (node (node (node (node (lf 286739) (lf 6641602571436743295004) (lf 286739) (lf 286739)) (node (lf 101716705222821) (lf 96767358402586) (lf 101716705222821) (lf 101716705222821)) (lf 8120885273) (lf 141304359002353)) (node (node (lf 2214715405) (lf 1135039059170656302) (lf 2214715405) (lf 2214715405)) (lf 3288703017) (lf 1603345245797105700) (lf 3178845)) (node (node (lf 8043492070650799079562) (lf 16577200160) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 12416524441) (lf 1957999) (lf 123155906650142)) (node (node (lf 35736342749209) (lf 129751768203276) (lf 35736342749209) (lf 35736342749209)) (lf 9445602264933327044768) (lf 2040055) (lf 963877535526600768))) (node (node (node (lf 1597587) (lf 9297969746852769595420) (lf 1597587) (lf 1597587)) (node (lf 401453) (lf 8191147090228696973344) (lf 401453) (lf 401453)) (lf 16846119067) (lf 9482770506747171700960)) (node (node (lf 1220629) (lf 1008922877246472250) (lf 1220629) (lf 1220629)) (lf 1080969475564880044) (lf 131407277777095) (lf 3482023)) (node (node (lf 6241394717) (lf 15973376110) (lf 6241394717) (lf 6241394717)) (lf 3959791645) (lf 132507192107185) (lf 878297596391964716)) (node (node (lf 1008911880453079192) (lf 8781343811501069385742) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1925325) (lf 17114833147) (lf 131955624009812))) (node (node (node (lf 1630343) (lf 1135030261869674524) (lf 1630343) (lf 1630343)) (node (lf 59926403915789) (lf 122056797306916) (lf 59926403915789) (lf 59926403915789)) (lf 9298154428528259072156) (lf 3162395)) (node (node (lf 7822122132367603810436) (lf 1117015867252473942) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1098979476296319124) (lf 136905372803241) (lf 963877532842246168)) (node (node (lf 990879889489084564) (lf 81373255860236) (lf 990879889489084564) (lf 990879889489084564)) (lf 11658900736126092673052) (lf 2056439) (lf 963877534318641198)) (node (node (lf 125905692598437) (lf 122055320911886) (lf 125905692598437) (lf 125905692598437)) (lf 13893165199) (lf 139105067180253) (lf 139653010710654))) (node (node (node (lf 1269899) (lf 6862999537914772619308) (lf 1269899) (lf 1269899)) (node (lf 131403519221927) (lf 15973531758) (lf 131403519221927) (lf 131403519221927)) (lf 141302345490653) (lf 3522869)) (node (node (lf 88520954929301) (lf 16577036300) (lf 88520954929301) (lf 88520954929301)) (lf 2023591) (lf 1639370194860933164) (lf 878307490923020316)) (node (node (lf 105014166282383) (lf 8781370831999322030092) (lf 105014166282383) (lf 105014166282383)) (lf 1581121) (lf 8389566549) (lf 131954483036212)) (node (node (lf 11745435815) (lf 96766955749396) (lf 11745435815) (lf 11745435815)) (lf 1098999269653364884) (lf 141304358887615) (lf 1144050657881211000)))) (node (node (node (node (lf 1138821) (lf 1008900885000323100) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 122056126218266) (lf 15637749925) (lf 15637749925)) (lf 991257) (lf 141304358904033)) (node (node (lf 401423) (lf 1008911881727377460) (lf 401423) (lf 401423)) (lf 106114751783085) (lf 130307766132901) (lf 3211615)) (node (node (lf 1286173) (lf 12013928496) (lf 1286173) (lf 1286173)) (lf 483355) (lf 132507192090799) (lf 878296496611885096)) (node (node (lf 88521357631641) (lf 1071984264059142156) (lf 88521357631641) (lf 88521357631641)) (lf 1859779) (lf 2039929) (lf 1035935129564659776))) (node (node (node (lf 1409392645) (lf 1080966175619760156) (lf 1409392645) (lf 1409392645)) (node (lf 3020201997) (lf 15570567200) (lf 3020201997) (lf 3020201997)) (lf 1567303803656110108) (lf 9482761497348356702400)) (node (node (lf 83417800140907063963435012) (lf 1135030263882940474) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 483379) (lf 131407143297191) (lf 3449251)) (node (node (lf 6241361933) (lf 5903597691702104670220) (lf 6241361933) (lf 6241361933)) (lf 4362510365) (lf 132507057856689) (lf 878307491996762156)) (node (node (lf 15235063971) (lf 8191075022739054264334) (lf 15235063971) (lf 15235063971)) (lf 1925327) (lf 17114816731) (lf 123159665205334))) (node (node (node (lf 13355901063) (lf 1135039057962696732) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577741) (lf 13288996912) (lf 130304007577741) (lf 130304007577741)) (lf 1576312102422495262) (lf 3293467)) (node (node (lf 7822230220957885309060) (lf 138554573062268) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1515699) (lf 1117024664621465768) (lf 131954482806808)) (node (node (lf 1302559) (lf 84671790792716) (lf 1302559) (lf 1302559)) (lf 4228341791) (lf 2056403) (lf 1116988374428614702)) (node (node (lf 125906229502117) (lf 140747018862606) (lf 125906229502117) (lf 125906229502117)) (lf 14430150867) (lf 139104664527069) (lf 131956831969382))) (node (node (node (lf 918820095354028164) (lf 7822257251347178405932) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 131403384938639) (lf 129757136912476) (lf 131403384938639) (lf 131403384938639)) (lf 140752589668572) (lf 3244349)) (node (node (lf 12416393365) (lf 1112485874513608718) (lf 12416393365) (lf 12416393365)) (lf 8120639541) (lf 139104396091621) (lf 123158389817372)) (node (node (lf 122606218076303) (lf 8707601870102859120652) (lf 122606218076303) (lf 122606218076303)) (lf 70922862469153) (lf 16712114389) (lf 864793392365174842)) (node (node (lf 11745419399) (lf 120956211920916) (lf 11745419399) (lf 11745419399)) (lf 118211661586583) (lf 140204578693311) (lf 1008923974476415000)))) (node (node (node (node (lf 1138823) (lf 6862972507520915324956) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034123428) (lf 1044956070164529178) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14967087323) (lf 141304224751841)) (node (node (lf 401441) (lf 1080980470881746996) (lf 401441) (lf 401441)) (lf 132504104607919) (lf 1062977070778040484) (lf 3424615)) (node (node (lf 15944730714125) (lf 14765416540) (lf 15944730714125) (lf 15944730714125)) (lf 137451504287898) (lf 140203773485231) (lf 963877533915988008)) (node (node (lf 123708011454623) (lf 8117234003248553295886) (lf 123708011454623) (lf 123708011454623)) (lf 8486466157489704943750) (lf 9445854497302812360888) (lf 1116999922857476160))) (node (node (node (lf 1220741) (lf 9298023790048298139676) (lf 1220741) (lf 1220741)) (node (lf 7315234829) (lf 1044956070567182368) (lf 7315234829) (lf 7315234829)) (lf 139103322218709) (lf 3178765)) (node (node (lf 99516071190675) (lf 1135030264285593664) (lf 99516071190675) (lf 99516071190675)) (lf 1466515) (lf 132506789404901) (lf 3219847)) (node (node (lf 86322065875085) (lf 8190993956846249820172) (lf 86322065875085) (lf 86322065875085)) (lf 8389140509) (lf 1153054011731837104) (lf 131954482970668)) (node (node (lf 55528894341157) (lf 8117306060842591354894) (lf 55528894341157) (lf 55528894341157)) (lf 1794187) (lf 9372081034554964132026) (lf 125359359549540))) (node (node (node (lf 92369178378372) (lf 1080969474288910366) (lf 92369178378372) (lf 92369178378372)) (node (lf 129754184654988) (lf 129754184122416) (lf 129754184654988) (lf 129754184654988)) (lf 122610245099679) (lf 3457321)) (node (node (lf 10268893319) (lf 1144050660901109880) (lf 10268893319) (lf 10268893319)) (lf 2023609) (lf 893035) (lf 774704907143184412)) (node (node (lf 52228882915351) (lf 8707556834106585333772) (lf 52228882915351) (lf 52228882915351)) (lf 12953575583) (lf 1728691) (lf 1144021519413788718)) (node (node (lf 8412490009117514285188) (lf 8781650056275731136526) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14698569875) (lf 1153060609606910172) (lf 136355549569144))) (node (node (node (lf 3154370575) (lf 9298023798844391161900) (lf 3154370575) (lf 3154370575)) (node (lf 1071953480082833550) (lf 130856782774366) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 140752589668512) (lf 3350935)) (node (node (lf 32437673631771) (lf 135805256450062) (lf 32437673631771) (lf 32437673631771)) (lf 8120639513) (lf 139104127590573) (lf 1134992877333479452)) (node (node (lf 7010483411371519295630) (lf 8191147079233580695564) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 141300197744801) (lf 16980549813) (lf 123158390063162)) (node (node (lf 1384489) (lf 6493974574551758274586) (lf 1384489) (lf 1384489)) (lf 1108003719927611542) (lf 9445881521099733975230) (lf 7822131141761518780444)))) (node (node (node (node (lf 1204363) (lf 6862999529118679597084) (lf 1204363) (lf 1204363)) (node (lf 1342130966965370924) (lf 90170691190816) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 14967070931) (lf 141304224555201)) (node (node (lf 10403094675) (lf 1144046258828066868) (lf 10403094675) (lf 10403094675)) (lf 132504104607913) (lf 1892455) (lf 3342701)) (node (node (lf 51129237069837) (lf 2023656) (lf 51129237069837) (lf 51129237069837)) (lf 8389140539) (lf 9372026984762365821102) (lf 131954482937896)) (node (node (lf 123708011454617) (lf 84671925010446) (lf 123708011454617) (lf 123708011454617)) (lf 181426532859970) (lf 2056315) (lf 1144021520621748288))) (node (node (node (lf 11074183301) (lf 9298113862040845713436) (lf 11074183301) (lf 11074183301)) (node (lf 7315267629) (lf 891809494248849444) (lf 7315267629) (lf 7315267629)) (lf 9298167940976811344076) (lf 3326221)) (node (node (lf 99516071190661) (lf 1008923978502946900) (lf 99516071190661) (lf 99516071190661)) (lf 101716973625493) (lf 136904835915945) (lf 878287699444989976)) (node (node (lf 121506840682645) (lf 9445372553860781031436) (lf 121506840682645) (lf 121506840682645)) (lf 8388976669) (lf 2056437) (lf 1144021519279570988)) (node (node (lf 99517413499043) (lf 1044931880103051278) (lf 99517413499043) (lf 99517413499043)) (lf 14832738445) (lf 8658067549) (lf 136354475827320))) (node (node (node (lf 11275534470) (lf 1144046257351671838) (lf 11275534470) (lf 11275534470)) (node (lf 3288719375) (lf 14765572188) (lf 3288719375) (lf 3288719375)) (lf 9371954918371161194654) (lf 3244331)) (node (node (lf 10671546503) (lf 1112477078286237708) (lf 10671546503) (lf 10671546503)) (lf 1564839) (lf 16846266603) (lf 878300893853155356)) (node (node (lf 105014166282395) (lf 8117288045344570212364) (lf 105014166282395) (lf 105014166282395)) (lf 17114325179) (lf 8121131109) (lf 878307492533633076)) (node (node (lf 1368103) (lf 87970862596116) (lf 1368103) (lf 1368103)) (lf 121510330785941) (lf 70927023726687) (lf 139654084452478))) (node (node (node (lf 927828394254614662) (lf 1080966176827719726) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1450033) (lf 130857722298476) (lf 1450033) (lf 1450033)) (lf 15504007331) (lf 3162443)) (node (node (lf 102815008792731) (lf 1112511164086730778) (lf 102815008792731) (lf 102815008792731)) (lf 16711622837) (lf 8855504637150434525356) (lf 783713205909569566)) (node (node (lf 8191210140627843072142) (lf 13288701964) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 869299194036617376) (lf 9298276040562678857908) (lf 1135009370007896122)) (node (node (lf 97318121824421) (lf 1044923084815204378) (lf 97318121824421) (lf 97318121824421)) (lf 8120885333) (lf 70927023841401) (lf 6420223628153316507676))))) (node (node (node (node (node (lf 548883) (lf 6862963500321660567580) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 8117360110635189665818) (lf 11879653541) (lf 11879653541)) (lf 991317) (lf 141304359002337)) (node (node (lf 3288457229) (lf 7084387492795500675124) (lf 3288457229) (lf 3288457229)) (lf 4362477613) (lf 130307766132963) (lf 3277149)) (node (node (lf 8043618172539944263818) (lf 1112510064977739808) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 16711622825) (lf 69826438291503) (lf 123158389833758)) (node (node (lf 4362346527) (lf 130851279847436) (lf 4362346527) (lf 4362346527)) (lf 1153027619828400288) (lf 2089207) (lf 123158188351552))) (node (node (node (lf 1597603) (lf 7084387479601361141788) (lf 1597603) (lf 1597603)) (node (lf 3288702989) (lf 1044931881311010848) (lf 3288702989) (lf 3288702989)) (lf 9224371956933029675162) (lf 9482770506747171700928)) (node (node (lf 29139004497941) (lf 1026943872825851962) (lf 29139004497941) (lf 29139004497941)) (lf 1080969475564880040) (lf 131407277777063) (lf 3252619)) (node (node (lf 1946329101) (lf 16577839214) (lf 1946329101) (lf 1946329101)) (lf 8389091373) (lf 141303419363561) (lf 878300894926897196)) (node (node (lf 1008911880453062808) (lf 6493974567954688507918) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1679499) (lf 16980599003) (lf 1117009268907638868))) (node (node (node (lf 10134610055) (lf 1144037461124431900) (lf 10134610055) (lf 10134610055)) (node (lf 7315234829) (lf 15570599972) (lf 7315234829) (lf 7315234829)) (lf 9298167940976408625308) (lf 3195163)) (node (node (lf 7822230220957885309074) (lf 1135032465456332900) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 9002839869819446395028) (lf 9150666052579048063144) (lf 123155503996952)) (node (node (lf 990879889489084556) (lf 8117234002149041668108) (lf 990879889489084556) (lf 990879889489084556)) (lf 1564735) (lf 2023635) (lf 123158389964846)) (node (node (lf 125906229469349) (lf 15570419726) (lf 125906229469349) (lf 125906229469349)) (lf 16040845519) (lf 141304224719085) (lf 131956697751652))) (node (node (node (lf 1155085) (lf 7084360466799689891884) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 17181491328) (lf 105015240155279) (lf 105015240155279)) (lf 123710025212065) (lf 3359031)) (node (node (lf 10268893333) (lf 1112510063635562508) (lf 10268893333) (lf 10268893333)) (lf 2023575) (lf 1639378441399517228) (lf 954870333855924252)) (node (node (lf 122606352326799) (lf 9445453618654073847820) (lf 122606352326799) (lf 122606352326799)) (lf 4362477601) (lf 7852564533) (lf 1116999922052169780)) (node (node (lf 15503532199) (lf 8117360107336654782484) (lf 15503532199) (lf 15503532199)) (lf 134155184283796) (lf 141304358756543) (lf 1144052853146370172)))) (node (node (node (node (lf 1204357) (lf 1080958479038251036) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 15570518042) (lf 12416589993) (lf 12416589993)) (lf 6376104027) (lf 141304358904001)) (node (node (lf 3288604685) (lf 1080969475765305396) (lf 3288604685) (lf 3288604685)) (lf 132503030849709) (lf 134705812644005) (lf 3318163)) (node (node (lf 18143888236565) (lf 108863665078320) (lf 18143888236565) (lf 18143888236565)) (lf 104466155454618) (lf 140203907735783) (lf 878297596123529256)) (node (node (lf 123705863954589) (lf 5682263785514463297550) (lf 123705863954589) (lf 123705863954589)) (lf 963883583311200390) (lf 13872528070710259515448) (lf 131954281373760))) (node (node (node (lf 2483134469) (lf 9150422815860589019164) (lf 2483134469) (lf 2483134469)) (node (lf 7315234853) (lf 129753110380576) (lf 7315234853) (lf 7315234853)) (lf 1567320846287716380) (lf 3318163)) (node (node (lf 83418980840616371656237074) (lf 1144046259230720058) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 1482931) (lf 9076870068535266394278) (lf 3473785)) (node (node (lf 88521223397525) (lf 6493893502061884063756) (lf 88521223397525) (lf 88521223397525)) (lf 8389140533) (lf 141303419347121) (lf 954870334929666092)) (node (node (lf 1017911383462019235) (lf 1044923084009897998) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 1794243) (lf 17114816699) (lf 131955758227542))) (node (node (node (lf 13356032135) (lf 1144046257217454108) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 120958090969136) (lf 130303739076749) (lf 130303739076749)) (lf 123710025195679) (lf 3178789)) (node (node (lf 2080579607) (lf 139654084690046) (lf 2080579607) (lf 2080579607)) (lf 1564857) (lf 1117024664621449384) (lf 1116999920173121560)) (node (node (lf 18144022454287) (lf 8117261023746805940236) (lf 18144022454287) (lf 18144022454287)) (lf 8523341871) (lf 2056371) (lf 1116999921649516590)) (node (node (lf 125906229436549) (lf 127556637540366) (lf 125906229436549) (lf 125906229436549)) (lf 14698586323) (lf 9445872513900345131228) (lf 1117019164512288870))) (node (node (node (lf 918828891447050372) (lf 1008908582655574060) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131404458745999) (lf 130856648556636) (lf 131404458745999) (lf 131404458745999)) (lf 123709958095008) (lf 3277117)) (node (node (lf 12416458905) (lf 12013649934) (lf 12416458905) (lf 12416458905)) (lf 4362543129) (lf 132507057823917) (lf 131951865454620)) (node (node (lf 122608365592731) (lf 96766418878476) (lf 122608365592731) (lf 122608365592731)) (lf 96718788228421268019740704) (lf 16712114357) (lf 878307492936286266)) (node (node (lf 15503581351) (lf 122055723565076) (lf 15503581351) (lf 15503581351)) (lf 122609976533143) (lf 140203773386943) (lf 1117015863091724312)))) (node (node (node (node (lf 1204359) (lf 1008901984511967260) (lf 1204359) (lf 1204359)) (node (lf 3959808045) (lf 8707854079378573721626) (lf 3959808045) (lf 3959808045)) (lf 14832853203) (lf 141304224751809)) (node (node (lf 1204243) (lf 131956429193268) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 1099005867797004452) (lf 3178861)) (node (node (lf 1946378261) (lf 16577691740) (lf 1946378261) (lf 1946378261)) (lf 4362559541) (lf 140203773255855) (lf 123158389915688)) (node (node (lf 106113677893785) (lf 8781316789903305113614) (lf 106113677893785) (lf 106113677893785)) (lf 745539) (lf 1153058410315284664) (lf 1135012668542779456))) (node (node (node (lf 1351813) (lf 1008922875233206300) (lf 1351813) (lf 1351813)) (node (lf 3288703013) (lf 8707854082677108604960) (lf 3288703013) (lf 3288703013)) (lf 123709890928797) (lf 3244301)) (node (node (lf 117108525670547) (lf 1117024661869101120) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 128108608659625) (lf 3359103)) (node (node (lf 121506572230805) (lf 1044913188270882828) (lf 121506572230805) (lf 121506572230805)) (lf 3557138461) (lf 1153054011731804336) (lf 1116999921515298860)) (node (node (lf 88253503491431971867082756) (lf 8781388847497343172622) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1925259) (lf 2072701) (lf 16107962507))) (node (node (node (lf 10201645188) (lf 1008922875367424030) (lf 10201645188) (lf 10201645188)) (node (lf 129753983254668) (lf 130853695766576) (lf 129753983254668) (lf 129753983254668)) (lf 140202699579551) (lf 3522857)) (node (node (lf 14429659287) (lf 1144052859924365436) (lf 14429659287) (lf 14429659287)) (lf 1564851) (lf 909419) (lf 783712106397941788)) (node (node (lf 52228882915343) (lf 8781343810401557757964) (lf 52228882915343) (lf 52228882915343)) (lf 17114341567) (lf 9224480056518695862450) (lf 837768496066019380)) (node (node (lf 8412526037914533249156) (lf 6493947549655459119124) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8043744303020015894674) (lf 1139548161054703836) (lf 138554572365948))) (node (node (node (lf 1215997190170861574) (lf 131956429127724) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1071961176731410574) (lf 15839592556) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 140752589652128) (lf 3440961)) (node (node (lf 10404224882845128286226) (lf 12013699092) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12953526453) (lf 130307497500845) (lf 1135014318951071772)) (node (node (lf 8191075032088930599054) (lf 1044931879968833548) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115288670369) (lf 16443547861) (lf 1026927929907249210)) (node (node (lf 10920724719606218145828) (lf 87971265249306) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1108007568553853078) (lf 9445881518900173848766) (lf 1008893188418813980)))) (node (node (node (node (lf 1335435) (lf 7084360458003596869660) (lf 1335435) (lf 1335435)) (node (lf 1342130966965354530) (lf 8191093047033168429088) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 16846151899) (lf 141303956250817)) (node (node (lf 10403111059) (lf 1008911882130030650) (lf 10403111059) (lf 10403111059)) (lf 864788446912544936) (lf 13208400242012121219110) (lf 3285391)) (node (node (lf 6241361947) (lf 15839158380) (lf 6241361947) (lf 6241361947)) (lf 3959857197) (lf 9372022478413690945710) (lf 1116999921246863400)) (node (node (lf 864779649745649816) (lf 891797398144368654) (lf 864779649745649816) (lf 864779649745649816)) (lf 1695949) (lf 8523849851) (lf 123159530987604))) (node (node (node (lf 1171591) (lf 1008923974744850460) (lf 1171591) (lf 1171591)) (node (lf 59926672416781) (lf 8707655926492527198244) (lf 59926672416781) (lf 59926672416781)) (lf 8265136760400524181660) (lf 3211535)) (node (node (lf 117110136316053) (lf 131956429455444) (lf 117110136316053) (lf 117110136316053)) (lf 134702322458773) (lf 136905372803301) (lf 878294296514854936)) (node (node (lf 121506840682637) (lf 5682263784414951669772) (lf 121506840682637) (lf 121506840682637)) (lf 11658630516849915559964) (lf 2007267) (lf 837765197531136046)) (node (node (lf 125906229436579) (lf 8707655914397899292686) (lf 125906229436579) (lf 125906229436579)) (lf 15906480269) (lf 8389501021) (lf 138553498624124))) (node (node (node (lf 11275534468) (lf 1008908582387138600) (lf 11275534468) (lf 11275534468)) (node (lf 7449485359) (lf 14899789918) (lf 7449485359) (lf 7449485359)) (lf 9371954918371161129118) (lf 3260715)) (node (node (lf 14429708439) (lf 806241099718197260) (lf 14429708439) (lf 14429708439)) (lf 1564823) (lf 16846282987) (lf 837755301926486044)) (node (node (lf 122606352326811) (lf 8191075021639542636556) (lf 122606352326811) (lf 122606352326811)) (lf 12819226783) (lf 8121131093) (lf 123157383045172)) (node (node (lf 3154452519) (lf 8117288049742616723476) (lf 3154452519) (lf 3154452519)) (lf 134155184283858) (lf 115457138711704186634747966) (lf 1135043454868357240))) (node (node (node (lf 927837190347636870) (lf 1080969475362652206) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3288719405) (lf 140753327095916) (lf 3288719405) (lf 3288719405)) (lf 15772442787) (lf 3260747)) (node (node (lf 120407194837147) (lf 806241101060374560) (lf 120407194837147) (lf 120407194837147)) (lf 12953526441) (lf 9298240007368015970476) (lf 878297595452440606)) (node (node (lf 1318945) (lf 120955675049996) (lf 1318945) (lf 1318945)) (lf 1153027620231119024) (lf 991351) (lf 1135014320964337722)) (node (node (lf 11342766245) (lf 8707583863400931000346) (lf 11342766245) (lf 11342766245)) (lf 5839167513) (lf 70927023841345) (lf 6862945485923151052828))))))
set_option maxRecDepth 524288 in
private def p18385 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c031837105220ba4023807a83b703ac0ed4b4786ee2d025a2c03d03a92d060208b4096870dc413482a69683010c17441db83b60312585c061077a2c2a0edc01700a904fe03083bd027e00cc036405f8422017602e800b00bd074e2df842e80ff076c00881d28093018c024826d00fd2cfe17c80c2967b105c2ab4b3b84260ba259cc3090c552cde10e8b218c5e193235ac629164218aa323c6b50c8d2cd617f837c951b133c266847b096516462c8862c94270e2c1dc498f9426047c095898e9427265408b89a093170ac454649519426262c08f89509427046c0968a129623056c5884b338b7e139a598c03f13f300d402a431385620d6c189494f93f2048c0898125129d27e64fc812d023e25224fcc95d023627e255bc585156d0c46158831087eb162c1fa46958d5a1a52597c30100a92cb600c81d4828301840a0479381a61e4a595c1e504e51a9e2c580df07e919063538640965300fc55a4683882a1a0a593c03f00660162040c06301012c162348b04964b17bc22f4b238bc61472590c5690bad2c7e2d48310963b0e342ab4b1b86020df234bc6590d2d2c6607682e88d3f03ac02b466f8d320d0434f866e8c7b19d431e4b1781d6031258ac41508bd2c4e20a85e308ca117a586c06116192c4604e85d8961f018c586c03f00f92c2e09f806c9613162c2c38462960f0e8c1cf858b0b0e1162257c2d90aa612ba325c69f0c952c162f1845e954f139c549c4610d11250e1ba837905d11f9e15a82b300511f4e54984e68f771a6c0e4479b842603b402d479380b2015c18280f08d3705840b282e889cb00b40348a9309c91186347869a88bb11841d5845c8e7f036c1f946678b0e0d7433345f58b0e17d237ec5a90ba11bee15780b905f60b12187c2b1061d1b563c986d50f2e17f43cd46d58c02180c3f346a58d4a1f4a0bdc17b0f751b4e4ac811d14451a0e23384428b2f1a0c1ce430f86b60c3a1dbc5850b2d0b0e1db8b05001a005455386d50336067402a82c300c2018c497806513362b44186811b0dbd0b0e5848195033a066c032806115a20dfc16b8b070da6003400e81171286030c062857b0586070437d807501ea1cfa37dc6fb0df92c260318af08ee7065c02b472986ae0dfa2cdc5850b350ede56883b70efa1b5e032806100c60c3458443b7960a2b441db83a700c2003400a8773067a094412a86d5033a188c27c81c500a91b56582877315a20ed41d3806108862c2c36a811b023e25ca36ac30d0dbd0cf619e86df064e1b5219ec329067a1ca2369c6d300ea1b5a585c06500c2018c584477380ca0184031819b0ee62c264cd8b078112252a3b9cad1061a1dca582cb0100c6269c030808912b12a9e00680150e030c0417f80548df71bec10b87008f0f161455346c786122a9a0c2c787030a1b1a581c3570c1e0e1235cc2d3059e05d235bc6b90d6d2c060308063011602444974aff8826055c07c4add83360e0a4c8c0f90c8a18d2382c06315b906160c287049287018c03089910112250a57ec08913312bee4c18af98112271a57bc4bb15eb079c2584af186a62bc2088c9dd128a04444ec4af3890e155a578c1e5052209c2577c58509861652566c58515992bb62b884ed0b9d2bae1b0851303ca09ea574c585060e15a4262859495cf0d8428d4ad58ae22b52572c2ff06ae0a741bf47c38f861eea56fc0bf087d1f0e56f87c28ea304ac4a746658c061d42318c6310cc91f5e2c385a50be11e3e15782f70aea0b12352c7d70c061e3a32ac6a50ca92b8e27885d495c319dc355c6ad0d550b2615782c895bf18043c34add8a2609d2568c06505622b4256dc5a50ba12b6615782f705892b5e278825495ab13b42e8417b8f7e180c3c3417782ee0b7c0bd49fb861a27ea569c5750ba52b2e2ba8aca8cf318c433c4ad186a20c3a567c5850ade0bf42ca46678b5e17d2319c6330cce0b2a349c6b90d252b362b48594959716942e94ac98562161c2d78556958f0abc16142c7855e0b1a3f1ca550b72293a3efc22d045e25e23c9c7df0fc617fc3c94ac5947e08d44b442778b4a17ca13ac27505ba09da561c13d034d176620d810485830abc16045d58bb214f42ea48d5856216a418a48d38b0a15ac3f747ed85620c3a24dc5730bad12562c287ec88fb16240f5847d095d0e1e24a853f09350e0e1c382cf070522de45b88d30bfe2352560c13b157f018401c806c957b018412783bf007601ba0a0c3bd00720504036439187120e421f3c585060e166a1f0c3e10a820f9a55dc53d0a9a0f7a55cc24900dd1fbe18385988fd71fac3f74ab78612166a3f6c3090b311fae3f683fd0fd52ad6031807e956715ac2c94ab180c601f403f805900ae037c1af8305151d19663598658955f10bc343c6390cc31a7c343462f8c5e1982556c4d907712aae07580c28ca71a3c329465b883a155a31fc63f0cb52aa621083b8954f15a42cb4aa580320044551c21100b12a861828214953f00640088058953b0d4c13d4a9b840e016254cc6590d6618d254bc20d00b12a461b185a515212a5607482e88c8b1acc322463f8d6a18fa549c69b0d1e18ea328c6a70ca12a462c384530c0e17d2547c58903ce0ba2546c35d0b5e0c4a0e4c3cb010506ee0dd81c900512a2e180819701e12a260f784b2950f079c2574a8581ae0fca24fc479093d070e0dc81c30051) (ReplayFast.packedGroup 6 0x219c40283171011219e432831b0642219a439c24b17f121ae118823312a921964038865065a21aa2c8c5c90b2121a6614887510d20c5c4394c29985221ac191886698530c741978864858f02fc1634c2781aa034401448db8126023446d4c258572264a611c52317f130860468930947f18ec03449bf89560e52163c57b058d24a6046892892f326fc4bc808d127126fe0498089137d231611d8241147d0bb62b082ec918316242c38518917b00f406147eb8fd622f446283ff118122f620584051179111e0198056888311041d1844681bb0374069805697f716a45fd4aa180ae01640f28aa0983f00cc5e94bf382122fcc08247d38fa601a260ec16902c6264260dc1330bb12df63308b7c96eb10445ba4b7d87b62df260cc6730d15305e31a8068982b00d4075803f00ad304e075803506e20ddc5d18b4101362e3a608c3bf157d303e26a821e981b0a2c02c4b6b80662dac5944bd3877e2f4a605c3cb16512c7e01f8b1e981307440ea84bf159d140e2fb85f1059e14f41db44fb89f60e942814c078842041a602c0290fce07a41744c03869e0aea600c25f04392ac60228ab09727012c5c94bff8b3e0aea13bc60506c2144c13b4bfd8aea1bea5fdc0fd06252fe626c84fe8beb16942fa4bf7881e10ba5fac415078e0ee22c1c03b0b052f565ea8b4697e70d6c33d4bf1876613f25f7c3b3087d2fb6188810a97d704bc0af8b46898f16142634be98412092c1544be786f60aa25f2c67b02152f8e1e0839097c310840be4bdf89b214725eec57917b92d2e5a5817182e201f209ac039026a01b25eec1cd158d2f6e586835f16512f661e4817316191ace1e280450d652f5e019813900d90bb6176858e97ab0d6c0844bd3849a01ba3c9c79300ad2f3601f8b4b13222f325e8c2b7036d2f3e1748bcd81da2cc259dc203167519a620986688d670e3c3598390969701f45a58ab497970bec1624bc982e205cc1744b4b86be2d2a5e3c037007e2a6a5e2c3d307e904de09b809d02112f0e1dc81090b620c425e0c3eb07ad06fe0df802881f3104c07c4bbf89ae086a5dec3cb00f916be1ae85af06212eee0768b40896b147425a851e975f0e245d74bb9806e015a5dbc04f05d12ed604b810a955313640328aa895630f0c5584bb3806601b25d8c3bf049e00ec0384baf89b22d425d6c22d00d12e7e2b78b9e96ef00dc5bb4bab818615ec0624ba982ce0f245874ba78796012434d8b0e974b11ac2214b1f87962c7a5d1c0c3018a15ec5634ba183a2075424882c496c7135c0d48b6289bb2cf42ab84dd07712e7e17e83b6968b008c0ea40cd968a0b12063c0cd001e031a5cec15b01052e6e211855697330eec27c8a138b9a171459e8a130aad2e5e1ac867a970713641258b82972b0f2c5864b93878a2ad25c8c03f031a05940b08b8f932201525c6c3bb1717172c27c4b1384962c4a5c4c35d0b5e17e2579c48b15e52e1e1cf83ad09f92e1603e804705d12e0e29284fc970300cc0374b7f89b2148427e4b13806e149410382a316860aa41328b13152b03bc54a43ef87de03825bec40f08592dee296848d09f92de601d824900d52dde106805496eb026408c80f896e70ba406cc0d901ba00a231fc3e3088901de03b863f04352dc600b805696df06a410d4aa9878e2aa25b6c04500512dae1cf806c8b2f165c10d4b6996820152321c6430d39165e331859696cf04bc5a34b6584220a9a5b1c26104352d860d5802896bf04a40168068957304bc55c468188421a025aec0e913212d6e322841101f6001c3344b57806e2d5a5acc20705512d5e1038054968f02740824b2586e22d1a4fcc0eb13f12c7e1358ab48d5b104c3564b13968e0152588c3c3071d2c1612f88629573027406244a7894e07ca558c4a507212646100820f05d11eee1e2804b00f91e6e03187ba8d6700fc55846ad805a2642347c0350f351a061e38b048bc30f1c59245df84461f7a2c1c0611571127e2c1849e8943160c250458f8afe163a2c0c5810bc10aee2c085de85570aac15d467f825e2c4233dc2b1163d19d61e38b128caf19ec32b42cb8d5a0b2a339c6750ce5198e33a86628c8719d432146718d1e19c2334c6b30cd10e7633f839c8cfb1a041ce46698cfa0e72165c66905952d56032806302ed2bde098806d07460412363c5850d8d2bd62c48af495df162457b473f87a61cfa13bc58704ed2b961838aee9567183c57245d980ca1762544c58515651fbe2c287ee820f0194083410380ca040a084c0650211042e032810a872b0e241ca407b80c601ea0e4c0630391020e03180828be3161c2f8431585620c522fcc5870bf117ce2c385f2820b019408243d787160f5a038c06100e101ae030806a8b3316142cc45958b0a16522c9c5850b2517de2c385f681470ad405142c5855e0b12258c58909612a1e2c48a88896716242594a858b122a1a1c9c38907250e3e1c4838e89030e3424041af856606ba03ec06300f901be030806e80db018403645498b162a121f8c58b07e10fe62c583f887e7162c1f943f78b160fda024c3cb009112be2a484ae95d3184c57448d38986234a4c8c115013226440344b53895a07ca5a8c3c307712cf620c8b3c969f03bc1078054969303ac598820f04021a6c5a4819e9623018c5884b4d873e0eac21f4b4b84c60ba2350c68f0d41142e2ee850a9693)) (q (ReplayFast.packedGroup 6 0x31c602583c507222e4c0f78c7495ef31c457b4ccd87962c3e0ad8b0e9997119c20a85e0999300fc03d4005800a165a284c4d30a1131c6005800f02b604c46384cc78b16161c22e40c78382031a662c25f09ae06a42cb4cc3878a0e443dd84a902ca0584660cb3b152a017265fc5bf023e10ba60dc15b183532f663482c50aea1102602c06307120f145c987bb02ca1a6c60281ef0e7e0e5265dc03701de325a65cc1e5042932de1a9837e996b16fc2154cb38c460e0a658c6850c8a2c82657c3570bed16c62d88314895b12b41ca4cad9782155a137c36904dd139e26984e6917b17a42da40ed81da22f2655cac7186d310616f8c40966f2cdc07b4ca9838230ea653c033077a3296129806e98f30ef463c4c9d841607fc1744c3381a60ba245ec2bd11791a76073809b01c10e76208811f073919ce01b820b186519be1e28c9c84df08f42dd866f09cd0726339869c82e709bc0b981c89947027c0854c33857a0742553cc330b7e2a9a63ac7bb18ea2e4a09bc41b026d073e031803f006e1f9a0dfc1cf037d328603f878f05512d160078b449923081415e807e8d0f052c648814682e31a1c0344047808e05c264fc3a3076613fa64ec5890b16012c1ca44e9877613ec274850093bf04b409389de84cf099c0b2807a993712bc02e45499726099c1318c2d078a012c2578391071e01742c485490aaa2a52598c0eb166132662578b9304ce098c3dd83c5071200fc0318035187e2cc43f380ed179a321c547c589072912be5c982670f760f1458f803f0422083c1c8838f095e037c54746b3871200fc03187e70d652efe0d48bbe89bb0eec26e4c85873e3212617c52d185d2d2e1e4803f16952a8e01f8035154505b61e4816d00f9325e1058054973710945cd4c958026009c0e84c938792020a648c09d0215323e1cf83ad0a0132361a8867a991714f42a584969913321c1ca4b858d362e12643c58b01be0ba2263c589098d28fe3178a3e988f16143f54c3f81ce2cc25f4c0d301e12dfe06d8c46884704bc2114b5b823e2d6a542c24716fd219e1128a8486630cc44334b21882230fa1cdca89073500262348b20800f002400343ef8a5a2fa2026c04d07dd2dee1258b7a98d70d546354c37806a30da61cc03718711d5e1a58756937f0f0c4df468182be1a02363c6150d8d0b1e17d82c68e7f162c39f4ae58ad62b92642c3ad09fd320e26b821e819b033403f4c818326306a63fc35304f1311e06b83ed188d31f62bc8492957300d40758ab895cf2b9c28c4c7b82ba0dc40d14c79821a2eca5aecc7900ae2d7402c4c798086010454a899100b91a7e01a869e98ef03ac5ab4a9b806e2a6a63ac35f04e52a5e01b8a9698e70c241db41db806a076a638c105075601f2637c0b500512c761c58b1c849f093c2804beb88422faa636c107021602740a54c6b83222fe25b0c09d0205145e1c4804f16c1145628a8517077131a62bd80bf17950e9e05c83a698cf1574632c2f30b1d318e1af827a98c3141415d43e7898a0f9a62fc2f718bb15d456346178c2e0c0c3c34c5b817203c262cc0b9028530761b085f68eaf17fc3a6c59f0b011d0612a81d88cb30d6428e439b803e00345cf83e703ad08763b68757065e1df207dc6590c8a087410c839b000a03ea382cc1d00a9199635286d50e0a1d04332874c90e714944394b5586aa0e020c2c17f16aa061262bc2fd0589315617e856f158d314e1ac87ec874f0194030814303320e9a628c19908790e9e0a480b9076a0e9c17d82c517fa15ec21e4c4f8aea0b12621c38907162f8a305c3030c161ca257bc15b02622bdc0368017073e01f206ec35f00ae016406e879301da07941744b218bce05a422f4a8588220c3461f8b2115093106171827284370c14174408f84362954531808f011a2722600c04b0051147e1d8851e872f0da41cb4a8589ae30021f4c3c500961eec1c7814d07d2113253ec2fb0581059e04a8a2e811f2e4c3dd835f00960f1410d8a55123e24841c783910d66037c28881ef00660ba44c28a7d00ba084c542855107e6059c0474a7d8436295448f8921152a023e0478a2e843731046218bc7007e298c53b8a4917262c9c1e2852904b626141c88a7d093a135c0d4822d0a12198c10d4c439392312c6214c4d808a0162625cc41006601640228a6298930f6c2164b67807e2dac0c6807a96b70c3426b8b5a84d709ac5c945d984622612211c09d16ce108c2ec8c4797560f7c0624b2d80162cb223ec01908fa0e42351c5090cc7198c3514c45808a0e42621c089130931061088a768c9b0e7c0374399807e083c100869b00f50e5e2de8340800f0e5c0038399187e0c34326862f043d30fe186811f01f52f5e1de8bd6987b027c0ac810498770be41604c3983fe06ac0e84c378136039c0644c35892212242ab4c0f831e1eea5f8c3a317e12dfe2df84d30fa5128623c84a08cfb12341df824f16fd0e7626a8233061a0e7433e864b0c5e03ec0028c0e9867049420781d289d30eec1d984e9088930c606f83f2985f123427d4c2d82ce1eea5dbc04d176d223e15c888e9857008c00880c896a30e245a84c2980960f141c74bf986020e025f1c0d707e921d6084810506b60c42432c4350ae6173a17ac45306c617da165c3f517c60fca067c57f05ea033c165480987e61faa198c331066e0c94443480590ca) (ReplayFast.packedGroup 6 0x23de41a8272848b091404748f192fe0f6c4a248eb86a60d7c0d248d9916e155446c48df86be09e22aac6010aa923662fe88b88aab180c46b42db85b615541f9429185220bfc65b4245848a08fc51d4827811e25bc11c896a90470a4c65c4805877e014a30fc5cb174915de01f8c928a8f0c3407d866b067d136e1118cc4879f187c25f8594873318841db415b8476090451d40bf87c20274076806509b60e6455d80371682056c05f80e705d232740d581d7005215dc58e415b87c2027455d8bab07be0f3c0ad44db8a76151a198c8050662136c40e8319103d136e195831f104d0cde19b882281ab034c06a807c866f0c7c19b882a8903136c2404835956a0d7c03e480f8776172c61143d387a6036c05147ef8ada0eda351c3a9156900e601c814102761a8a356c26305620abc48f87ef121a024c04688e311de018455e803315ee00fc48588f90fce1ab418687588fdf307c015879391c6022447746ad8aa60ae447b46a38a86155415782b507be032a350c035155519461e38b228c9b092c104848d00fd154e1df8ac08567018c15982b5071230022a4c4d907762fd2284c21500a9014e0988bb280a3014c028802884c7098c04a890289d71d9426ec3170ef1098e13184dd0116240a131c02b04c5139632881b689bb154c2a785430aaa23ac04888d911e20eb6030803307591326125820719f112be1dd8bae84c723fc13188ff160200cc48783ad85660ad41c48b6c8733150c2aa83de853f20d4191882684c7024446f4257891613720e4c3ab0889056e1888108822b0bec65e40dd84560c3423d404b825616fc218402b978e00ac337891280572c7c01589250056012c58f8a65130e12bc593404b8056045406e8ba9163e292c5328a7513e61eec0a6815b045a012a08ac02b163e0244518404b8d5a2842023c12916be2df431c402b807e018c023890b12220e245c98c990fce096c015803311c608b45df862f0c7623dc5af8915056a02440348903022a306c47c40478096326402380dd0392050460f8a2b14be290452e8a63045e134c55341c9809632640e4897c841f046c03d41c98096037464c8be881bb011c01a8c99007e099c5988b491322083c5c88c04808f0f240238b4b059e2f3203dc02f1759012e01f80dd04ce012c019807b0392015203dc03f04ce0e644c8404b84ae012c4c18a770096291c06e8ba900f627c45398a61141e1eec116814d0d5901ee01f815b00f601f400783ac80f700fc1338ba9163e056c03d8263152a2e3c02a809f05220a4c3f7425781ba2ea4025898313e229cc14f8a610f7605340ad86ad141d037612b8033007e1e4c06e8c0c84af012c12b43f789ae1a8c5df4309845e08d44b5429f9306091452342579306024451641c9952a098c5b3404b84222c9c025416d81ae0fda025c04b007e099c27584e10422017c54a826304ae0a7a025c4eb061225ac11784eb0612256c4b5894509c2048415c804b0a62262467581c919e5012e01f894512b604840b6804b12f911ee0d48c8286131324275404b842201741e287bb0096193406983f30612150423d44c9970a091c264809113b9132626987d3024e139403484830c761a842648531012228ca264c21100ba2f4428484c882db05b40a18257101d13ae275854914c60844296805f007e099c54a826317c113ae2758a2f01222612275cc9b1a0625f413183c509d5326e681826309d60f145f4c09114552e165c28945006225aa5c2c02f005a278a326c7bb17d2326a1ccc201041e00cc01f826705b60b9c1cc8b8505161932647c3c9008d3036019803f00fa0e7c606806e8f2700fc3c9807a875b0eb41d5839f007e099c0ad807b02162fb464585a9191e0a3c27c4cf9806e33e2681c2110a5a2f4402e4ced94fa017261fc11312c12f8601f807b03220a9a4edc11b025a276a5e7cc3f179d2a8e1f087ea853f00fc03d8191053d1fbe60d815b00fa06941d5846d17da042c29e85a917121fbc31344eb842214b467d803f00b2004c02e8aa3163e018c03e80d309d603c40258cec89ef095c14f44eb81a614b4078830106120aa426784eb09ee0ee41e8845507e52f4601f807b054e034c18080f09643042c0a448f38236048c4ff42e597c204220fec20503fa0ba204bcb210352025c5e8427b85ca09ea0b8c12d02e216f45fb416b82d60ba2478c8f111e6155a1d9c3b308892c960758b25182534062de843099ff039c5b445478a8e0f7a5c3c52d170d2eee01a80591776017267ec3570a3933de1088c4c84cb099467b4cfb8b1216142664cf9855e0acc0e84cf784d20ba267ac787076e15b42224c75855e31d2679c5bb06d60d12678c37b0a622d92677c427077133b61848a8c99d716ec2734ce98af22f2a673c209006e3132672c04507252c965928b5699c7011402a442b881e10aa284c25b093a14223e9c4d30fa533865cf81d699bf03ac02f47d38b76049c3e94cdd857a2eda66dc045153533662c285870c55335e5cd810a995719ec2d78628958703ac5614a85825a2a1223dc4cf099a11ec24c4c17861a046c07d8c168097012c1c741cf8f7605840e74c058d3a0fc42a083cd195519a608a8669182d073e01f8cbb006e2ea41c4866f039e301266ac30d01f52e9e01f8cbb174d334e01f8a9699a30e340d6802897a32f440644ccf8ae2126263ac2f705d1))) (q (q (ReplayFast.packedGroup 6 0xe645c68bdd077613fa08ac39f03910206086881106aa01e4555814f084a31a408a83830a7e2d84040894f088222d45a685cb0c3614741ccc255073208cc1eb877d160a252c09189f48efb255c0918a0087af08cc089811b12b22c144b241818302049408f89fe830328dc0898a16816b0afc05a80bd055e240c66883af0762310c1eb408180c210944088355021a14fc5b080bd029e04541c182e100f22aac63482fb02822afc035839f07420e94040818118ba186c2a381bd0a3a214c48144cf899e1df2429c617008a2a343be418190a6060408f8999011a27d20c0c18110ae10a442c485390da0604429832910b121b6511808d135514fe544811590220d5403c814f084a03ac086811514fa14fc01d806d073e0e8c040810710da21c4046898e90e3279c08b8a0690db263c046812b023e275a29fc10d022a14fc0818107002e0eac5ce886d025a04ac4a2486d92fe21b4043812713cd21b6093899490d7279c0938972909b0e7c1d1845e90230bec0a7837d18ea14ec26640799556053c2128c6905f60d4c0f88cb706fa31d40ce8191032e162c29d8cc7058a2d84426827104e601e4435886d107e204447e486d922e047c47d486b888222d430d8518909b0bec0a7835306fa064441dc271177a09ca417c903005200dc53e48138462305a172c2fb016a0b92405c82f10162142193c82b108a0c9c40644ad8bfa211a027c04f078612b2408c30d1055202e1938810900f022c39cc9af0112258229fc10d022a1d42274c123023627da1e7c06b017a29f20d5c1ab03a90e66479895486e72afc53e414f85f613a416280b5084a053c56386fb18d214fc14d8b79053a00ac54d8739165a2d841e788070a5a202c41d837310d60e64045881287330e6449c483b9026044c045892a902725241cc8962901708c41b9811b02462bf2403c8e9100e0dcc1188937142a254a29fc2fb099a13a60a7829b084a31a4157853b0ade15e4274853f017a02e415f806b10da2a9c1b9880b0a5a08c44c1453f853a0a6c29f44e98af2053c14e829b09d214fe49f8a7c89d315e4634856f0aea14fc0a7829d0536109405e80b9057e04dc0a084e9088206743118bf905ba204c474852909963134259481390160dca1d9c3a50765202e184808e86e7202c2038810829f1094634814f0aea15bc2bc884d14fa02e41b981370282204c4258407107520a64058829064e20f2409c441033a23a410884ce86e7053c4268a7d017214ec1578c1310e2213453e80b9017a053c2bc856f0aea14ec21282af10260dcc436481398d62fe45b08813052e133c3be8840902713ec0358aa7102521c64268a7d029e14ec157819d10da0dcc23b486d93222eea426ca9b05f6053c29d82bf01e20dc40218c74829f053c17d84cd81d60b120a7c2fb058a21342128137016a1bec5638c6900562de439c84cd11d2283c51689c71132053a266c2fb10e2081c43684cd03e20a8a438c3b70c2e1884220486d840e33ec15781cd1776133c1b983b687330c34119886d080e21c41cc886e91d323a461f895291d3046c09189fc909b0bec56388e917f20d4c47a8909084a1bec5fc82fb058a2b1c5bc8aa7173e23d4426881314f60734267484d8baa2132409c5d5102621364268a358b7a16ec53648138baa29c453f88131311242612582a28efb1df44fe811f1469201e4fe8961061a201a47ac2fb040e2b1a474c2fb158e081c17d86fb158e2ab467d890900562de447a808511d12ab617d82af06e62eec1624a15861a053e0a787f2900f08c4403477d824a044c50a473986aa05d219ec33d0e721df419286f487af0f5c2da85569557161c1ab8c7483e30d4c2c481ef18e905d60f88174954f0d541b88b61129d2a2e0cb8c5a95130bec0784a77811226a24edc0b9151525564aa811312c524fe5968a9a8ea315043a8893f023e251a3a8c1170ea1150609389da85cb0b142a080a283e30b9408141eb83d607c2483c01b00b1109617d8351084a29dc56341f183e2240a212c3510622109429e854505f60b14157837d03fa2eea409c2470b7e204a473c90711ba04944734907825a048c48344258322065c5448351084a2d1c3f6442587560ebc1d18424907f1fdc41f844b108d2a2617d8351058a29de29e831094332864532c093184128664b7890b811226e2481c0bd18dd212602e8903167e242a41ccae70be919b62c98a890ad213e210dc3cb007e012402b8059106a035410d45478382221a272c1a9061a151c19f828109ca19b22f8c839080e21222d5c5ab0be1244e03183cb155922d61d28bee91330c34507488591320c5c45a485b861a27da2a5c88500ea216a23fc027035e15442a5847f19dd23661868a18916f06cc52344258fda0c4404e84251225058e0b181691939222e1de8bb283f7077c14081fa910f0be462e46098c1217ca3efc339064e221a30fc7df1589176e18c83330656222a2aac5db116e155445d45db8bb62362244c3bb0c3d06b624481ac879f0c0c1e74925813a2f5248fc16919951a76020869c922b092c61740db81b62f12489c0651785243e04e8bd5017d242e02e8903174607040614487808a2a5a240c64716e9095e2438256835b06b42558480896b096c25a4903801e2dc247fc2af05f21a6a094c129155e2d7a2f9c51306c217ca47cc00f002e0162462c2471189) (ReplayFast.packedGroup 6 0x30a087c111024e256c087894c899b0bdc1bf40e581ca002a265c51903de1472256c4d90a421462250c25d14a5053e0a78107820e177c4b6447b80ea271a22ec257122511560f282fc8757232c466860311650b3e16982cf02f9095e20b83b50756095a220c32f0ec910c61d0801300dd016e639805a885317042e38b1c87670da43cc422384460eca212c455186102e605c8a7c879f108408240f3840e03cc54f805d03a215e437d43cd906a05e21d9c25f07ed0e6661380f086e713541198b32869b0c0c31087ee864f0d7c5b942fd86be30ca066c2fd0ade033462a430f8ada31ca179c56f18ad03f607e830e85b70f3416542c58b561f5c27f42ad8b7e139a021c22b08f50106156804300823302156c05700b2080c54a4281886a0f7a0ffc2b9113507c60ca807c83d707c401581eb0f2507ee549843083f313c42fe879883e3243413181f11752244416d8c2883e3023447741eb875a24420c8c2af056a1a8205ec1910179077e045892e83bb16d458e41c9874213fc24c41ab86a60a541c241918122024c4804103806e040a0b6c03300d505561aa8353199103ce10380f2810b25a44d880851435054604889a8829f08a430f4107844e187a081c1ff035503ce01b8b2d00b102f646e809511c102d61d083b10a01020604880930112269a005c2fb029e002c16e837d010203ac0ff8a7c81030bec0a7800b05ba0df404082fb029e002c16e837d016a0bec0a7800b05ba0df40cb819d18d211042128151020e22b417d814f00160b741be819d084a22ac05e82fb029e002c16e837d033a109442f842905f6053c00582dd06fe17ec1be8197032206740ee842501e60a14140886f10f62f740f888a71152319c3548693094103ce08180f301d621c2083c0bd0652054417d814f00160b741bf85fb06fa06740ee88d110c21f043df855f05e6041c0f588c918ca1aa435786930caa055456381b103f105562bc84a1118d041e17982fb14fa0b140d88579118e319c357865503f1040e5038b610206041c435800f074601b20a8c2fb029e002c16e837d033a31a446182fb029e002c16e837d033a31a405e84250652229205ec2fb029e002c16e837d032e0674634883705f6053c00582dd06fa065c0ce8151017a0dfc0c8842502aa183c42041558bf620ac2db83b30b421fdc421884710020d341798c650d521abc35b86550b022ffc28282ad0f7609d40fd881682a30bec0a7800b05ba0df40cb819d06fe0e6442240bd85f6053c00582dd06fa02d62b784cc810303ac3c740798752147a005c14f00f2054404080bd0392002c1cc814f00f202d43c74151833a18741c140b581d60e0a03cc1df02aa020405e81c900162aac03c8845095a210a03cc1df084a2aac03c8811068e0d540058081017a072417d832702aa205c0a7816d016a03ac563825907061564312852b042a20ac42287f7108620040a8884682db020405e81c918d20554005881105f603c41ba8372816b31a417081bd03921bac05a80eb008a0e0c31281c103920bec5ee8355055a05b422e8a810a5609520b6c35517c605b42a883d10aee178425984cb02290ab6224816d107d077e0aa82fb064e020405e81c9001620441708aab029e1094634856f18aa0b140de86eb016a00fc50c4155864e020405e81c9001620441aa80791556053c212819d00220e0c2fd862110320bec6348bdd0be231a41a384cf0ac6212c41687f9109e05441e7880282a30ab42bf81df05e6319435486b70c661d345ff815102aa097c4fa43cf83820942193c081017a07240058425079e067419343cf884a002c04080bd0392053c1c183cf0c420c9a1e7cc69084a002c04080bd039220a4203880a8767157c2b288508393065c62c40bd93b602f41de8141039102f600582fb017a2ff462e8bb10baa18741ccc61b108102f6005814f18d202f41c1819d032e0dce41b8b9f080e210a05ec081001620441aa82e1055e250c0c080bd18d21fd420387fb0c421fda05ec081055e20441708943030201e45b583990016053c60880bd10360f3c046808b144102f60058081055e2044170894303020e646088425029e01e41aa83b316d602f4634806b06e6070462a8075079e133e428840710790dce0c08b6b06e601d4140830d13350f3e4e485bf13850ece5b587f3102a304405e806b04a607043ff8075050226e21ccc2af10220b844a18a8886e71ffc3fe87f100ea216c04a89b8839329f401d806c830302e40a2408190220d5421282fb01020e8c5458106822b04540468095135d020617d8a8b01010456513808b13790206408835500f2053c2128103020e003c00b83ab010601c60368a1880230674659400b90220d5421282fb021a02040ce800b16c203c2005c081029e06741c1861d0c46043403c8aab18d20bec172811500c206041d883a5039201c40058011105d07266348081029e06741c1861d021a06041d983a505f62aac03c8623022a0e641b9418185f631a40a78aab00f202040ce83830c46187408a810d03920f3c5ee83d7111606021ebc3bf09f1072617d8c69029e2aac03c8081033a0e0c311861d022a07241e7c10d079e00ec03541c985f631a40a78aab00f202040ce83830c46187408a8c7903920e6617d8bdd029e02040ce83830c4618840e084ce839313841294115821a253c1d981150a3a)) (q (ReplayFast.packedGroup 6 0x185c1fa8add032e2a8a1d9c2b90ec10b761d883a109fa123416e8734870b0e341c4852109e22bbc1c287330e7a1c9428385aa870b083416ec3a1002613aa12ec1ab00b60e34013801307120e141d9871d0a4213c4276870d0e32075462f8711036a28ec1bf82dd096609721d9c01300362cba1c2c1ab00b6183c390871d0a420e1438f85fd0e461c5c1ab85f708a21c543948301080a1afa1c2c1ab00b61c7429084b906061c6c1bf8cb70c16097438787230653141c52b41ab865206ac02d8a530c1e0da438e82ff0f210ca602d8a530c1e0ca41d984f1070a0da439643b386520ecc05a84a115ca122a250c60f00b6294c0d584a1049a0be4258875d06721cb2258c603050e1cda250c799050e1cea1d9c32900b6294c30783b303560ca425083070c1e12c43c484dd8c061ef2258c60f065206ac27784a1060e0be402d8a53071a0e2c1b485bd0f2a1d7453585fd06760c8c3ce86e50ede10dc2be8ac88943016c529860f06d21c4a194c1ab0026006c38041ab8962016c529860f03560da419484f1070a1c3439687330a820a445598a790e4a141c39e438580b6089452943298c1e016c52983690f22016c1d7802506fe0d541a8810b11321de20d5c4b100b6294c30783b1074206ac19484ff09f208641c282dd0bda09721c2c05b06fd06ae26e81ab0a26016c529833f06db006c35141ab83561374258805b14a6246c48e807910460db45d3809514590db6529833f811a271a0f9c361165506ae258805b0c1e006c1d481ab067e093438985950ce214f4304870f03e6125a19fc4b100b6294c12e837e83e7246c48e802700361c3c0f9879b0942271a12ec71b00360ea41a9835706aa1c3c39180790106141c12e41ab8962016c529860f00360ea4516836d0e260e1458181ab06aa01e43878083067d12c61c6838915ea12c40f7870f00b6006c1d484a1156a271a349c1f50d1f004c48346718e4217fc39145ed838a08522dbc5870b4a2c722a0c291156601e229bc0a913c513ae037815b82b625bc11b896a89bb016c29b44b585fa1d0a133cab504cd09361268720892f2ad419f448b871a009c0098c09068715ac24b405b80b6004c5e9898300562be21a0cae503a10cfe53c8261138d0ca61d883a1159a16542b584f8856f02244e540f181e21f42133c3a1002601bc57d424d8e26180c38f40f18f9e180c3c6405b8a5a183c1d883af0752016c16a82e10b0a161c46089270fba1f542ee860112321ee43c88b09032a0e0202dc52d07620e8430780f100b613e4009801b024a08642618058824b004c00d829700b1016e02d80f1049a0ec41d08b7b12d607ac296838d00420ea450984f50c1e1f1c092879104ce1f5430087dd0b4a16bc56984ea84cf31542b48765163a05262d484dc824b0a5c62f871d03661d92078c1eb0a5a0ec41d08b7b071613f427f8af30b521cd43bc8319063e1e4462f876480b7016c1d883a116f6022401589b280b704941d483a103d60e341d8802100b6284c29684770f71016e09281eb0a5a0ec41d0838b09f2122c57981490c1e004c00d821101e2016c10c40f18422004c00d8055060203c20a4c60f075e004c1c5801b07520e2410881490f7211d410c805517c62fe463585ed08c508663ec87d50c061e420dbc01b07520a3455a41498d1e0eda092c06703d614b41d883a1075e004c1c5801b004a049427c848b15e60524108805501d60f8c0db8219021215043784219875e00940c68b20836f0ebc1d08c51036d05260a4810d025a049c10c832913d9086619481b682930524338863b00f50526307852d07620e842d786a1061613e4120802f00360ea41a0833f0b7a0ae40a48219036e04cc3f6806904ce0d6431d899317be18bc5b189f2843304f43784149848200bc1d883a900d206a431d862f0086086425a8a6e824b090401783a9074207ac1c683b10042284c34980690c7619c431785b70a5a2dec1d78025024a0c2c2d485af0cf60c541a1804306b22fcc09782b917be27ca092c241005e1a4c03486390cc218ec338806703d6049437885b70c1e004c0128149056e1d9426e8341061a282c68083d901d6032215bc5b70c1e0adc5698c55068a16943ee86010fa904961d78013003600945f9810b024a05740c68b8e8d431f742ff87d88d270ebc012810d025a046c5f98a0a8cab0ebc1d48c4308c5193e02a807518d61c220f3c1e7096518fe2ba81d68c671d74191876e8c3f1704396831f0eb9170618c83170e4d139636183190d8106de1d7853d0b8103ee18681a909ca0a2414181b701f6193a307c38914cd17c618b877e8bd70ff420586c48653006c0098b4f004a03ac63b8ba283971b943b783290f310136073804c837b06f40e58028853f0a7c18b832f10611786093807a8bbf019420d84ae8233104408c8c488b830eec2a685c50c7d0ad615a88748adf17ac5ef42b5856a028461a412582b2328a090c56f0246049409089468b57295c12ec25d1395168662a80c88aff125c12584928aef1ae45aa445589e2184c2ea4305860a11522b7c9df128204ac4ae45658b52175a17ec7530c061d3a076c673004603b209bc0d306c6114c0bc8667026e11ca06bc30106a60bf417480d708c503c607882df0701126e21d849a8a7f00d4424451f85fe0a5c1bf44d5832e2c6a267c2ff052e0df2088c01d001a) (ReplayFast.packedGroup 6 0xebc01287e10f8218043f4818f03e6029407882dd04920a440a3814b0b5e1b4409b810a81e31f040cc82910da102960d887e105e208641c683890382071457782990ed21f2c078856108f21214348863105560da40528a4f07c20f6c3d441f38c1e014c0388219011e08cc39d418f80a60e84009818f024b049439d418f8c1e1f8430087e90f8201c410c801b075207cc14c818f06c2144c0f282f500fa09e20c7c60f00e208640f982990fc218043f487c100360ea417e836d031e2ad4385828309d50db61b680750e16114c23841f38c1e1f8430087e90f8201c410c805305221b440cc836d03e60bf403a870b06c6034c229817c83e70a3c0f9436d80360ea403e8ab50a260bd2148c0e3052102e610c80b905220e84654829904b22b0416e428d810e0a74146830318aa0c0c1b68307064a0eda054c0a913d50c962b687a9064a15b43d4838b07120e121b6c76900a60c043e5838b07121c840d9836d061e1ea41c2cbe307f61eca1b6c38b06da15b41ef436d8da2004c01287a90b4214da180c38d06010c0e029860f071a0e2c18181cd0ad61da424984bf0d420d3656485f08607009c0098b9f03ae0c1c3e087ef0f520c0c192c4090da10c0e3078199156e082416e428d853a009c009828d060607640ea8acf098a1f62181c02700262b945cf81d0860315ac24c428d853a1cec029828c853b014c2ea428d8742004c092c06f0529021e092808683e3014c51a860e80eb061c03a89a8824b01c4372860f075e009409281f10de6180437686f90b0e2a442d281eb020a2c744c585750dc20c5c36e41f18dda01c437281250d8e1af421a86e7075e0e841c5838919ea0b4c1fa83ff0dd1049630783af0742004c1c580250dee111430186f3061e2e7c2b680f581860f8a043c0530c1e175451a86f680e301c4092829d032a066c0f88025075e0414180898b004a0ebc08283a1002601b437887090ef203d44a6899d064a021c03a8735140a0a343a54301824a0a740ce807100a60e2c1c483010baa119c21a83f10f4a1b341ff87ae8603049414e807100a6183c1d9819b07420ebc222834d0faa1f742fe87d8853b01c43dc412580e2014c1d08013091604941c1429b804e004c2b8863e852b0c2420642918026006c02a424586a633f20dbc3a1002601b2038c071036e0e0a0f9c5130a6906de14e868e80e306dc0298071060612e40f9829b0c1632dc03c853483e701c42c281eb002607cc1b88b5c83e7014c0db8071098a10c40138013181212e418182450c1632dc1b6872500f2056a038c0710862014c0f9836d03e20a541488cb705ee3254122873083e701c421880530026006c180829d070a07cc398430180e20a162188a1880e3014c009829b00e21754585825480e30a6c0f581b700a6183c1d0802700260e2c29a8071050a161c1ab8ab306fe1334169830104aa2b04585825303ae123c58e83e50bd22022038c3a10026066c0f880708943114c3334245848a209a206c985045a29220dbc1b7081a0e84009829b00de0a5400d83a9156a2bea206c0530a7206de20684a1051a1d2c0db82970026006c32789c68943014c1d08013091701bc1c28734881b0e0c2068013003628641b6829100b111460498984881b014c3078013161617541d9ca350fb10e1611985d886b71c843e588b70ed10d563e384e30fb1014e3498052832f065c02a42858f7a1f142fe87c083e3006c1d481f08503024c4b5425d850a1cb20fcc77906461d920f9c19d00a906ae26e87c0816b0ff43d6405b816a1e92029c60f00a6016c1d9405384ba06ac389805306aa03363ca838b071210343618be30709014e12e805309e21e4205ac5730501014e029825d0356183c06680b506b6086429081f30f2a07e460e878908a20e16200878483e7183c0d580cd06b602d40f9838508071f942ff87e083e7016c02980cd0356183c12e835b043214840f943b387120da452640cd80a609740d5860f0e260934338871d0e2e14842f98c1d0a7a1144639871508061afa029c25d0356016c307801b0752014c389870f019a19c438e87170a420bd41d940cd80a61c74307805b0356097402987130916009c27884ed0e1a0334195871089171c3c389801b0752093438f86010e2e1c8c38e8a910a420ece041815a83f31e543ce81f90f210e1630186010fd213c43ee405384ba06ac02d860f00a60e141ad84b506da056a1adc3b10742131426184f882b716ac130825f1371014e307805b03560974245815b07420e3400d83a907120ecc2d7867b11aa0d6c041805305ba1e443a1879d0a422bbc2d585070f190ece245860f00b606ac12e815b0742004c250806f110e016c30784f10f220b741b48a3b0742004c0368ac1031e0ecc4f244b1860e1e1a250c887094213c401283af021612c43c844eb80ea26e2258c369140a0c343bc44a18942187c3b7832b0eb1056e128815b06aa02d43968737110e180439e85af0943187c395448b841a06aa16ec36906d6288212ec1ab00b6097416e80b5070608341d0801b04a22ecc0cb8446870b0ec41d083a90a42146c25b84f8816b0ec41d084ff098202d216ec25d05fe06ac02d82dd06fd0d561d883a1098a130c27e42dd841a0b5c170805b06ae0e0c1a9801b06aa0ea4041838505ba0e341c483b10742008450982df00260e2c128806d1582)))) (q (q (q (ReplayFast.packedGroup 6 0x1aa40c985a30d6e1ecc2258580822702e406681cb0506014c293811303560774200874483bb079446f411380a617ec10684c50a56044c2c786a90d6e02e406681cb0506149c0ee821915d618343a3421984ea1d520eec1cb019a0a0c029852701721d5c13a86ff0896064c3a241cb81720e2452641b795c20dba0d5c38b07121a9a066c4c50199064e009801b1886015a09bc2750e9d02e605c80530a6202e4347829905260ea400d826681870ec41d0838d018615ac0e2813683231d941978790826f13fc24940b98d1e084434780b905161d2c1c4838d15ea0ea41d8851b0036125a05cc0b907620e8427c8137031f0d5439a413787122a0a05cc68f04221f641c680b9052e15fc3c88579088102e63ec83b1074213fc39a80b906721d92091c8070e72024449b4113871a15642b1855b09321f22078c32f063a1d62068c0891385030e1c6834281570644592407186ae01c2026c09b009902a61df824e810f0ccc3ef402d805a021a053c0d105c902961e88424811f00b43344087848e1f4a041c4c9162501c61d883af05c20d440ee40538c1e014c043810d010603c405280c30246044c03886a1011e029c3f485b913da0f840c740a78c1e048c0388087014a17fc0544071810e043404181230186044c052807100a6183c3cc875d0f22023c2dc89ed014e02ac361830f0f05048e14e80830ad2030c2c28087021a0ebc1d08013004a33d403682cd163a16a4084810f821e049c08b894c821f276408d8944818702940418087021a004c01280c281e302940418087021a004c01280f10187032c18780c281e301c408780f10f32020c043810d00a6183c0898a34821f020c043810d00a60ebc1d085690b4a16dc2e782cd19e903c608780f082270ebc1d0838b088a15b41f1410f866a021a078c087014a02a61968768814b2e7c041c087014a043c078810f0106044c0548219055e15d42db4113821e183c301810f010e0294180410f810e04340528071039601c43ca808303d616dc2ba81928153044c0c94083804a021c08683af014a0424038860f02461e543ce85fd0f32043c0548083051a1d42041c071024602a43ae87950c1e1e742fe879903e6021c0868013004a10d406580828153183c0388123021e1e543ce85fd0f32044c054410f821e021a091c60f010e029416e808701e20296043810d00e2014c3078013004a06ac0f98123036e16a405288650196086409b41238c1e01c40d581f3010e04340298013004a1e543ce85fd0f3216a405288650eba032c09141f383e61e220d5c0710c1e0e341c58ac905fa0c0c0d587888607021c0868053075e0e842b9843f0ba90bf6043810d05fa262a180c31b0efd0bf61d780250212128408241b78806180c30087e8821f04340db40a980e21e240128087021a0ebc02980a502120e2c1c48751021e02a421a84670d861e0c1f883ff0f09044e02980a5010e01c430785d5004a04341d7810900260bf43c48435018a04341d08abf01d613a44ad811312990bf615785750b6e0b76300831b0f01064e043810d00e2183c00980250326032c2b9828d086a0aae3c481f30b0e1694148c1eb16390a36043810d00260094065824d8ae60e2c1ef419380e2014c10c875d02471754041c071010e04341d080130f1210d43c180ab06421dbc5cb85a90106064c4ee812300da25120c9c025075e04141c58389032630f41fa85ea8107006c1d489d90626044c381808313ba264c233815713dd0866307838b0c0208642b983e28433014c2ea8087021a183c1d783a1087e08641b5832d063627743b5875908ce199a10cc10d075e00940c78a91020a262c18d875901561dc20c7c7ab01561daa09bc32d0ecd03c618d877a815315d45e540a58aea1bf2043c07100a6183c04380a5026e02a407884390f7a183c0298071010e029409b80a901e210e421d84070f3d03c610c81ab011e10dc0c78603080e1ea205cc38d18f902a60548053004e004c07880b903e33384092c38d0ad612fc24940b9814a021c05c84390f7102e60548137010e2e7c05c40f1973e0f9c09b81f503e202a404380b98172110418140b9804e004c1a081d8815302a462a80a9026e0294043807100a6183c1d0801301e2180c11980b9024908ce119860e81e302a409b80a5010e014c30780f1046710e42ba8adb03e503c6307805300e208640c7808e815301c4029860f01e208cc10c808f031e03c405484830466021c052860f026e06ac21b857d071a0e2c30186010ed20d343f4423381e2021c0528439087607de3cf87bd08160ff43648c430f5907ce3e286010f7907c6258871c81e303c42b48087014a10e409b805303e2153c2e841f18ad2161458e81e18b521d840d9c3170ee903c60548483026e183c078876905d6159c0f8872106b606cc3ec84b90fa2078423c84850d22195c1b481f683e304dc307838d07160f9c3508325069903c609b80530c1e03c422040a9826e0294043807100a6183c0098025071207c434981f306021d8c38c87c70f6a131421b8ab70f421b2c06480a883e7086412681f30f96180c3e441f389820e1a0f8c38d0872333c3da418f8b761f8209bc07100a6183c09b879901e201c43c84137814a021c03884390f1103c62dd808e814b01c402980a503e217543cc40a580a6183c51a80530baa0a3404380710c1e) (ReplayFast.packedGroup 6 0x6aa09ac31909ca07e439b410786960d243c040cd850e082c39b40c195ae01c205cc0c1026901660388ad70192183c038838d0026006c08380b909da124c2608058817307ac064860f00e2004c00d814f0852148c17080cd017201620a7c0c90c1e041c067872d017a04240388027002615942eb876f0a8a053c0ea81d9042e2ff43a181a511d6079447f8270820f033c3968071004e004c2b885750b8e1e2c3ae81d9020e23140da823d12d103260678071004e004c2fd80c903e6169456987b915c609dc57681d901fa1e2c396875d0e8606d413f823112d106463b3832b0e6d03f6398832b0ec1032603880c915d21ee2064c0710bf6033c07e808501922b8c067825d0e2503f603880cf03261e242b4838d071624342ab85a90bf61ee40c88ae318aa1d8419585c10e5502f607e80bc83232ba4013801315c63022064c2890e2d02f605e80c90c1d06061438734819301c43de86130f7102f608480c90322183c0c08263019e163403885b70c56072c1c6838b0392078c109872b0b5202f42ab4213829601c42e08bfd0182082e36081f988161cba0f1c0c90322183c13180cf0b1a01c42db8ad70c55072e038860f019e072456b872c8393072448089590852091c51441c9844e2374214823d145d06462c681c8830301c408480cf026e02d60c080b4831f086405ac79f188602d2064c0710aea15a42b98109002600940a580c902431e7c62180b50f7904260388191021215cc2b48218821304240678191034e098c038838d07161bb4473818f0aad04260678191026e069c1318071075e0e341c580250c1e064c3c486ed024207242ab87b90b522ba4084871713ee0a2436941218dda033c0d38013004a2eac09041c9819e0aac03841ab8aba163a0c9c5850b0e07ca0c8c191004a01c41d78bf2832306444a786ec832303ac3a886ec831f0ebc01285a90b8604244a7405b8716016a0c0c0bb0ae604d61c5843b07c9044e073800a819f033c07ec5fb00a503c62148252819f01c4307861b0c3a1ee2066c8db11da022447040b980360ea45958ab480e301c434740858e3a0a243c840718172033403881e5049e04d4042835300361d9419d83230de21de407e883a810b04d412780cd010a072c1998790810b0214067824f019a07140c840c380360ea4089408581e204d406784e1049e01c40f280cd01720ec41c6801300360ea40c08259031e072406183870a76084c02b830500fa02141a98a9506f902161c683b109c209640c781c90a76014c313808506c22a52042c4e104b2072c11e82430109060606784e101720e840098ca481e304d406784e1049e033405c838d0562150c24c818f04b203c400982d7003606aa09ac0cf019a04d41d8838d031e071c2bc81c8826b033c27080b90742004c00d81c1195209645608141026a01b40c08056819f03341d883a1019e13e427f819305f22f720c9c3a1019a0ec4067824f00a6064c27c80c303c5033e0678193049e014c066830705f2078e31385af01e1072e396832f0e4d033e067807103ca02e412981ca81e303c431941cb8742004c03781ca8327033c03881e50172004c00d82ff06a6064c0e581ab8356015a0c9c07101720d4c06683b10742004c00d84ff00ae06ac12840cf80e2079406680b907620e8400980cf038a01bc27f819305fe072e0f1897883270e8406683b1019e071427f801300de014c03881e5017207e44bc820b0325033e066824f00a6072c0fc83b1074213e403880b9019d07e62c285870c4d033e0f280cf0742009c009806f03b225e417c819283970ec406683a109f201c40f280b905fe072c63f81e39242064a0e5c2ff076203341d084f900e2079405c83a911822bc40c9c6ad00360ea403e869b02ce29520c8c18f019f07040c84071819a072c3ee80cd03960ea41d8851d03ce01c4067826701721d2c19487cc819f014c31087b880e3072c02980cd07520ec428e81e70c4e01c43ec87dd0bf61d2c2cf87cd03c6141c0c986bb0d2a127c3e34071819a1f640e580cd0c4a02e406782d700e20d442bc81f8819f17ec17f80cf0eaa0df41d783a100260e2c012838908d211ac0cd819507e201b436c81050dfe1d142258950819f0ea41d8851d03ce1f343ea87dd03c6167c283834f0326248c35d8b35033a065436680cf0e11030e26180c28397014c0e58611019a1ee20f3c38d0712079a0e5c0cd0396099e3a582830f21093e06687d880eb1e243a380750e0d08663cf86c908161ef20eec7ad03ba1e7a106c6c9041a1eb206fc3af07160ea41c483f107ea037c22f420d880a1ef20eec3ff0d910336066838914c106ae1d0801309aa01b20c9c507180504de364818b0f110336066819305fe02e409b828500a614ac00d81ab152e09620d5c35106fa0e84009801b0ee601b209bc0b9026d064e06680530c461f0402980cd0c4614ac0c980b904a607043ba83230ec1064e05c8285026f006c1d48ab5106a2cac2938052822723dc13a40cd80a6149c05c801b0752033455a8835165503360e580cd041a014c29384c501720e2c1c4828302260bac17882ef0ece1d3c36782c703ca2bac13c81dd0caa1e9c16f83f907f61ec2089c1cb019a0a0c0298527098a02e409b81cb019a0a0c02985270bf6130405c81130f961d4c2ae81e515d609e41ac81dd0b1e1fa41a3877f0e16)) (q (ReplayFast.packedGroup 6 0x2f6c6208178831f0554267418b8cc6142a0c4c9b3005628ea0c3cb3b179d06064e4802b14a905fe12182ac829f00cc01f8aa1181505261e388c10cb603c209bc237057216f41a241358cc23402009c0130379036600980d8824b004c193412180260e62028c01300a1044e00989128217004c554410980261522083c013037d040e009851481fb004c3f340fb80262fd207ac013037503c600983b881bf004c0e14029802600a2067cb41094d033612d881281932fc45f940c3840e092c01b848d0c9a32440898b688183081c015824b0a5a12341f782a302062a7205ec22b16c502e661d8cec816b256c0498a20816702044ac808d1259001e5b1869709cd001620880070009016e0098bd707962f6c01f8033172a01240308abd0a9205e416982e701aa016c28440af80262e541df891301fe2eca042c5b3062901e6003839c80eb045c07d405b802613641df89130a420f2c030854900b6095c25183d7171a20e42564071825a074a02dc01309b20f2c03183bb08ba2e6202cca4f07b62792000c0b3000202ba029c093004f02445104025811226ea010c0891379006e0158a4c8027014c038801b0c32004c012802100b20bc42fd80750696016c1b780270169016e33b86ab004201641788071003618642fd858f0abe016a012c013004201c400d8619019e009203ac01b00e2181c30c87dc8027006c03886070c321f74038801b0c3201d4067808504fa0ea41d886070026127428c80b904cd01d603a80bd00f102d605a8778817b00841a5805905e2006c03886190bf61de405a836f0cee1aac17640b58312061c3788bfb0e1101e600d80710c321d9203ac021003601c430c83170ec9016600d80710c2a18643ea4013803601c430a86190faa008400d80710c0e18642fd838d07121f343ee834b00b21d9417686a90d6e01d400982b105b21de425985a318c1004e038801b0c321d94303858900420ec41c6838b0752155c2b8832b0e6a0c5c3bc80b5172e14740f3801280eb008400d80710c32052202cc0710036186430380210fba0d2c2c482f10bf6033c1c6838b07120abc2ba85570b3a16a42e1877900b21aa435886b70cf20aec0138505150e099a02cc58f0abe2aec3d2402786de0c6c0c586f117fa1b32009c0270026075c2c4801b00e2186406782a7121a03c2012c0850a8e0602010c0cf00e2006c30c87908037033c3c48059019e01c41d883af07420e34009838b00420ea401285fb032607ac509801b00da10fc2b985b70aae07cc2d48b9f066202f412a401b80b20094038801300362c2c09c836b13ee23541868774803700841c683b100b2033c012819307520e8403881eb14261ee42fd8027002601d403c801b046607cc2d28ad50e81006e03880270026006c574812503ae2ff402b407980ea00841c683b100b2033c012819307520e8403881eb142617ec12c807901f901d6010838d07620164067802503260ea41d0807103d6284c3dc85fb00ea01e405e81f301820a6430f85af0ee903060388277019e13da05ec02500e20dac3dc8569017a1d8203ccc55046501d6010838d07620164067802503260ea41d0807103d6284c3dc85fb004e004c03a829b0b6e07c40f9407580420e341d88059019e00940c983a9074201c40f58a130f7217ec013801305322ba403a82330ae20762012c05900e20e341c5860f0b92170c03c81eb0aae009421d8761065a1bb2012c60f004a16140904025804a03042c58c46818301c402c85c30b920a42012c07900b201c42e480130716009421d80f480f301c402c85c30b920e341c582af0aae162c16a8585189e08341d783a117fa2b7a02cc0710742004c02c806d00f20abc2ba8bfd0b6e030203cc0cf0f1201c400983a100b201bc03687610192183c03c80c308aa1ef4066849b031d03360f08070818706cc064860f00f201c406785a901861ad2064c07100260e8402c806f0bf62b8c3dc40c380e21814067835d195502e60f280c280f301c400983a100b201bc27881eb017101d60f580710b6e033c1c6838905320a4c5748aef03e601e4307852f0a62081c14a87250e661cf42838a7880b3033c038878900ea016409b81890dda2fec5fe87750ec2033c18b878880b31ee402c807101921d8405e85730ad207da05ec0cf0f1207ac038838d071616dc3e2834b017a155c2d481b281931ee40f58059019e01c42ba85b7019214bc296860f159e07ca064c7b900e215d4067878900b217540f585b70f8a0d2c13e838d0bf614c430984930f7a053c3da40bd8f1209f41c6858503261ef430782f10a5e14c41b784930cee1ed435581aa80eb033c3dc805900e2006c1d4807d017a03245cb8074819301c406787890e0e0ea400d807d034606945fe876106561cc41478ae30e8e14c423d40bd804a0ebc08580bd129e1a1c37640bd8eea033c3c48071034602f40d240c181be09340ee40bd97fa0c5c3b040b9819e01c466c842880b3033c02c8788816b033c0388267172e1de202cc0cf0192183c02c8cd900e202d40f58428816b095406780c90c1e016466c80710302243421480b50aea159439a83190ee902d602c873506561d9202cc0c90c1e02f408480710c26181402c80c10d1e02e40c880b5049a086205cc17f019e01c42ba8bfd110e02e40d281c717f6041c06681350ef61ddc0a7c2f1036e) (ReplayFast.packedGroup 6 0x2b64237883310560c64406403d88de0cdc4064035802e1494023824b09f6081c65040178032011c1e1826b00ca1fb40a3894f09b2149446081eb049600f400b809b013a011410380ed009a01fc01a8265003e2d4a04ec047049607ac1e184d90a4a230403280170d7205d417180b4813705dc04e4017807a005c011809b03fa074415e82e904ca2d4a04ec1eb01da01fc23786ea80ff00f428b803480cb011c12580b6806b0ba45bf869c8033011c0e580350842042c1e184d90a4a23040f580470032052c04e849109e60ad42f485b500ca01fc08082f315b22134313847680cb011c01a80d30786136429288c10032052c21081eb013a0ad42f484cb00ca027c28e824b0552035c01b8ce2813b092c29280c901de01fa00cc047006a034c03283c309b2149446081eb007a027428b80a101fa011c0f583c309b214944608065006a034c04e803d0a2e028404f81ad0496108405781d10032046405d8054810f044c434808711220c7c45140af813a00f405782b51576032a050c09d0496324405040d38a4a09a40b781e0814305ac0974035808e072c01a409f840a2edc07a407f89b21494460824b001e008c04f80a103a2076461a820503fa09942b740358a4a011c01a814b00fe034c077c24b09f6032462782051689034e1258491038e2b6415440c9819213ea03fc035029609ac1e184d90a4a23040f58047049606b401b82071872074407f807f004612445cd8105059e321c0be83e101a611bc2cc87ea806b01941e184d90a4a23040f58047049600f404e8517040e03fc01a82bd01dd00d61e180470496081c07f8045006a019401e809d0a2e136429288c103d6041c08c40ff8a4a09a407f4107808e081c0d681eb0786136429288c1049601fc2488b9b020e011405d8b56823330ac61b8b1882270d942ed8868820f027401e890f019503fe5ef8357054103f666e8106816f14941348bdf06ae0a9205ac3c309b2149446080b504d206ca05acc87176e2c42057c09d00ca0afc15e8b9b124a2fcc5db810709f50296535812b13e1016e22b8394808f011c01f802b0796018c27086ad016a02dc1df80af0066016c5d98b9518162f6c07e811301fe04ec13680a51456025451e40b7816a011c140802b147a2ac452340b589c21ab4023802b016a03f40a740a58cde2f3c0f780a5060a085418380cd137e113c0d78029016e1faa07ecc0b04da00ac02d80ff07962f6c01980af077e00fc03184d90a4223045e780fd191e0582066c3cd00f902d608c80b5008e024c017803f00560f2c55a80cd140904660f98047005625f408ac093149902d605a804700560254048896e816b011c666802b0169011e08c8123183e2ac402381148247011c08c8ab1024504960468a2081df03bc1744035806a051208ec2cf16a904660238a2b023203e404a89ba8233011c60f8a2b01f2024449940f9811628aa023c047077e2b0409f8805183e03e2087ca4313c6078c50140f9819e03e4046899d03c6264a07cc08d1385033e5278a0503c6279204bca5d1412078c4f54047808e033c55889c6808f286406784e10d5a011c2ef80f9008a02244b589450572025c4c0810903ca00340ae4097929a055c04b40f98786136429288c1008a00d4075813d13f22d3c1008ba3003a008c04d8124812f2534209896b128a2e1408782b9013203e432486470c821a3405880ad07fe1132023c0cf03ee011c04489b3133a270c022820f0c72198431a86450c76194c120802f0822047408c842d13260f6401a80eb13f207d404b4135845a08ec4d8404783ee033c50c804503e2011c04489c31366264c4e6812d0bc20f6c09a8638808f01140f884e10d5a1a040ac82210112270c4c980471389056629281e9078613644608ab117ce26440ac809f025e322c1888bed193e171c62284ab19ad07de06781f39562260a0f8c03501d62d3c0d540cf804a033c4be8089139d00960128933011a25c2012c0930049078e04c81e283df00fc41a82d301aa08545b441e984d20dc415241e7861a079a0e9c469078e136429186510bc6074c0f788eb04e1079e112811f072e3354335412581d600d429280ab033e04940d98b8e83cb0424233875e83c732c408c415d969e0b02097c4fb17e22f9203ac237057200c403a40fd807e00d407e40bf806e03ac55c812f0846057405f40ef806a33fa067c1eb0a420844552805f168633ec07480ef152a0994067413782560da42de8bf7183204da0f0c3c708422f7c2d78c6c830f2a5402f40fd81fa061a0b0c52109b203c40b085a70b5a13e425b851883bb0eec164857b0b9a111202dc033027e018401f80fd00b506ae04e812f174505260d5814881ff0efc07f811283b702ac0cf4161884e11fc1ea8028828b019404e802881ff0f2c031803f18162c340198bb304da03fc0a28ba902c211fc01483d50145074e26c85230a31072e125852509b2020c103853b0a8a23045f385d3190906961dd8523034907261ee813d162d070e2088cbe837f045c49541bd92622ea44c041bb93c6280c5f58a44836f0c2c5da416582ca3322028c1af00a106d66058b9504b6053459b40c781d6031c0ed41ab878e06aa0d9c36317bd06ae20f84df01e1069626c8b8a83270d9c1b58a58824300cc0308bd90792050401f8b2904e62cac16881e9024201520c8cb0d1652))) (q (q (ReplayFast.packedGroup 6 0x1384356800b002a28ec023c4d704c2062c05e403d803e04fc00f83bf09c21ab40058015001a295c01e89d3136e2b0409b8996807b023452b401f94ca007a01ac8cf195e22ca00fc01512de00544854017812624ea00acc1f002a003400b81eb0016007c2fd8981130e23942ee8983042200d401e80eb027a02ac4fc8b65033e07b4631403d928a0ae444e82c9058231542e682f70aa9007e00a81eb001625aa00ac01f001a2be42fd81eb0016005415b85dd011200d402f8cdf14fa264c15c889c803f02244e2401584fa005200bc01f002e260201accaf183a2d92011c5bd08da23343eb88ce802f00342fd827d03d6002c00f89870bba00544bf8931081e16f400b85f706c61f5c60e854a802f1f6c00b401f8112271413e81eb00160054068802f048205c200bc1a909ae09841158596802b0624044896a80172af40058a18802708c443c400b849600dc006801306e2081c005827b0545002e1b883770015004e1258b588017081c0058b68801b003400a85210796011c26c84e10d5a2304009400d801a005c26c8015008e0eec5bd867d0049005e00a80470cfa003400b8024800f08bc003401d807e2dda00cc03701e5005e00b8047002a123412589150c9a2e1c00c8015008e193424685210412131c48a878f09c21ab40614017802a011c33e800d006a009200ac00d14c1004e01b821a802300fc03e883500c600dc16982e701aa03640dc8b68801b2ac427086ad002e003408480470022172c1e185df11aa17142e68061003a018c20a8045015e06b42ab83eb178210ec21a83dd08b6004c35c8577189e0cc41258080802713641e1800d008a02bc00b80110b8a173402381ad0aae0fac20a83bb021200745e08435002a013422d804f006e2a540b180548023005c006810900c60eec023887300c2020400b83bb008e21cc006810900c601143418cbb0022074c0c686748023247c23383bb008e21cc084806100c60e6c1bf817b0169003627086ad001a0f0c02280af008e00dc00b83bb035a136400980110b9a172c2e28a130aae0e0c00e801f19760dfc03f84ed09e2076456c80e5027a0192008c013001a01141e1804709b200441c18523048a02ea008c013078601140578047006e005c0d68011034a203c24881c5167a065c2444011808e00dc1e18045015e027400b813f002600342ef83bb004612bc1618ad119760dfc03f805b00222b7402a833d0382044401e8093011a06fc494405b808a00dc3b984428047011c00b80130786011420b800d19760dfc16f83f3071d004e006801300c6018404083c3008a02bc00b805b0b9a011c0d685c50aae004c00f801d006e008c27684f103b2075417c81c9189d01961ee80c48047011400b805b008e004c2ef88d50b960184031800d0776136465d802309fa1edc21c8435018e313c03280830169008e00b80470bbe235400f804509ea008c0e380cb0f6d020e37783690eb60c843b6406580c227a44bb81270ddd016e009806100c60034040801700ca148c02381a5092200dc235805a80cb004c0308063001a011c00b83bb09b2020c0328501010a070405a80470736003436a86650b5e087436b82830eb60c8c3cb4085808e005c1dd801300c601841da808300ca007c022803703ae01541d38c690889020e006808080cb011c2488013002e177c1e184d90b2601940e684ef016e1a9446c821c80cb011c2488593003e003402280170bbe008c0e3808700c2018c4c586d50169008e65d803713f22e82009c00d078601140578047002e177c1dd81ad09b2284c5a88419082e30d427c80130046033416980a08047106402280af082e30d405480808027005c1dd84d9078601140578047035a284c5a88419082e30d428081a5167a00dc2ef8cbb0b36008c0e08013014e0152011c0170bbe02142be8433013500361e18045015e011c01b80170bbe0eec0d684d90a4a092c60f802b040e13240418b8310e60034032880f054205dc24885c5142617d423a866d0aae007400f87c3004609945d080e70145008e01b801f03a219cc17d8143030a1bbc4fb811b12cd00361dd83c309b214941258b83118209144078491070208140d682cd05ee2cf4257800d0045032e21c8330801703a40058c391529016e065862c809b01342f78462802b0f0c1f5841d08b62d4422c801500b5005e0238abd002d032e24a804511a6015205dc03706fa2c6c64b40a387da038201ec03d0db61bd405d8ad106461b7a01ecbaf01be0f5404280a3007a0b7c28f40a1878601f441a80a0802f005c02380370d662862064ca4f025a25ba014c3d3005102ee37a86db065e1b8a05bc5af0cb21fb205aca59011a024c49e40b3808a27e202dc3c30a1e016a057c58b151d02860f583c3172601242888c88813f0da4459409d85662e9a04dc09b110a22b204dc09b065e0c8c44f409b91120c7444640818166020404a81de80ff0dd465b835717bd01361b1835f0a3900f614f881f104a0c7440e4035808e081c12585250551005e02381cb002d008e00f81d0803314941348bdf0bca2b2a00bc01903d6011c1258525035a0f0c03287ed002e00d4248803d006e011410383e1004607446748bb880470f0c26c88c10046007c0a483a309e622f4656403d808e00d4248801700320f0c03287ed028e253c125804d129e051c3f6803c809b) (ReplayFast.packedGroup 6 0x4fc2338023090e00ea011c25104ea00e44b4897b125e08ac011403984a2022409a8876803b00140128017008a00e41df8bb3158201641f088bf0332111a00bc025001a00240058ba9003a04fc13a8467011a005c12f8882803b0024012800b1752003400e83bf158209d41f0808d02b6264c4e183db11010076004802500161124049808d037900165268025000a04fc004801d00150016012800900162ea40028abd1431001604680250012002c5d4800d007200cc1df8805158201bc110807b00ea00144cf4075934226d403a899480f726dc4cb8075134900e600480250072002a012c07b004a020452640258012009403d813f0fc617ec2ea8a3b00c6279405c81fe8103121c529407b801201ec012813f011a27245d485fb0101020e04689c080f70024012813f0bf60234041807b185a020203dc08d027e270c2dc8045027e17ec2ea807b06d222e40ce8446810704fc2fd89c117520206236807b8bf628d42ea88cc80d7070c4ce4025804a24344b7808913720106529802114990096008809311c60202008c093130500260088ba900122734004808d14b10026012804100120efc5608abd100a00445d489b9133a264c03a89b2801300442348041027e2ea4004802507c2270c0358992804b00442348041006601ec1d68045078202bc012808d14a501ee0468a4c80d70f6c45f4041802200e65d48a1880530e3c23e8028804b31340208c450bce0dd425e862a801311a40198ac101d604ec01c839f07462c1c0d381a100d600241bc8b6902c6094a00ecba900490046008800d003a0efc4028abd17662b04019813f00de0884041808513da01ec067408587c2033c04283db117e066c60788b104ea0a0c440408593e62764002c4d704be00144334083802200741df813f1582201404b407b821e01d4505401d803a004427086ad00f6020650c802112f901ee4c1801d802213843568a19003a0454010c03f0cde330a00ec09314a500460088a55003a0044526801f00220084038ca21004f022c4dc4021804e004400e8a4d027e018c02c8a53090e2ac452785bf08561a242308a3b02fe295a00ec01114b2009c010801d08d625bc50c8235149a073c04040658b120e4a00ec01d0043014c4b7401d92de08d4010890b0192293c20785bf00e204a434589e50c7a03ac03d801d147500864b78235004200fc527840f0b7e04a434f89e4807700844bb401180760044228813f02cd004601d806501060ef409f8263012a02345eb8a2b13520f1400881908107019404a80931432256c04981cf12f9019601d8ca70076019404a809312b62624235808184b221da03fc095011a26a2032c239047e25aa01dc03b009f024c04689851392007c531403b809e00ec04689c3003e297201dc04f00ca00ec03f8095011a28ac35989a880ff0194046802700fe073c6698a6080ff08a42df837300f21a644ce8661017e2fdc095899280cb013c0328095011a01f6515801f135101960468027009e01f40328af7003e2904504823900f1019620789b313822ac4032827502b61d2426d407d8066298435989c680cb007c55889ca80c703ac09d853f02d9013e027805b812625f2027c027012602544ad8a1912fe0f14587894d0f76053420783e9182a1a342408944809b055426a4035881e32d2013ca51004e02344e24027804e007c52f402781262602011c26110c5007e01986b280230f2c5ca8b8117b62f5c00881788027008c00585fb003e009c0118013001617ec0068a39144a00d41c18369009a106c09c8bb1143e05044f081dd111d01364fd825f1142314c43f40358046002c0098a250bf611cc1c1809e804f008c0098027012202544ba40278016008c009895f01262892011cc1f0026009c0118091004f002c009895f011200ac4d64023811600ac49a40138016004c13e85fb07060da423a88b2803f11d401340138026002c2fd800d003e1774026803508ea008a01aca21001a26e40a983830326009c42a82f500690136015800b0026307c01ec9310116256a01ac85d023a22ea013c383032622ca011c5fb0056288452b85dd032600d200fc987183e295a009c013001600ac01340138016024453b400b8046004c005813f1301002e009801f0015008e005802300262bdc00f8980804700340098a7514d228342de8411023e10bc5ad8684803f024c0158a508027002c2fd800d00c60134009803d0bba002c467813f0126008c4be4013807a002c2fd800d0026013400f80630bba04fc0d88251045621e2011cc0f17261eec427819511760cd418d88d7172e22ba009c00b00e60624009800b157a00ac4b74013801a002c01e85dd00e617ec01183bb0312013c009822109ae016c031c5f7183a059202dc05b13ca19fc09e8a050236213a02dc7db024e023c42781331409004e1dd8012809f092c009c2c50025008e00685fb001600f42ee802b0046293a026c03d0bba17ec006846d006a233c1b287d70a060eaa01ec03d001600340268093130e2bdc2a98a1100ea27ca026ca4b157a024c4c3403d8016003400a401f8056002a00ac02b14ad002e00f813f0016007c00a800d007a013402789d1100a097c0f389a2809f0234026c0150016294201eca5b011a2752005c01f027e007c1df84e10d5a002c01e808d1582270c4d98137132500f600a89b9007a)) (q (ReplayFast.packedGroup 6 0x24000800d19e20304118825b136604b45b7802f147d001e0048001000a112429680130022000c4e68151001200042968006800b0044001815100062714008800900020034002827d018208c40c4802f001600dc4e1899d025a2fac0af842100d2264c02c863b0c6e0f6c3178641016206dc0214011802200ac002801e801f00ac00740118032000c00089b9183e24c2007c005145600040068c708013003c0048a528017000c00083bb007600dc4ce40098056271c001c089000601cc0008abd14320004006800301822af44c1400381160224001400780020eec002800d06f633c423585cb1586164431483610bf215342d683e30081000e0048003024a00240018001183e256a001c0070002001460f896b002e14b402f8cdf07c223c453e80031289001e008800109c21ab40038005008a00940058cdf183e25ac4c0894500722532008c001000a307c006898d0002001460f898112d6003402389890b9614bc0114009802201141e080090722006c24e8001001a28c450e895b183e088c510401b878201141c884a9093a02bc00084e10d5a001460f82110a5a061c1b882a70552096c1108001001a25ac1fb89868013005c039800112b6307c00440178002001460f8982802328ac003c0050002307c4be40018002001c4c280930002001c4c280890301001e000804f0002312c52a400385722252000c00301260002001c001002e000c008800719b626e2008c0030021005e015800500a5001e0008091000d004600d89c0800f00040018189005e001c00b8011000a00ac55889cb042202cc4c980b900b22a1401689c3139a11ac2988896802f288401589a88023000c002802b138d001e5158005000e000e0448001800200140018011002e025403e401780220004001801d13710046000808b00e60014004c0191441000600b8003000200cc67b800780562702000c0010006005c0198cf7000e03e40198cf7027e29740048027006a070c4f583d915722822003c03319ee297a001c01700022604001895b00ba0194001c003090e25f2001c96b000625fc2078005005624c4108897d156202cc4c388f107c2134c18481a904c2001c2cb85b900a21e8a001c00512fa339c4b58005005624c447188e51562261c005894d0826055c001400b80be03a410881330016004463d84a9030d006613e800500fd005e00b800f84fa003a00bc00114c2260c529802b005200640198045169e005c0198a73148e29ac12180790042283c02689f08033294c09f8030800300040028019003f00f404a895b003e28aa01ec01912de007600f8a4c8033001403f800500e1003e04a800514590006000800f002f092400c8b78801f000400e8017001e00ac0198cf700b628aa007c02b0012003c013803f00d5003e2df803319ee112400481c3004e06ec504800f17d6001c4f94017800200cc00e8cf70056005c4e1808b00ad009e1ed804a803b000400b8027003a00c60158029938e022c516401d806607ac5308045078202bc00e8033169e0f841608447148e27c405282b907b620840cc8892804f005c535401d81d604ec38281da8003005c015803d0002261c0f9897c800325f44bf89830422339c059805f12d6251447880e302fe04ac15c8000802f0154013802900620ef4019806f04a60ef45d9810d006601bc110814117ae018407d84d1082a098c0318a21120a28ac046885b008a26a41378173172a302c0248c8f002e28cc00e8bc9020614342328b3880c7025404589e5140a26e41868099036900c603a8029804e01540318033077a01bc110806101f613445eb8bb3021a160c0a0802b0052022c4d98059133a264c1868099006206a410f865d0cbe190432580ad030603da014ca2b156228b2013c055005201b465383bd00c210545eb80770782121c09080f10a6609d40ad85b110fa216c04a802680ef28ac04a808b024226e2036c055005201b203ac05500db256c02ec09512dd00a602e80450782018c030803317ae050467b802880cb00ac01e40638056015401e405d80aa28ac015805b8116270202ccc25136501560028055008a0f0405781eb08ce04fc02c821119ce3114254818706e205a458a836109ed016609f898280af28ac52e8055827e25f2028c5311311013607581aa8083172c235843c807f2fac4c9403b8266119c0af8c070d0632340d14037806e083a01cc09900620ae408b8aff0c9219040588409015900063218000806f2a6406e40258b160192011c37b08d618a43168b8918aa026a001c4d304c208bc0d48597000601da010c5bf02562fdc004c0090d11003e0988529078e057c21083cf180e003c2d7806d08c60e9428c84a501b5005e01f818f009a0152002c005002e07ac020401d806e327402a4017802e001450c813f100a018c0674017800a295400b801d1562295c50c813f090e018c5278a3b13ca01642df817f025607ea00ec0051499005e0028a52802301146228ce505b62d32002c005027e07ac00b8093002200844c14017800a04fc02d4011827e2992005c05d11f23202002c00b000a2bdc00f8c15012d0016041808d000a121c4e34005800a002c04180450066018419f8c4d00ae080c25d80e9188a33941e082cb0e7e1544028400b94ca07ac02d8021002100262308372800b005c0028025001a00240058ba9003a) (ReplayFast.packedGroup 1 0x88091001e006400280030002003400a89ca800b0044048800f0022019c50c8007000a112400080090a5a004c0088003139a270c26b81510006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18385 : (runProg 6 (evenMask 217) (s18385,get4 s18385 0) p18385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  intro h8 h21 h30 h36 h38 h40 h44 h68 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u40 (R u36 Z1823 36) 40) 44)
  have u34 := (R u44 (R u40 (R u36 Z1829 36) 40) 44)
  have u52 := (R u44 (R u40 (R u36 Z1835 36) 40) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u40 (R u36 (R u8 Z2018 8) 36) 40)
  have u48 := (R u40 (R u36 (R u8 Z2029 8) 36) 40)
  have u56 := (R u40 (R u36 (R u8 Z2030 8) 36) 40)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s18385 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5081 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1021 68),Z7305,(R u68 Z1021 68),(R u68 Z1021 68)⟩,(R u44 (R u36 Z2231 36) 44),Z3271⟩,⟨⟨(R Z350 u72 72),(R Z5555 u56 56),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u8 Z1207 8),(R (R Z7787 u35 35) u52 52),(R u8 Z1207 8),(R u8 Z1207 8)⟩,Z2537,Z3668⟩,⟨⟨Z656,Z6304,Z656,Z656⟩,(R u91 Z1426 91),Z2804,Z4206⟩,⟨⟨(R u8 Z779 8),(R (R Z6996 u34 34) u98 98),(R u8 Z779 8),(R u8 Z779 8)⟩,(R Z1655 u94 94),(R u57 (R u27 Z3012 27) 57),Z4512⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5118,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1095,(R (R Z7424 u34 34) u98 98),Z1095,Z1095⟩,(R u101 Z2317 101),Z3309⟩,⟨⟨(R u65 Z450 65),(R Z5659 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1249,(R (R Z2618 u35 35) u52 52),Z3824⟩,⟨⟨(R u30 Z683 30),(R (R Z6560 u34 34) u98 98),(R u30 Z683 30),(R u30 Z683 30)⟩,(R u30 Z1506 30),Z2886,Z4308⟩,⟨⟨(R Z825 u72 72),Z7062,(R Z825 u72 72),(R Z825 u72 72)⟩,(R u101 Z1890 101),(R u57 Z3112 57),Z4600⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5174 u48 48) u56 56),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u30 Z1112 30),(R (R (R Z7522 u34 34) u35 35) u98 98),(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z2378,Z3415⟩,⟨⟨Z504,(R Z5799 u48 48),Z504,Z504⟩,(R Z1354 u94 94),Z2686,Z4064⟩,⟨⟨Z715,Z6902,Z715,Z715⟩,(R u30 Z1524 30),(R u121 Z2933 121),Z4378⟩,⟨⟨Z920,(R (R (R Z7128 u34 34) u35 35) u98 98),Z920,Z920⟩,(R u101 Z1995 101),Z3186,(R Z4668 u48 48)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5401 u48 48),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1164 21),(R (R (R (R Z7737 u34 34) u35 35) u52 52) u98 98),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2433,Z3524⟩,⟨⟨Z560,Z6056,Z560,Z560⟩,(R u91 Z1389 91),Z2753,Z4144⟩,⟨⟨Z755,(R Z6942 u52 52),Z755,Z755⟩,(R u91 Z1597 91),(R u57 Z2950 57),(R Z4444 u48 48)⟩,⟨⟨(R u27 Z945 27),Z7197,(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R Z2165 u98 98) u108 108),Z3234,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5091,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1028,(R (R (R Z7353 u34 34) u35 35) u98 98),Z1028,Z1028⟩,(R u44 (R u36 Z2238 36) 44),Z3295⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R Z5591 u48 48),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,(R u8 Z1218 8),Z2574,Z3747⟩,⟨⟨Z669,(R Z6336 u52 52),Z669,Z669⟩,(R u91 Z1430 91),(R (R Z2829 u39 39) u56 56),(R Z4240 u56 56)⟩,⟨⟨(R u8 Z791 8),(R (R Z7000 u34 34) u98 98),(R u8 Z791 8),(R u8 Z791 8)⟩,(R u101 (R u65 Z1698 65) 101),(R u121 (R u91 Z3040 91) 121),(R Z4528 u48 48)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5129,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1099 21),Z7431,(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2348,Z3314⟩,⟨⟨Z475,(R Z5688 u48 48),Z475,Z475⟩,(R Z1253 u72 72),Z2630,Z3858⟩,⟨⟨Z689,Z6884,Z689,Z689⟩,(R u30 Z1510 30),Z2892,Z4322⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z7072 u34 34) u98 98),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 Z1894 101),(R u121 Z3138 121),Z4616⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5180,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1133,(R (R Z7528 u34 34) u98 98),Z1133,Z1133⟩,Z2382,Z3445⟩,⟨⟨Z509,(R Z5845 u48 48),Z509,Z509⟩,(R Z1358 u94 94),(R Z2696 u100 100),(R Z4096 u48 48)⟩,⟨⟨(R Z722 u94 94),Z6917,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u27 Z1554 27),(R u121 Z2938 121),(R Z4407 u56 56)⟩,⟨⟨Z925,(R (R Z7134 u34 34) u98 98),Z925,Z925⟩,(R u101 Z1999 101),Z3196,Z4684⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z5441,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1183,(R (R Z7754 u34 34) u98 98),Z1183,Z1183⟩,Z2471,Z3575⟩,⟨⟨(R u68 Z596 68),(R Z6088 u52 52),(R u68 Z596 68),(R u68 Z596 68)⟩,(R u91 Z1393 91),Z2781,Z4160⟩,⟨⟨Z760,Z6947,Z760,Z760⟩,(R u30 Z1621 30),(R u121 Z2973 121),Z4464⟩,⟨⟨(R u91 Z973 91),(R Z7234 u52 52),(R u91 Z973 91),(R u91 Z973 91)⟩,Z2170,Z3251,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5099,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1034 68),(R (R Z7360 u34 34) u98 98),(R u68 Z1034 68),(R u68 Z1034 68)⟩,(R u37 Z2285 37),Z3300⟩,⟨⟨(R u40 (R u8 Z368 8) 40),Z5606,(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,Z1232,Z2585,Z3783⟩,⟨⟨Z673,(R (R (R Z6534 u34 34) u35 35) u98 98),Z673,Z673⟩,(R (R Z1495 u85 85) u94 94),Z2839,Z4264⟩,⟨⟨Z809,Z7041,Z809,Z809⟩,(R Z1814 u100 100),Z3089,(R Z4540 u56 56)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5136,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u30 (R u21 Z1103 21) 30),(R (R Z7451 u34 34) u98 98),(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,(R (R Z2355 u38 38) u48 48),Z3339⟩,⟨⟨Z484,(R Z5721 u56 56),Z484,Z484⟩,(R u121 (R u91 Z1293 91) 121),Z2644,Z3864⟩,⟨⟨Z699,(R (R Z6891 u34 34) u98 98),Z699,Z699⟩,(R u30 Z1514 30),Z2903,(R Z4344 u48 48)⟩,⟨⟨Z883,Z7083,Z883,Z883⟩,(R u101 Z1899 101),(R u121 Z3149 121),Z4640⟩⟩,⟨⟨⟨(R u68 Z175 68),Z5190,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R (R Z1142 u85 85) u94 94),(R (R Z7647 u34 34) u98 98),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,Z2414,Z3491⟩,⟨⟨(R u91 Z541 91),(R Z5850 u48 48),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1380 91),Z2700,Z4116⟩,⟨⟨Z731,Z6927,Z731,Z731⟩,(R u91 Z1580 91),(R u121 Z2942 121),Z4414⟩,⟨⟨Z930,Z7158,Z930,Z930⟩,(R u121 Z2102 121),(R Z3206 u94 94),Z4704⟩⟩,⟨⟨⟨Z298,Z5451,Z298,Z298⟩,⟨(R Z1195 u85 85),(R (R Z7758 u34 34) u98 98),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R Z2484 u108 108),Z3603⟩,⟨⟨(R Z614 u108 108),(R Z6134 u35 35),(R Z614 u108 108),(R Z614 u108 108)⟩,(R u27 Z1401 27),Z2794,(R Z4176 u56 56)⟩,⟨⟨Z768,(R Z6973 u35 35),Z768,Z768⟩,Z1640,(R u121 Z2977 121),Z4480⟩,⟨⟨(R u91 Z982 91),(R (R (R Z7253 u34 34) u52 52) u98 98),(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2217 u108 108),Z3258,Z5057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5111 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z7394 u52 52),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u101 Z2310 101),Z3304⟩,⟨⟨(R u1 Z411 1),(R Z5636 u48 48),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1240,(R Z2592 u98 98),Z3814⟩,⟨⟨Z678,(R (R Z6552 u34 34) u98 98),Z678,Z678⟩,(R u30 Z1502 30),Z2853,Z4292⟩,⟨⟨Z816,Z7053,Z816,Z816⟩,(R u37 Z1883 37),(R Z3102 u108 108),Z4548⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5159,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,Z7481,Z1108,Z1108⟩,Z2371,Z3376⟩,⟨⟨Z497,(R Z5748 u56 56),Z497,Z497⟩,(R u30 Z1324 30),Z2678,Z3881⟩,⟨⟨Z706,Z6898,Z706,Z706⟩,(R u30 Z1518 30),(R Z2911 u104 104),Z4362⟩,⟨⟨Z910,(R (R Z7108 u34 34) u98 98),Z910,Z910⟩,(R u101 Z1904 101),Z3172,(R (R Z4660 u48 48) u56 56)⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u100 100),(R Z5296 u48 48),(R (R (R u68 Z190 68) u72 72) u100 100),(R (R (R u68 Z190 68) u72 72) u100 100)⟩,⟨(R Z1147 u94 94),(R (R Z7651 u34 34) u98 98),(R Z1147 u94 94),(R Z1147 u94 94)⟩,Z2429,Z3517⟩,⟨⟨(R u91 Z550 91),Z6030,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1384 91),(R u101 Z2729 101),Z4136⟩,⟨⟨Z751,Z6934,Z751,Z751⟩,(R u91 Z1590 91),Z2946,Z4424⟩,⟨⟨Z934,(R (R Z7178 u34 34) u98 98),Z934,Z934⟩,Z2117,(R Z3210 u94 94),(R Z4716 u56 56)⟩⟩,⟨⟨⟨Z345,(R Z5505 u56 56),Z345,Z345⟩,⟨Z1199,(R (R (R Z7764 u34 34) u52 52) u98 98),Z1199,Z1199⟩,(R u57 Z2490 57),Z3619⟩,⟨⟨(R Z640 u5 5),(R (R Z6254 u34 34) u98 98),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u91 Z1422 91),Z2800,Z4188⟩,⟨⟨Z773,Z6979,Z773,Z773⟩,Z1651,(R u121 Z2981 121),(R Z4500 u56 56)⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z7301,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,Z2222,Z3263,(R Z5069 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5084 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1025 68),(R (R Z7310 u34 34) u98 98),(R u68 Z1025 68),(R u68 Z1025 68)⟩,(R u44 (R u36 Z2232 36) 44),Z3277⟩,⟨⟨Z352,(R (R Z5568 u48 48) u56 56),Z352,Z352⟩,⟨(R u8 Z1209 8),(R (R Z7791 u35 35) u52 52),(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2541,Z3670⟩,⟨⟨Z665,(R (R Z6310 u34 34) u98 98),Z665,Z665⟩,(R u91 Z1427 91),Z2805,Z4212⟩,⟨⟨(R u8 Z782 8),(R (R (R Z6997 u34 34) u52 52) u98 98),(R u8 Z782 8),(R u8 Z782 8)⟩,(R Z1656 u94 94),(R u57 (R u27 Z3014 27) 57),Z4520⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5120 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1096 21),Z7428,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u101 Z2320 101),Z3310⟩,⟨⟨Z455,Z5661,Z455,Z455⟩,(R Z1250 u72 72),Z2621,Z3825⟩,⟨⟨(R u30 Z685 30),(R (R Z6561 u34 34) u98 98),(R u30 Z685 30),(R u30 Z685 30)⟩,(R u30 Z1507 30),Z2887,Z4312⟩,⟨⟨(R Z827 u72 72),Z7063,(R Z827 u72 72),(R Z827 u72 72)⟩,(R u101 Z1891 101),(R u57 Z3118 57),(R Z4607 u56 56)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5175 u48 48),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u30 Z1113 30),(R (R Z7525 u34 34) u98 98),(R u30 Z1113 30),(R u30 Z1113 30)⟩,Z2379,Z3420⟩,⟨⟨Z506,(R Z5800 u48 48),Z506,Z506⟩,(R Z1355 u94 94),Z2688,Z4080⟩,⟨⟨(R Z718 u94 94),Z6905,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u30 Z1525 30),(R u121 Z2934 121),Z4380⟩,⟨⟨Z921,(R (R Z7131 u34 34) u98 98),Z921,Z921⟩,(R u101 Z1996 101),Z3187,(R Z4670 u48 48)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5427 u56 56),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1180,(R (R (R Z7738 u34 34) u35 35) u98 98),Z1180,Z1180⟩,Z2434,Z3525⟩,⟨⟨Z565,(R (R Z6062 u34 34) u98 98),Z565,Z565⟩,(R u91 Z1390 91),Z2771,Z4146⟩,⟨⟨Z757,Z6943,Z757,Z757⟩,(R u91 Z1598 91),(R u57 Z2951 57),Z4448⟩,⟨⟨(R u27 Z954 27),(R (R Z7205 u34 34) u98 98),(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R Z2167 u98 98) u108 108),Z3245,Z4726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5093,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u68 Z1029 68),(R (R Z7356 u34 34) u98 98),(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R u44 Z2239 44),Z3297⟩,⟨⟨(R u40 (R u8 Z362 8) 40),Z5596,(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,Z1228,Z2578,Z3749⟩,⟨⟨Z670,(R (R Z6362 u34 34) u98 98),Z670,Z670⟩,Z1447,(R (R Z2830 u39 39) u56 56),Z4248⟩,⟨⟨(R u8 Z794 8),Z7022,(R u8 Z794 8),(R u8 Z794 8)⟩,(R u101 (R u65 Z1703 65) 101),(R u121 (R u91 Z3041 91) 121),Z4532⟩⟩,⟨⟨⟨Z35,(R Z5131 u48 48),Z35,Z35⟩,⟨(R u30 (R u21 Z1100 21) 30),(R (R (R Z7444 u34 34) u35 35) u98 98),(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,(R (R Z2350 u38 38) u48 48),Z3315⟩,⟨⟨Z478,(R Z5690 u48 48),Z478,Z478⟩,(R u57 (R u27 Z1258 27) 57),Z2632,Z3860⟩,⟨⟨(R u30 Z690 30),Z6885,(R u30 Z690 30),(R u30 Z690 30)⟩,(R u30 Z1511 30),Z2896,Z4324⟩,⟨⟨(R u65 Z859 65),Z7076,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z1895 101),(R u121 Z3142 121),Z4620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5187 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1134,(R (R Z7529 u34 34) u98 98),Z1134,Z1134⟩,Z2401,Z3446⟩,⟨⟨Z510,(R (R Z5847 u48 48) u56 56),Z510,Z510⟩,(R u27 Z1377 27),(R Z2697 u100 100),Z4100⟩,⟨⟨(R Z723 u94 94),Z6920,(R Z723 u94 94),(R Z723 u94 94)⟩,(R u27 Z1560 27),(R u121 Z2939 121),(R Z4408 u56 56)⟩,⟨⟨Z926,(R (R Z7135 u34 34) u98 98),Z926,Z926⟩,(R u101 Z2000 101),Z3198,Z4688⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5443,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1184,(R (R (R Z7755 u34 34) u52 52) u98 98),Z1184,Z1184⟩,Z2477,Z3598⟩,⟨⟨(R u68 Z602 68),Z6110,(R u68 Z602 68),(R u68 Z602 68)⟩,(R u27 Z1395 27),Z2786,(R Z4162 u48 48)⟩,⟨⟨Z763,(R (R Z6949 u34 34) u98 98),Z763,Z763⟩,(R u30 Z1622 30),(R u121 Z2974 121),Z4468⟩,⟨⟨(R u91 Z977 91),(R (R (R Z7248 u34 34) u35 35) u98 98),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2207,Z3252,(R Z5022 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5100,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1035 68),Z7383,(R u68 Z1035 68),(R u68 Z1035 68)⟩,(R u37 Z2291 37),Z3301⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R Z5618 u48 48),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,Z1234,(R Z2588 u98 98),Z3784⟩,⟨⟨(R u30 Z674 30),(R (R (R Z6536 u34 34) u35 35) u98 98),(R u30 Z674 30),(R u30 Z674 30)⟩,(R Z1496 u94 94),Z2841,Z4272⟩,⟨⟨Z810,(R (R Z7043 u34 34) u98 98),Z810,Z810⟩,(R Z1815 u100 100),(R Z3099 u108 108),Z4542⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5141 u48 48),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u30 (R u21 Z1104 21) 30),(R (R Z7452 u34 34) u98 98),(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,Z2356,Z3341⟩,⟨⟨Z485,(R (R Z5734 u48 48) u56 56),Z485,Z485⟩,(R u121 (R u91 Z1295 91) 121),Z2646,Z3866⟩,⟨⟨Z701,(R Z6892 u35 35),Z701,Z701⟩,(R u30 Z1515 30),(R Z2908 u104 104),Z4352⟩,⟨⟨Z898,(R (R Z7085 u34 34) u98 98),Z898,Z898⟩,(R u101 Z1901 101),(R u121 Z3150 121),Z4644⟩⟩,⟨⟨⟨(R u68 Z181 68),(R Z5251 u48 48),(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R (R Z1143 u85 85) u94 94),(R (R (R Z7648 u34 34) u52 52) u98 98),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,Z2418,Z3495⟩,⟨⟨(R u91 Z544 91),(R Z5869 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1381 91),(R u37 Z2703 37),Z4122⟩,⟨⟨Z733,(R Z6928 u52 52),Z733,Z733⟩,(R u91 Z1584 91),(R u121 Z2943 121),Z4416⟩,⟨⟨Z931,Z7161,Z931,Z931⟩,(R u121 Z2106 121),(R Z3207 u94 94),(R Z4710 u56 56)⟩⟩,⟨⟨⟨Z300,Z5452,Z300,Z300⟩,⟨(R Z1196 u85 85),(R (R (R Z7759 u34 34) u52 52) u98 98),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R Z2485 u104 104),Z3604⟩,⟨⟨Z618,(R Z6136 u35 35),Z618,Z618⟩,(R u27 Z1403 27),Z2796,Z4180⟩,⟨⟨Z770,Z6976,Z770,Z770⟩,Z1641,(R u121 Z2978 121),(R Z4486 u48 48)⟩,⟨⟨Z985,(R (R Z7255 u34 34) u98 98),Z985,Z985⟩,(R Z2219 u108 108),Z3259,Z5061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5113,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z7399,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u101 Z2311 101),Z3305⟩,⟨⟨(R u65 Z434 65),(R Z5648 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1242,(R Z2593 u98 98),Z3816⟩,⟨⟨(R u30 Z679 30),(R (R (R Z6554 u34 34) u52 52) u98 98),(R u30 Z679 30),(R u30 Z679 30)⟩,(R u30 Z1503 30),Z2855,Z4296⟩,⟨⟨Z819,Z7056,Z819,Z819⟩,(R u37 Z1885 37),(R Z3103 u108 108),Z4550⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5161 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1109 30),(R (R Z7502 u34 34) u98 98),(R u30 Z1109 30),(R u30 Z1109 30)⟩,Z2374,Z3378⟩,⟨⟨Z498,(R Z5749 u56 56),Z498,Z498⟩,Z1331,Z2680,Z3883⟩,⟨⟨Z708,Z6899,Z708,Z708⟩,(R u30 Z1519 30),(R u121 Z2930 121),Z4364⟩,⟨⟨Z913,(R Z7109 u35 35),Z913,Z913⟩,(R u101 Z1939 101),(R u30 Z3173 30),(R Z4662 u48 48)⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),(R Z5308 u56 56),(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨Z1148,Z7680,Z1148,Z1148⟩,Z2430,Z3519⟩,⟨⟨(R u91 Z554 91),Z6032,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1385 91),(R u101 Z2732 101),Z4138⟩,⟨⟨Z752,(R (R Z6936 u34 34) u98 98),Z752,Z752⟩,(R u91 Z1591 91),(R u57 Z2947 57),Z4426⟩,⟨⟨Z935,Z7182,Z935,Z935⟩,(R u44 Z2130 44),Z3211,(R Z4719 u56 56)⟩⟩,⟨⟨⟨(R Z347 u72 72),(R Z5525 u48 48),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1200 u85 85),(R (R (R Z7765 u34 34) u52 52) u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u121 Z2516 121),Z3620⟩,⟨⟨(R Z643 u5 5),(R (R Z6256 u34 34) u98 98),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u91 Z1423 91),Z2801,Z4194⟩,⟨⟨Z774,Z6980,Z774,Z774⟩,Z1652,(R u121 Z2982 121),Z4504⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z7302,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,(R u44 (R u36 Z2225 36) 44),Z3264,Z5070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5089,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1026,(R (R Z7333 u34 34) u98 98),Z1026,Z1026⟩,(R u44 Z2233 44),Z3292⟩,⟨⟨(R u8 Z355 8),(R Z5582 u56 56),(R u8 Z355 8),(R u8 Z355 8)⟩,(R u8 Z1213 8),(R (R Z2565 u34 34) u52 52),Z3742⟩,⟨⟨Z666,(R (R Z6312 u34 34) u98 98),Z666,Z666⟩,(R u91 Z1428 91),Z2806,(R Z4226 u48 48)⟩,⟨⟨Z783,(R (R Z6998 u34 34) u98 98),Z783,Z783⟩,Z1657,(R u121 (R u91 Z3029 91) 121),Z4524⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5125,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z7429,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,(R u101 Z2322 101),Z3311⟩,⟨⟨Z459,(R Z5673 u48 48),Z459,Z459⟩,(R Z1251 u72 72),Z2626,Z3830⟩,⟨⟨(R u30 Z687 30),(R (R Z6562 u34 34) u98 98),(R u30 Z687 30),(R u30 Z687 30)⟩,(R u30 Z1508 30),Z2889,Z4316⟩,⟨⟨(R Z828 u72 72),Z7066,(R Z828 u72 72),(R Z828 u72 72)⟩,(R u101 Z1892 101),(R u121 Z3132 121),(R Z4608 u56 56)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5176 u48 48),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,(R (R Z7526 u34 34) u98 98),Z1114,Z1114⟩,Z2380,Z3441⟩,⟨⟨Z507,(R Z5820 u48 48),Z507,Z507⟩,(R Z1356 u94 94),Z2691,Z4092⟩,⟨⟨(R Z720 u94 94),(R (R Z6907 u34 34) u98 98),(R Z720 u94 94),(R Z720 u94 94)⟩,(R u30 Z1526 30),(R u121 Z2935 121),Z4392⟩,⟨⟨Z922,(R (R Z7132 u34 34) u98 98),Z922,Z922⟩,(R u101 Z1997 101),Z3192,(R Z4672 u48 48)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5431,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1181,(R (R (R Z7739 u34 34) u35 35) u98 98),Z1181,Z1181⟩,Z2464,Z3570⟩,⟨⟨Z592,(R (R Z6064 u34 34) u98 98),Z592,Z592⟩,(R u91 Z1391 91),(R (R Z2776 u38 38) u56 56),Z4148⟩,⟨⟨Z758,Z6944,Z758,Z758⟩,Z1606,(R u57 Z2952 57),(R Z4456 u56 56)⟩,⟨⟨(R u91 Z967 91),(R (R Z7228 u34 34) u98 98),(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z2168 u98 98),Z3246,Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5095 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1031 68),(R (R Z7357 u34 34) u98 98),(R u68 Z1031 68),(R u68 Z1031 68)⟩,(R u44 (R u36 Z2243 36) 44),Z3298⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R Z5601 u48 48),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,Z1229,Z2580,Z3752⟩,⟨⟨Z671,(R (R Z6454 u34 34) u98 98),Z671,Z671⟩,(R u30 (R u21 Z1455 21) 30),Z2836,Z4256⟩,⟨⟨Z804,(R Z7032 u52 52),Z804,Z804⟩,(R u101 (R u65 Z1704 65) 101),Z3052,Z4536⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5134 u56 56),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1101 21),(R (R (R Z7449 u34 34) u52 52) u98 98),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R (R Z2351 u38 38) u48 48),Z3316⟩,⟨⟨Z480,(R Z5691 u48 48),Z480,Z480⟩,(R u57 (R u27 Z1267 27) 57),Z2639,Z3861⟩,⟨⟨(R u30 Z691 30),Z6886,(R u30 Z691 30),(R u30 Z691 30)⟩,(R u30 Z1512 30),Z2898,Z4328⟩,⟨⟨(R u65 Z866 65),Z7077,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z1896 101),(R u121 Z3143 121),(R Z4624 u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5188 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1137,(R (R (R Z7643 u34 34) u35 35) u98 98),Z1137,Z1137⟩,(R (R Z2404 u39 39) u48 48),Z3447⟩,⟨⟨Z511,(R (R Z5848 u48 48) u56 56),Z511,Z511⟩,(R u91 Z1378 91),(R Z2698 u100 100),(R Z4108 u56 56)⟩,⟨⟨Z724,(R (R Z6922 u34 34) u98 98),Z724,Z724⟩,(R u27 Z1565 27),(R u121 Z2940 121),Z4410⟩,⟨⟨Z927,(R (R Z7136 u34 34) u98 98),Z927,Z927⟩,(R u121 Z2093 121),Z3201,(R Z4696 u56 56)⟩⟩,⟨⟨⟨(R Z295 u72 72),Z5445,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1193,(R (R Z7756 u34 34) u98 98),Z1193,Z1193⟩,(R (R Z2482 u104 104) u108 108),Z3601⟩,⟨⟨(R u68 Z605 68),Z6124,(R u68 Z605 68),(R u68 Z605 68)⟩,(R u27 Z1398 27),Z2790,(R Z4164 u48 48)⟩,⟨⟨Z765,Z6956,Z765,Z765⟩,Z1626,(R u121 Z2975 121),Z4470⟩,⟨⟨(R u91 Z979 91),(R (R Z7251 u34 34) u98 98),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2211,Z3253,(R Z5029 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5103,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1037,(R Z7384 u52 52),Z1037,Z1037⟩,(R u101 Z2304 101),Z3302⟩,⟨⟨(R u40 (R u8 Z373 8) 40),(R Z5621 u56 56),(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,Z1236,(R Z2590 u98 98),Z3787⟩,⟨⟨Z676,(R (R Z6546 u34 34) u98 98),Z676,Z676⟩,(R (R Z1498 u85 85) u94 94),Z2847,Z4284⟩,⟨⟨Z813,Z7047,Z813,Z813⟩,Z1817,Z3100,Z4544⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5146,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u21 Z1105 21),(R Z7475 u52 52),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2367,Z3372⟩,⟨⟨Z488,(R Z5736 u48 48),Z488,Z488⟩,(R u121 (R u91 Z1296 91) 121),Z2674,Z3868⟩,⟨⟨Z702,Z6896,Z702,Z702⟩,(R u30 Z1516 30),(R Z2909 u104 104),(R Z4356 u56 56)⟩,⟨⟨Z901,Z7089,Z901,Z901⟩,(R u101 Z1902 101),Z3155,(R Z4652 u48 48)⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),(R Z5264 u56 56),(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨(R (R Z1145 u85 85) u94 94),(R (R Z7649 u34 34) u98 98),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,Z2421,Z3512⟩,⟨⟨(R u91 Z546 91),(R Z5870 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1382 91),(R u37 (R u21 Z2710 21) 37),Z4130⟩,⟨⟨Z737,Z6929,Z737,Z737⟩,(R u91 Z1585 91),(R u121 Z2944 121),Z4420⟩,⟨⟨Z932,Z7165,Z932,Z932⟩,(R u121 Z2109 121),(R Z3208 u94 94),(R Z4712 u56 56)⟩⟩,⟨⟨⟨(R u8 Z308 8),Z5462,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1197 u85 85),(R (R Z7761 u34 34) u98 98),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R (R Z2486 u104 104) u108 108),Z3613⟩,⟨⟨Z621,(R Z6156 u52 52),Z621,Z621⟩,(R u27 Z1404 27),Z2797,Z4182⟩,⟨⟨Z771,Z6977,Z771,Z771⟩,Z1642,(R u121 Z2979 121),(R Z4488 u48 48)⟩,⟨⟨Z989,Z7295,Z989,Z989⟩,(R Z2220 u108 108),Z3260,Z5064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5115,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z7401 u34 34) u98 98),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u101 Z2313 101),Z3306⟩,⟨⟨(R u65 Z437 65),(R Z5649 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1245,Z2594,Z3817⟩,⟨⟨Z680,(R (R (R Z6556 u34 34) u52 52) u98 98),Z680,Z680⟩,(R u30 Z1504 30),Z2856,(R Z4300 u56 56)⟩,⟨⟨Z822,(R (R Z7058 u34 34) u98 98),Z822,Z822⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z3105,Z4552⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5163,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1110 30),(R Z7503 u35 35),(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z2376,Z3380⟩,⟨⟨Z499,(R Z5789 u48 48),Z499,Z499⟩,Z1347,Z2682,Z4052⟩,⟨⟨Z710,Z6900,Z710,Z710⟩,(R u30 Z1520 30),(R u121 Z2931 121),Z4368⟩,⟨⟨Z914,(R Z7114 u52 52),Z914,Z914⟩,(R u101 Z1940 101),(R u30 Z3174 30),(R Z4664 u48 48)⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u100 100),(R Z5309 u56 56),(R (R (R u68 Z192 68) u72 72) u100 100),(R (R (R u68 Z192 68) u72 72) u100 100)⟩,⟨(R u21 Z1151 21),(R (R (R Z7735 u34 34) u35 35) u98 98),(R u21 Z1151 21),(R u21 Z1151 21)⟩,Z2431,Z3521⟩,⟨⟨(R u91 Z555 91),Z6044,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1387 91),(R u101 Z2734 101),Z4140⟩,⟨⟨Z753,Z6940,Z753,Z753⟩,(R u91 Z1592 91),(R u57 Z2948 57),Z4428⟩,⟨⟨Z936,(R (R Z7192 u34 34) u98 98),Z936,Z936⟩,Z2150,Z3219,(R Z4720 u56 56)⟩⟩,⟨⟨⟨(R Z348 u72 72),(R Z5528 u56 56),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1201,(R (R Z7766 u34 34) u98 98),Z1201,Z1201⟩,(R u121 Z2529 121),Z3661⟩,⟨⟨Z647,Z6276,Z647,Z647⟩,(R u91 Z1424 91),Z2802,Z4198⟩,⟨⟨Z775,(R (R (R Z6992 u34 34) u35 35) u98 98),Z775,Z775⟩,(R Z1653 u94 94),Z2998,Z4506⟩,⟨⟨Z1016,(R Z7303 u52 52),Z1016,Z1016⟩,(R u44 Z2226 44),Z3265,Z5074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5090,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1027 68),Z7337,(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R u44 (R u36 Z2237 36) 44),Z3293⟩,⟨⟨(R u8 Z356 8),Z5587,(R u8 Z356 8),(R u8 Z356 8)⟩,(R u8 Z1215 8),Z2568,Z3746⟩,⟨⟨Z668,Z6328,Z668,Z668⟩,(R u91 Z1429 91),Z2824,(R Z4228 u48 48)⟩,⟨⟨(R u8 Z785 8),(R (R Z6999 u34 34) u98 98),(R u8 Z785 8),(R u8 Z785 8)⟩,(R Z1658 u94 94),(R u121 (R u91 Z3038 91) 121),(R Z4526 u48 48)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5127,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1098 21),(R Z7430 u52 52),(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2325,Z3312⟩,⟨⟨Z471,(R Z5687 u48 48),Z471,Z471⟩,(R Z1252 u72 72),Z2627,Z3854⟩,⟨⟨(R u30 Z688 30),(R (R Z6564 u34 34) u98 98),(R u30 Z688 30),(R u30 Z688 30)⟩,(R u30 Z1509 30),Z2890,Z4320⟩,⟨⟨(R Z829 u72 72),Z7070,(R Z829 u72 72),(R Z829 u72 72)⟩,(R u101 Z1893 101),(R u121 Z3137 121),Z4612⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5177 u48 48),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u30 Z1115 30),(R (R (R Z7527 u34 34) u52 52) u98 98),(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z2381,Z3443⟩,⟨⟨Z508,(R Z5841 u48 48),Z508,Z508⟩,Z1357,Z2695,(R Z4094 u48 48)⟩,⟨⟨(R Z721 u94 94),Z6911,(R Z721 u94 94),(R Z721 u94 94)⟩,Z1553,(R u121 Z2937 121),(R Z4396 u48 48)⟩,⟨⟨Z924,(R (R (R Z7133 u34 34) u52 52) u98 98),Z924,Z924⟩,(R u101 Z1998 101),Z3195,(R Z4680 u56 56)⟩⟩,⟨⟨⟨Z247,Z5432,Z247,Z247⟩,⟨Z1182,(R (R (R Z7740 u34 34) u35 35) u98 98),Z1182,Z1182⟩,Z2465,Z3572⟩,⟨⟨(R u68 Z593 68),Z6080,(R u68 Z593 68),(R u68 Z593 68)⟩,(R u91 Z1392 91),(R (R Z2777 u38 38) u56 56),Z4156⟩,⟨⟨Z759,Z6945,Z759,Z759⟩,(R u30 Z1620 30),(R u57 Z2955 57),Z4460⟩,⟨⟨(R u91 Z971 91),Z7232,(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R Z2169 u98 98) u108 108),Z3247,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5098 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1032 68),(R (R (R Z7358 u34 34) u52 52) u98 98),(R u68 Z1032 68),(R u68 Z1032 68)⟩,(R u37 Z2278 37),Z3299⟩,⟨⟨(R u8 Z367 8),(R Z5604 u56 56),(R u8 Z367 8),(R u8 Z367 8)⟩,Z1231,Z2582,Z3756⟩,⟨⟨Z672,(R Z6458 u35 35),Z672,Z672⟩,(R (R Z1494 u85 85) u94 94),Z2837,Z4260⟩,⟨⟨Z807,Z7037,Z807,Z807⟩,(R Z1813 u100 100),(R Z3074 u52 52),(R Z4538 u56 56)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5135,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1102 21),(R (R Z7450 u34 34) u98 98),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R (R Z2353 u38 38) u48 48),Z3326⟩,⟨⟨Z482,(R Z5704 u56 56),Z482,Z482⟩,(R u121 (R u91 Z1284 91) 121),Z2642,Z3862⟩,⟨⟨Z698,Z6889,Z698,Z698⟩,(R u30 Z1513 30),Z2900,Z4336⟩,⟨⟨(R Z878 u85 85),(R Z7078 u52 52),(R Z878 u85 85),(R Z878 u85 85)⟩,(R u101 Z1898 101),(R u121 Z3144 121),(R Z4636 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5189 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R (R Z7646 u34 34) u98 98),Z1140,Z1140⟩,Z2412,Z3488⟩,⟨⟨(R u27 Z518 27),(R (R Z5849 u48 48) u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1379 91),(R Z2699 u100 100),Z4112⟩,⟨⟨Z726,Z6926,Z726,Z726⟩,(R u27 Z1571 27),(R u121 Z2941 121),Z4412⟩,⟨⟨Z929,(R (R Z7141 u35 35) u52 52),Z929,Z929⟩,(R u121 Z2096 121),Z3205,Z4700⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z5447 u48 48),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1194,(R (R Z7757 u34 34) u98 98),Z1194,Z1194⟩,(R (R Z2483 u104 104) u108 108),Z3602⟩,⟨⟨(R u68 Z608 68),(R (R Z6130 u34 34) u98 98),(R u68 Z608 68),(R u68 Z608 68)⟩,(R u27 Z1400 27),Z2792,(R Z4174 u56 56)⟩,⟨⟨Z766,(R (R Z6972 u34 34) u98 98),Z766,Z766⟩,Z1631,(R u121 Z2976 121),Z4472⟩,⟨⟨(R u91 Z980 91),(R (R Z7252 u34 34) u98 98),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2214,Z3257,(R Z5039 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5108 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1044 21),Z7385,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 Z2307 101),Z3303⟩,⟨⟨Z406,(R (R Z5634 u48 48) u56 56),Z406,Z406⟩,Z1238,(R Z2591 u98 98),Z3810⟩,⟨⟨(R u30 Z677 30),(R (R Z6548 u34 34) u98 98),(R u30 Z677 30),(R u30 Z677 30)⟩,(R u30 Z1501 30),Z2852,(R Z4288 u48 48)⟩,⟨⟨Z815,Z7051,Z815,Z815⟩,(R u37 Z1882 37),(R Z3101 u108 108),Z4546⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5158 u48 48),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u30 Z1106 30),Z7476,(R u30 Z1106 30),(R u30 Z1106 30)⟩,Z2368,Z3375⟩,⟨⟨Z492,(R Z5747 u56 56),Z492,Z492⟩,Z1307,Z2677,Z3880⟩,⟨⟨Z704,(R Z6897 u52 52),Z704,Z704⟩,(R u30 Z1517 30),(R Z2910 u104 104),Z4360⟩,⟨⟨Z904,Z7093,Z904,Z904⟩,(R u101 Z1903 101),Z3158,(R (R Z4658 u48 48) u56 56)⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u100 100),(R Z5278 u48 48),(R (R (R u68 Z189 68) u72 72) u100 100),(R (R (R u68 Z189 68) u72 72) u100 100)⟩,⟨(R (R Z1146 u85 85) u94 94),(R (R Z7650 u34 34) u98 98),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,Z2427,Z3515⟩,⟨⟨(R u91 Z548 91),(R Z5871 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1383 91),(R u37 (R u21 Z2716 21) 37),Z4134⟩,⟨⟨Z739,Z6930,Z739,Z739⟩,(R u91 Z1586 91),(R u121 Z2945 121),Z4422⟩,⟨⟨Z933,Z7176,Z933,Z933⟩,Z2112,(R Z3209 u94 94),(R Z4714 u56 56)⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z5490 u48 48) u56 56),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1198 u85 85),(R (R (R Z7763 u34 34) u52 52) u98 98),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R (R Z2487 u104 104) u108 108),Z3616⟩,⟨⟨(R Z639 u5 5),(R (R Z6194 u34 34) u98 98),(R Z639 u5 5),(R Z639 u5 5)⟩,(R u91 Z1421 91),Z2798,Z4184⟩,⟨⟨Z772,(R Z6978 u52 52),Z772,Z772⟩,Z1649,(R u121 Z2980 121),Z4492⟩,⟨⟨(R Z1011 u52 52),(R (R Z7297 u34 34) u98 98),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R Z2221 u108 108),Z3262,(R Z5066 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5116,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z7406,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u101 Z2316 101),Z3308⟩,⟨⟨(R u65 Z443 65),(R Z5656 u48 48),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1248 u72 72),(R Z2616 u52 52),Z3823⟩,⟨⟨(R u30 Z681 30),(R (R Z6558 u34 34) u98 98),(R u30 Z681 30),(R u30 Z681 30)⟩,(R u30 Z1505 30),Z2858,Z4304⟩,⟨⟨(R Z824 u72 72),(R Z7059 u35 35),(R Z824 u72 72),(R Z824 u72 72)⟩,(R u101 Z1889 101),(R u57 Z3106 57),(R Z4596 u48 48)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5165 u48 48),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1111,Z7509,Z1111,Z1111⟩,Z2377,Z3384⟩,⟨⟨Z501,(R (R Z5798 u48 48) u56 56),Z501,Z501⟩,Z1353,Z2684,Z4060⟩,⟨⟨Z712,Z6901,Z712,Z712⟩,(R u30 Z1521 30),(R u121 Z2932 121),Z4374⟩,⟨⟨Z918,Z7115,Z918,Z918⟩,(R u101 Z1941 101),(R u30 Z3178 30),(R Z4666 u48 48)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u100 100),(R Z5356 u48 48),(R (R (R u68 Z193 68) u72 72) u100 100),(R (R (R u68 Z193 68) u72 72) u100 100)⟩,⟨(R u21 Z1152 21),(R (R (R Z7736 u34 34) u35 35) u98 98),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2432,Z3522⟩,⟨⟨(R u91 Z557 91),Z6054,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1388 91),(R u101 Z2740 101),Z4142⟩,⟨⟨Z754,Z6941,Z754,Z754⟩,(R u91 Z1596 91),(R u57 Z2949 57),(R Z4442 u48 48)⟩,⟨⟨(R u27 Z941 27),Z7196,(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R Z2164 u98 98) u108 108),Z3233,Z4722⟩⟩,⟨⟨⟨(R Z349 u72 72),(R Z5538 u56 56),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u8 Z1204 8),(R (R Z7767 u34 34) u98 98),(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R u121 Z2532 121),Z3666⟩,⟨⟨Z648,Z6302,Z648,Z648⟩,(R u91 Z1425 91),Z2803,Z4200⟩,⟨⟨Z777,(R (R Z6995 u34 34) u98 98),Z777,Z777⟩,(R Z1654 u94 94),(R u57 (R u27 Z3003 27) 57),Z4508⟩,⟨⟨(R u68 Z1018 68),Z7304,(R u68 Z1018 68),(R u68 Z1018 68)⟩,(R u44 Z2227 44),Z3268,Z5076⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18385 ok18385)
