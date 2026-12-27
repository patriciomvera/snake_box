import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s30138 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16443416757) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 3342701) (lf 1335331) (lf 1335331)) (node (lf 103916399665309) (lf 8855301942174068244526) (lf 103916399665309) (lf 103916399665309)) (node (lf 105181121531399715324264476) (lf 129754184122416) (lf 105181121531399715324264476) (lf 105181121531399715324264476))) (node (node (lf 1269899) (lf 115457138711704186634747966) (lf 1269899) (lf 1269899)) (node (lf 12416524453) (lf 1080949681804935196) (lf 12416524453) (lf 12416524453)) (node (lf 141300197695665) (lf 9372081006510169096264) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345375905) (lf 1071960072789655566) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 14429708439) (lf 3162371) (lf 14429708439) (lf 14429708439)) (node (lf 7583703085) (lf 1116998270033264704) (lf 7583703085) (lf 7583703085)) (node (lf 1925259) (lf 17181335680) (lf 1925259) (lf 1925259)) (lf 8255283307)) (node (node (lf 103914654638229) (lf 3359035) (lf 103914654638229) (lf 103914654638229)) (node (lf 2023575) (lf 8265006121918684200988) (lf 2023575) (lf 2023575)) (node (lf 16443416725) (lf 17180917774) (lf 16443416725) (lf 16443416725)) (lf 70926084186193))) (node (node (node (lf 1335431) (lf 17249018041) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 3252619) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808194401697964) (lf 8265042163909842763828) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332690001951) (lf 130855172161606) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1225005489071439880) (lf 2105473) (lf 1225005489071439880) (lf 1225005489071439880)) (node (lf 1417261) (lf 1116979578335592478) (lf 1417261) (lf 1417261)) (node (lf 125358554284164) (lf 9372063005305799114848) (lf 125358554284164) (lf 125358554284164)) (node (lf 15906676963) (lf 8191147086930162090010) (lf 15906676963) (lf 15906676963))) (node (node (lf 101715631349909) (lf 3326223) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827497320616) (lf 1026938372113596502) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5436465167) (lf 9127149576) (lf 5436465167) (lf 5436465167)) (lf 68727060930605)) (node (node (lf 52231030431759) (lf 3211591) (lf 52231030431759) (lf 52231030431759)) (node (lf 16711622837) (lf 9371720695450234617886) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769431) (lf 103364428267546) (lf 66526963769431) (lf 66526963769431)) (lf 141303419363505))) (node (node (node (lf 1006706695) (lf 9372081034554964132026) (lf 1006706695) (lf 1006706695)) (node (lf 3154452519) (lf 3383707) (lf 3154452519) (lf 3154452519)) (node (lf 12953575599) (lf 9372026955618059157562) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918371161129118) (lf 140752253354076) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 46732801155093) (lf 70926889394241) (lf 46732801155093) (lf 46732801155093)) (node (lf 103365905588388) (lf 1116987274916986924) (lf 103365905588388) (lf 103365905588388)) (node (lf 44535120453641) (lf 12013748250) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911075) (lf 1062952873400696874) (lf 16040911075) (lf 16040911075))) (node (node (lf 50031738740763) (lf 3293467) (lf 50031738740763) (lf 50031738740763)) (node (lf 64325524299813) (lf 1144046255204073539) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510223437) (lf 5682263782215928414216) (lf 6510223437) (lf 6510223437)) (lf 9298226494919463764140)) (node (node (lf 35736342749213) (lf 3162451) (lf 35736342749213) (lf 35736342749213)) (node (lf 855787295844221082) (lf 7379481350381815316524) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 103972048137830297584173080) (lf 120957017227296) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 111830139851395718072385586))) (node (node (node (lf 1677795333) (lf 141304224719069) (lf 1677795333) (lf 1677795333)) (node (lf 31339370061861) (lf 1026904287253135384) (lf 31339370061861) (lf 31339370061861)) (node (lf 96718788228421268288241712) (lf 9371900862525073948744) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 53332555735073) (lf 1153006175592333326) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 7822230220957885309074) (lf 141304358772929) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 130853696299174) (lf 1026919680415924276) (lf 130853696299174) (lf 130853696299174)) (node (lf 745551) (lf 13960110160) (lf 745551) (lf 745551)) (node (lf 16711983305) (lf 1071965570348023878) (lf 16711983305) (lf 16711983305))) (node (node (lf 33537051025429) (lf 3244331) (lf 33537051025429) (lf 33537051025429)) (node (lf 466983) (lf 8855392002071987912728) (lf 466983) (lf 466983)) (node (lf 14430150867) (lf 9445732839631948070920) (lf 14430150867) (lf 14430150867)) (lf 140203907735783)) (node (node (lf 88521357631641) (lf 3293535) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738221977629) (lf 7896107278036934131756) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846151899) (lf 11811553322) (lf 16846151899) (lf 16846151899)) (lf 8121131109)))) (node (node (node (node (lf 286727) (lf 974935) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 3285391) (lf 1351717) (lf 1351717)) (node (lf 139100906021021) (lf 9150485876150976970798) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890928797) (lf 114361826410556) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 5301985295) (lf 141304358985951) (lf 5301985295) (lf 5301985295)) (node (lf 11879653513) (lf 756691608145297438) (lf 11879653513) (lf 11879653513)) (node (lf 9445602264933595545776) (lf 8855446079352376918102) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214430625952) (lf 120952453791758) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 48930482233365) (lf 3318163) (lf 48930482233365) (lf 48930482233365)) (node (lf 7583834161) (lf 1008916277022687304) (lf 7583834161) (lf 7583834161)) (node (lf 7315529805) (lf 135805658841102) (lf 7315529805) (lf 7315529805)) (lf 8255266859)) (node (node (lf 846764701413228692) (lf 3277117) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 3825639465) (lf 9298059818845317169180) (lf 3825639465) (lf 3825639465)) (node (lf 52232775721031) (lf 108861583835156) (lf 52232775721031) (lf 52232775721031)) (lf 13577380161132323242032))) (node (node (node (lf 729663413244969092) (lf 8389615707) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 99517413531813) (lf 3449251) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808193998979228) (lf 8265105214304626065460) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69825364418591) (lf 122059750096976) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1543675923) (lf 70927023841345) (lf 1543675923) (lf 1543675923)) (node (lf 33538124898341) (lf 1026913083346157608) (lf 33538124898341) (lf 33538124898341)) (node (lf 98531217821735768226848834) (lf 9372081028500401651824) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443613413) (lf 990879885126090784) (lf 16443613413) (lf 16443613413))) (node (node (lf 720660063086346376) (lf 3195157) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1080969475564863656) (lf 1117015862219309152) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 7449862223) (lf 114358336749576) (lf 7449862223) (lf 7449862223)) (lf 110016382146554406048989228)) (node (node (lf 88521357615255) (lf 3342663) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416524441) (lf 9371846796239801221150) (lf 12416524441) (lf 12416524441)) (node (lf 66526426882073) (lf 120956614574106) (lf 66526426882073) (lf 66526426882073)) (lf 16175177905))) (node (node (node (lf 4764852231) (lf 70926889492541) (lf 4764852231) (lf 4764852231)) (node (lf 6912532487) (lf 3277185) (lf 6912532487) (lf 6912532487)) (node (lf 12819325087) (lf 8855401031261475225664) (lf 12819325087) (lf 12819325087)) (node (lf 53332690051161) (lf 130857722298476) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 83418980840616371656237074) (lf 70926084087873) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1062952877965025444) (lf 864786795295408174) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1646791) (lf 12013830180) (lf 1646791) (lf 1646791)) (node (lf 15503777959) (lf 7674692308155511570480) (lf 15503777959) (lf 15503777959))) (node (node (lf 85232590957988797898440714) (lf 3490079) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916265447589) (lf 9297861658262689251352) (lf 103916265447589) (lf 103916265447589)) (node (lf 7584096337) (lf 9445426594857286320136) (lf 7584096337) (lf 7584096337)) (lf 69826572574827)) (node (node (lf 4362346527) (lf 3227993) (lf 4362346527) (lf 4362346527)) (node (lf 1126004372998078618) (lf 8855220876281263800364) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376104027) (lf 140748226822176) (lf 6376104027) (lf 6376104027)) (lf 2007251))) (node (node (node (lf 79791760605869319544422404) (lf 139104664527069) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10920724719606218145828) (lf 1143997877564981272) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 96718788228420168508112928) (lf 9150548940839411433544) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 70925010280481) (lf 990879885126008846) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 1237015) (lf 141304224686305) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 1026922978950807610) (lf 1450033) (lf 1450033)) (node (lf 876611) (lf 1466456) (lf 876611) (lf 876611)) (node (lf 16712081577) (lf 999913472794493008) (lf 16712081577) (lf 16712081577))) (node (node (lf 51129505521685) (lf 3457325) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515699) (lf 9371909843336049639448) (lf 1515699) (lf 1515699)) (node (lf 14430134419) (lf 10737680398) (lf 14430134419) (lf 14430134419)) (lf 9372026984762366017742)) (node (node (lf 123705863954585) (lf 3514795) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311901) (lf 9298059827641410191404) (lf 68723839311901) (lf 68723839311901)) (node (lf 1810525) (lf 720938) (lf 1810525) (lf 1810525)) (lf 8389566549)))) (node (node (node (node (lf 548899) (lf 2023639) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 3457393) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557073053) (lf 8855401021365870575662) (lf 106115557073053) (lf 106115557073053)) (node (lf 8265136760400524181660) (lf 129754989428796) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 5435940873) (lf 141304358756543) (lf 5435940873) (lf 5435940873)) (node (lf 32438613270563) (lf 837756401438113822) (lf 32438613270563) (lf 32438613270563)) (node (lf 9445602263833815416992) (lf 9150666042126304673878) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1876069) (lf 6936696429023057936404) (lf 1876069) (lf 1876069))) (node (node (lf 84628054144109948558278664) (lf 3383707) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 106114751783081) (lf 1144024265844047944) (lf 106114751783081) (lf 106114751783081)) (node (lf 15906513101) (lf 114361222496336) (lf 15906513101) (lf 15906513101)) (lf 16040943843)) (node (node (lf 990895282853224596) (lf 3375425) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 4362543129) (lf 8855446047466539712540) (lf 4362543129) (lf 4362543129)) (node (lf 1108007568553951382) (lf 122055723565076) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16175194349))) (node (node (node (lf 2483200005) (lf 16980599019) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 3187075) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 9298167918430513791028) (lf 4362592287) (lf 4362592287)) (node (lf 105785658228184424395685918) (lf 14764703832) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 82814444134824463330082835) (lf 70927023743073) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 59926672416805) (lf 837764098019508268) (lf 59926672416805) (lf 59926672416805)) (node (lf 127008023060679) (lf 9127780360) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876133) (lf 8191291205416773091360) (lf 1876133) (lf 1876133))) (node (node (lf 828750302635262088) (lf 3326229) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1482931) (lf 1080989264223535204) (lf 1482931) (lf 1482931)) (node (lf 14966989007) (lf 129751499767816) (lf 14966989007) (lf 14966989007)) (lf 139104127639781)) (node (node (lf 122608365609119) (lf 3260747) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064422427) (lf 9371909846634584522782) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426865737) (lf 140747824168986) (lf 66526426865737) (lf 66526426865737)) (lf 17248952529))) (node (node (node (lf 11208302727) (lf 114852675792889672658419772) (lf 11208302727) (lf 11208302727)) (node (lf 11745419427) (lf 711652313336627224) (lf 11745419427) (lf 11745419427)) (node (lf 17114325151) (lf 9371954901322555981888) (lf 17114325151) (lf 17114325151)) (node (lf 53332690018385) (lf 891794094777597966) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 117108257235091) (lf 141304359002353) (lf 117108257235091) (lf 117108257235091)) (node (lf 61026184060943) (lf 1026916381881040942) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512009) (lf 11811577904) (lf 13490512009) (lf 13490512009)) (node (lf 15504023721) (lf 999895880608448560) (lf 15504023721) (lf 15504023721))) (node (node (lf 8043492070650799079562) (lf 3309861) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 134702859460773) (lf 9297933715856727310360) (lf 134702859460773) (lf 134702859460773)) (node (lf 8855446076609906966728) (lf 9445471630853560107016) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 69826438324327)) (node (node (lf 35736342732825) (lf 3195229) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738222026781) (lf 8264952087519248678956) (lf 35738222026781) (lf 35738222026781)) (node (lf 6376087579) (lf 108862657576996) (lf 6376087579) (lf 6376087579)) (lf 2056403))) (node (node (node (lf 900812293645844612) (lf 9445872513900345131228) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11342766245) (lf 783712106397941788) (lf 11342766245) (lf 11342766245)) (node (lf 141300197744817) (lf 9298167929425630068808) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490653) (lf 130849266024462) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 5838725143) (lf 141303956250817) (lf 5838725143) (lf 5838725143)) (node (lf 3288719401) (lf 1144016569262653498) (lf 3288719401) (lf 3288719401)) (node (lf 1794253) (lf 14764925020) (lf 1794253) (lf 1794253)) (node (lf 1117024664420122792) (lf 9445723872015111913552) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 10478164998020239958042) (lf 3424565) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2023609) (lf 9372026936926361485336) (lf 2023609) (lf 2023609)) (node (lf 64327672078421) (lf 12616957966) (lf 64327672078421) (lf 64327672078421)) (lf 9372026984762097385646)) (node (node (lf 123708011454621) (lf 3359079) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714830349899919622172) (lf 9371909854331165917228) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 68725987057741) (lf 15972810794) (lf 68725987057741) (lf 68725987057741)) (lf 16712114405)))) (node (node (node (node (lf 1204357) (lf 13872496543863466033208) (lf 1204357) (lf 1204357)) (node (lf 55528894275589) (lf 3391859) (lf 55528894275589) (lf 55528894275589)) (node (lf 139100905971885) (lf 9298239972726016966702) (lf 139100905971885) (lf 139100905971885)) (node (lf 9298167940976408625308) (lf 13288276038) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 3288604681) (lf 9445881521099734106302) (lf 3288604681) (lf 3288604681)) (node (lf 90068884478223274941366282) (lf 963857191004717086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15369674953) (lf 9150666047623862812768) (lf 15369674953) (lf 15369674953)) (node (lf 13134604257418382426148) (lf 6936696432321592819738) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 88520954929301) (lf 3326217) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030833321) (lf 1117009265149542484) (lf 132503030833321) (lf 132503030833321)) (node (lf 1695823) (lf 81372987424776) (lf 1695823) (lf 1695823)) (lf 68726792478821)) (node (node (lf 52229017165839) (lf 3506497) (lf 52229017165839) (lf 52229017165839)) (node (lf 8120639513) (lf 6420241643651337650206) (lf 8120639513) (lf 8120639513)) (node (lf 53332287348821) (lf 87971265249306) (lf 53332287348821) (lf 53332287348821)) (lf 17248952559))) (node (node (node (lf 11074183301) (lf 17114816731) (lf 11074183301) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 3416479) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341883) (lf 9371846811632964010042) (lf 8523341883) (lf 8523341883)) (node (lf 140202699579551) (lf 17180917848) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 10403111059) (lf 70926889590881) (lf 10403111059) (lf 10403111059)) (node (lf 11068532865974057410596) (lf 1008900883859898412) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1035945575462789254) (lf 1466382) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 61029808365639) (lf 8191291207615796346916) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 50029859676187) (lf 3162395) (lf 50029859676187) (lf 50029859676187)) (node (lf 1482805) (lf 1117024658312331376) (lf 1482805) (lf 1482805)) (node (lf 16040845519) (lf 693629111150690312) (lf 16040845519) (lf 16040845519)) (lf 9298240007368016167116)) (node (node (lf 999903581619609750) (lf 3211601) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 94905178124557991190806554) (lf 8265105207707556298792) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287234073) (lf 103364830920736) (lf 53332287234073) (lf 53332287234073)) (lf 9445818464107209818288))) (node (node (node (lf 891803995751907463) (lf 141304224768221) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 15503515783) (lf 864774700667502616) (lf 15503515783) (lf 15503515783)) (node (lf 35738221944865) (lf 9298276011418640646208) (lf 35738221944865) (lf 35738221944865)) (node (lf 53332555800657) (lf 846761396367736846) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 117110136316053) (lf 141304358969569) (lf 117110136316053) (lf 117110136316053)) (node (lf 131403519221927) (lf 1135002772938129454) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027399305) (lf 12617932860) (lf 14027399305) (lf 14027399305)) (node (lf 16711999657) (lf 8781650074967428808752) (lf 16711999657) (lf 16711999657))) (node (node (lf 1286173) (lf 3424553) (lf 1286173) (lf 1286173)) (node (lf 9002857885867424759956) (lf 8265042148516679974936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1080987069898670280) (lf 8781442887394336833544) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 110621361578709332567834702)) (node (node (lf 4362346521) (lf 3342685) (lf 4362346521) (lf 4362346521)) (node (lf 68723570860085) (lf 7379562415175108132908) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853203) (lf 122056797306916) (lf 14832853203) (lf 14832853203)) (lf 1728691))) (node (node (node (lf 1138699) (lf 9335178535360133824700) (lf 1138699) (lf 1138699)) (node (lf 101716705222821) (lf 954848892238331932) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115557105825) (lf 9150666034429723279432) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345490593) (lf 990888681219162126) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 14429659287) (lf 9482770506747171569856) (lf 14429659287) (lf 14429659287)) (node (lf 35737416605737) (lf 1008911878976176192) (lf 35737416605737) (lf 35737416605737)) (node (lf 1925327) (lf 15839158380) (lf 1925327) (lf 1925327)) (node (lf 1117024664285675688) (lf 999920069864292440) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 121506840682651) (lf 3424567) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564839) (lf 8855211860285916020764) (lf 1564839) (lf 1564839)) (node (lf 14295916693) (lf 14764703758) (lf 14295916693) (lf 14295916693)) (lf 62129856946225)) (node (node (lf 8265006124671624773784) (lf 3195245) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557187757) (lf 9150666019036560490540) (lf 106115557187757) (lf 106115557187757)) (node (lf 105180088500219139439820828) (lf 114361021104176) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 16980549845))))) (node (node (node (node (node (lf 286725) (lf 991351) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 3162479) (lf 2885984291) (lf 2885984291)) (node (lf 139100906021045) (lf 7896107279136445759534) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890978005) (lf 130853695766576) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 3154239495) (lf 115457138711704186634616894) (lf 3154239495) (lf 3154239495)) (node (lf 11342749833) (lf 1116978478823964700) (lf 11342749833) (lf 11342749833)) (node (lf 141300197695649) (lf 8855401042256591503444) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564942032) (lf 1153024867290284046) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 14429642887) (lf 3195139) (lf 14429642887) (lf 14429642887)) (node (lf 4362477609) (lf 1135012668542779456) (lf 4362477609) (lf 4362477609)) (node (lf 1053962173398220938) (lf 17181892736) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 7315742763)) (node (node (lf 121506840682645) (lf 3440955) (lf 121506840682645) (lf 121506840682645)) (node (lf 9076653869361316282518) (lf 8855301932278463594524) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1098999269653364884) (lf 87970862596116) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 70926084186161))) (node (node (node (lf 1204363) (lf 1153058410315284664) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044227608580) (lf 3375481) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9298023808194401697948) (lf 8855337974269622157364) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332689936415) (lf 140750776959046) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 1225023082331373582) (lf 70927023841401) (lf 1225023082331373582) (lf 1225023082331373582)) (node (lf 26941055131685) (lf 1134993976845107230) (lf 26941055131685) (lf 26941055131685)) (node (lf 125358554316932) (lf 9372081019704308629600) (lf 125358554316932) (lf 125358554316932)) (node (lf 1876195) (lf 8781541976481743814682) (lf 1876195) (lf 1876195))) (node (node (lf 101715094446217) (lf 3457297) (lf 101715094446217) (lf 101715094446217)) (node (lf 1080961229026328744) (lf 1080981565829988363) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6375989319) (lf 96766150443016) (lf 6375989319) (lf 6375989319)) (lf 68726792429613)) (node (node (lf 86440483642843358226989070) (lf 3227975) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12953526441) (lf 7896107270340352737310) (lf 12953526441) (lf 12953526441)) (node (lf 53332287348761) (lf 108861986488346) (lf 53332287348761) (lf 53332287348761)) (lf 132507191877809))) (node (node (node (lf 4764803079) (lf 2072701) (lf 4764803079) (lf 4764803079)) (node (lf 6912548903) (lf 3408255) (lf 6912548903) (lf 6912548903)) (node (lf 12953575583) (lf 8265042170506912530496) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918370892693662) (lf 129757271130206) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 46732801187861) (lf 70926621089889) (lf 46732801187861) (lf 46732801187861)) (node (lf 129754184655012) (lf 1135001673426501676) (lf 129754184655012) (lf 129754184655012)) (node (lf 48933166964745) (lf 16577151002) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007367) (lf 1062958370958917674) (lf 15504007367) (lf 15504007367))) (node (node (lf 85231410240267290920763402) (lf 3326235) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 64324987297813) (lf 1135043454868357240) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965261) (lf 6493920521460625080328) (lf 7583965261) (lf 7583965261)) (lf 9298240007367613317292)) (node (node (lf 2214846489) (lf 3342675) (lf 2214846489) (lf 2214846489)) (node (lf 1126004373065261234) (lf 7895990184446622285868) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 103972048137830297584074776) (lf 122056528871456) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2023669))) (node (node (node (lf 2751668233) (lf 141304224653533) (lf 2751668233) (lf 2751668233)) (node (lf 26940786647049) (lf 1080947482781679640) (lf 26940786647049) (lf 26940786647049)) (node (lf 96718788228421268288241696) (lf 8265105225299742343240) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 70925010313249) (lf 738678302235164686) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 7822230218758660702340) (lf 141304224751857) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 130854635831471) (lf 1135006071473012788) (lf 130854635831471) (lf 130854635831471)) (node (lf 876623) (lf 13959618640) (lf 876623) (lf 876623)) (node (lf 16711983273) (lf 8781641079862801956934) (lf 16711983273) (lf 16711983273))) (node (node (lf 51129237069845) (lf 3260715) (lf 51129237069845) (lf 51129237069845)) (node (lf 466967) (lf 8265105198911463276568) (lf 466967) (lf 466967)) (node (lf 14698586323) (lf 9445804897225986129928) (lf 14698586323) (lf 14698586323)) (lf 140203907735727)) (node (node (lf 106113677910173) (lf 3318163) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311925) (lf 8265042159511796252716) (lf 68723839311925) (lf 68723839311925)) (node (lf 14967070875) (lf 12616957994) (lf 14967070875) (lf 14967070875)) (lf 8121131093)))) (node (node (node (node (lf 548871) (lf 2040055) (lf 548871) (lf 548871)) (node (lf 29139809902627) (lf 3309935) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557138605) (lf 9371846805035894243374) (lf 106115557138605) (lf 106115557138605)) (node (lf 139103322218653) (lf 12617187388) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 81605370723245044522893318) (lf 141304358985919) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12416524425) (lf 774706006654812190) (lf 12416524425) (lf 12416524425)) (node (lf 9445602264933595545760) (lf 9150593984532266614870) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913040483) (lf 122052099637262) (lf 6913040483) (lf 6913040483))) (node (node (lf 48929945329673) (lf 3326211) (lf 48929945329673) (lf 48929945329673)) (node (lf 97318524526761) (lf 1026930675532202056) (lf 97318524526761) (lf 97318524526761)) (node (lf 7315628109) (lf 1153057305031344160) (lf 7315628109) (lf 7315628109)) (lf 16040960235)) (node (node (lf 990879889489084564) (lf 3309885) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 3825639449) (lf 9371846795140289593372) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 114359142055956) (lf 122609976631495) (lf 122609976631495)) (lf 111225898279995991998988336))) (node (node (node (lf 1089541) (lf 8389615675) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 3473785) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 8855401024664405458996) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664186958) (lf 129756331606096) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 1812111379) (lf 70927023808625) (lf 1812111379) (lf 1812111379)) (node (lf 59926403964965) (lf 1134999474403246120) (lf 59926403964965) (lf 59926403964965)) (node (lf 98530627489893313900199942) (lf 9372081032898448162936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941733) (lf 7674638256163890004000) (lf 1941733) (lf 1941733))) (node (node (lf 828750302635278484) (lf 3227925) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 434227) (lf 1135030260728823904) (lf 434227) (lf 434227)) (node (lf 6375989263) (lf 9127526408) (lf 6375989263) (lf 6375989263)) (lf 110016824881924623630434348)) (node (node (lf 105014166282395) (lf 3162443) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622825) (lf 8265105202209998159902) (lf 16711622825) (lf 16711622825)) (node (lf 53332287332425) (lf 122056126218266) (lf 53332287332425) (lf 53332287332425)) (lf 141303419347153))) (node (node (node (lf 4764917767) (lf 70926889361469) (lf 4764917767) (lf 4764917767)) (node (lf 11342766243) (lf 3309953) (lf 11342766243) (lf 11342766243)) (node (lf 17114325179) (lf 8855446067257749012544) (lf 17114325179) (lf 17114325179)) (node (lf 53332690051153) (lf 140753327095916) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 83418980840614172431630340) (lf 116061638510497148659695712) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1433647) (lf 864786790463569966) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 16577232932) (lf 13490512009) (lf 13490512009)) (node (lf 9076870067985174806694) (lf 936845485422542896) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 85232590957989897410068490) (lf 3178789) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103916265447573) (lf 6420178589958019465240) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553901350691461298487368) (lf 720650709988802568) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 69826572574823)) (node (node (lf 6509830175) (lf 3277145) (lf 6509830175) (lf 6509830175)) (node (lf 1548349) (lf 9297942734051098345516) (lf 1548349) (lf 1548349)) (node (lf 6241869907) (lf 11006197796) (lf 6241869907) (lf 6241869907)) (lf 2007219))) (node (node (node (lf 110512261243017) (lf 139104664527037) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724719606218145800) (lf 711654512359882780) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115691421873) (lf 9371909869724328706120) (lf 106115691421873) (lf 106115691421873)) (node (lf 106390194929471084095471648) (lf 1153009474127265806) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 2080579607) (lf 141304224686273) (lf 2080579607) (lf 2080579607)) (node (lf 35737416622125) (lf 1080966174479351866) (lf 35737416622125) (lf 35737416622125)) (node (lf 876635) (lf 974936) (lf 876635) (lf 876635)) (node (lf 16174882985) (lf 1071971067906162768) (lf 16174882985) (lf 16174882985))) (node (node (lf 51131384602653) (lf 3440943) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564857) (lf 9150593950447406153752) (lf 1564857) (lf 1564857)) (node (lf 981902380739747986) (lf 11006148622) (lf 981902380739747986) (lf 981902380739747986)) (lf 9372026984762366017710)) (node (node (lf 123708011454623) (lf 3391845) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570810909) (lf 9371846803936382615596) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057755) (lf 14764703786) (lf 68725987057755) (lf 68725987057755)) (lf 8389566517)))) (node (node (node (node (lf 77978150488493595035746308) (lf 2039929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 3482023) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472877) (lf 8855446057362144362542) (lf 139101174472877) (lf 139101174472877)) (node (lf 9298167940976811344028) (lf 130854501072956) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 3288604687) (lf 140204578824415) (lf 3288604687) (lf 3288604687)) (node (lf 58827831877675) (lf 864777999202385950) (lf 58827831877675) (lf 58827831877675)) (node (lf 581699) (lf 9298239994716249522262) (lf 581699) (lf 581699)) (node (lf 59930162520101) (lf 7674638249566820237332) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 84628054252200188107210772) (lf 3211529) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132503030849705) (lf 1144024264971190339) (lf 132503030849705) (lf 132503030849705)) (node (lf 1810637) (lf 135803645395024) (lf 1810637) (lf 1810637)) (lf 16846282987)) (node (node (lf 1302559) (lf 3408193) (lf 1302559) (lf 1302559)) (node (lf 8120705081) (lf 9150593952646429409308) (lf 8120705081) (lf 8120705081)) (node (lf 1108003719927611542) (lf 129752305074196) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141303419363565))) (node (node (node (lf 10000343173) (lf 16980599003) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 3219847) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523358271) (lf 9371954894725486215220) (lf 8523358271) (lf 8523358271)) (node (lf 140202833862871) (lf 14898937944) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 10134659219) (lf 70927023743041) (lf 10134659219) (lf 10134659219)) (node (lf 59927477755949) (lf 864785695783780396) (lf 59927477755949) (lf 59927477755949)) (node (lf 1035945575865450695) (lf 16577003528) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15906676901) (lf 1153009474127724576) (lf 15906676901) (lf 15906676901))) (node (node (lf 1269787) (lf 3375385) (lf 1269787) (lf 1269787)) (node (lf 1532083) (lf 1117018061242564708) (lf 1532083) (lf 1532083)) (node (lf 16040730831) (lf 130851011411976) (lf 16040730831) (lf 16040730831)) (lf 132507057823917)) (node (node (lf 855771900802187414) (lf 3293515) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 94902964506261946789871642) (lf 9298239963929923944478) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 48933972287513) (lf 90170691190816) (lf 48933972287513) (lf 48933972287513)) (lf 17248952497))) (node (node (node (lf 13355786375) (lf 114852675792889672658288700) (lf 13355786375) (lf 13355786375)) (node (lf 15503515811) (lf 774702708119928856) (lf 15503515811) (lf 15503515811)) (node (lf 9371810785588751483038) (lf 9150666030031676768320) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 70925010329689) (lf 1071938082556772366) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 117110136283283) (lf 141304359002337) (lf 117110136283283) (lf 117110136283283)) (node (lf 25841409253391) (lf 1035923581135798318) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712329) (lf 12013928496) (lf 1712329) (lf 1712329)) (node (lf 16712081639) (lf 1071953475720118320) (lf 16712081639) (lf 16712081639))) (node (node (lf 8043618172539944263818) (lf 3326245) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 134702859460757) (lf 7379508360984463310872) (lf 134702859460757) (lf 134702859460757)) (node (lf 1008921229322191048) (lf 792708304429465608) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 69826438324271)) (node (node (lf 4362346525) (lf 3244381) (lf 4362346525) (lf 4362346525)) (node (lf 68723839311931) (lf 8855247897879028072492) (lf 68723839311931) (lf 68723839311931)) (node (lf 6107586587) (lf 114360215797796) (lf 6107586587) (lf 6107586587)) (lf 2056371))) (node (node (node (lf 7379454317793297612932) (lf 9445872513900345131196) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121824393) (lf 810733704162213916) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197744801) (lf 9371954905720602493000) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025212065) (lf 140746078633998) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 10268893331) (lf 141303956119745) (lf 10268893331) (lf 10268893331)) (node (lf 62125695688745) (lf 900825487919087680) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925325) (lf 16577691740) (lf 1925325) (lf 1925325)) (node (lf 1080990369708572840) (lf 8781650092559614853200) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10478164998020239958036) (lf 3473717) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1564851) (lf 8855148809891132719132) (lf 1564851) (lf 1564851)) (node (lf 51133264076821) (lf 13288128526) (lf 51133264076821) (lf 51133264076821)) (lf 1974385)) (node (node (lf 123708011454617) (lf 3408231) (lf 123708011454617) (lf 123708011454617)) (node (lf 95509714816837451367415836) (lf 8855446056262632734764) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 68725987057693) (lf 17180917802) (lf 68725987057693) (lf 68725987057693)) (lf 16712114389)))) (node (node (node (node (lf 1335429) (lf 13872528070710259286072) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 3424627) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100905971869) (lf 9372026949020989390894) (lf 139100905971869) (lf 139100905971869)) (node (lf 1826911) (lf 120959567364166) (lf 1826911) (lf 1826911))) (node (node (lf 5436088329) (lf 9445881521099733975230) (lf 5436088329) (lf 5436088329)) (node (lf 90068884532267570048622602) (lf 1008893187278503966) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 125358554317000) (lf 9298240000213807661152) (lf 125358554317000) (lf 125358554317000)) (node (lf 1603340847750594596) (lf 9445453626350655242266) (lf 1603340847750594596) (lf 1603340847750594596))) (node (node (lf 84122774184073) (lf 3162383) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607917) (lf 1135023663659057236) (lf 132504104607917) (lf 132504104607917)) (node (lf 5436465223) (lf 84671522357256) (lf 5436465223) (lf 5436465223)) (lf 68727060930661)) (node (node (lf 17044242358287) (lf 3522881) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953526453) (lf 7895981169550786134046) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603593) (lf 90170288537626) (lf 48934106603593) (lf 48934106603593)) (lf 16175194321))) (node (node (node (lf 1220741) (lf 17114816699) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 3441021) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 8265105217603160948794) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918371161194702) (lf 122060555403356) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 14161240211) (lf 70926889590849) (lf 14161240211) (lf 14161240211)) (node (lf 103915728511141) (lf 1026915282369413164) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035945575865442438) (lf 974862) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13208400242012121219142) (lf 8781587017975575740452) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 32437539397651) (lf 3195163) (lf 32437539397651) (lf 32437539397651)) (node (lf 31339638464533) (lf 1135039056821846128) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071978771065200838) (lf 738665108095483912) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 9298240007368016167084)) (node (node (lf 999903581552459926) (lf 3244369) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105016045559963) (lf 9371954888128416448552) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769369) (lf 108862389141536) (lf 66526963769369) (lf 66526963769369)) (lf 1007733))) (node (node (node (lf 1122313) (lf 139105067180253) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 900803493190197272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 70922862567473) (lf 9372062987713613070400) (lf 70922862567473) (lf 70922862567473)) (node (lf 70925010313305) (lf 891797393312530446) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 117110136348821) (lf 141304358969537) (lf 117110136348821) (lf 117110136348821)) (node (lf 131404458762415) (lf 1144009972192886830) (lf 131404458762415) (lf 131404458762415)) (node (lf 647245) (lf 13289021510) (lf 647245) (lf 647245)) (node (lf 16712081637) (lf 9445732868219250393148) (lf 16712081637) (lf 16712081637))) (node (node (lf 18143888236565) (lf 3457321) (lf 18143888236565) (lf 18143888236565)) (node (lf 9002839869819446395028) (lf 8855337958876459368472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898653896) (lf 8781541966586139164680) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 110620845065368920025317422)) (node (node (lf 6509830169) (lf 3162463) (lf 6509830169) (lf 6509830169)) (node (lf 68723570860077) (lf 7896071249239915102252) (lf 68723570860077) (lf 68723570860077)) (node (lf 16846135515) (lf 129753378816036) (lf 16846135515) (lf 16846135515)) (lf 9224480056518695862450))) (node (node (node (lf 122891) (lf 9445872510601273245884) (lf 122891) (lf 122891)) (node (lf 97318121808009) (lf 963856091493089308) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197728433) (lf 9298239987019668127816) (lf 141300197728433) (lf 141300197728433)) (node (lf 141302345474257) (lf 999895880608120846) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10671546515) (lf 9482770506746634698944) (lf 10671546515) (lf 10671546515)) (node (lf 3288703017) (lf 1026926277485690944) (lf 3288703017) (lf 3288703017)) (node (lf 1695883) (lf 16577822828) (lf 1695883) (lf 1695883)) (node (lf 1925227) (lf 1153042459476590680) (lf 1925227) (lf 1925227))) (node (node (lf 103914386186389) (lf 3473719) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564823) (lf 8855220867485170778140) (lf 1564823) (lf 1564823)) (node (lf 16443482325) (lf 14898937870) (lf 16443482325) (lf 16443482325)) (lf 70926084202577)) (node (node (lf 1008911880453079196) (lf 3244397) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557187741) (lf 9298239971626505338924) (lf 106115557187741) (lf 106115557187741)) (node (lf 105181121531399715726983196) (lf 11811881008) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 16980549813))))) (node (node (node (node (node (lf 90119) (lf 1040503) (lf 90119) (lf 90119)) (node (lf 11208532131) (lf 3211631) (lf 11208532131) (lf 11208532131)) (node (lf 103916399599773) (lf 8265042160611307880494) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709890928845) (lf 140749300564016) (lf 123709890928845) (lf 123709890928845))) (node (node (lf 3154370575) (lf 115457138711701987074490430) (lf 3154370575) (lf 3154370575)) (node (lf 101716705222793) (lf 1134992877333479452) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197630113) (lf 9150666041026793046100) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564941984) (lf 108857557303310) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1253401) (lf 3227907) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 1144019867797536832) (lf 62126769446953) (lf 62126769446953)) (node (lf 1679437) (lf 12012830734) (lf 1679437) (lf 1679437)) (lf 7449960491)) (node (node (lf 121508719763613) (lf 3522875) (lf 121508719763613) (lf 121508719763613)) (node (lf 1515577) (lf 9150449837458353291292) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 90169885884436) (lf 1761367) (lf 1761367)) (lf 62129722499121))) (node (node (node (lf 1335435) (lf 2056315) (lf 1335435) (lf 1335435)) (node (lf 99517145063587) (lf 3408249) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808194401632412) (lf 9298059832039456702516) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 69825498701855) (lf 13959364688) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1225023082331373576) (lf 70927023841393) (lf 1225023082331373576) (lf 1225023082331373576)) (node (lf 33538393350187) (lf 1144001176099864606) (lf 33538393350187) (lf 33538393350187)) (node (lf 1630279) (lf 9298276037806919712880) (lf 1630279) (lf 1630279)) (node (lf 15369789605) (lf 9445669799132769419290) (lf 15369789605) (lf 15369789605))) (node (node (lf 101715631349897) (lf 3490067) (lf 101715631349897) (lf 101715631349897)) (node (lf 1080969475564880044) (lf 1026943869671735392) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7449731143) (lf 103363220307976) (lf 7449731143) (lf 7449731143)) (lf 110016824881924623630630988)) (node (node (lf 86441664369572614550798358) (lf 3260743) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953526425) (lf 8265042151815214858270) (lf 12953526425) (lf 12953526425)) (node (lf 66526426882121) (lf 114359544709146) (lf 66526426882121) (lf 66526426882121)) (lf 17248952557))) (node (node (node (lf 1543626759) (lf 68727732019293) (lf 1543626759) (lf 1543626759)) (node (lf 6912532515) (lf 3441023) (lf 6912532515) (lf 6912532515)) (node (lf 17114341567) (lf 8855337980866691924032) (lf 17114341567) (lf 17114341567)) (node (lf 9371950412022486253726) (lf 130856782774366) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 83417800140907063963435012) (lf 70926621089857) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 129754989985965) (lf 1144008872681259052) (lf 129754989985965) (lf 129754989985965)) (node (lf 48933703852041) (lf 12013797408) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911047) (lf 114355115524138) (lf 16040911047) (lf 16040911047))) (node (node (lf 85232590831888008332066826) (lf 3391773) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93091568025198314593337380) (lf 1144050654123114616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223433) (lf 8191020976244990836744) (lf 6510223433) (lf 6510223433)) (lf 1957999)) (node (node (lf 35736342749209) (lf 3178841) (lf 35736342749209) (lf 35736342749209)) (node (lf 9224227824150620029082) (lf 8264925065921484406828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103972048137830297449857048) (lf 129753110380576) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 2056437))) (node (node (node (lf 4899151881) (lf 141304224653501) (lf 4899151881) (lf 4899151881)) (node (lf 31338833158153) (lf 1116976279800709144) (lf 31338833158153) (lf 31338833158153)) (node (lf 96718788228421268288176160) (lf 8412679177889687191624) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 70925010280529) (lf 87963749056526) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 7822230220957683957892) (lf 141304224751841) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1071961176731410598) (lf 864793392365174842) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 647179) (lf 16577593424) (lf 647179) (lf 647179)) (node (lf 15369576617) (lf 8781650087062056714310) (lf 15369576617) (lf 15369576617))) (node (node (lf 51131384569883) (lf 3309867) (lf 51131384569883) (lf 51131384569883)) (node (lf 516119) (lf 8855401009271242670104) (lf 516119) (lf 516119)) (node (lf 14295916691) (lf 9932275726) (lf 14295916691) (lf 14295916691)) (lf 140203773452463)) (node (node (lf 123705863954589) (lf 3342687) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738221912093) (lf 8855337969871575646252) (lf 35738221912093) (lf 35738221912093)) (node (lf 14698569883) (lf 13288128554) (lf 14698569883) (lf 14698569883)) (lf 8121131061)))) (node (node (node (node (lf 286739) (lf 2089207) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 3342703) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557138589) (lf 8855392014166615818286) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103053717661) (lf 120958896275516) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 2214715401) (lf 141304358887647) (lf 2214715401) (lf 2214715401)) (node (lf 6789194545579406164104) (lf 783713205909569566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933595480224) (lf 9371954913417183887446) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504023779) (lf 999920069864292366) (lf 15504023779) (lf 15504023779))) (node (node (lf 48930482233353) (lf 3514795) (lf 48930482233353) (lf 48930482233353)) (node (lf 106114751783085) (lf 1080973869248479299) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712333) (lf 130853897093162) (lf 1712333) (lf 1712333)) (lf 15906726115)) (node (node (lf 990895282853224602) (lf 3326269) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8120639541) (lf 8265105201110486532124) (lf 8120639541) (lf 8120639541)) (node (lf 122609976533143) (lf 9932832788) (lf 122609976533143) (lf 122609976533143)) (lf 13577380161132323012656))) (node (node (node (lf 1409359877) (lf 8523833403) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063557) (lf 3506553) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592315) (lf 8855446060660679245876) (lf 4362592315) (lf 4362592315)) (node (lf 105784551419033653416149022) (lf 130855843250256) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 5570207763) (lf 70927023808609) (lf 5570207763) (lf 5570207763)) (node (lf 59927477723179) (lf 783720902490964012) (lf 59927477723179) (lf 59927477723179)) (node (lf 98531217785703672605851654) (lf 9127223304) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 8781496943784004911136) (lf 15906676901) (lf 15906676901))) (node (node (lf 828746454143238280) (lf 3277077) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 483379) (lf 1144037459983581280) (lf 483379) (lf 483379)) (node (lf 7449731087) (lf 120955406614536) (lf 7449731087) (lf 7449731087)) (lf 110016824868412175078228012)) (node (node (lf 122606352326811) (lf 3195211) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711622809) (lf 8486466131094915432478) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769429) (lf 129752707727386) (lf 66526963769429) (lf 66526963769429)) (lf 141303419347121))) (node (node (node (lf 4765048839) (lf 68727329366109) (lf 4765048839) (lf 4765048839)) (node (lf 11745435815) (lf 125353654517827) (lf 11745435815) (lf 11745435815)) (node (lf 12819226783) (lf 9150593972437638709312) (lf 12819226783) (lf 12819226783)) (node (lf 70925010329693) (lf 140753461313646) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 83418980840616371454885892) (lf 116061638510497148122693696) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 26941189349391) (lf 900815587818102830) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027399367) (lf 1466410) (lf 14027399367) (lf 14027399367)) (node (lf 16175128805) (lf 8191291214212866113584) (lf 16175128805) (lf 16175128805))) (node (node (lf 102815008792731) (lf 3195173) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973625493) (lf 8264852997332330070040) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353743) (lf 6936696422425988169736) (lf 132506252353743) (lf 132506252353743)) (lf 62129856897071)) (node (node (lf 53330676293663) (lf 3490139) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026805) (lf 7379508371979579588652) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255152219) (lf 96768029491236) (lf 8255152219) (lf 8255152219)) (lf 2056439))) (node (node (node (lf 756688309476966532) (lf 139104664395965) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318121824421) (lf 756690508633669660) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691421857) (lf 8855446071655795523656) (lf 106115691421857) (lf 106115691421857)) (node (lf 106390194929469984315408416) (lf 1071946878649925646) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 5838675991) (lf 141304224555201) (lf 5838675991) (lf 5838675991)) (node (lf 3288719405) (lf 1116994971498381370) (lf 3288719405) (lf 3288719405)) (node (lf 99740291233317385855844362) (lf 2023512) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 16711753897) (lf 1153035862406791248) (lf 16711753897) (lf 16711753897))) (node (node (lf 51131384569877) (lf 3375413) (lf 51131384569877) (lf 51131384569877)) (node (lf 1515687) (lf 9371954879332323426328) (lf 1515687) (lf 1515687)) (node (lf 1744981) (lf 344078) (lf 1744981) (lf 1744981)) (lf 8855513644349823500462)) (node (node (lf 106113677893785) (lf 3424613) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570745373) (lf 8265105209906579554348) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057749) (lf 14898937898) (lf 68725987057749) (lf 68725987057749)) (lf 7852564533)))) (node (node (node (node (lf 1106053) (lf 13872528070710259515448) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 3539313) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472861) (lf 9371954891426951331886) (lf 139101174472861) (lf 139101174472861)) (node (lf 9298167940976811278492) (lf 140750105870396) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 5436088335) (lf 140203773386943) (lf 5436088335) (lf 5436088335)) (node (lf 32438747488291) (lf 900806796221415454) (lf 32438747488291) (lf 32438747488291)) (node (lf 680003) (lf 9372026971011221946454) (lf 680003) (lf 680003)) (node (lf 64328745918501) (lf 8781541973183208931348) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 84628054252200188107210760) (lf 3227913) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607919) (lf 1008922874092453972) (lf 132504104607919) (lf 132504104607919)) (node (lf 1941709) (lf 1062963873282097232) (lf 1941709) (lf 1941709)) (lf 1941613)) (node (node (lf 18144022454287) (lf 3440961) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825541145) (lf 9150666010240467468316) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568553853078) (lf 130851816718356) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 132507192107217))) (node (node (node (lf 11074084997) (lf 16980598971) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 3375485) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341807) (lf 9372026952319524274228) (lf 4228341807) (lf 4228341807)) (node (lf 123710025162911) (lf 15838576728) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 10403094675) (lf 70927023611969) (lf 10403094675) (lf 10403094675)) (node (lf 59927477723173) (lf 954857688331354156) (lf 59927477723173) (lf 59927477723173)) (node (lf 963883583378350214) (lf 98415417606152) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16443547813) (lf 8781641058972081029152) (lf 16443547813) (lf 16443547813))) (node (node (lf 17044376608787) (lf 3424537) (lf 17044376608787) (lf 17044376608787)) (node (lf 1466531) (lf 1135032459752079460) (lf 1466531) (lf 1466531)) (node (lf 14966972615) (lf 140746616209416) (lf 14966972615) (lf 14966972615)) (lf 139104396091565)) (node (node (lf 999887088878043286) (lf 3342667) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 94905178124558541550665770) (lf 8855337967672552390696) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426865689) (lf 10737762336) (lf 66526426865689) (lf 66526426865689)) (lf 16174948529))) (node (node (node (lf 13355901063) (lf 114852675792889672121417788) (lf 13355901063) (lf 13355901063)) (node (lf 11745419399) (lf 783709907374686232) (lf 11745419399) (lf 11745419399)) (node (lf 1581121) (lf 9298239982621621616704) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 720660604922314766) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 99516339658901) (lf 141304359002305) (lf 99516339658901) (lf 99516339658901)) (node (lf 61026049810447) (lf 1080959575597277230) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027399305) (lf 11812134960) (lf 14027399305) (lf 14027399305)) (node (lf 16175128745) (lf 8707854091473201627184) (lf 16175128745) (lf 16175128745))) (node (node (lf 8043618171440365453450) (lf 3375401) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6936804533563976614036) (lf 8264952076524132401176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1080978823360118984) (lf 1152996279987814408) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 69826438291503)) (node (node (lf 6509830173) (lf 3277149) (lf 6509830173) (lf 6509830173)) (node (lf 33539064504365) (lf 9150395803058917769260) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825608357357961242) (lf 11006574628) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1859795))) (node (node (node (lf 900812294652502150) (lf 9445872513900345000124) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879653543) (lf 837755301926486044) (lf 11879653543) (lf 11879653543)) (node (lf 106115557171377) (lf 9371972920119112007752) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490641) (lf 891809487940616206) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10671562903) (lf 141303419248833) (lf 10671562903) (lf 10671562903)) (node (lf 4362477615) (lf 954868683447631936) (lf 4362477615) (lf 4362477615)) (node (lf 1679499) (lf 14899634270) (lf 1679499) (lf 1679499)) (node (lf 1117019166727536808) (lf 9445732879214366670928) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 88521223397525) (lf 3522869) (lf 88521223397525) (lf 88521223397525)) (node (lf 1466535) (lf 7084306414808068325404) (lf 1466535) (lf 1466535)) (node (lf 14832804051) (lf 13959299086) (lf 14832804051) (lf 14832804051)) (lf 70926084202605)) (node (node (lf 864779649745649816) (lf 3424615) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 95509714830349899516968988) (lf 9298167914032467279916) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 68725718556701) (lf 103365904662576) (lf 68725718556701) (lf 68725718556701)) (lf 16712114357)))) (node (node (node (node (lf 1138823) (lf 17249018101) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 3506547) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139100905906333) (lf 8264979113515059462196) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690034719) (lf 122059079008326) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 5436219401) (lf 9445881518900173848766) (lf 5436219401) (lf 5436219401)) (node (lf 90068884532266470469812234) (lf 1026907585788018718) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 116561924391044) (lf 9372026976508780085344) (lf 116561924391044) (lf 116561924391044)) (node (lf 1603345245797105700) (lf 7674638252865355120666) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 88520954929289) (lf 3211535) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607913) (lf 1144030862913814612) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376005711) (lf 87970057289736) (lf 6376005711) (lf 6376005711)) (lf 62129722662989)) (node (node (lf 34636696870927) (lf 3547567) (lf 34636696870927) (lf 34636696870927)) (node (lf 12416622761) (lf 8264916051025648255006) (lf 12416622761) (lf 12416622761)) (node (lf 66526426882133) (lf 10335109146) (lf 66526426882133) (lf 66526426882133)) (lf 16175194289))) (node (node (node (lf 1351813) (lf 16846250171) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 3539325) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 9298167921729048674362) (lf 8523341855) (lf 8523341855)) (node (lf 8265145767599913156766) (lf 129757136912476) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1220629) (lf 70926889525345) (lf 1220629) (lf 1220629)) (node (lf 130304007577765) (lf 1080958477897957420) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646665) (lf 2023438) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219110) (lf 96762929217578) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 50031738724379) (lf 3244315) (lf 50031738724379) (lf 50031738724379)) (node (lf 64325255864357) (lf 1135039055815114819) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 792708304429236232) (lf 1712209) (lf 1712209)) (lf 8855504637150434525356)) (node (node (lf 1318945) (lf 3260753) (lf 1318945) (lf 1318945)) (node (lf 138001528627387) (lf 6641611587432091074604) (lf 138001528627387) (lf 138001528627387)) (node (lf 66526426767385) (lf 114359947362336) (lf 66526426767385) (lf 66526426767385)) (lf 958563))) (node (node (node (lf 1677795335) (lf 139105067049149) (lf 1677795335) (lf 1677795335)) (node (lf 1384489) (lf 963853892469833752) (lf 1384489) (lf 1384489)) (node (lf 70922862567457) (lf 9372081002112122585152) (lf 70922862567457) (lf 70922862567457)) (node (lf 53332555800609) (lf 936833390257324046) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 6641530511650192507012) (lf 141304358904033) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 104465417232550) (lf 837768496066019380) (lf 104465417232550) (lf 104465417232550)) (node (lf 745549) (lf 16577511494) (lf 745549) (lf 745549)) (node (lf 16175112393) (lf 8191291226307494019142) (lf 16175112393) (lf 16175112393))) (node (node (lf 33537319477275) (lf 3162411) (lf 33537319477275) (lf 33537319477275)) (node (lf 9002857884217955877012) (lf 9150485864056349065240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933395) (lf 8781587002582412951560) (lf 5704933395) (lf 5704933395)) (lf 110621361578709332567638062)) (node (node (lf 53330676293657) (lf 3211615) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860061) (lf 8855301941074556616748) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832853147) (lf 130852890460196) (lf 14832853147) (lf 14832853147)) (lf 2007157))) (node (node (node (lf 221195) (lf 2089087) (lf 221195) (lf 221195)) (node (lf 11879653541) (lf 1008892087766876188) (lf 11879653541) (lf 11879653541)) (node (lf 141300197728417) (lf 9372026963314640552008) (lf 141300197728417) (lf 141300197728417)) (node (lf 123709890896033) (lf 1062946276330831886) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 14429642899) (lf 9482770504547611443392) (lf 14429642899) (lf 14429642899)) (node (lf 4362477613) (lf 1080969473014235200) (lf 4362477613) (lf 4362477613)) (node (lf 1925339) (lf 15973376110) (lf 1925339) (lf 1925339)) (node (lf 7449976939) (lf 1153043558988234840) (lf 7449976939) (lf 7449976939))) (node (node (lf 121506572230805) (lf 3506487) (lf 121506572230805) (lf 121506572230805)) (node (lf 2023615) (lf 9297942725255005323292) (lf 2023615) (lf 2023615)) (node (lf 14832803989) (lf 15838576654) (lf 14832803989) (lf 14832803989)) (lf 70926084202545)) (node (node (lf 1008911880453079192) (lf 3260781) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139101174472891) (lf 9298276000423524368428) (lf 139101174472891) (lf 139101174472891)) (node (lf 105181121531399715726917660) (lf 120958090969136) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 16443547861))))) (node (node (node (node (node (lf 155655) (lf 974951) (lf 155655) (lf 155655)) (node (lf 15235063971) (lf 3260783) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021037) (lf 8855337970971087274030) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103322218709) (lf 108864268189756) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 5301854223) (lf 115457101795695841518534718) (lf 5301854223) (lf 5301854223)) (node (lf 12416589993) (lf 1144000076588236828) (lf 12416589993) (lf 12416589993)) (node (lf 7121298999747529801888) (lf 9372026969911710318676) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1153045214564843680) (lf 1071965570347876366) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 18143619751945) (lf 3293443) (lf 18143619751945) (lf 18143619751945)) (node (lf 7583703081) (lf 963880277192015883) (lf 7583703081) (lf 7583703081)) (node (lf 6241787981) (lf 130853897093134) (lf 6241787981) (lf 6241787981)) (lf 7181459499)) (node (node (lf 121508719730837) (lf 3178813) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362543157) (lf 8855337961075482624028) (lf 4362543157) (lf 4362543157)) (node (lf 48934106587207) (lf 96766955749396) (lf 48934106587207) (lf 48934106587207)) (lf 70926083956785))) (node (node (node (lf 1335443) (lf 8523849851) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 3424633) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298010295745849426076) (lf 9371846808334429126708) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 69825364451359) (lf 120960238452816) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1204243) (lf 70927023841377) (lf 1204243) (lf 1204243)) (node (lf 59926672416811) (lf 837761898996252712) (lf 59926672416811) (lf 59926672416811)) (node (lf 56630687899719) (lf 9372063014101892137072) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789605) (lf 846764694902751264) (lf 15369789605) (lf 15369789605))) (node (node (lf 6789122479188201341064) (lf 3178773) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1080969475564880040) (lf 1080987065200279648) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 5302181903) (lf 108860778528776) (lf 5302181903) (lf 5302181903)) (lf 110016824881924623630630956)) (node (node (lf 86441664369572614550765582) (lf 3293511) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16711688377) (lf 9150485867354883948574) (lf 16711688377) (lf 16711688377)) (node (lf 48934106505241) (lf 10335485978) (lf 48934106505241) (lf 48934106505241)) (lf 16175177937))) (node (node (node (lf 2617368583) (lf 70926889492573) (lf 2617368583) (lf 2617368583)) (node (lf 6912598055) (lf 3539327) (lf 6912598055) (lf 6912598055)) (node (lf 12819325103) (lf 9371846814931498893376) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 140752387571806) (lf 1843297) (lf 1843297))) (node (node (lf 83418980732527781374738436) (lf 70926620958785) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 129754989961380) (lf 837765197531136046) (lf 129754989961380) (lf 129754989961380)) (node (lf 14027399367) (lf 16577200160) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 1153035862406725674) (lf 16040911015) (lf 16040911015))) (node (node (lf 85232590957989897477251082) (lf 3359007) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93091568025198314593337364) (lf 1144052853146370172) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965257) (lf 5903651732698609958920) (lf 7583965257) (lf 7583965257)) (lf 62129856929895)) (node (node (lf 53328528793625) (lf 3211609) (lf 53328528793625) (lf 53328528793625)) (node (lf 1126003273486450842) (lf 8486285994806401679404) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1794139) (lf 130852622024736) (lf 1794139) (lf 1794139)) (lf 2007267))) (node (node (node (lf 4899282953) (lf 141304224522429) (lf 4899282953) (lf 4899282953)) (node (lf 89462576903014139050622984) (lf 1134990678310223896) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 96718788228421268019740704) (lf 8855401035659521736776) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 53332287299617) (lf 846764694902669326) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7822230220957885309060) (lf 141304224751809) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 130854635823270) (lf 1008908580441292858) (lf 130854635823270) (lf 130854635823270)) (node (lf 745539) (lf 720947) (lf 745539) (lf 745539)) (node (lf 16712081609) (lf 990906273405534288) (lf 16712081609) (lf 16712081609))) (node (node (lf 33537319477269) (lf 3326251) (lf 33537319477269) (lf 33537319477269)) (node (lf 93696104730989123072213014) (lf 9150548914451132366872) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14698602707) (lf 10334978062) (lf 14698602707) (lf 14698602707)) (lf 131407143362735)) (node (node (lf 106113677910169) (lf 3440993) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311917) (lf 9150485875051465343020) (lf 68723839311917) (lf 68723839311917)) (node (lf 16846119067) (lf 13959299114) (lf 16846119067) (lf 16846119067)) (lf 8389566565)))) (node (node (node (node (lf 548883) (lf 2023655) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 3441009) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472885) (lf 8265105211006091182126) (lf 139101174472885) (lf 139101174472885)) (node (lf 9298167940976811344076) (lf 122058407919676) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 3288457225) (lf 141304358887615) (lf 3288457225) (lf 3288457225)) (node (lf 32438747504683) (lf 810734803673841694) (lf 32438747504683) (lf 32438747504683)) (node (lf 9445602264933327044768) (lf 8855464093750886432854) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1053968771944571042) (lf 1153042459476590606) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 84626873552489231146975240) (lf 3547567) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132503030849709) (lf 1144024264971190283) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832771277) (lf 1112503468981616688) (lf 14832771277) (lf 14832771277)) (lf 16846266603)) (node (node (lf 990895282651873428) (lf 3350935) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362543145) (lf 8855401011470265925660) (lf 4362543145) (lf 4362543145)) (node (lf 1108007568553951430) (lf 120956211920916) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 13577380161132188794928))) (node (node (node (lf 2483101701) (lf 17114833147) (lf 2483101701) (lf 2483101701)) (node (lf 125906229469349) (lf 3539321) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592303) (lf 9150593965840568942644) (lf 4362592303) (lf 4362592303)) (node (lf 105785658228184424664121374) (lf 140751448047696) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 5570256915) (lf 70927023808577) (lf 5570256915) (lf 5570256915)) (node (lf 33538393350181) (lf 810742500255236140) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217821735768159698950) (lf 12013600776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007269) (lf 8117504229121800667168) (lf 2007269) (lf 2007269))) (node (node (lf 828750302635278472) (lf 3293461) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 417811) (lf 1035953267949748324) (lf 417811) (lf 417811)) (node (lf 14027448519) (lf 122054918258696) (lf 14027448519) (lf 14027448519)) (lf 110016824881924623227781164)) (node (node (lf 122606352326807) (lf 3244363) (lf 122606352326807) (lf 122606352326807)) (node (lf 1531963) (lf 8855401012569777553438) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 130852219371546) (lf 53332287332377) (lf 53332287332377)) (lf 132507057660081))) (node (node (node (lf 10134560903) (lf 68726792364093) (lf 10134560903) (lf 10134560903)) (node (lf 15503532199) (lf 702645114081869848) (lf 15503532199) (lf 15503532199)) (node (lf 17114325167) (lf 9298167925027583557696) (lf 17114325167) (lf 17114325167)) (node (lf 53332690051105) (lf 693635708220506126) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 83418980840616371656237060) (lf 141304359002361) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 61026184060971) (lf 1008901983371526190) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912455614601) (lf 2023466) (lf 114912455614601) (lf 114912455614601)) (node (lf 16711999717) (lf 990888681219489840) (lf 16711999717) (lf 16711999717))) (node (node (lf 6862900449933387776138) (lf 3227941) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103915996881045) (lf 8855148807692109463576) (lf 103915996881045) (lf 103915996881045)) (node (lf 132506252353737) (lf 7674566185375712411656) (lf 132506252353737) (lf 132506252353737)) (lf 69826572574767)) (node (node (lf 2214830105) (lf 3178845) (lf 2214830105) (lf 2214830105)) (node (lf 35738222026797) (lf 7896017206044386557996) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241869851) (lf 103365099356196) (lf 6241869851) (lf 6241869851)) (lf 2023635))) (node (node (node (lf 900803497552822404) (lf 139104127525053) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 92919941079177) (lf 774704907143184412) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691323553) (lf 9150593976835685220424) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212113) (lf 96760244813838) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 2080563219) (lf 141303956250849) (lf 2080563219) (lf 2080563219)) (node (lf 35737416622121) (lf 1135009370007896122) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695949) (lf 14765416540) (lf 1695949) (lf 1695949)) (node (lf 1117024664420122824) (lf 8191345275000580702288) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10478020867438799962132) (lf 3391797) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1515671) (lf 9150666008041444212760) (lf 1515671) (lf 1515671)) (node (lf 51133264076883) (lf 11811553294) (lf 51133264076883) (lf 51133264076883)) (lf 9372026984762365821102)) (node (node (lf 123705863938201) (lf 3457381) (lf 123705863938201) (lf 123705863938201)) (node (lf 95507501207548606221221916) (lf 8855401020266358947884) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332555767837) (lf 15838576682) (lf 53332555767837) (lf 53332555767837)) (lf 16980582645)))) (node (node (node (node (lf 1138821) (lf 113643749955258445950812216) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 3359091) (lf 55528894341157) (lf 55528894341157)) (node (lf 103915996946589) (lf 9150666020136072118318) (lf 103915996946589) (lf 103915996946589)) (node (lf 9298154428528259072156) (lf 114362497499206) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 5436219407) (lf 9445881521099734106334) (lf 5436219407) (lf 5436219407)) (node (lf 90067113590792198824411146) (lf 954849991749959710) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 811075) (lf 9371972933313251541088) (lf 811075) (lf 811075)) (node (lf 1603345246266892386) (lf 8781587009179482718228) (lf 1603345246266892386) (lf 1603345246266892386))) (node (node (lf 84628054252200188107194376) (lf 3260681) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751766697) (lf 1026937272601968724) (lf 106114751766697) (lf 106114751766697)) (node (lf 15906611405) (lf 9126920200) (lf 15906611405) (lf 15906611405)) (lf 62129722712165)) (node (node (lf 52229017165851) (lf 3473729) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120639529) (lf 9372026939125384740892) (lf 8120639529) (lf 8120639529)) (node (lf 9076798001593970114710) (lf 140747421515796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 132507192107185))) (node (node (node (lf 1122437) (lf 17114816747) (lf 1122437) (lf 1122437)) (node (lf 8412526040113757855906) (lf 3391869) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341791) (lf 8265006138411358617658) (lf 4228341791) (lf 4228341791)) (node (lf 140202833862815) (lf 15972810840) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 14161191059) (lf 70926889590897) (lf 14161191059) (lf 14161191059)) (node (lf 11068316686594672508964) (lf 963864887586111532) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1035941177416278150) (lf 417806) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1892455) (lf 8117504231320823922724) (lf 1892455) (lf 1892455))) (node (node (lf 32437673631771) (lf 3490073) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466515) (lf 1144039659006836836) (lf 1466515) (lf 1466515)) (node (lf 16040714439) (lf 666607512983814152) (lf 16040714439) (lf 16040714439)) (lf 139104127590605)) (node (node (lf 999903581619609754) (lf 3178833) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 94905178124558541550665754) (lf 9371846801737359360040) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769417) (lf 96767761055776) (lf 66526963769417) (lf 66526963769417)) (lf 141303419117745))) (node (node (node (lf 13356032135) (lf 114852675792886373586534460) (lf 13356032135) (lf 13356032135)) (node (lf 15503581351) (lf 837753102903230488) (lf 15503581351) (lf 15503581351)) (node (lf 70922862583857) (lf 9372026958916594040896) (lf 70922862583857) (lf 70922862583857)) (node (lf 70925010329681) (lf 792718200033984526) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 117108525703317) (lf 141304358969585) (lf 117108525703317) (lf 117108525703317)) (node (lf 91277957943850287122137102) (lf 1116988374428614702) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1646729) (lf 16577331248) (lf 1646729) (lf 1646729)) (node (lf 16711999689) (lf 8781641067768174051376) (lf 16711999689) (lf 16711999689))) (node (node (lf 8043618172539877081226) (lf 3408169) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9002857885867424759972) (lf 7896107267041817853976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1080987069898670284) (lf 7674638242969750470664) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 69826438094895)) (node (node (lf 53330676293661) (lf 3293533) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064504349) (lf 9297969755648862617644) (lf 33539064504349) (lf 33539064504349)) (node (lf 14967087323) (lf 120957285662756) (lf 14967087323) (lf 14967087323)) (lf 1859763))) (node (node (node (lf 900812294652502148) (lf 9445872513899808129212) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11342766217) (lf 864776899690758172) (lf 11342766217) (lf 11342766217)) (node (lf 106115557171361) (lf 9371981927318366765128) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025113761) (lf 96762929217550) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10268893319) (lf 9482770506747171700928) (lf 10268893319) (lf 10268893319)) (node (lf 7583703087) (lf 963875882702389312) (lf 7583703087) (lf 7583703087)) (node (lf 1794255) (lf 16577708126) (lf 1794255) (lf 1794255)) (node (lf 1117024664419893416) (lf 9445795929609149972560) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 103914654638235) (lf 3359031) (lf 103914654638235) (lf 103914654638235)) (node (lf 1466519) (lf 8855193845887406506012) (lf 1466519) (lf 1466519)) (node (lf 121510330785941) (lf 720910) (lf 121510330785941) (lf 121510330785941)) (lf 62129856946257)) (node (node (lf 1008894837821505688) (lf 3178861) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557187765) (lf 9371954890327439704108) (lf 106115557187765) (lf 106115557187765)) (node (lf 105181121531399715726983244) (lf 108863462883376) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 16980549861)))) (node (node (node (node (lf 1204359) (lf 16712114361) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 3539315) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7084401006900703232156) (lf 8265006135112823734324) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69825498701911) (lf 129755660517446) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 5436219425) (lf 9408965512754617893054) (lf 5436219425) (lf 5436219425)) (node (lf 90068884532267569981440010) (lf 1080950781316562974) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 125358017413252) (lf 9298276029010826690656) (lf 125358017413252) (lf 125358017413252)) (node (lf 1603345246266892324) (lf 792718202718519322) (lf 1603345246266892324) (lf 1603345246266892324))) (node (node (lf 88520954912905) (lf 3293455) (lf 88520954912905) (lf 88520954912905)) (node (lf 864788446912544936) (lf 1008923973604081750) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7449747535) (lf 90169080578056) (lf 7449747535) (lf 7449747535)) (lf 62129722662957)) (node (node (lf 52228882915343) (lf 3162439) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416622745) (lf 9297933719155262193694) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348809) (lf 96767358402586) (lf 53332287348809) (lf 53332287348809)) (lf 141303419363537))) (node (node (node (lf 1105927) (lf 16846119099) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 3359103) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575611) (lf 9371954898024021098554) (lf 12953575611) (lf 12953575611)) (node (lf 9371954918371161194654) (lf 130856648556636) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 29139004497941) (lf 70926889525313) (lf 29139004497941) (lf 29139004497941)) (node (lf 130304812916909) (lf 1080958476085649452) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933703852103) (lf 12013699092) (lf 48933703852103) (lf 48933703852103)) (node (lf 13208400238163494748198) (lf 990888681219162154) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 32437673615379) (lf 3277083) (lf 32437673615379) (lf 32437673615379)) (node (lf 33538661720085) (lf 1144046256076603504) (lf 33538661720085) (lf 33538661720085)) (node (lf 7583965263) (lf 1152996279987585032) (lf 7583965263) (lf 7583965263)) (lf 9298240007368015970476)) (node (node (lf 2214846493) (lf 3293521) (lf 2214846493) (lf 2214846493)) (node (lf 138001394393243) (lf 7084333445201925619756) (lf 138001394393243) (lf 138001394393243)) (node (lf 103971162662587912732344344) (lf 10738139168) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1007667))) (node (node (node (lf 2751537159) (lf 141304224719085) (lf 2751537159) (lf 2751537159)) (node (lf 22542605918217) (lf 1008889888743620632) (lf 22542605918217) (lf 22542605918217)) (node (lf 96716463925156082222497824) (lf 8855392028460266979400) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 70925010313297) (lf 1071941381091704846) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 7822122132367603810436) (lf 141304358904001) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1071961176731410598) (lf 1008905281906409524) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 876621) (lf 13959299123) (lf 876621) (lf 876621)) (node (lf 16175112361) (lf 8781587036667273412678) (lf 16175112361) (lf 16175112361))) (node (node (lf 51129505521691) (lf 3195179) (lf 51129505521691) (lf 51129505521691)) (node (lf 516153) (lf 9371846792941266337816) (lf 516153) (lf 516153)) (node (lf 102157552558725185994768402) (lf 9445723832432693313544) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 110621361574202983892762670)) (node (node (lf 6510092321) (lf 3277151) (lf 6510092321) (lf 6510092321)) (node (lf 35738221977645) (lf 9298023798844391161900) (lf 35738221977645) (lf 35738221977645)) (node (lf 14967070931) (lf 140748495257636) (lf 14967070931) (lf 14967070931)) (lf 8389599349))) (node (node (node (lf 352267) (lf 70927023726687) (lf 352267) (lf 352267)) (node (lf 101716168319113) (lf 1026906486276390940) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115288670369) (lf 9372062992111659581512) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345474209) (lf 1071953475719790606) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10671546503) (lf 9482761497348356702400) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446957) (lf 1080969471201927232) (lf 62126769446957) (lf 62126769446957)) (node (lf 1794187) (lf 16577839214) (lf 1794187) (lf 1794187)) (node (lf 7315742819) (lf 9445732885811436437596) (lf 7315742819) (lf 7315742819))) (node (node (lf 121508719730843) (lf 3522871) (lf 121508719730843) (lf 121508719730843)) (node (lf 1368215) (lf 7379508363183486566428) (lf 1368215) (lf 1368215)) (node (lf 134705007206549) (lf 15972810766) (lf 134705007206549) (lf 134705007206549)) (lf 62129856716849)) (node (node (lf 1008911880453062808) (lf 3309933) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 103916399665325) (lf 7379562416274619760686) (lf 103916399665325) (lf 103916399665325)) (node (lf 105181121517887267174711324) (lf 122057602613296) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 16443547829))))))
set_option maxRecDepth 524288 in
private def p30138 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x62c2d880d7152d409e81288a112ea23645488aa107a6200c1c987df08c226545148a27102940962168433152225d4552502182be37f280fca41147d407680f81c92039407e80f8ea1204619ec81050239ade02546fc4ea18102408c75081951cf5408e04081970332395a810c1bd1c0a22fc45488bb153e2a94550880d0d0e3ff41d688230f361f1444b501da03e005c00e866f0ce2381445f88bb1eda2a7c80e8aa0a03f06f40408017003a3ef40da866f0ce2381445f88a911762d1459f8f6d203b1ba480dc6e700e140667d18b00a02f17440cf8144a02b2b3c1478ab8a02707c4246501190463c8a807c0ab028929ee7c08a7aa01b110c247836f0365402e0809006a01313542a950078ac2164a802c44d05ba0dfc0d9500393b628c44db4f119e2240064cd899d147918e60de8081004a005c00e84fb1ffe06d431c845103663ce40ec81df14bd3ffe0e481df15353ff60e481d914a13fee5148970818303041a34981948226027fcc1cd14a107160e281dd15353fde59581dd14cd3fd6216842f158d3fce22682dc9fcb3f945624ff194ca22bc5344fef8c163fb67f68a77039229aa6ccc0811b8636640cf8d689fdb06fc0e98a929fd702047f4c4031eb53f9e0378f6c9fcb2acc4578ac0862311041884ad38e9e1d2c56946a18d421f6a7f1c41d03190c46126831105b93f8612682dc9f57113c3b64f879f0e2c9c59c88c715f93e1e7c38fab11862be27d5c8c5118e2c9a79fc3a3088a0c742444f239f563cfa4aac3671e4625527dcc7fb1d513eae7d58fb89fbf29f445c8a849fbb1f7c3f18b1a9f7722dc55e497588963eea487c90f12e90d1e19583469fb720344178896963b2c744578af49fb329dc4628a809faf02040da80f50c6e06cc5438443115e29da7eac0911af13f3e0408d2d02c6346a7cec0811f3a02047e74fd3810207c420681889fa3182c0f88d449f9f056c0b48da89f9b02fc5474fcb8662103c1cd87fb06b135160408d449f932a4c4628a9e9f8f02140d34fc59482288a7e1cfc3117622dc57e4fc396762314581495b9426256a7e0c30f1f513efe247836d05b93ef6040863703693eee040833310760f227dccb05118e2cb27dbc9951f6b28a45134fb39f662cb44518b2a9f6722e44568b469f630c547d4425b804a00743b0876304b53ebe7d78b2711722cea7d7c8b711862caa16bc08505ad3eb611d82c6838f071c549435d86620d727d5c8ad115e2be27d4c76305c13e5e04083331f2d3e9e39a82c49f4b0f4409b8e9895bf2b7c45c8ae29f473e8c59588bb15f13e8e45c88c716053e8655c88b915853e7e07a8451036506de07a8443036506d60da837b036d3e766e081631b313e062288f809f371fec43a4f99921e266a49aca2912693e5e21f83c09f0302040808f80942f018c08a49119222285c3e04f9589fe13d40c2861089230d9c248845e9f27264c4b7ca3912dd25de488897706cd3e464ca8959945225624f8ca4113e13e3e49a8a29132928465098a109a8b10540c64d418ffe3aa269bc0811a6e35140cf8d409f1b2034227889b113a1f4c16c83829edb3d047b64f8b9f16232445e8b029f172be445f8b2a9f1320bc43882bf10e93e1e58088c916513e167c288bf114a2c127c2cb0311662d1a7c1c7b50aa9243648689369f0318e40dd4f7f9efe084c1088ae09eff2aec10a8aae9d6b0cc41ab4ea986620d6a734ce691d520b5475a4f7d804a005c11d823908320b126a9cd3d1aa60b546ac4f7b9b9a37847bcc2ab1c013dde5a18b4511522c027bac82b1e1d3dce41583b5865a0ed27b8c8c116853db66948f6d1a453d067a08f6f8122023c6fc4f6d812e345a7b5cd1f1ed335ac0488dd29ecf20bc44c42e39a3e34c41558d2085c30b841bc82e29ecb060c0ff4f6387523d7a7b0c0f302593d7e07c812c925b28244964f5d8bba054243dc1ab0352055419983c30f9a0e0a1aac33106a921de43d87c510ed3d6e1998835078d3d6640880f90ac216427abc333078121e63fc88789eab35a404d8d749ea710bc7a8c46706ce1246791899082631f143e88582825304c41b78128891b12441b5848c9e9f314464e88c519413d366298ca51152329a7a5c1830afa18427a4c8e1088a226a7a3c12f1e8b06c41c14f43874a079c0974481890211c41c14f419aea02746b7496b86f2122216bc2d706ce25ac51489789e7f2d1459488b516013cee79d837b11393cf66b780991ad13cee40685910fa2225a79cc0f501e618f427f8028853301fc14c49d5946225724b2ca0913a9242648489649e6f1ebc2ab495193c6254279ac5df0fb5257e519895e929f253c4af4f338bc6140a798c5330f361552797c705059e0a62796c7ef10453cae010801b1e530a24038499f9462267a793c021003601c2792c7790e513c8e52089769e4309ec0384f1f850601c278ec5330aa93c36228882f1e19246e518891a9e371acc39e4f19823a0e0a78bca3112713c5649d894f946624722adca21129d15662ac84ef0ab53c4e1b1836508c53c462f687e910a53c3e216832d051e0f3c1da4f0d901a18dc469889a9e1714e43b84f09901e093c1c148858e9e22cc4424f07886207342334f0584ae1b2a34cc68b0d313c0e1c3832b042e0f7c1a24f0181f2164213ac28704ea0e0a60bc387079a118235ec68b0d790bae17f82eb182d) (q (ReplayFast.packedGroup 6 0x6cc224837d152e2a2424781c71bc22bcc4578fd715b62bc40c6828f083a2b12579c08115ae2bb4541828f031a10745604a97837a1b4c5448081036a07145818ac9152e296407a81b308922b948118de10cde0a3c8108ab31fc629da54bc1bd0da62a2456481c5160602040da90231bc2073c3378a77031a10742048ab3051e2b92544c08120091b4e24781c5037a13fc04084fb1512381454b8af716062a4c5828ea10da63a7c322866f1022408453b818b038629640e380d716022c7445585b115fa153c5794af79c0a07140e48aa5154622bc550880b038e3ff254bca891c0a123c27f84fb0c823a8454d8a93116a2a92544c48f09fe13ec54486411d423ffc5494a8995122a4c8178ea095133ff481188a1038a06f404086750cf63a84810902b1546409453588e50316063455080bd01ae03541e58a97151e11843f18a5d9f260d1a31cc2e114be29747688a54891f123c0de86391f7a40d231cc639091f408c0de8a891f7a071424788d30cea2a667508aa2891f2a640de8a891f7a071424781c91545123e70281bd15123ef4247880d038e2bdc7e48aa095ef072454cc1bd15123ef440681c501022c0c54988d31d4218cc36981c71d3e2bdc3378b010b3a408457a8a7701ae062a544c48f1e72408a247c1c5037a020424788d111ba2c0c59581cd1fee3e7c551448f891e40d40de8fbd0c733ff452c81c31525123e7028fa912ea06f42478fbd0c7211747f681c5039237845518a8d15220a3c545841d1be91b4e0de8fef0d1118e60de848f1f7a20340e28b031526071c7508e9f160218cc57b85a50b3a2bcc57a854f0c0e1a22247ce0510fa06f424786690c721b4c54c448f8c722be20e3c3ad1e59071654481c7038a2be431c81c71512071457c90231e722cb445487b11c0907160de8a892046071479c8081091e237c0db81c7151213fc27d8a9b0c823a82247c1c5074a06f424741c7838a06f40e38b1f074a123e247844520592c7e0de81c5038e381446088a70da619a454cce9f15251b4e04080f5201a06cc2288b04838f07148118a89108606f404081c7036a03d40d9889108861b4a0e3ca8909f613fc0e386410396408c27a85570f3e37841708a8d1cee195476c82d51cf5071e0e59023151213d427d85570c72237c54941c5a0462a2427a84fb038e2a647c081c5163e237c2ab4b1f963e071c5448a991f02071422281bd1c0a123c45c8669074e3a7c5504b1f838e2a2454c8f8114be070c54d4a99838e408c5448843037a020454c845103660dfc16e8ed314be2c7c5678f8b15f23af480688db1cee16a45944f8b951218e40e34ed3838e2a640de90231512210c0ed8a5d0c72114404081b306fe0b7452a8a591d7a403446d8ed19cee16845324ebd810206d44468e05201a3e2c3cd8afc95332a2427f84fb0c7a40ca0e3ca89037a13fc04084fb038e18ec0da8ea115322a6c5288aa50b46187c76841c7838e2a240de84ff09f63fe432090329cef3af473b82d51da53fe60408443020206ca0e3d0231512210c0de84ff010213ec0e281b5203a18ec08081c70da71ec447d41c7902213d400e84fb1c0a3c8c80887c90b26133425b86d30aa107160e38af9038a297a0e3c1c71ff229620e3c1dd038d40d631c8af903b62962819c1bd010206d47508a9b03b62942816ca89037a13fc27d8e05201a19047508a9b114e2a92814c44511be123a79cc4f509f6155a69ec61520412a560128017003a13ec07c8f389513408c69e8a891d4240cc7028a95108606f428084f50102009400b866f204229dc0c6818b1d3e070c52c80d701aa2bd48148af30a9e3f0c57e8b011f0a1bb44ba86e10476108439c82c2a05313d427d84bd0b6215548148b009e7b035c57a4e9f810239dc0ca8e9e967f228c45b8b3e9cfb2d144528b389a7b40cc0de8d3d091e10fc222837b1f7e12345448ea10102408c6f081bf038619bc79e812b1cfa06546cf4e7d9c0a210c73c88471cfa40b454388a50f4e2a02816c50109ea005c20880d70e7e153c24e4f3d949e295452b8411051e294a69ec1bd20663efc5448017003a0e941d181c300da29540428f3d1a792a2681681bd20662a545498fbf151a1234702884309fe13d46f08a89091e0dec1be8445087e2a9454888a3051e2a84545841114d6073c8108a510c2e208c2bf812a9513005c00e83a507462944544806d00c6348a7dfc4411f7d40ce8168a95108606f428084f50102408c33a867b1d4240845498a6b11ea06342088a9f15161cfc3908e00a04302048108d9e876f0cb409b83b6a0630cb41db502d837a02040da902d205f19d4811502d837a3ef454a88431c0a40345828f8511462bf45809023205313d400b854f0db6127a80ec08106de0dac0d9500d8102403254ac1bd203a381445f88a911762a547de8b3f168a408c0de8fbd002e00742a781d914d203d41d6812f1aa71ba40384a95a03a381445d88a9117e072400b801d20462a7c5528aa10a9e3ea454a8a8d0dd21e6c544807100ce354a80ec1c9203a06f404088a1204619d40da9025204e2a94814902b08c20f2c1f4818d14d540ae0408675036a13d427d838f07262a2455088ef0dda1552814c827100a02040de8675036a40944508455132a26445148a41144e28fc440874505c22a343a78a9f11de153c5508ffd1fda2a541c987df102e) (ReplayFast.packedGroup 6 0x2a660e28db7035e06c41158017003a334c66b83831532381453981e90cee3db413b806c9533052c4538159045619e447f81ff11f2047c4ba8d23084a108c1a782c30f563d02539d0191f463dc459446e582b2071427f84f50c2a1b943398db68dcb13d427f81590c2e052c2bf8615114e08ac2808081002e007401181b50cfa19fc0f480dd069e29cc0dd8449084a0b0c7b6806d00de1bac372873894e73814115850109ea005c00e838110463db4036806f0dd61b9439c8fc31ef60b0c560414b91b6229c0ac822b038a13fc27a8079002e00746db8cd319ae35bc6c38163015637f430a86170c8e19cc33e867f1bf637fc702819f0ba214ac53989b503d23db4037806d15320d6c1d7814b1286263c4f284cb0c5a16246fb435b884a108c114880106b52a660408a9786de0dac0dd4a7381021fcc411836f06d60e840dd83ad14e5297e040836f06d60e840dd89b595262a8c45d8aa0926f19cc30a48e3936a13b2453c0811b3e07146db84f509fe056445386150ce637d4115808119a635bc6f08dff0762067c47183e915460f0457748e381022a4c57283c188920f02453cdfd02ca37d2336c80b10450d5e5588137151508ae336822b03b6005c00e8f6d03aa229c0f9806d1ade0c440f581f303e2020452f8f9709120dcc6cf88e31bc2005c0118a971b0e037406f880106ae08a449b4a9782c237d252fc1f103d6238c0f98de10102005c0118d9f14be03746c381631bfa19cc6ff819f14e73f345284a5f87ee102c49bc8eb010a04dc56348eb95322a32453c66d1eda075411584f5002e229c40588230fe61fc425148a78cda3db40ea8de1045638140ed88a71f663ebc4ba84451f52122449b8aef15b20a3c56184110816297c0f388ea94bf2b8c54280170046299c06e8a72926f19b47b681d5045638144538fb3088a12247d78fa912ea37840ed8017004622e457390150822102c49b8adf152e079c06e8a5f14e702fc6c348a78cda3db40ea822b1c0a076c27f84f516862ca445388bd168a2ce44ba84451f522bb42448ad714e6185449b85f31bf92a5e04088b91f662a6c4ba8fa915ce2b3c09b80851cad2456510891494e7078c2088aa106f22b0249bcfdf150519b6336822b1c0a076c28084f50102005c0118d9f1ade378449b81f10cee19f40f981eb1bfe37f40cf884b108e29ac6fa8e0102c6361c06e83f708162a44545873f051e1e54513c2e1151924de6f08d6f0102367c336822b1c0a076c27a84fb0aae289c0f189371bfa06147cb8df510920ec47008a910f2a02141708ac6926f37846b788471c021e541708e0305aa24dc5674a279bc235bc27f84f50c2a37f44238e010f2a0b8470182d5159e17cc538466d845638140ed84ff09ea13ec3368b2b0aae23ac0f186151bfa24de32d8dfa91d735bc0408d9f09fe13ec551819f010a37fc56c8fb10c8119b66b780811b3e076c33b81eb1bfe067c551422b83b611f46fa8f9704562bbc20ac0811bc20ec46cf4379810a0a3c737422b83b611f47cb84f509f608ac0f181eb03ce23ac16082c511b619b44758017003a008c7b6806d045203746c3816114ea0f64539422b83b611f47cb850109ea005c00e837911d60b0416284150d0207cc47a8f6d0e7208ac036441583b60de423e8f9709fe13d430a88db082a05946fe4415882a29d2475c8eb14ea0f6c53748eb87ba0fb455848e394d6021453848db8102367a336c7ab0aad0de623e808103e207b46cf8f9709fe13d427d866d1bc20ec4573837915da23c446d855715d6190457885490c4a3b321bccf970cda1f7c1bc466d952210561d88de086f3200c7cb88a1038a02046f083b115ce295c07585bb0732205c5138a2d145227a44f389370226045405e8f41031e14f42f4866c83b707146db41d5802e00741d283a300d9071627a84fb037a07140ed8a9715f207541bc8aa311c6408c80e90290aad07560ea81db037a1054475848c83ab2be454b81db037a2bf4475900d1536075453548eb95f2076c27a84fb11d62bda57ecaf9038a13fc27a8d3d15092be654b81db038a06f457c83791546408c33a900c95f32a5c0ed81bd11da40342468fbf08260ff45468de115332a2c1478a90952f2a640df8a9695333a840ed81c5037a2be454c902f1f7d2be60de88e315f2105446a848c95f3072c5954a9983b607140de8fd115b2408c6f08675091a10441fd8ac3051e2bba54bc1db038a06f454281cb1bc229f4476848d1f7e104c1fe8a7114de0a3c53a48e389fe13ec3208ff90c750de60e281bd010206d454c41db838a0de40ed8b0303be2caa369cfc5147d123e51989f883b7123c0de86d3203a0de454b8e0511c623f404084ff036a13ec31d81010366112454490231bc21e7c0ed8af915ce074c80a8a7d083a3e9a0edc6d309fe02040de81b5091e13ec1bc863b02022a2480e81df03b607545648b0114b229dc73b812b0b5a3cf2471c48f037a1b4c80e8379152e381427d84f511c62bde2ab9022952f22845798f2286f32a5c0e2837915ee07645334af786f22a5c3698081037a06d480e848f15ee40bc7024af791422bcc0ec8ff095e7202c7964379a04606f4369808101ea06cc1bc837306fa2a5c80e81b5091e071400b801d0cea38147a38af3168e3e144578b3b1686153c6a94af3810206f436981b50cde408433a8e0501ea))) (q (q (ReplayFast.packedGroup 6 0x15843ed4e8b9d161caa50cca190f813b1e07a844d03653a9675283b11d8d3b5e0108238929327a44a44ebd89ae2a7a044c0890a4e146c6ba4e858d221ca2044c0891c0d39be2fc8e5793a226e24fcc9f9146626e228cc5131cad022604485191cdd1b9633a86e49cf7244c494ca3312512a6e2868a9a8a33146470f4e579d0a183a49cc57b0aea3b7228cce570112212428c867b1c4514660448e57127214623cfc0f51e851466424850f0a32155c3cf8e7a9d47093416f4e7b9cf6388274ac03b09453a162bd85751dc9396e408900a9273022472b89391c3d39463cd855092732124421866f0a1e175c307856d0c2a056428c8f2d1dae05e42ba8e9503263bfc2ab84d512721e7e3cf8e229273394472d8e851d7a02ac49c8a31124e3a8c063810b1a4d3a8e0168d269d2b19bc2eb82e90a32335431e859306de0dec07c8e95091207f2495ca211255396e72d852d1d453a5628c866f0bae18f466a88430a1e183c2b0859301f23ce43204e859d0a14b47704e519ca214b474a4f398aae237c0fe4f2d83063b5a784c7b10aa124de2eb89369dcb3b742814edf9022401a76ec7130e221f6a737ce1f109e386a72bce571c2d2e7e28e8e1c92bb139476f85291db9139628f851d1dc902267038e571dae146470b8d73011e14ac6938e1d0cee402472b8ed71cde385c6b9808f1a4e387c2958e1d09b6138c3958f0913ee28c44ae852d1c42022404382e909e214641628de509ca368c0d68b2d10ee2e7a784c51909aa3bfe287867d0aa52cb633c8b2c912b22543204eef8a263d2a76cc83507853b5e6dd80931ae53b4e761872a9da315f406f4e7b8a523872272c4e509c639ea761c9d513ed3afe34086e49d7b1394270900e9d431a042ab4e9f823e01ba746c4d5153d2626504898893a328cc4e84e8b93fa25942fe4e7b87620a6a73cc5d70c8139de2eb888d0ce21902737c2b3054a3b0a72bc5211ae5354e0b585fc9a7b020405a8f5c99ab2044406864499a32044406863a968f06140ff4b45867208ea49fca09127d2ce63d0876e965b22343204b29806e01ca58fc053099612da58ec9ff13ad120e239848307052c1619b833500512c0674686591d152b8e36284c9096d2b7e27085f8959f2b3c56f86510cb23bfa56fcacf1de2192477a4acf8ca6199432d8eee84973c241c184b70972092c27d8535005215a42c84a9f8076144c2be849c951f01c403783a9025528fe01b849e944f090c35e49ff93c627fa4cdc03d0941190e1d4812e8c7f190c27b863e92e303f42c8489b901a226a46dc827100a22943a78880914f0cc406a839f06b1208e04083c186660f02372c79f0aad0e060c281810b05052e0e2801700460564453814b07020d2c06e81211b6d0e0645383cb045607141c086e51142208c46d8a931546409455084651322290451f897111de409c54f8aa5100a209c44087450e9e289a4b8c22b070207140ac897091b71b941c088db02b208ac0e28a9912e307ec6db48238dca0e0446d822b1026266c4118a93026e2a644b88ae493371b941c088db04562a8c09b8a9915de25c64ba88f890471b9445088a7079607141c984691336267451e8995145225c44098381029602f446d822b0fbe0d1c411897511f22a645478aa5069e0ffc4138a8b10a21c547bd4a99838a36dc33c8d6f1523067c6ff48238dca22841c0814b11b6229c1e58159045607142128423069e0b0c38a885710a217cc4158db71ade2b9c548819f0cf237fa372c38111b608ac70286e5136a04dc31c897515ca1cce57788bb15d918e67bb86391606228c58246e58296229c0ac80170046202c41183530fe603921c0c14b114e056411581c51b6e2a64567835307020df4372873316023812399c6e5114e052c1158159038a36dc54c8acf069e0e0422484250586114447d81e915c51b96453814b045605640e28db715322b3c1a783810892109416187a50456229c0ac8381089210940a581c50dca36dc54c8acf069e0b0c399845106fa0d4c27a80171c0a4044341854f093d18e645788bb168d0e06453814b045605640e286e51b6e2a645678353069e02040dd838115be109416186391c0a2c043368a730f4e1a0a580c82315fb3f0c5808b43117e2ce257bc5790fb518e628088a7029608ac0ac81c50dca36dc54c8acf069e2b7c21282c309ea02040dd810102320dfc16e8af70c722be635587388c73237446b87ab0f2618e257bc8a7029608ac0ac81c51b6e2a64567834f15be10941618081037604643d28ae38456140427a8017003a1ce447b88fb0d021b847f34adf953202040dd837f05ba07146db814b114e08ac0ac8acf069e140427a84fb12ea0ffc56f876f0e7e3dec5628abd155a1d3c7014adf84560564453814b038a36dc54c8acf07fe25d41a9834f0a0213d456f8e050cda3f947bd86ab0e812b7e1158159114e052c0e28db715322b3c04083ff037604641bf82dd01d20d3c4508cd519a235bc6f08adf0f4a3dea56fcab314a62ab41c88ad785a63d4a567c081002e008c21180dd089204640dd4a99838a36dc0a588a702b208ac04081b115321f2c3e283530792108a31cc63915ae35bc6f08dfb1bf2380c32c82d5159d2b5e73c8ebf1d9e3b5c16a8ad70b762b3a54cc1c51b6e052c0ac822b1532202c411867903fe047c7b68ad989ea13ec54dc7b10aad) (ReplayFast.packedGroup 6 0x268c49e509f82021652792c6fd1e493dde13b8f76a13b14a44bc509b873e0d6284cc0c7212f24c44ec5095888e0f0a2bbc57720f115a62b48592a0a3193c828498582fa02d40aa47c1930a1f020a2c1970ba20512849c7050531415628a9054907700f427885e70bca1a9c251444b889620ec1e1509182463e9a847c021047542262b99088a11b015c1c1508b8156031a844c109018d15fe28b88690afe185a799c0811e6541563599054850b14dc14250878c9a17da842c909120d420e495893ca1031fd4833507f8a2a1aac51f507d81ba200406f507b924e031a83cc70f20ef1c343ed507581ba037c4008eb4a0e71ffc1ae476d8d6e1db2838c9a313a541be2c484aaa0171c14101900aa0db1c144be506b92fa2772073c51501cd41a610386c30d1d419e1d0866ca0cb009c11c40e78d663d0a070c0e700320382831c5e50fb54186223895ca0ab1c2c15e90549faf00dc7eb505f8a2e218c39c505d807a1acc25146a9889620ec44f46a18d521a8282dc4ef09f21cf282cc5610b21415e38590558f2e1cf2829c70b0f221cf2828c5c90bf13c660928f18a06f172481b504f8f523c6a826c62d13be2692825c0db06b141263fc8874a08f14543d486ab0e794116446863aa08727fc48350418156058c0a240ff870603ec07f8028929f022c4a78298a07f142c42387830e5d40f600f806ea077080c14c50398d8a12ca81bc6490bf13cce29c8f32a06b1a4424f50339e2a022a817c053005140b628588470f061caa815cf590969409e4af807b0e060b344be80110531409638182032047242c4715015a02a0a62810c979139e17e280ccfa700d9405e4988a00a02b259c471501189fa1da252fc20714bd403e0ba8f38967f0a2408f8b3ea01b0a24193500b85aa0a627ebc0531fad40261028028a00f173c0a35005890a292e3d083268d6b05d452546a78d4e1ad43ed4a1f8bc6287a7ffc88d11f53ff608e82729fef3e64232434d80720d327f8c0371fc7014c7f14fef9e2e173c0a2800f12f13fb62e78fb3815605227bcca0b134d3cee01a8f3a9e8f09ec1944f3b84f601b279cc0b502a13cbe2378fb29db3047c79c4ebf8a2600ec2be84a29cfb09d41934e7789922a7a60bc5370d8a1db259fc4d700e92cb608c812107052b8e29b84b494bf1a94360868e949702d406f4a498bb2176c35387da94830b3414d4a398dfa0b443ae42858d8a12da139c273050a0e0a51bc27d065128ce2898a3e90f7020443d4a3181ea3d1a514c8a10cd9289e1cd8a5e910b10cc4424a218a663afa372c5390dc9287e29c8b2c912b14e444a4a1d967e39f250dc07d202d28664038a2694270a8c7bc4a09901a3cea14bc07f052d0a7603f829c8d7b201c35e46bf900e1afa35dc8070d750a7e03f829e853701fc14d4a0380fe3cba1dcc32d07710ece19683b2902f200c40b481b9006206a40ac803102920664018818910720144414887900a221a440c805110112be24984ae828701f40a1414980fa05220a3c07d028d12a624984a8895b124c256414580fa05121a2c32b0689022e03d808a8957124c25549ed885a305a4aec3331db113964ae851b09c927a629b8ae2933b14e473b4985933a26124d7ca29135d240e5148902931f28a44f6490b931e242a4c6c98f1319259e4c7896692a7263c4a94943931e250a498c98f126124864c7892092fb28cc4be40139466004a4a6ca33129917564f485d4816327a405849ef942627ba4b4ca1312d1248e509892293d728e450c49e3947228da4edca3913d5251651c8944928f29044a349cd93c6292a4c5c9e31315272e5048a48939328244e54905944224124e1ca211391268e51089a2935b28c44d64979946225e2480ca31120127065188a02936728c44ed47c1943e1f024d8ca1d0f8126be50d87c08bab27342ea455f9386157a4d6c9c10abd13b64d884ec935726bc276497d935a13b24bdc9b309d925e64d584ec86cf25f41b3492592f60d9a481c97906cd02c649280b08027240c009490b9216004a483c907002524164828012920324040094f67810206d20e3c80b038d236e21d88da92e315a44b84f3f901a3d9a46fc8df1e7d3d264068f489ebb02047ae41538102054a0a7c081029d0556040815482af02040ab4897901a225a1e4c33307910f1e19983c6913f203444f4899901a22620a8c08102a12276406889c86b30cc41ac4f05901e3c12365c80f0d953c0e3f68f029e032044780458f9022163a2cbc8110b2d164640885908b2b20442ca4fe7886240924efca0913bd3f8e2658070869b0e0c090834d01b93f7e01e85130af61ad42514ef38bb63bca7ebc4cb00dd3f362c484ed095626b451989a09f8b13bc27b86109417278c5054fc38d461abc3ed4fbf90fe1d727cfc11f1f3d3ece23f8fa7809e3e9a7d7c46f05b60c9a7d3c05107053e7e7cf80de9f471bf43ae4f9f803e01b248cc98f123101de144807580ea005403b47f78fee21ca7c5c50f0cf6155a11fc281070508de11f801b046d3bce2ec87da92bb257429185251de53dde145838292ff0d9c4ce897e927728cc49d468d8df21bdc34686ca9ee3207447f4f5391863a927a5c50d09393d0e01e849e9e7b213c3954f39806601b21e2c33308920f12745c4e309c2136c4278e8a9e5b0ccc1e243c386660f0a2c9c8110b2527d651489f49dc3)) (q (ReplayFast.packedGroup 6 0x43f236ec0d509fe13d41cf818506b24404400860e84b713fc27a839f066246cc58d91a90dba184430a880117463f2c1ac81fb10ce19b471c8f871e4620342288f191e7e09bc12d46dda35213d4012839f1c6246e453c87fb1f723f2c1ac8283083201c48da8a6f047229dc36e82fd06522a042a48ecaa3730e7c5d186b1230546de117849900e146d60408d8d02c6369a58dc4f509f6155c2a984d5236929e653c85ef0be62c6a53cca790bda2a128dad1b309fe13d41cf812d152a03d48d581fb1c623f2c30a51b389ea13ec08f91a92363155c8d7d1a91a5635dc8d6c08f0f6a37ea8d5d1a91a5638cc6bb864d011e38e43db8dfaa35334ac71280911aed233e4678af2a34f095c17251a5912206c432051a39242279278ac19f14363c548aa48cd88b6212c46651a18dba08e2501c203140521b643687daa33f19dc2a9519d873e0d5289dc5072275466e2b985be9caf395c2fe50c9a192152a76bc0151dad46663ad8a0d92ce283273dc52f099e014c25b4b4780d239ec062494188f22d1a274c1ab03e9139e273800f09d246541d88941232f242414e5195876205940a45193817206a40a85191873a0d528c7c34f0469038e059811b01c543b627890eca31b00dc250518b872a018c1335189873e036409646bf8d161afa8c3c41310ed207e3f9881f15e6183a8c2c7a70a2215527a1c50d1e85081e11c8237040e0d443ed493f80fa1c0c15683b109da25ec49f89090292003489244ab8986010c2c4904d0955460e26b8a3ea303010c256517f90861c928bec66f0aa545ee22082dea2f31ab439d51778a1a131c24e4a8f81f22a3a8bac4f10aa545ce3fc858286c7219439d411789923d0a088c11706c60442846c38d102d015602a908ca2e314bc2988596a07314dc81c516f81f2164a8b6c015211d45ae013823aa2d3144c01b84a2a25f149c89751678a26126a8b2c5b50fc6205a8b1c6070ff221c28b0c63708a222728afcd77012e38928adc03d094544fe6b682ad1af93dc66608cf5033e32e2634c3330662456a5d3c2ad1bc115162a28bf30a8e2f8a2a2c5450a922f925cccb99178618845e24ba5a27e37da430c8611ee12e8e06c8c688e5f064c0fd40f7974a2e9c2d08ba281e703dc07980288e4f1c9c26f872ea2bb32f404b8ce4a2b7061423e8867084545668a38cd2a2af025c6b5511b9e82446c8a98d56a28f338404b8cb89f23359c0558d64991703f40144c6f8ca216246314c6990023aa25b5d1471be92d9e6b280971b152d767008d7d012e38aa3dfd0af1c220abe1578dda8877407c402843b223a1efc4bb4b59885e0bbc1208f908b7316e45b38b6b16b216845ae4b6b8b52168c6374b678b72318c5ab85bb18d116e65b585b916c616dc5b345b98b7a16e46454b6b8b3e16942d38b6aa2ab0124293808aa2a7025c69151519e8234a28a7c51d0ca2152a857c2b10566373a51ec7e5215d243e3f583eb068e215c4878a3ca29b3ed4507514b8fd6214273ac5211ce94526407880d0ed1451e15a8dcca28b015425b5143807203728a0cfa700e544fe6ff85891bf544f637e851f12f12ce64468b38a277172428e897ca16701fc8594619809212b2309c61309e218621e2c835078943be0aa90ef02a144e643f862ea26f11e41925135836206bc139513382f23d72898c589225f0124255512d8bc606b431e50418b9e4102895c573206d44a623e81fea24f0db4096412382460d2c06e51258e060a72891c04309553e461c78f908e87227444b836b0f8a19b239dc73b09e61d0a7a4c82f0c663d22890c5e302a509460148b0504a20e0a7c8c26b1f22119a419c8311066140a88fc3ad025d447621d8880a2373d0468b51198b92141c4bd511789a2014c14251158a26140a889c82f11a621c2888c50f0cfa155a778c82d20611fa63f485f510a5357e7788e8f0122357a887c827110103063f4839107c60302468c8d1089e1d8c79f510d915210cc231510b8f8a1f24319859106f6226a884c43108c5441e2868a3ea20b106c45350eb8fc616d445790eb102d353603181d91a99440e2d68816a2031fec45343c5829a0f12801c51d0a96400c31550ff886243f645d8393102e3edc23150fb905e226a87cc7a70a22154287bc5d70a72140a87ac64b0a953c2e4468f0aa1e7197c3bd854aa1e325e44fb872aa15b42b479c50ef88922572876c4fd0e79276e0bc85dd0c21255e4ed8956a1d73edc23050e98ce2411257bc58115ed439e1d785dd02a9411629c9044a1cb13b4871c9650bed43860ba81ad1e71437e2eb8eeea1bb202c37850778e861cf44189076a1b71aac75f50d7a1ae349286cc6ab20a5435e70480911ae1435681b85c90b55434e01e86b109452d165a280caa1a31c3c386857b0aea1f6a867c2030025433608580c6a197121419450c992f226da863c0ab0b9e40924a9c9531401087e101821ea18b268c4dd50c38b9e25f2860c0911a4942fe3388614a17b007c039506ba0d618b2796c8351e5941b6292906ca17727fc4bd50b98bc2140a85bca43110142d638189789357268c4d550b38e0625f283fc4d720fd42c6446876885331c0c14c4663908e198c30050af871a20520a2c0ab028942b62248154a15727244d250a985aa253a853c5e70d43179435045ab92ca13b22ccc5ab0b3212aa852c6b10475428e2c48c66a143) (ReplayFast.packedGroup 6 0x382c47588f314530d4471c8681031e005c00e915f235237ec144806c822335dc712839122be02442348f8f022123ce0408da71aee063c6df815f032a38c48338f671526074452848eb8102369c71c863b1c160a940c7825b11e6102c23e8ac314a62b045588dbf07321f7c415815f102e214c4f18a248c7705740b28dbf0cfe38c21a8c2a50102369c6f488a121022bf412d83510816382c1d88aeb15da22dc577435195863eec560434b8102369c27f84f50c2a38c40b1816502be29e46c68e0b1b7e20041a582a5031e0d448948e3886a328a431d8a72854b0a946f483511c6a0aac6ea82a71bf6063c00e8f3b0f6a46a23cbc0631a550a966f483511c6a0aac6ea82a71bf60a943cb8d8d054202046d388eb1c7242045508fcb08362d0c551815b02c636fc7188f470cfa46a2550c8eb210238e46f483511c6a0a9c6fd82a50f2e36340408da715fa103423c8f2302b636fa475caa1054a37a41a88e35054e37ec23d87970542413c59d872311d62cc2827c2a506a238d45508de9054e37ec23d879705421c8438f88eb16693c8e540872115092a861528de906a238d41538dfb08f602046d387971b1a0a8420d88671c62058c540871f14fe23ae7ca832886a30a94150850109ea0d4439f886511d50d461528de9154237ec1518dd506920d4479187a50cd93c8e6f48d77154237ec16682a50f2e36340408da71e463f2c20d886510de38e4718816314ee2a0c53888af1f522a1a791cde9154237ec1518dd50542140427a86ad0e812a8615282a115421ea4475d0811c720a943cb8d8d054202046d3850109ea1cfc7e5841b10de2a8c0b18e30854b0a846f4850109ea382c15282a9055a37ec6ea904f1c691e5e6bb8de9031e005c00e88eb21fa37ec85f8e351e461e5c3d78e3705aa1b848d48dbf00da3cec1898dd514e20aa40c08e0a9e4737a485f8e3521fa37ec47582a10a0213d439f91351c162a8420d840f1e4638e289ac50109ea0a846f490bf1c6a43f46fd82a9209e375285fc2ad055642fa87ec2a3054a42fe6ea834f1c1523ae0408da71bd2063c85f8dbf21fa382c0b282a505520ab47188dfb1baa38d400e84fb1e7623ac8d450fda17e36fc0c78159054237a41a78dd505560a8c71a8dfb08f22a840ff81f50046005c0c780df20fa33b419884f509f63b442bc90fd0f5e155424c9076a1fb33b40c78331002e00748d48683226a01b285fc2a10102369c6f4850109ea057c0ae8e311c160d3c6ea82ab054638d46fd886f0e7e1ebc3704aa58fbe43f231dc40b081e2a920dac081036a13fc27d8ff911da235431d506789fe13d443390bea047219c30a4ed1802e008c7684fdd86fe0b9a7ecc4ff09ea02040c4818d01b6183a7e4c82d11053e86305818c9f2b0e743ff822f1d513c8e53b8a81118a42045414b43914242047c34047914223044638ac315821fec8334045808a011c4814b2b87420d6258dc18b0bd2214a58cc3a10fea3ad258ac60701bd2c0e20d841914dd2aae20b840115612a967d08ac095473f6454148eb8f5e44421fbc50109ea0e7411482c1058e3ad418c87ff0ff61ce21a9c2cd15ad096e1fb8f96831f063c12d835311d529e653c8b2b0bea2c52550c50109ea29f63d688650e7d23ae8d4811f1b7d0d4e370825b8102369c12d818f09ea13ec1a98dbf023e07a48d8435384b603d40c780d501b202040de81b50366113422883530a0213ec6f48d771c62057c53882cd05aa37ec71b87a30edd0d4e27f84f50cde184212dc18f01aa036427f84f506a6096c6f48d77032a29ac0ae815f1c1638c41a786171baa21bc20c8e3505562a2a12dc25b1b7d0d4e0408da684b702046d3818f023e13d427d91b1031e036406a8a7d1c62096c0b28e0b06a635dc6f4839f0d0219dc0f98e390cda38cc0cf8a93136a2a847f58419115e3f2447588d11549096e6bb818f01aa096c5358677160529f627f84f50cfa1842149c4471ead0a46148829320451b7627a84fb03de155a0c7caab073e13d40408d8d1bd235dc6d3818f0dba04ac0948dbf06f60dfc07a815b032a29ac2068401082e23ac16e82e70f463c7403583288dbb063c0408da71b1a2aac1cf84ff09ea005c00e86dd02b2058c718867d1f2a18547f58fcb0832219c5798e391f0e3c8c4688a7d152a2a8c0964a7d8102369c6bb8de91c6643ec0cf845111d51b760408da71aee2aac36e8a7d0cee07a4719819f14d529f636e825b94fa005c00e825a8dbb07bc27d84f51556154c2ab84d5235d063e0408da71bd236341cf83591c161f141d88161078e29d40c481ef0dba063a581c19f1c652bd6437873e955746a426b839f09ea005c00e849d093e01c41178ba28dc335dc04a8e2484b713fc27a808109f6096c06a81e10dba063c20b86e11002160c2b0863d154646a471891ab0aad2a8e1cf8ba309ea00948db8a3f00d608e2370c25b0102035436e818f0802105c20d83cb03c207b40de84f509f60e7c58d8ea91556155c8d48e311e3e009403582390dc22a8a555c25b01aa0e7c0f086dd09fe13d427d8aab0aa613547af91b31c612aae12d80d5073e1b74040818f082e2c6c754802523520a0c8d08070954729cc5518fdd163217b45a14aa395ea2a8c5618b0315de2d0c555843705fa0e3c22f8fb7102d46ce31e91aa963713d43ff84a295eb17b457a8b191fce)))) (q (q (q (ReplayFast.packedGroup 6 0x1e5e7da881487d72cd459881bd15c20fac4758afb070e23847c9879691d7009400b831708f23eb2470c8bf08d11e5e59a8ae107d61fac0ac8501010213ec1a28347041202f406182c7162e11e4098842312ea0f24223876e8ec30b4c8c3887715d22bec1e58419083a10b45708a7f070e117c4ca89911ff6407c3b083470f761f747c48b37116622023b0c0bd01862c5c399c13122c51b86702863b0dda2ccc46288b715f6461c59a463b85860b14012801704763df420b814b14fd12463cd849085f70bb417e82fb0c732b4457d83111551124655d84f51442293427d85570aaa444459886470cee0c041f683571c0a38e419486ed1666116604080791be636046d88e471c82392c38185cf0a56067c285872112fa43944ee859d0c590fb618081f103d629fc54e83c708f221dc59a872107da38421e3c0811ade2a446cf435795762cc41808025002e2bec1ab88c51ef62ccc840823c86af2cc457d8329118a1bb4599435389ea288427d82c3058e1e8c23c911116622bec71c88c5117e22cc5998b35166e1fbc7c44305808e2b841c382e90dda0c2c5998ad10fca231421784671f6e4232088c84307b20442169c081080e3d6a14bc991203e22020c7c031218d05760b18d8c82232b9456e83e315dd011e28084f501020ce46f48d771b4e0a94023815902220f2c1d8815d05d20b340c6898707de0fcc22a845b08b2210c71c8dbf031e0a5c1d087f516320d640c18e31109e38d43d286ad0e710a5e47c88ff12ea3ea4563418f82ba04441528339008e05646f480811b4e0ec46bb82cd031a261c1f784591b7e116c71c868122bd05766f480811b4e04441d88047054a37ec0ae8e392102063c14b89751fd618e214bcab115ca2bb439988af118e1fec5788ae70c163e220c7cde90102369c08883b107960a940c78017003a096c5588a5707ee2a9c036879682bb37ec6f480811b4e04441d883cb008e05641528d770672140427d815d07de261c0c682cb05aa38dc3d0876f12ea2b9424288d511c23f620c6c9d51e2e0a6c14b84eb001a05220aec8a11bf637a40408da702220ec41e582a51aee339c675818f08aa05740c68dbf05a60c14217819d06ad063608883cb07ee37a40408da70762011c6bb84fb037a06540c6835306ae0c3c7c586e086af2b1c4118a8c86a737a46bb82cb05aa292c71b42d382220f2c0c78ceb19ce37a46bb80811b4e0a941d888a102ba0fdc6fd8dbf060a0b4c16a90051c6d0b4e52a82d307220d2e5238f9908cd0c1608883cb07ee063c27a8017003a13ec187806d1d4246a2169c081158e25d41e3882315b62094546819f110505760408a5315620e447ab8823088e2a2c556819503362b5a088c04702b20a947058417160610345558ac3156610b40888dbf154a060456083a10fea19b4754815d1bf61ecc51b415d854a011c7058417081a2acc0888aab085a05645818ac3154a2b043fa83a10cda35dc6f482e9059a2ab4170879906122af2088c18f054a011c705841714a610340ec8ab2808f0a940408da71aee37a46738ceb031e011c5378a4f02222a140ae8e0b081629dc0ec8047054a29bc6758ce71bd235dc0408da7031e293c0888a8502ba382c2058a7707fe29d42168391154a2a0c1d087f50cda22842318991203e0b4c6fd82cd14e20b843a28799221e2a045438305089e3f8453642d3831e011c52782a514de33ac6738de91aee02046d38111150a0574705840b14ee0e441ff8a75085a2a9454187f5074219b44508463132a24d46df82bb0f663aa405e8a29022623ec0fc80ed14f5057604083cb07620fdc53a8a6d12ea096c7ab8823072a2a1c53b844714d622a4538819503360d4a088c047054a02046d38de91fd62c0c53a83b11c15011e0408da7031e005c0118111008e103c7e58e0b01be05942be8e30808f0b4c08880811b4e063c023815d03fe36fa023cfeb054a02046d3818f1c1610645298ab915662ac41c881d7008e04dc2168e3908c62a2c4338995132238c449a901f02c617bc0898ab501d203b455b8f810ac22b142c8861b1f910b4e08882a5031e0b4c1ab8e0b069610646df8a5303a22aca1abc1110102369c0c78017004605840b28d8d162a38c21a5c1bd1fd60a940408da7031e382c20c8a5315662ac41c88137085a2a2c786834b1c72118c472899515820d467da881a869722848408fe485a704440408da7031e005c011840f1f96382c06f81650c0e38c2088c0811b4e063c088816102ca36347688e3082230444450908106960a940408da71aee063c70582d31b7e06541a886391f7a26d21a8c40b039e294a169ce0b06960a940408da705a6096c20581eb06ad0b4e0de8e0b022222848408351069602046d3818f0c7225d42128fc10c763fd43998137136a0b4c1c8839314c90b4e43e86470102369c6bb8de919ce33ac00e84fb0326458431b8f8108a21d8471981bb097614ac2e8862f01d238644f280491242022c16682d3092118ee45090810c723f044ba80811b4e35dc6f48ced031e0cc400b8ae5159204dc16682d5136a37ec71b863708a21e8c18c8a27203246a2088c35106960a940408da7031e005c00e8e3911d62374477863b1c1623cc0de867f0d0238c40b18a5102222acc8af91a91bf60c640364a5194ce29645348a6508662a921a8c34b0102369c1a88e390c76) (ReplayFast.packedGroup 6 0x28409c81350a1214fc02f802f2049021e012801715760bec0d1808704720b8c7bd81f30651021e0d18abb05f601941f68a9d078e021c23c83110415021e0328abb05f6068c1e3832500ca068c1f68afb1fce2a745988abb05f606f41268087166e22cc1488b2f052e0b9c3a283c907261b64599429785f606f400b801d06f6111c57483cf08ca26444c0901f1de23f2409b861b0c5229fc59081ef0b2a164453084b10ac22c2c0378b170b6646a2148cb31166e22cc28084fb0d6e1d2c3b482e7088e2ba41e7882d052e1192043cafb089e0b9c3b28b2f010e0e1c1c98ae116662364840408795762bec4ba8ae9079e3f9c54e81a316620bec3238065037a2934040807908be26444c98981128a021c53081ef14fe04dc6d3816f076605c46d68da5206215cc381850b0e4214fc2e690e4810f06f457d897515d20f3c7f382fb08be26547da8807065a2a74526810501d607d44818249010e1c8459a860b22261fbc3fc8b33162e23148b24087932e25a404080791c2237bc6be8dad057238ac0c08087027e05042a18d9300620a421f6cb3115760bec0de81eb03d2079457d8a6114fe0e441f283c7064a093422682e70e8a0f2459b89751e1a2cd421287211c210f2604084331166119c4c8901f1102209441683c915d10f1e7bd835785063db20d1cabb05f60194012801703463dec7b68315850608e20d1cabb05f606f4012801701462bec0d18aa904720b8c18f838f03d207bc54e8fe714fe0f9422f89911302407c18a861b0cf20d5c59b8305166a071c59988af1be6392c1558dde86af25d44688ae9166a04dc4159030862b0c5459b88dd0ec60d4e227889c862b0c54574882d076d0c56040844707921f4441a8f01166a2c8431483048347028c57d8abb09fe009400b84fb06262b440d181e903de0ea454e8a7f010a0f946b88d6d1afa0aac1478d6b15d208f41a7827b12ea3d7c59b8b210c8a18a46bd41a395f610bc17d8065037a29841c881a3153a079453f83e508be26444c0901f062a0d4c59a8357166e25d47ba8ae886af10bc454910f0eaa1b545974353872223a43748f0d0d062ccc59b860721d62c5a18ac6370cf218d459b8b210dd22ccc45785a91c710c1645488271105068e57d8a61072210bc17d8065037a064c075808503ea05640d183050d06186c0d389491332117c1e583e710ee2cd2182c4f5002e182425141a381d60e442178647149a01e445088ef11d223742338b33166a2cdc4c889930fbe0f9c413901f128e278c875911d1106068c42988510eae1d4c2e8850b2041028e18e830480cb028c57d83150cee19f434081f303d62a740328abb05c60bec1f68b31063a0f1a032c0a315f60c540f58a9d03e629840f886810cfa19dc1a984f5002e007427d9187166a01942aa8b3107ba1b84186831708de23ac5688aa900da2274840808500c6287469f406594c229fc00b801d0046153c18d8b0b00de0b1416180650816450c7e78d36862b028c57d84f509f6154c2ab86e716660c5418d82c5058611f420983eb04550c56375830595760bec012801704720b8c7bd81e7062a11e454e820b95a2021489f8d7081470d4c27a84fb01460b8410587b50aad082e1a980a305c20b2c31c8455037a02040128017003a19dc33e868108b229841c8835705420c2c1878aa900da2cc403188f3060a2ccc840874315c208ec59b832b100a22cc2338d3f1ac2358c6aa8d491aa22654022852d033e1d24105894e91e710ac219889d166d0d5e53082e109ea13ec1718313049a155417386ed06ae0dec5998e390b6a16a458b905916410b8e55d8a61004a005c00e8aa9047201b403182e288b31a0433e86770c8e0d4c05182e10c7211540de81e903de3f9c47987b51576293427a84fb0aaa2cc419486ed06ae2ccc22c8e3891e711540408025002e0c2c1878aa916620c145999081038e0eb411d866d058e1f14211843b888e0f22182c38f118a119c4ca8fb5147a205457087df166a106443b40a386a618e422a853d037a13d427d8ad1085e23cc4da8a210aae155459883250cee1a04376830516660e4c4628467132a26444cb8fb5124610ec0518a6088772b448b285a9162e2c842b0858f141216442588b3701d22b4c59782470875288656887b511e5028e0f48a9d010a028a4dacad111e611543da832691e710bc1a98639004a005c3b088f30c7608e2479c3530c7223cc3408ad891e706f470287dd21022ccc45d88af118e2cd459b8b250cee3f6a3eec7610412009400b8ae1070e1b7411e82c50796117c7c983448ec33dec1618aba8dbb1f743f28b33075619b231cc2e905ea12461708ad086a70d4c1ee879b16610fae10483cb09fe13d401280170822102c20983f914fe2b8411d8b3515d21fac1c6831110560d14568896d086a260481883b5026e0b3454e81eb164a185445c85f31d1d0f7617b8309060e18e21a9c49109ea28843a2853d037a13ec3cd85570aaa444459886770dc21d8459a83dd14fe1b740f881e514c22bec54e8fe7072222fc23389951322265c7fd8981203e248c8878b3712ea2ba41e9882b20620fac15d841706a62b843f58347021602921f5ce83033e3b6a1eec1bd0e8a2cc43b08b3501020fac8408b3311e62bec0f5830d0816096c54e8ad115d2021409b83dd1cb123ce3ef88b707d20e4c23488e1932a)) (q (ReplayFast.packedGroup 6 0x21c0fd841d030223ec096844f1fb9021e3a283ad01ea113409682e7017a095c1a38b2f0fd61d2c59a88cf166d020e57d83cb164a06f420c83ff082e42041d08b3515d207fc4508ba3105611a47888b1680c301940228f6d00ba2c94012801705760184599827d155208ec84087f5090a2bec3d98b31064e15240d181351c12018c5748a6107a2229c53f40619eda46a401280170b7616842d68a6116422c5c07c918904fa08ea022c08715f60444022806105850116088805d164a009400b801d008a0aec13d8f3b0476049408f804706b2200418d404585d20444150808715f6016c02e8b25037a293403c82c70796020c20b841d080a2b8459a8ae906560e1c46087eb085a20ac4f689951322265c4c98ffb1302248c4f18345068e0ed481880a50142214442980ab006215242a0865903ce33ac022408382220b1c0438afb00b601745928065037a13fc27a808114fe07fc092811f0106362c6d281631c4e18544338af31c5e231c599408394fe0f2c17482a1164a293403c85490a822cc418c830f15522b441c7842f0482117c4ca899713262564491894504ce0284041817102ba05cc0558031054a0b540f38e491c6a1e843328e4a854b13fc27a8de91bd6199430a88671be5079e381820320861ca20aec65902b905c604081710cb2369a088c06500ba2c9408881e71576021c57d81ed05122aa41718125023e0c541528ba31d520c6e58b87f50b5a2cca18acabb164a13fc27a8ae11efe0f7c6ea8dcf0cca19646ef8dd7052f061481142958b76087e3f2908c83db374c6f382ab1c55079e012801704f608e2088cabb05f6009400b83151ef5021e0328025002e07540438abb05f6028c7bd8b5d1bc208ac11e82ad081e37d2051cabb00ba2c9403280810146121423c8b311f2e15245748e0907b63a9459a88c315e62cca043c05d00ca005c00e8087153a079c10f4087964a020400b801d0326021c18d830d062e23ac5988ad100da096c2a4808503da2ba472e813714fd021e0128017058a0b0c8ac840b082611b4208823b045607dc137915d1e3101760328017003a021c02e81f103e607ac53f8a9d0222087e036806f062e0d6c161847d08261bb411583eb166504467b6830d11d62b4412d813915d101760438065037a2bec02e820b15a210bc17a821f15520e3c14a8111114223bc474846716662cd44ca87df0f2d044655481111b02021454e81e914c2018c69a411195f62aa41c782f5085e06f40128017052e2cd445d88a916662cdc840897515c208ec08882c708be108c0c2899103de0794341894714c22a7430d80eb1f8d0a5e1698ae9052e29fc20e860b10ed0a5e120838f05ea10bc0de83d108be26544ac8139153a07a4530806304d504e6042813702710a560de8065010e2bec02e820b15a2087c5548017003a016c03681e903de2a7453f8085052a2b8414b90811666360445788bb166e2cd441784190ff621ca14bc1bd11422d6214ac241071e0bd421783e108be0a4e4ca895904d5087e18c83570585082e57d830f05863db4030c28300bf2aa4181863a80bb2bec0438065037a0204598830900be01740f481ef153a3f9c53f806104162b4418582c31eda08a403587dd16162a642a38e9c8417082c57d83090102021409f8ae9026e34e472e806b0a8e2c2a09fc3cb027e2bea105c3cb15f60c247a0830b15a2021409c813715d204fe4ba840704163e147fb8a46827302046b34061858a0fdc1858ae115a20f840428d7080bb017c12e8b31010e019409c8f4106162b4402e827d058d017657d842f14c201740308f4107220c2415081bd149a01e41e582bb08be3da44c88981203e082c5748291166e0a4c59a882b20620ed414a821f1296240409d813f14fe079454e413995f629841c8805f16620c240438065037a04e41ad83cb052e2b44185824d05860b847f982dd04521d147f381f5089e1f7422f841d166e22844c88b35203e443a14bc3cb15f629841c88309037a10bc22f89951322265c4c98935203e248c4f1820b15d20a4459b8293166a22fc415829703ca2a7404280a086b70b1413d82c682732bec59883090a0213ec88d830b15a20d6c1fb8ae102722ba44ba882305a61dbc59b8a9d166a1d3c04283e31d010d6e57d842f14c20e4418481bd0796117c4c8901f04162ba41488b3705262cd441588bf052606f457d842f14c20e441e5845f1326278c4ca89351f6a0a5c0f28417153a2b840428d3f11b228f45994297966a0f2c57d8a61072206f453f81f508461fa47c08331073a2c5c590835b01da02f40874293883a3c340fa42918e9e22cc416911c841725d42038b3711b62cd202fcafb16620c2404382a100ca06f400b801d155218ec1c7832700be2984036806303460f2c15d820b15d225d4203840507fe2cdc59a8a7f15c2443405f87eb14b9082e0d183cb05960e3c18481bd01020cb4216845f132a346c6948d311962348468b8d1f0f0214fc3818045040634d44a78679033e34ba0d1c13515d204e60408d1b1a420ec4692405f95f6021c032808103d207bc54e8fe714fe017c15d813515d20f4409b8da0826b0204149405f95f606f41c78309058e0f2c22f89971246264480f8a4d09ea020402f81351b4a02448c18d1a826b04dc0cf8ae912ea101c59b83051669017e04080791ada359c6b58d751afa) (ReplayFast.packedGroup 6 0x13d430d88870416290c372896f0dba0d12050c025002e2aec11e82fb1ef5020e022805d00c22bec104808305861d8417e8aba8107011402e806115f60a2414380830392076454e8a6101ea04ba041c04500ba017c570806115f60e1c17482090512020c55d831906162b442178b31058e0f2c09f845f15d2264480f8291166e021c54e80851ad1021e0408f671f0211447de8b2103662c9454a8dbf0b462982030c05f004a005c0308abb047a0bec7bd80870512020e05080831a6202346be40a18556020c6b6808d1a41021e6d98d6b011a0a2468f406180be01841e5831115a20e8c570831708260fe420882c3166a08ac5748a7f041220ac1ee8435166240a459b808712da260480f83b520620b3c09b8887153a186c7b34087966a1fac1a2838d0dd22cca030c31115a23e5c5748061062e0b12030cae115760a3c1ea8de280bf0e7402f8afb0622096c5688ae900c20fdc0438abb153a0a3c221848709160c740da8b31166a1c841ed8ec080c3096c574831115a2102c207840d15762cd453f82fb051e052c6f7831d0e422cc202fc39d008e017c1e58061014229fc0748abb045210641ff82c3166a2ba4174830b063210b44158ad1166222fc23289911326260480f89e32062236c3f48137166e2c5c54e8f8117463ef45908a610b462c92074c39d00c2017c02382fb1b6e020c6d9827b069e04a468e8d8302162982050c39d00c2017c1e58047082e100420d8abb15d22cd417d80a101aa036c5308b170b6a16cc59986ed16150286415842d0102062c2f480a114c20e4422f8991132626044f18f0f15a203a459883131b6d03a639088bf10a90286040818b073a011c094812b00d603e45858b210b3e166c5928609162d01860e481d903a62a745308a7f01ea0354095405f81020fdc55d805f1b7207640e98a6114fe03540c4405f87ce0f3c59a8feb15d101760228081155201740508afb06060e3c0308a9d1fce0724074810f166a044402f80bd031229fc1f48db882230f2c1ff841708be2ba453f8991105604dc4c0903080bf01740508afb021e2cd40e4805f15520e3c18182c7041204445748975026a2cdc56883271152090404284671cd626543db89591eaa099a088c1c9010202941e98e991d2204dc06a8a7e821f072404082d308322ba405291011f4a29fa074c04500ba028457d8061153a07247f38aa9071e0c0c012801715c208ec08782c70796117c4ca899113263fec4c089e301d2044459b815d068e1f943f58b33166a0eb4467415d95c22bec0e48017003a02f4094807102ba05c459a88bf11762cc43738b3282e3228420e81c714fe2ccc0618f9d118e2c5c3038b2482bb02f4574808102ba107453f81371f3a219c74d415d95d20f2c5708081166a108c3f5882b163504460748ae9079602044168ef1026e29fc20e8b350fd622a41a38853017a17a40c540e9879625d42038405166e2cd453f87eb104e22a41a388530bd23e72030c045010201845748449036603d40874061808a01740508afb01d22b8480e8aa9071e0c0c040810f01ea01840d9812f15a2114402d8241166e0a4c4f688a1115e22a459981c71669043e02e80171552028457d801d14c201b40ec80631a3903a67b3861b15520e3c1818081008e03a41e5841907fe105c59a8ae914fe10b40e9845f1322407c1828b371f7a3e042288b25164206cc2d180f514c103a680e882315d2029407a812b01aa29fc0e983d11b7102965548081002e0074530806d03b2018c6a68d470762352a050caa90102009400b80a1041208ec205825b058a2ba4174830d065a2b441208435010e2a747fc844303662c8407480f5101229841ca89552315021e12d8ae9010a028c0e181cb037e021c53040a38102399473383b11ca9028604082c3058e0c3420583f908d610445688ae115d229fc120843501422a7404281bf026e3952050c389065602047fc81b3164203a407a880912ee29844998063039e02fc087405d95520204012801704720b8c02e80a1036e2a72050c081014236cc6b581951b35028655d8f7f0106072c0df8087964a29fc06a8fd280bb2aec17d8017004a08e47bd82e315f60c7c02e8061153a0724041cdb500cb0aac6e2406181023b1a02ecabb05f6005c01282391ef60ca457d801d1b6635ac0ef8095011a2c940f68d1f0a9e01c2022c06100ba2ccc02283ad07560b8a022c05d1666018403280451eda13d400b80a3010e3db427a801706521b9c24f405d80c2019402291a900ba2c9401280170b7616842d68a6116422c5c07c9189047a020c5548f7f1ed5020e02e8b25008a01947b68061235216ec53085a1164216b458b80f92312020c5708abb0752028c57d83df21ad020e57087e5071a0ba40de83cb08f22bec4638469132a3fec1a283471efe02f47b18aa880c301940228f6d05d246a402e8b25037a018416383cb08f22bec0418b330b7616842d68393118e29845908b1708d203e44ca91891f6a28f4570408389ea005c04180878dda127a041d1a91eda11e40508afb05d22aa4043838f01062b82050cb2514c207fc2d185af16422c5c2b087f30701021e7b6847915f62c9427f84f5075a021c579866d103e2cd43f988c1162e17b46af4087875a11e457d8aa9071e0f2c1748b25037a22843d9846916620c9c4ca89970a923fec508878d0e8a))) (q (q (ReplayFast.packedGroup 6 0x20ac1ed885080bf0e648b240478fbe205a022c0ed022500961c987df07a620ac231900110a1008e28084f501020114023802300be2ccc0418afb004a01845748f5b0f4a1ce2030c0610f2618e405040618a0213d439c88e500d9009602f8b330046011c022850109ea009400b908100c21ce439e8af305820eac11d408380be2ccc022850109ea01ac041405f8046011c022850109ea017c39c8b350e82028c0528ae901d22bec07887950f560b8456882f11552237c1d183f7166e122457088a308860f6454e80851d0503c602280230a0213d402f8739166a011c05180e915f602945748f6d03aa1e940408489088a110c2208b37153a2b4445180851c2a39841d88e7281d3029457488bb0c720f4c3c98e14814b3e5c09a8afb05ea2b42051cb350a0213d439c822b15f622ec3d28e0480bf008c023804501023d6c574805f0e6a2aec17d80a1882a37d202fc0811eb62ba459883dd038a017c702806d11da234c57d8b37072610b441684671322407c148888115a21d14170406d96620f7427a84fb164a155c2a484151d91017e45088c5118622ac57d8b25166e123422290fb0cee12240ea8f6c8047011c022850109ea017c0368b330146008c598873907ba104c70288c515f5008e38a8735166a008c57d88bb0f220282011c735166a1f7c05183cb0e2a08ac1fc841108162ba453f8ae110560e3405287951eda075401188510f2e28ea011cae114fe020400b8023114622e459b8b251f6240a40f58ad103e62a7453080dd010a04dc05f8e4e814b1f7c1708ad1014a228c45c8b37164a458409c8a9c814b10d44158851146a26041da82cd1b01028e38a850109fe13d445088650e722cd43c980a115f6104447a840b08fa29fc30a8b2515c23e742f9838d121d02861708ad1166a1f7c1e583930c7210bc230814b132629fc4f1840510a220ac574406d80be0f2c02380450e2a140427a806d1142219439c8b3511e223bc3c988d715f62c9459b863903be10cc413814b08ca29fc4c9841713c6452c570406d808a140427a806d01071ce4030c6e9002e007480d804700c20112036d08115c2017c0238045002e00740118735083a104c57981c7166229fc06e8afb075629840368309017e2aa40318d4280bf011c022850109ea005c00e873d0e82219402f8b330dd2071c03680618f4e3db202fcabb05f6011c022850109ea1d044328e050e7a017c57d83fd15d2378414790530921017e17d88c7115e2c9459b89751f523c345748ad106f22a72023c0450a0213d4023806080bb1f941a24047808a140427a80470f521ce2023c045057a0afc02e8aa905d21cd41698ae9008e2bec1868ad100d62ccc02f808715c20f5c53f8fd10106218c2428d44810f0e6c03c4083966213d404084fb164a155c2a48f5280f31fec75a406b91ce0e9c579405f886a09041968b3110060e5c02f8e090a922c944768e1511561dec59b8f491e1a2c8454e80f105ad017e59884f509f6155c7e888ed14fe38544558b37088a3c3487d8a9d0cee06fc04280a2808f0b4c57480450e6a2cc415e82bf00ba2aa41748715071e10b4023805f0a7a01ac59988c50f1e11847cc8a1480bf011415f82bd05a62ba4023805f1c1101ae3f780450e6a017422a832705a62ba415f850109ea13ec2ab855511ca2bcc0e3836d06d6029436b82e722223e243b44047879a2b843fd8b19008e2cca02fc0450e6a017422a832705960b4c574842d15520e3c1968b31057a0afc15082e9149a01e42a4853f0a862c9402f8b37116620b4041885f11ca2ccc0238dcf08c226444c0901f1de20ed47e488810ba2080c3a49014808f0f341e88ae114fe011c1ae910100d5020e71c8e15079a0f445708a7f0ff62c641ae9101166601ae06d8a610b6a2c5a02fc549164a0e3c2278f0d11a643ec79f8a9d0c3618cc3b281c916422cbc40480f104860d9c492894912b6069c048826a80bb0ba4022850109ea020402e805f00d60c5c1858319057e2bec5688b310e720fdc7ad842f15c22ba41c383cd08be26444cb901f14220a4459b80831c1215242a38b251616234c3768b33118a3852041c501008a13d439c8b310e2a13ec29e85570aaa19dc34086ed1fb62ccc3a288c50f1501ae27a8501008a01863d4873c80bf0174022850109ea017c39e874120ae2aec3d687af063a0c4c6df8afb15a201844378e690d122c9432c8dbc80c302047ad8ae9079e0a3c753405f80ba011428084f5010213ec18b830b06320afc57d8ad10e720fdc7ad8ae115d20f340518ea7010a0b5454e8ead010e1dba02ec0450a0213d404081bd00ba0c5c18c82bf15f61ce40ef81d3164a3e8453f405d837a011428084f50e7a1d043d687af063a2bec0ef81d3164a29fc3058688808b011402e806115f6020c050805f039207640ef81d3153a29845928a7f1ece407407a812b0c6a190c06b8b2104f601ac58b8b0b0b36375202fc0a105d2020c022805d00be2b840308afb070e043c185831901d22b445988a9d085e3d9c043861b166e2014459834b1109043e0128017047a36ca074c30b15a2021473182bb1cce028c1f18ae905a62cd2050c04500ba018457d81db05ea2b445448a9d03923664022805d00c22bec0ed82f515a20f7459886390ec62cdc12682dd088e2ba44168a891fce1d1402f80a1058a0f2c0418ae1070e) (ReplayFast.packedGroup 6 0x1e563d4827d0d5a1e54375473d86da2a12378c7a90e761cf482b832906461c340358f050de12a1e0e3806b03fd2a161b582e690f721ec0a844e189c2138c0a4c149001a0a721f5c2890f520afc1f5486b857e1cec435907686af175c0c183569507083448043db8cde0f6a540c58914ff194c43f8c8c86c70afc1b14a7b89fa185a133c55914d2143c33d8f3104ce1a3253cc17501b9134626884b48d431a848764a779ed234ea53ac7a920b529ce29685d1033e44e23b0c7a90ec129c60198071212201d2537c3ad025529b644d89f90ed529961448fe285b30b64532417b82f63ce2535c46b1f4d29a6407880b0ded299e19883350469299616d838294c302ec3ed4a5f8ee60c92152c50f054929760bf8f5c94b30ec4892800d02851176424845d07e9295e24287b320190d360ba834c9137212446b434985760d223e8c6c5207245143b483810b221f4444d4a55884a3ee420f4a53908e235a528c0530971114e0d58452949f16d440c4a4d8dfa1dd43924a4b8cfa143c30a4a3b901a044251cc5c90bed28de013801b01c9289e0198a26946b13ac2fb4a2989ee13c42aa434d816a0d32513c1831f3d288633b8558943f047c03b4a1d8cca1e042a548d78eea235a301c2bb0c050a1623c82849433202c40688fc942b07fc07a81fa94031edc4c2477185761dc24f9c589074126d6421858f90fa23ea02bc7b30a6e1b1402b91450b1e09d24d8c2cb04ba40124d6c6fd0eee1caa4c6c6fd0eee1ca202bc7b300ad2616340855892ef13bc31e497592ba112c47d488f823e3d92142c2bb0651015e29b86c5050a1bdc8a2805710420e0c2c7c2db111e0442071c50f0cf63c2206fc58f0f92158406f80e303023ad2100c00d04022d124b8c3b1031925563398e788c2705e43f840b1816226c22eac1830c2502b605680ab0ba9254e35b82fa9297042c0b180c6912b19cc2eb88948ecb112c32047638ec61d94378494793f2152a499cf771e3201d2492c07f2169248e42781650bf9243e28e90f491eb235479f48f39376453a478c9f90e4d23ae02180ec91cf1bf4292897891bf1bf4292897c91bb0acc4278822913b111444e45d58baa26c23b6c76d2301236e38182a70e551c8603f8720919f01f446748d78dfa1caa469c9eb13e62862468c6470a95233e2e7855e84e309c42a548a9911a19c447e488786620cd411d427f84520e7420b835482370cfc5e640df8066046c05980de84df09fc1378382910b05ec0aa488381ea0e0a432c703055640ea42fc5cf02ca24fa16fc44705bd214e1598f3c8fff173c3ff482792a61cb2411c6fd0ef243c240fc98d14011ffe0af85f884e3157c4db423f84e208fa0cbc1970ba218b23f8c5dd02a5193e2e4864f20d51fa64e089f68fbb17744c24795846e3f2c194478b803241923b8c34f03021dbe23c84288ed7147c3bd86650a9511fe28f851b1ab50a1e23f828706511d86437873a8eaf203c25d4755857e0fb23a9c20321251d0e28b873909fa183a3a0c52522451c862e4870521391bae3d49178869309e41a446e78a3e146c77146e586620ccc21346e1866e0ccc0aa40fb81f603d48a146dd8bce418a1a4c349046d1b5e3ff8eb48c87204408083828c77203c86e46398a2e21bc31bc185126d18ce2948fbe8c3303d40954603869e08da2d9c2a7204d16be03e8fee804b22ec01244ab8a4612aa2afc5092279155e3ef90fe8a9f147488c454380fe41b22a0c51f21e514063bc8a3889d3136479444e78b9e4652258c6792349004600884e68923149c898448d8122454a091c0330245122e3f1910281630cbc0584487892a26b2237c4950abd10ce26c8f2a871b14340e740e38066038a02ec38d00b90c16219830488b3149c30c444381f2447a220c1ad143d10d60b18fec810f103c043441591ca071a209c39f174510463fd9104881b03e476f440b8e22297a1fcc81112e10fde382829c87db145c57a43eb88f20ca2148c053099e0a421eec4cd0a5e46121edc53103d50f26298867703d50f1e29784cf0aa90ece2ee81790c290e9e33e855887470a0c03a43a18b9218b21cac19302ad0e2642386fd21c90b5e0198293023e05d416b8f2f09d10e067d5876886f306ac23781fa86cf14bc2678efe86b7175c1abc6730c210d2e01c918e86571ac44cd431b820a032a18ac17d1a790c462658a3e861f135488342fb8a3613048c042e382ee0eec0d5814e85af0b5c0378ffd00e10b5e028804f1e3209cc03a42d3835a178c0bb8150854b19bc2ab41a38a22068a149c0331d3d0a4601a8f2084d700d478f42678cda1f1c3f886cb0de5096e1d6866c84af00dc26b8f28848f464c1c1422b8a5e12d2105c5730bf107b62ad896083d7144479b41db8a2e18420ecc2750651075612e88130df1056e2998e50828b056c0a241d382b6422a0e7c52f098e15520e5c5750c063b920e1c4d30d623d0a0dfc7a31e3906de24985c90a4625e20dac5e321c1069e28a84d30d56127a0d1c7af0aa9062e28a905c831300dc265849c82e314c42ab415d8ac2163a0a5c5c9213904fe3d184d50a1a3c7209cc531233d04d6203906082231dc427c876a821f02d40a740f180ae4022076c52320dd03a64158852814b1f9c415871b10a1028e3f6834680c31f9c03040a19002036484d4083848e1d3435e406d8fc20e5c40a40618e46)) (q (ReplayFast.packedGroup 6 0x3a0e269850d1e61088e4318af8843b088c001821c9d031c148544c3198620f346274c198a4626aa5d9cc19010a2eca42ac855102939e6269855893b325944b1414982922762739c48f0e4d09be0d781b104dd39ae01d8b2093cb16244f24e69a0e244aa4f2d04113ca0e8272ec0ab0b9e00b472e4e678ba212aa732c9f91319398e155900a9a7319bc2a8c5310aa12fc60558161018d2f4e3618b5883a704240e94ba18092063a5cec5e70bca3f0a5cdc9f5141d21568a6878c900f0e7403c446990aa1eec42b4243900e0e3c1218f5088cb10641148b1886bf11a41af8464959f22cc651484189ee13e442046299f6e28f2312c61b159e2f4a30fc61f17da2e743148bf68c3f18945cd861f17411896310862517e134565018f4d1a72315a667ce111b9e0aac6f14c5980a6132c01b8fd700e23d643688a5098ab15b42fb43578a260d5a039c0370996014c0394a0390fa31624d6c8af18a9207e285881e8ec30afc3b0498d8a122632487c50913592256283890e804b10b401245438926150a280c52d0a010a8e1518a02887302d485643b588720ed2375c50f199d0a9629882a48c6b06c444a4569857a1baa080c1010c6903f607e85688c0b2cc468a41e780fe079a0e5c6050395398603f9024849701541254b4780fe4052443c02d168d081e443820691d7130c4754e5d8ae6082c84b894a8417141c32c820a965300dc3588283094208dc0508b289cb71ff42c146b5833e17443288c8c862b177401d857d062a3bbc0f486b49cb31adc2c2888d208a14e48084e558c92466a4d5c4c31355239e24988e6967314e459c4ceb8a1a33aa728c4cb00a60a0c3588b2906224634277902a8b5f1c0c4eb89cf121216bc042886480af132402b4e4f93d200545904db18a16368637e90bb1e49366626c8f309ac713e439c47d58f6a143426985548f8f1f543e3858282b7134c0ad4d618a5e131c77f4d5f89a62a7a6adc67b0ab135562598d51a28a41626a6c1f703f60e9409646358c6a41626a5c4d9190b1ec44c24b6198be2d842de8c849a93006481e4d47823e06040fa4d4590fa18aa6a1c5cf0c9234fe0cf8c8c9a7b006400f80709a7734e47a68cab9a7232aa62ccc591e9a34e462a4c59915622cc4528c58995722fc6554d39918a22bc69c4c559156228c62a4d39917632a252ac36b08da111c52a417d8bba05f430848858bce221269bd0c50921139e27389ce9a1b158425a4d078a6a341602984b70da201c22b5c7db0af215aa675c4d502710d5e2be835699cf1bf4285877910a5333e298917c998706b48994cc18cf23ffa49cc9391675289e2be8a26991b14ac2c4904d225d037e06f859498771fcc2b0858291a7201c34588d2971b2e3461d83d7185122c664688b1189a22cc65048b19162232462d4c8d918a230c4558c50847b00e41a7823c97a72f4c77d864b1dd92f4e32686571dcd2e8e5678efd1dd2197c77c4b598e1a1a3a5a2c37f224d2d0e2eb90451cb6267259dc51321ed2cde01a908f00e50ed641683b492871fcc33641499286259c0a44af5807a09f457a4b35802a40d253cc03314f12cc65988b33997202446574b31a0fe33e253cc331066e047c53c4b2f8cb217e44e7878b9e2e1e2c0c64b1b8bc60ccc19b8b1a964b0af413e86ad046d2ba60bc8ae89643145435584c9093d2c6e0d6815695f732e40ca8afa962f0a9c54e42cd859a0b3c1688d0495f3145457c42cd9a0e0b346864b15997202546624b0b89d617fa581c55b04352bf684291248443080c01882208dcb061c3724afb83260ccc19b8cb9198206640ab85e319e92bd619a83312149299e13d8a66958714542648ac28dcb21bc3724af1866a0cdc8174aef82fe2ba62ee86e089cf3c5c273455f800a002c2af4a939526376255ac50b13ee273c39485f90d2215b42504885816a0efc442416b82d62ad2573c4c915a126663338e30801b031c0068298929325244cc4ad18d622b42572c48f1d092b8632c854a95bb19646df4adb8c7641e256cc51500761aac3d484a30af221aa301c27d0d62180a56bc6b11d7d1bc613e86ad0de12b4e283913b1372243a55cc20300fe2ae2568c03d0a26127a564c4bf1a552b1e348917e8a8314242a089f9149923ce26088f311d50d8e3d986ab06c52b163a6875288bb059c19f82b510921172561c6ab09352b0615f86ab0ec12aee292858911d621fc4d289df0c552ae605583b1120a25841fb4a5385520ec41fb49ab892617244d588ea949b142c529481f908e293222ec45d103e1c9a0c7c50b00fe063a1cbc39704d12ade0b68ab5909e18020cbc18d124d05160cb81449567149443f86530b1218c23a3c4a90e8e453a0cbc19713cb250c4f24ab18b5e273a556c70523321d4a479c9a311e52aae07c8594955331cc5048c6287ef080c1fb4221867e088252cc2ad14b12a8e3818df09543330c6608382953b333c6668382953321fc64a4a67806a299a327c5890c9d2a561fd819102a12a4e43f8dde9523147c28e8e44951b467403a4a8b890a19fc0ff486d82ae05440bb83c290bb217443643fb82ae05441fd84050651051e0c0834f083d050e0a18147001a13ac14e478b810a401a13cc78b04db09e41368382899f268c4b0422b80a6133c115479586fe0db40954255857a1e52128c25104aa0e0a544c33f17a52a16431867f0e85) (ReplayFast.packedGroup 6 0x3d2a552c4f722e92a864fb89c10a010a963da82a494cf093426f4a499d7e3bbc7ef8a488bb715f42ea43ed90de0fb22bbc5db1066185a1f6c3ed0aee3ba2059c2bb0ee2051c05988350b0221c252bc8431ce528de64c8c9b1176312a4a5c67f20450ef61de84229267144c01b84d72306127435186af0aea3bcc42e8614913f2a5c09648838b12194c43f8aa88fe71e9c2ac44b39022203c25947d78f6a39e22ecc5130bb2176c7e1849b0af613dc27e8ef30d861a3c01084b68fa73bcc2ba8edd222906e61b7836b03711cde06183468e631cc439b85028f971c0c1558728872f1724423908685e71fec1ac424184820bcc1cb42ef81aa4672134c24105de09a2294c5c90a5243923dbc50d09350a5e2eb82968f4702ac4a5479b8bc605423b5c79d05123ebc13b457f806e316220fc2b11be90d2e0478df484db1c4c60b423d8076403c2788b9d093d039641583b6816f0934146406580ca36d2059c34f007628dc072823d069602dc05986a704da11ac1de841e8aef13f42bf85768ea323ac83890368e93141c737854a8c5b146c2c486510c5919362e4850b207e211c32690e313f91d1e079812a8e7f135c56846e18e060ab479e41cb8af6072a302c50d0aa9165e28684d3093d09e605c827889c70af4378430789c60c1c1818b8289c72ddc1848b74889b0e4c0e0c1c1221107462d481d1154903fe22680fe89bf1134441425b8fe6096a26dc7f516550f060a683c08207040c645440988123cb2210c8371fb61cfa1fbc84f121d0dde15483f686eb1ed40e743738b1213ac26f84e3097e19441b989df0c561d243a8914f218a12a21b9c4bf0b12137c27189a5137a1d1a13bc27700a2013c499427780de01c413b8f18837f194c0df43698a42147c6bf4337890a330219ac07f0e0a149447143318dfa14b4471421184fa08da0f3c05919a506fe2618aba82e319dc0b8405983ce338426981e7020e338428680591a7233d43eb87d306ea0dcc3ec8377071a06fc2ac8cdb0b2e33f4365889f0cfa33140dc8ce915f61624108405983ce3384286810706660cdc02c819315f6331409c8a2902ae3dc202cc1e719c2143402c849d006e32bc6778107071a15542ac8cdb0a62191c67a85c917810c7626d8ade80b3079c670850d020e1f5c3e9837506e61f641bb838d037e15545148cdb19fa1b2c8b8853119ea227c02c86e103763dc418e8211975e2ec43a58bac80b3079c67081070a1a15541bb87d909f60e341ba87cb0b06035c01d8b0500ee01620f3c1e719b632d459941e795ea12941ba837719720cd402c8b150092332428d8493094a2cc438a8509020e0dd41b983690fb20ddc199833709ae0a246748593143e32fc0f387811a02121452b8ccd06520b2c15582030e060b1c4a78b4718d2064c2e38cef02ae173c55041e7806212fc2498b310a122c54083837506e60da41bb833118462ed463382150422162467a8b1b199a2a8405581e6866b095c599431d8b1233a2166c4d9144108d610482c28367280c69d8c5c824f143c69c4107820e334c093871516621e9c6704127859a0dd41b9836906ee2c5c67c4107859a18143d781071cca33e2083c6050f5e33e430287b70f5e1f4c3e5833510e20cd416682a11992299c11a8313063a18143cd8aef059a0a843d787b70ed60ccc198841f030e33341bb8369024e0dcc30287a319fa32bc6628cbf020e32e40d98afb05aa2d2a19ac2cd05420ccc1988cc9046a0c742108cd9199908d619a8331007a08d2302c7a9178e332416686051ccb0aac666476b88f21daa66cc2ad19b12f1e5e382cd0542299c6574bc79df633823cdc7d30f961ebc3db88728ed71f4c3e583330662108420f818510e10b363b58ce10f6a0b323b5cb33059a2cc465a8cdb0f360dd43eb86cb0a122f1c3e583690f660a2426b866d19d2340437a84bf0ed61a447324cb580a6095a5e3c79b19f91fa631987e914992f062558ce8859b334c16691590d9a2f041878bc697834564366830f17812f1e77e8cb49783023c65742cd859a3c12253c40d09390b363cd82cd1e12456473d837506e61e6c17287d906ee13643d3859305862f045e38bc3094e336a784c1c322b12e86249852717413c166578efd811e32e277dc09119713be625f854a8f371e6c3ce91588e2727a400a84c9207213cc389849d093e15847e14ef1812a35ba776cd831aca02546c54ee984e60fb2097c12f02553b9e70288471c011f3e3e785829dc73dec1588ee29dcb38f41588dd69dc70a9c6e5406580ca36ca01ac0351dae01c276dcdc11c4e02546bc4e958cb619247234e89812635e221bc0971d110ede21b83b689ff145474a44f589ea13fc3084ed19d3a389a45ccdf502ca367a2d6c5ad11723bea5d1c4ef09e21902312c6251745081610282389d933b247aa8d169d933b246de808d1a513b2604880951a393a9e7538de694f702446b6427389e629ea097c273025d3b1e27784b684e709cc53846ad8d5a1be2757c5ef1d5d3b067158ead812a35f2753cdb5012a35b2752c08f1bfd3a860478d2c9d3f10fc1e14e9d9bfa025c6bc4d07811e34c2138c50904e1252e016857312952796293819f0c92279262ccd0718b1198e28586629d371c4c2814e998cea2a6a748cdb9012a35c2747c229100d01162d4804481a303447b04e858fc2205241bc837112d))))) (q (q (q (ReplayFast.packedGroup 6 0x231436f8c7c814b0f9c0e88c8080c702f47ca40618106028c6238063015e2fac0528c8107ce0eac0de87e70e460184630894311421b641af8c77132a1a2c4c7869680c32fac0528c810e461a441f381bd0dd231f439d88bf1c220d7c4ca89931ff6278c060806108d2309c61c85f508022e2a052c3ab11ca2bca031c08317d6028c62381bd18e6029437486e318ea018c5d481e3029b0f3c1f28c3917160534224840883c731f438f8c730a92311c46480a3037a0d7c4cb8a110f1d07461e583df184e08bc40340a598e60eac5f58c47190223041f3835f132a264c7fd89e3014a02be3718c74814b0f9c4608f0300c21c8c6138c3908d21fd42f985ed17163184200904a8107028c62380af18fa074463f808318e61564464854903c6320447d80a51c0a1b8c57a82bf18ea1c6c77b41e3815e31f462380a303a231fc0418c730a9223241d5880b03ce06f42328c27070e03944cb8a1103c62bd420e81ff03f6299c60586d90f1a1d3463b41e388ca309c1f08b8b03c62ea4371806281070eac04188a1117e2bcc6404083837a08d464080a506be020c4ca40c18fd60e1c0608248814b0eac1e583e30c3a309a041c6e318ea1c6c3f386d918ee27d44c780830d32302c104824d061602941af83cb07c62c6461340a58e36265c4c98a1113c61e243a282df18720f4c052423588ca10544728c2716be3814371838b06161b6463a80e5181631dc4ca89f5010507460578c7d0146311c0de8393118a074410c80e5184e26543f2879683a3311c63e88c50726204c0de8c8111ee1f7c702830b181623841a840af8146311c0de8319015e31cc3748c7f0726231c70288f901ca26547da862081cb0d441e087c8815f311c2b383190146311c0de80af184e0e74114821919021ba463f88bb1c0a19fc0e88c61046a2d7c0f781e917162ea41f4844d1bea26441ff898101ca30e211ac8bb00be16d45178ecf1f3217d41e08467171630e4218839917510746623880108263ad45af83cb07fe105c61c8b8b03ea10b408081d118d502be05787e50ac102be0518c47037a0c640578c8107c608d445088ef18fe18a41af42498e6e2d7c122c1ef171508d670288bb0ac102be4748735015e0f2c20e8407171630e42168442815f21dc6fa860b07c22e2a051cc47061231f41818bb705fa2fac2b382dd15de31cc22d82e9015e28944b788a10dd21b7c63f8c7511761f8464087350432309c1a280a3041202f4164841d17161cdc1c840af988e0c2463e8303176e0bd460582fd17d6159c16e8aef18e6115c22d88a105d21ba436f86d518fe31dc45d8c81026a30e40578c270433106474740af865a31d43f088190e6a1a2c4018b0f162608d4630860722c62094098803b017a165c1a387b912da25cc3a289f1130224444f786bd0d7640c405785d30d3a092412285870432242c23742358fc2293c5af81ef17161cdc4b989ef046a1a7216ec2dd132a3ed46238303176e0c2463e86218dd21b7c63f85a99d0a31d216ecc4705ea302c1818bb7049a0bf45f5830918fa0ba40de82dd0acf0e4c2b0c6e918fd0b761e08c39088e0b721e0c42d08c60f2c1e683d3184e3a3c6404399880a0f02118cc7318fe311c46381bd0b760e6447e88f90462309c14a8a2f1f32078c231835f085a0bf461c8beb080e0f121a8c2f5085e119a118c8c708361fec1e28c39085a0d4460582f508ce26544c88fb51302122c40b8c610f761f8406d8f0f18ea0d741188bea86a3106c1e28c39085a15845db830308ce0d444ca456188363a3c1898beb05fa15820f1c3cb03c5158620d8e8f078a37d45f583cf1871078e0f18c47079a0f8c61c83c51901110e22f89951ff60d1c39b80bd072331843038732870b16a41b0c5830ac231aa031cc750c8e15640ef8c7d0a922324184845503260e144ac8361176e0e3c78389971422110c5af81fd00ea018c6a74361832631d463e854911920c241b08f07132e28443c7871b0e3e32043118bea86c331f44648c750a920c2436c8c7715f6302c1d581df070a27d40c986470ab211541b0838707221afc6138b5f094a1fd4310863f22de1034336856718c223ec32084111f8a2e2c0fd8eae870b23244ca8a0f06be3c1c3c783cb070a0e1c1c7871f184e2edc5f5861d8fea08a475a444398ea191c2ac8c7d0a92232418484550f1e1c6c38f8c8117d6188c5db86f3160a1adc0fd861d0c7e2e8c51f84428c47191c2ac81df18fa1524464830908aa1b642328c77184e2bec6058135061630e475583cd03f6107457a461d8c8e156463e854911922ea40e4843108aa2c3c5898bb7071e119c4ca899712b228443c7878d0e361c7c38b871d19022fac58281fb1d623aac311861d064e25ec1658a0b0ebd2c161c78411083a309c7048215079a27b613487c9987204d4605462198ea191c2ac8c7d0a9223245d481c908aa1bcc37783ab049a2c140f381fb0f9231ac3108ef51d9a23ec185827d08222fac75c8217184d1f264058c7d1192191c22a80f91e020e0c3e484470cda30e447d8411184e27b41e6899515ea3fec20e8f0317d52c167588eab0c420a242218c6a95f71d340418b9b0f192bd663e8c730ab2152470444bb8dc61cea02ac05509752bbe463830318fe1ba45db4adf8a2a3c6a3dec043021601a234dc69b0f7a1a7a509cee31bde284c6ed4abb806e) (q (ReplayFast.packedGroup 6 0xafc53e422d8ce20a5a114c4930669089e8a381e682e722cc0b9422582c6397210fc5311d3108663529068822f1ac408b420b8a2a4362104c4d51575079622288f483c7142c2d741df85522ae20eec5370fa102b619780ac83af142453641d194d21a320e6c4d7165105ce3b98caa82df05a4844416b8ce22d0a0a6c50b02d504de2858852826b124c46f411594f20b5a089c4511e7d04061d58af281f70db44b540f99276257c52c40f3849e1b2a075cd81012234d2074c5e11d350396029804f0b25035e02984d081ab42ac2df40b7806e13c42ef8a3f1cb61272057cd37229d02966d28d8b02c6389a051cbe317c216845f340838b7e271c4e289d1133e0c7489140798b9e058c105406d8ae6042c26286590b7d018e0bb81ad224101860478e0280bf0b6c59c405d899240e2023c48f13a2142432f8847146a40b2022c3a914cd009663f8c470726011c61380251456256c022805d17d6017c1e5806119020fa41e98b8b18720354453827f05de1f145db820904d242546054061873e0f2c1c98411043201e45c58bb704120f444f6405f80ba2fac0238c27008a0e7c63f8025144a25146238c7300be1fec2088419171602841ac81d718c202f42f7817280bf01745f58c7f008e309c0128a2513c6311c63988c7190223e43ef8e1507fe105c61c8b8b0be603a202ec04518fe011c6138025145e3e6451289e3128a288c4c08c4718e6231c1c9805d00be320447c87df1c2a01845c58401187210b44158f7308c20a9c428406183ae17cc1af846905f21c8c5db817300c631d202fc05d08222e2c0eb805e80bb0f9c1f28c8108222e2a022c045176e31cc6238b5f03ba31fc2dd8047184e00945178f99145a243446383930606119c1b28a16808b31cc6238b5f03ba31fc0238c27004a28bc7cc8a2d121a231c1ce804504522fac02e805f85fa0d7a02ec39307960f9c1f2805d19022e2c5d487fb01d6017c1ac4045808e309c1ce8c73188e2d7c0ee8c7f0b7600945178f99145a24344638393008a0f2c1aa8eb500f2200464088f918c217b42d685d51d650116231835f1e2610bc17481151816016c05b4025988e31cc4638393004a2d7c2dd881a804b311c1c98c73118e122c6308b11073e104c06c8025176e01b463a8227046603cc0228393103500966238393118e122c63080d91f2a31d43f088170b4231ac1d480f9004a04aa023cc7f188e31cc4638a3d18fe311c639806116be011c4638393145e3e640418b8b03ae07041af8463175210ac217842d01ea302c61c833301460c0c17e8bb717d6039412683a911f2342c1c14083945e3e6463f8047118e020c0ef835e810731fc1c98047145e3e6446381df2212118c5d4842d18720e6417e8bea80c3011c3f288c7072616ec14a81dd144a28b4517896f121a3e641a2834706be44242318f13017e2ea42168115171630e41318399176e2fac17f8f0318fa1b7c63a4047918e0e4c1e583df07c20f8c1e68beb1716320461c8135078a302c5d481cd008e28bc7cc8350808f0a54245821f16be31842d080d70c1a1fe41b040458b4204b4635807100a61032012c0a3188e06f40418beb00c231fc1c9804518e6231c0238c27004a2e2c0ff83e506be26547da848b18c2104c11785a8808f231c1c987e507be0d7c4ca8ffb1f6a3c0c1a3848b052a205c63a80bd18c22d7c2d08c6b1ec615fc206402580c231fc623804518e6231c0418beb037a011c20880d5190223e47ca83e718ea38543918401004a30e2023c06118fe311c0228c73118e0e4c0418beb014606f45af81fd0b7608c402e835f1c2a265420d8fb5008e320202ec3e7029a3202022c06118fe020c5f580a3188e06f402e8c75008a07bc0f28b5f175202941e583df079e0f9c6138c3919020e743fd835902ea3fa2052c0eb08620e4c22f89951ff624d47818c27073a017c05285571902106c17940a58b6a318440086090709017e05e80db022616d46304045808a0174623806118fe0e4c0418beb0146079c0de8b8b07ca017c1af845f118a22ec215842f086210b463e8c8118162ea461c831303d237d466b8b5f0806309c05f8d8701f608fa02fc3e5041231d458889951322265c7fd898112d23c0c15c82b7184e1c5438f8723073a08941168c7d190223a44cd91630f9a209441a8c39051e0edc6058ba9049a03fa022c06118fe017463a87e101062fac0518c47037a0294613804510021fec6308c8111760f9c391835f132a264c7da89e300be215c5af85f5048901160528c27073a018463f80a3188e06f475a8ea9079602f40c08b8b015e30e42018c8111760d7c4ca8993126a251402281730bea3182057c0a5184e0e7475a8ea903022e2c05e83cb00c231fc02e8c750fc2311c1c980a3037a10b422f899513263ed449a8945008a05bc0808c60814b017463a8c4700c231fc1c9808317d6028c0de83df1e06085c4b7899306be117c462842f18fa302c1898dcc80bb311c0308c7f01062fac05180a5015e26547da805d184e1b7c51e88c518f901760308c7f188e020c5f580a5014602bc4ca8ffb00ba264c4a289351f6a0e4c0de839d0dae3e5405e8181171605cc0b7804518c21f8c2fa8c81080630e4080c137175207a45278b5e808b311c1c981bd08262d7c0fa8045020231aa060c51f04e10176104822f00ba309a057c1bd06be) (ReplayFast.packedGroup 6 0x1e4438581790bba020c1c290ee8447361c04e8d18841701fc16c40838a2e05e42ee846b0e71008e01184a520fe0bcc7b640238416008c2528095039a024438a8b310f220c8c11182bf07d610040bb82871966020a111c3230046129404a81cd01221e44385871520fe14543558af91e66210c100822321b613fc69683c10ada12fc24890710885088e38a870b0a2a3ccc1008d251a32088c696850702da0f0425f84628447349468f8d19067e1c5438585151e6608043c88af90d5612940bc84090bba088c69589db0916195c2c4815d18510c8e10580e900460244024807b092641fc68f8d251a42346c15483b10d560b6468c90db09fe34b41e0856d0a0e173c0b28b2e85b300c410183b105520c8c05583e08417008c83f848c8047008c27080e9857e082a041c2d92326179c35040238ac20de427082e903ce149c3c8870b19ca374c7138515208e41fc3558af9054234a4041803b09fe389424f856d0b02130c01181b502ea02d471490ef0b9223ac2c4864909ee179c4d28af710ea277c3608d450891008e4218de71c4e079c70487451b4a3d6c2e781650762350c3c58e29130e273c07483f307e217ec5758023042a0e1c1a0865b154e21543768aec810741fc69485151c4e38243858d8b07ca05b46d28f331c4a020c714437986f2158683f8ec886f3436c28b84e11c121e44252870b0ac23ccc2ee81790d562be41968e291c4a464c245840910b638bc2c486530b2a0de41e18b8c8ac338241f28da48aaf093c6fc44e1a0fe3db2088c58902210f9603e84931ba6362c6f38d75006202ac1d8820305520f9222fcf1713aa267c22f897089a305946d244cf91862e12245c51706ba2004434861688df029c873446b90d2216c53090ee8207040c2ca44699a2634443ed4465816a05d483a44639cd21242230d0832081117e27082cb0ed90f9e28982e903ce00f413e86b10c760f9a215cfdf05d2079c359842b057a09f43d48adb208d01160fd81ff008a0c9222bc67f035d00d626b86b10069112e1a78181228504be358812e88931c2c3c9876885ff20144049002835f18d42428a1905fe267445481af10420b6432186c7078911163328b268887141c3258a38887f173c491402184ae135c01080a100ed10be0bb83bf02a510ae2ba818a883f00648b5441b8e1e42e220bc5710ade27aa208c66518590fa631c817907d1103605581610199102e28485071c7910262ee90ef0c0e0064251432d8cfe0cb2203c67f0a2605e42ee89db0c2a09142ba88591dba3f0c3ed86c10d1e009c87744038eee1dec7254401857e44da1ffc79d05d2079c144803714d21daa196c6ab0f520ba40f38485150a0cb450c90d0844734c41118d3487fb345c83f8d7c87ef20042c14137891e2744427813702da2c2a19ec6b70ed104464d089dd0221033e34880ce822312bc31586b70221098627885df1f86460a10ec2b113d625fc19e869504c208721c2c02707090fa66618673035a448407e844b0c7d0f9e7ef840b0d621f4c25143e580920c8c1f0c90709d6465a1efc031219d0f463d990ca86470584055807d04060ec4482893d1f6503a629c80e9064621d436090b0879f464c1a640e98a7203a21e2c7a11e150806721907f1a5d000e0018200822321f408843c1a0fe34aa111c7a50445077e01881de876f2834319427f8f0a09fa1d5c4bf1aed0e764108746873315e44428fc2872f0ad41fb4393909e354a1c8c01921790c8e29c883306450e2e19f800083a700c40e943858d822d62191c53922923cd4281431d80fa430a0e6c12b1b7504be76b81cc82570c7468e80d906a20c7468e8d6909ae41fc144812b162a36fc25f825700ea013c6d98dc5198e1e746da82db025e0e941d683270dee0b2c35b8865099e116216dc2db06460c9c23582c684732684257412b86a20db414484d71e5601d409580a189ae0a2401b86b1047202848c6412b86a20db46e38d691b7e12fc83f8dc50a12095c028804f0512135c03a851b0716370475e812b075a07443d98dc9070a28721c5c36d1b8e35a46df84bf20fe37143bb851b065e0e164dc895f1b6636d4032900a814308ec15d80a086db14f47644365901e202c37a426b8c7e2e8c25340d9806e135c358828304d60e8c8c68f27003a45b406c839f0e8d09ae26b826a86c30cbc4fc823486b30aa48054355a3222a321a8cdb7012e35a2110c703055208821a3d00b1d86243a1a2c4bf0d690cde2e88d3e866b173c46e43338022217a197c50715c10cb63d2905e863b14f402d8ec88443209c110431993a60c4e495800086170314497892713fe24041068728860b203c51d43038552088217fc5d721d10be642785090e563a2c4a342f3857a145437842ef82ea043a041c4c30c9216242b9810b01050936126830b051909663fe8ee0845708ac73d830f04121b447ac8072819f15b48c640c9812e35da000c0cf00020322129c10f201e179c74f41db8bba076a117c39d045e1b5a014c25304b200a216fc4930b923f3205bc5d7016d0b7615a841e85af1f7c1c988150da60c1215cc08f1bf50ade0478d86855f20d421f83fd07850a5e8ae8cd6852b17c42f5897c851f14f47b6427f8eee380a138ce11055e3802134c80b101a23da127c0931b79092640e87da848b06144a5423f8a160e5a11ac50b0dc108ce3d083368463))) (q (q (ReplayFast.packedGroup 6 0x2740c588691582382486d802311421084355907f0e2a030c15e835d036621fc64e8c97186607c46508571062e0c345dd8c15042a09044ab869a83e301ac5798c5106d60f344ae8c3e836722846ae8eeb1d2e3aec085833f16aa30cc61681c7115630ba061c173013a062c5608e0921b6008c45084210d56145438a80c310fe325c2ea81b30ae20abc7e583d483170ba40f386ab15f21cec3a1870f0e1a15ec2ba90d108d2202c31d8653062e10920b9c8a10c4a0274061887f0046228421086ab02e6325c0c582bf057a38240f88317010e2eec61982151ba507c6450857118a21fbc58c8875186620d41e68c3e831702743558023114210840b980c310fe145482385d50e1e062c3558c971142088c7cd81f084471aac64b88a10e2a06cc2b8840f03e330cc10b8dd2836701ac8408c5118663c0c3f6821712e627bc34f418b8d5622845928587046e103c2b841738ad21cec15f8e09018621fc64e8c9719460d3445b884b062e328475b8bbb1632085461940ef813a030e0118e2c813b2284011817303e203bc7ed907f0366027443f856f10de436c434860b0c0e088c5cb818b190e030c1ae8c34836741fc01188a101de3f6c0f8817304e503be0f881730e2a2cc4450802320fe1aac2108af905821a1c34180ef21a2062c0d942c1a0fe09ce32b8c9d10fe02720d9c273030a0b0439d409d813a06ca0f8c17300461e1c3bd907f036735640488e7e82e7195c450802302e6108434381b3193a21fc25c41b382e6008c3bd84b882e706cc32b8715166214544508023064221fc3bd907f0d56108464e81730ade436c434860b0c0e2e5c204818b1eb60d7486b8c4107ae30d20b9c0231142108435585150ad22be439d84fd0d0605cc57c84fd195241fc28a880b1632434461a81f118ae0f8c86b456f91421a0a190c02320fe12ea0b9c173062e0c840f84421906e3f6c57c434d869a2b3c62743218c7643420d9c6571142008c15f81b3084215bc43f8687064115be2108023097312e46e3442188f2008c2d7851511420afc21086ab050e1cec5798560897735fc0488d3283672b043bd8023036612e604a8d7e8367008c6e385151142008c15f84210d0611e415f865703660ca42a386ed0add0f5661f83d5186511562c286b709710c8645085b5193a11547ed8353084a12ec19045d588422fda2e9c837112e20e428145bb9ae2373c8058de281f70ba416785bb06a6315c07d82e9059e45ec60d409d813a34ca2ddcc1b113a30022d6c7050b5a0a8a1dbc70505aa0edc1ac45b5993a227462545af914221bc3aa8185057e11e43b78837210205ca2d6ca0d0eb916a6296819f14e6468c04545a1a01637aa2c3c18b15be20c4824457f82da3b422b8c8b1036615c446388b5194d15c60d988b118ae22b462945578aae32ca0a9c17702a515be6368c43116631ca2b3cc4518f222bc63e45618c4a1a0c0d941f18c1e07c430b455d857a45e22abc0911979139e2778d6289c30eb43b1424f849e35d2130c5e104c10f7e03f83de815f12fc05743938a160e4a199c50b06651346285885e84a705d4129434785560d1a0c3c6e5030d0d3645f834c806b0a0c01a412f850604ba21fc50b087d0ffe26b83fe84b3204412c42d7915e0b5a127c097049d122e261848a87db146c5cf412b894a04aa0c3c18707d9133e38a8ee281831ddc060449989921762246c5091439122e01687bc88d712642bf433180f60cc220fc52d1d010a060f78074846f42045798281046d0fde1b88e1681a7107c06983f688c7107c8a1445f88be118c5ca88c71705118e46484ce88bf2e4c5c888c51701112643d861902a110062008e08884f2f645e683e317d1109651b8425193e23146274425917e22f445b8c4c869b229445e8c508603381404b8d8085fb196471c40398072020405a80f106990bde408875685eb0f6470442ed85ea0c0417e82ed18010bd617b8bc905ea2f7217bc30905ee2efa1eccdf5012e35c21e9c3d3186230f21e9c3d307c60f6461b43d3983a0f4c60f434186820d461a8809f813e3bc21f5c3eb1c111006713816d1b150fae2688e26836722c47a78c99115e312a0b9ca03036634540b988b718b50e6e2138425073635021f2ce050cbe199476743e188a243ea1bcc3af00c5008e01183791c9e385a1e0ca9f1b150e1e7ea8d2c86f3393c1bc409b813607321c2c2e91ed90de683f802306e335cc0488d268683155c6ba4323821216fa182c0951ae50b6604a81cc846708cc6c0424d9c2e08be6b980971bed020e0558082828717240b6874881df339466b809d196503a608f8ebf0afa060c513822f01c102c62b8856f135d020e273807880db02140a14023804641fc82a8f6c8047158427080e9004641fc53b832305b2020c385879115f2210c28a8f330266146c2498d17008600bc65b8cbb1af235b46bd850700fe080c32585c91aee23ac2c489ab095626844d287090e0e274400989c908861574077806d0ae202c2041c2d909c20ba40f3907f0f221c2c82386ab15f2020c1b8863b049a0c1216cc3230e1613843c8907f0046124c1a090470d562be415088431a2e13040218f691ada35c46b38d7900fe0ec416c850702ca173c6b284ff0ada35dc3a885ff1af6273c29c845e868341fc011849321b6345c0218f691ada35c46b3820b1ac90c8e0118d748107) (ReplayFast.packedGroup 6 0x19e40ff426f88fa19e422640ef909e124c2e7831d12f226844e780ee82d70014717867902d609bc122843d0bae14d40ac8e0921be362c0b08da5035a1d943f8426f82b219e46728ce1048a03f46d2826f12663822137c26f02c2362a137c2450bae19e477742458cf2091423e81ff089a0292122c3eb036a10020b5ce2b02d60914137843d08fa35d4716852d05a21bf43bc853500a619e403d8e251c4e0d340ff83d509962c7c25a80b70d6e12c43ad91a7140a303456a8c07182630042478295187616dc175872a84df35d41228e2d0a5a0b44715816b0a6a38241378e27006e132c6828a3284df1bf43bc8ce713ee27043ad86b7163d091688b816b8cf235d47158e170926149c0b58e2d0ef20b44137827308fa11346d283350bae09140c284b116f63a8c18343358dfa149c249807b1c4e0d341ea85cf063a239c50289cf0a0226d42ff42739c5635d470b816b1c5a124c293826f1b161de433c8e090566062c71384d70e7e374c16483551511062e6ba8e2d0a4e124c03d8ce11c5617a428588dd086e173c43e8da5035a2e8c31f84d7230600dc0c5849c84df19e4137847d03fd09be0da8da51c561de46ba807b19ca338470482b304de389c1a6833482d738ac6ba8e170a4e124c33c84411b4a05ac23e8cc103fe210c43383d51c4e0d342e785ff139e24946f3416b84e6389c0b580370a26135c24e42739c1211046d28d751c2e149c2498e2b09a2379a137c679023e060c13981f716f209bc164444d835a05dc0fd443d8a2608b207ec679035a330c0bc843d01fa07ec46a863e887b175c0d68cc3076603f44bb41ff823e07fa21bce2b1aea38b45508ce6800b41fc00241898ca2162425f8373031109a62a5877f012e35fa0c4c4930b922b4c89d89a113ba12a43a5862a82e724848aa400582e60014700417386823db406b80051c0a06240f3817304d237f20b9c43702e6001470281891bee11f46fd8425974a35bc25f864b0b920d1464684911b3e064c4d281771a8e07d44e48d87020a3952134c47d10ce09a421241ff830207fa21bc0051bf1109633f81851265091627784f7048906260028e0502e637e41a88f6d031219fc6fc8df5174e0bfe39f84d7059215120c4c3411bf237f47b68df5031209fe15082b5006a37320c4cd6f00f637ec32584d71bea213c28482ff1ca2445c164818904fe380c5fc8abf17ca1bf42d8852885ff00dc66b84d703ce09dc1bd8dfb049a2e942ca84bf058a2f820ddc1850cfe219c23e81fb142a23ec22881ba84e719fc44782731db1087602881d083d316dc5f94005800a2d72058c6510c9610da026c7c30f9d0016002835103d100167b681e90a121e140b980d7000a03243288439097e02bc207804b89ae31b2002c17303d2109428487850c961724064844d092612fc0578589229e0bfc6b58cb7200626e44db894d133e26cc076862d000a001c026804b0abe10f456987010dfe22045218a45148e02c4243821c889b3db406b824c8873025c6b9442582e607a47b680d70f0a025c26b83a31ae635dc5558421897e428a10ad0b31ad9035e26580371fae03ec27780d71a0a0852207cd810cfe35e21f1c0971ad9077638981dc879f10e41e741e983d22d721ebc4610f45037e2ca836f01bd0f567138d8b0ae638921e6c1ab0776054a1a6c50b1c4d0c861618abc817f02fc61143178b4a2dba186c5c90a16192442785f68613043432a85be8583257c10183df08de44920f4c1e91ed90af62bd815d06ba2f3a127c67f030a11f44338a1503fe23fc1d6812c81e71bbc07986f884732eac5b181b90c3107a626b817303d22b443588e510506460c37985050d6e385c71385230b9238942c48d751bce01242d9823883d307a43bc824f222e38b2127c23703d200dc26b817319c2385c7178ce51c4a1624127830904ee0dec239859505862f6a139c051009e120a0f4c4d702e607a456886b11ca20a0c8c186f3231a1be428286b702ba389470b8d751c5e389c24985230b12012403d85c90c92323c2578c89134223944be87191925062626b824100e606247ac80d714a213bc3679182831300dc0c484a109de1b3c58f424180a6135c37186d91d8e460a0f4c1e90482035c27780fa848307a401b84d704823d640c484a109de3412120cfd703d308dc0b981e919c2389470b8e2f0b122084139880b006e135c555815d0b2a12841bd86e3228107a611b824f09ae05cc7128e171c5e162415e8aab18ce2fbc64885b7059216c464483cb08fa320c0f781e91892104c5c78baf04823edc22642bd9c4a00dc153815d0b2a12745b0836f0a26037c71385731b150a9e6338b650b7a3242139c2c317dd09661538de68483324451e8c2a846f0ac46e94223951e2b8a10acf59231905ce0b98dfe83e30b0c5f241c78a2631a4122847d143212620d9c4c90d8a14dc6a8805c83171a8c098825882e738a404b8d7a81f7460c235818881df10fc2cc85fe81870274450802320fe1084061817321b603bc43f818b10de38240d981c70ca63b2c3be845b01f63b120e3cc9d16da1df46ab8ecb02163a4a0d9c8a1038e15c41d2848906f604b20c5c87f0d562be43a1870f0e1a15ec2ba84690ca632743be81e71a1e1aac57c90d10e8505ce450862501de027406180231142108443f8c9d0efa37e2061c09d0186194c71240c382e6)) (q (ReplayFast.packedGroup 6 0x109a091c0471bea008c09185130e7e460c6fc8b5d04d61a4400287991c0a008c3b988491bf6093425f848d142623c20a5cd6f015e37fa091c023008e37d400287991c0a21dc1258df907ca135c0238df516ba37ec1268123097e047c6388d8703de15fc5c4412389ae011c6fa80051bf609fc03a83a30dd20b245fe8b510b7a2fa2023c047011300147f886d50dbe2c7c2778310808f41fc26b8123012e011c39f8ebd14661efc16486af06ba0bd46b98b671aee35ac25f811a808f0014023907f0246025c3b98089029502c60588b0082970bd483f840b00b635cc6bc8d7f1aee0ff432c8ce7097e27e413441239aea3824002907f008e1ee426b8123029619fc39f8a330f7e0b2435786db06ba062a110c33f0b122f3a0c5ce251b16374c19f8bcd17aa16dc5e8414b9c2e048c03d8e09000a41fc02387b9092638b45ae8e270dfa339c1a689f7029638a433c818a8247385c75e811f00f6382402380050ee641fc04484d7006e041c2498e2d16ba0a5c13b83a31c4e0d341b588dd08ca173c6d24047800a1dcc83f808909ae1e6409182730516011c39f8a3305ea1a44002879920fe0c045ae8b671ad62124284822107c5011e1ec8773008d0a2e1398123000a1e643b9907f01123af417a8047a0fe102c26b805b1ae635e46c08d7707fa196425f82b30a96011c4dc4273812e048e70484d720fe00dc0028107051609cc2f485130e7e28cc24e87bf05921abc36d857506ba048c6728e251ba63b7419f8bcd17aa2abc2d28b3b057909ce14580050f3241fc43b8e0909ae41fc7158e2f0566212413982c5025d0a2e002879920fe3af443b811f1c12135c01b8e2b1c4a389c71782b31092116c32d83a31a9201d4164828b17ea2f7c8099074852b213c32c806a852712448508a1a84e7362c70482c91ba60cfc1aa8bd684d7146c73a424b9092212c76a42419aee35ec0818c6e846f3de431941f9823e07e2116c2371c5507c625f80ee82d712fc1b041118b9e36aa025c5cf1acd001683f8b5d000a228402580d789ae0a0c358832b0df2420412d8b3680d7142417c8e8b09d6395c2a5404b800a01ac088878101ae144c07d8dfb0cca144c01b8df7097e012c3398dff09ae05aa06bc00502221e040358037114207c402984cb07ca37f44238fd71fe20a4c12080fb01ae13bc25a8d050b1612848b985831936329488581f3135a32a20f8c00502221e04284806b11420f946fd8dfd1bee033c4dc89d1091e133c42387810a1200dc393872b0d2213ac26b8c55094104460358df880df1724088406b80de01ac0f4c51301f505ae24e815d084101ae037806b000a025c26b85130f0600dc24e8d731aee12fc3328c6d0ce605742108d7a80df01ac8ab806b000a1e0c01b82b1064201bc0b5805309962bc404b8ed1052e3f5c7f89117052635dc4238125023a35fc5b3824b121e27f407d896509e201e41e68d6682d70ac426b806b1d3a01ac04b8509000a1e0c32f8d77008e26e412680cf8a363be2023c48f019e011a05fc5210a3a35ea037c8a1045a09aa035c4d7046e00143c181f1017e00143c1803719c233947138e250a261274035806f026f104c070c185006e144c24e857501c228ca037c0370a2612742ba8a3300de3892070c6a312663f0c13b885d03e60ef2037c06f00ea039437182a70b4e0c5a035c2370f06382416480e108b621245fd806b17b9048e1e08e2681c33824164884917f62fe430381e8817f135c00288470a16038405f8105046e17a405e83d51c4a196c6e98031026e1e0c1398ce519c200dc0918276826f02f42f480a51b4a18040559098824711b40bb82c314aa0bb205fc0e1000a1e0c11b85e904e6211c09184d716b62f9405f8c7a824703840028783046e17a41398037097a33846728dd31aea3f5c70b8d4904ee0b8c080cda51742379a070c137024600143c182370bd209cc6c588470bd208dc3c1818109ae00dc4508be518f6461c20c80dd01c20e442c08871105e04042b34123824604de08f8d8a824712f40028783046e17a41398847006e089c14b806f1a9201440278d8b05d622840c081371a8e048c7a2816a819f033c81f40bf883a106405f8b8684e72284704884904d70b2443b8bfa845b211c4248e0c83f30d3c231416b83022284312868319362fcc0fc83e108322a5c2b0894301c104de0c081b5016a2214312868320fa21c464d40c1924a27dc46d40b790ee2214438407388b239648974005a0fe01cc6698e050182001414b8037016e00dc0398005052e381433c8cd309ae09dc44881b108e609ac0fe40b78a6a3f5c2658ff1024a047405b84b1049501ce5ae80c102d6001404b830116ce19e46bb80731ae6146c25f81371d3a144c11683d905660bfa09bc0970f0a14242b9832f01de26e46b3813704de0bd2077c6590ae6173c0b1874880e714d42658053096a163405b82f7163e12c404b8cb90d923ddc78c80728183001414a83571bfa001414a8e0504e62d7414a8005036a22e46fa816b06ae102c702811f1fae0934249851b1bf6196425f8d6f1b3e01ec02485cf087e03bc06089cf0df6380c4cf8539111a0cf422c42eb88ee11b41c14295852a05ac002827306010a5600281b5023e05ac1ab8b5d012e3a741ec8fd70f0a359c1598089066635b20b5d07f02d50926361824882d705ac6fc427388fa) (ReplayFast.packedGroup 6 0x8ec00184c9012235f46b88ac3164239ac3d486ab01ce15b40158d651ada35ac0b6820305520cfc6bb84c50cb2042c000892f125225444e3821b03aa17120a5c1ad029508ee29e8ec90476000c0f38a7b09921ddc28f85070bd207c40488d771ad6131432c832f055626dc2a08d810f662c3463687210cf235ea11dc0030bd2079c11682338f52132428a8ac3164239ac35582bf009a005453a8d0d10d508b60488d7c844b0c744d0420f898a0cba0d8c7b312222bfc4c8835e8137196471a400383ce083c04d87770dfa147c29e83f70982000c0488d71036235da009c7770a0e35c46bb83970cb227e406740038086124c04885070a7a32f46bb865911e6033c6bd89b912520c746b381b502ee0b4c0d685e31aca464c6b68019014e02ec21783cd005a15cc085827500fe0f7c0098fc300063da2107c1e70136147c283853d06e213040488d7d0a2a1ea435584e3197a35dc6b68f6b00fe1c1460c8d7b041e359411285730216359c10c8d71067e05b41548001125e249c4968909133e26f417d8ac5065d086643580bb05a5083e65e8515036a13fc6b38579002221ac86b41ff862625820fcc51d0c960e82059c091016507c608b84f304321ac413e84c906ca0cac27782bb0c06084476b8131096a2004770414b8cf214d43d984c90bc644b425886410b1a162c13a88891f861be412486f280af052c29b84c90966015a0a5c79d0a72132402e86c5096616342c587130ed20e0444982751f861bca0a3c1ad0bc60b4c66a8101885e02ec35380bf8576178c1e6827905a502ce1b685070a7a079c25d8557004635f405980bf1af617246bb80571ae6124c4758215134102ce29e80231afa141c0a58d77098a19640a38d65036a359c2e780b31ed6059429f878101d604046b98d6d09261c0c10182ab168e42cc16589a112a60f120b2c79d0a7a008c6be8d6d0293155c29e870305561cac4fb89ff13aa26fc43280cf059609b41fb40b39ace14f40118d7d0c0602cc6b68d710a7e02c20a3cd770cb2131429c879d0a7a008c6be8557017a08946b38441035a178c0758781028e3dac0ee90d708f20b4c0bb83cd085e007c05c80bb03ea09d47e189e90b2604b419384e10c89051e3ce853d004635f40a4827d1ada35cc142851b06c235c2059cd670a7a008c6be85570bd235b40b290d708f21dc415d8147016620d43d0843b064905960b282ad052902ce0c080b283bb213c0b682b500d5015e3ce84c900ae07720d8c3611ad9052e4218847046505263ce84c90d8a1ac413e86f2818303041c94123855635b2080ccbd00ae360206fc2ad1ad903260b48319029900462e7870500fe294c1548909002225ea060c3b1029102c61568332812f0eec596404784fa1ab426d8b24800b001408380470112144c26b8a330dbe00dc24e873f052e04dc03a40898112135c0238037000a041c3b98097016237f46fc8df719ae09ac130827708da06c41e68d471b3e361c0f88dfa8163022406480b10d62460c2828047012e022483f80050ee638ac70b8e271aea379c12c84930a4e1c0c06f8e2f108e40b406089f70b9e27546d283791481037e0808096816302c404480c9849a025c26b8047006e00140838773052e09dc130846d0362351c06f80c8820319e4023847d0112135c01b8005020e0a5c13b8261036212c444881fd09de129c31f40b1812e022426b907f008e00dc00281071ba633947158e171c4e35d413080b11b1609dc1e681008163011c713907f1c56001404b8dd3045a022470b80b11c5e211c6ba852709260d343b981b51b4a173c12540b19aea149c024807b092641fc715834d1c4e135c01b87730f3211f433c826f1c5a36940ff82450dfa173c6c588e711c6208c6d080310156249c55a85ed1216083c06640978112135c0238037000a041c3b9809705061ac48c183650a0a13c405881230296032421c80df897e037c11d4123808e025c14186b10162460c27884d706ca00dc0028089020e389c70b8e291aea048c06fc3cd04ed02c60c081f8812f0014044907f008e037c3dc847d0482025c6fe8df71bf610946ff4097a0fe0904205808901be139400284d7006e041c3b980c9012e3a74126829704ee35ec0588d7f092612fc1bd85c90b120dcc2ca8b072191090604480df09ca001426b907f008e00dc0838df919ca38ac70b8e271c5235d47168e25045a0d3437e84930b921624324807b09da36844ef8691074209dc8c1819f09e20f346d240df811241fc002877304d2102c0a58269000a1e6434186250112135c02380370192037c12680470112032426b8037000a041c3b984bf012e0a5c584823b048209dc01382e284d300143cc808920fe1dcc7178df91c56385c7138e291aea211c1a684930a4e1724125c0c11bcd037e08f818101be16e437490810722037211dc51b012e3a746bb81ef9aca03bc6b3414b9bee052c6fd418b8d4e08ea091cda51b16279471240db85e2303a023c089000a048c023907f0f72144c01b84d7093a15d433f800523061b6c35186af020e0a5c13b87db08e6216444588f8808f011c6fa8df9000a41fc3b98b5d049a036c6c38dfb0afe12fc13f82951bf9036e08f8005020e011c091907f0f7237d46fc84d7006e0a5c6fd8277074601d46a484bf06f60dac23982c920ea1ba436f84a101b63b7c2dc8a1311d2)))) (q (q (q (ReplayFast.packedGroup 6 0x42c2b681491ae2037c0734149830a0aec4a08479142a462410840e79aee359429e8ec903ae03ac3d9848501fa0c9c6b38f91059605844b8907a80fb14f46b98ec90eee130428485130556039c4dc854b0a7a3b241ab8d7700fa199486b843d01d501f66b28d77021600b429e8d731d921ddc37e80430982124c28481d7067e03ac07e8d671f2201f405c81610615048e001809d03ce048c0488d7906d235fc5738d77098a35dc29e84c91d9235ac6b682ab0eee144c38a80e713721234075843d0f660b1c5f240e78556123c4af890f01ce210c31b8d70824702446bc8d7d0a6a32f42eb80178a262c84561801721a2140a073c37714a60ebc6b380c1835a184a04ec0030182027428480911afe35ec6b9877711e635da060ca91000614f404e8387012212ec6bd80c101ce2b9c7b440e7812235dc0918509098a1ddc8a789bb138626fc50589b9091e194437e80910a7a3b24289898d0d22132473b80ed22ce127c6b280eb0ada0054085887f0b7e11543ac40c18a1202446bd8387097614f47648d77098a1ddc8a789b9091e194437e90d701ce03ac57385090a7a3da415a872b10861ecc06041478a2615f475f8ac70c2d03b633f87b3038d039e06f81d6813b02441c38d7d158214f486b80911af63b246bb865101ce03ac3d4809c81cf218c3d6855d018103362018e488183121433f88fb11fe1aa458c83d281771aac56184c915f2139c25990d0817302ac0b0833f110d02ce2be817c8153057c2e782ad018101ae1fc85910bca0542001c003051d00e65a08fdb1679000e0018039015201ac1b8853d1d92146c24980230a0e345c68d8d310b9e02cc3ce8d21216626844dc8d2b097e1234075867900e502ce68d8d1700df34bc1a28d2a80d702a40f3853d1a4e3b24035865f0c9603ac2208d2e80d714f47648d170092148403d80231a621e74690806f04fa0a14860884f055a02cc69781b508823464075816d0f022b2403540b39a6234843818507036e27dc059854705be34aa037cd210a7a3b243ce80231a62141c68f806f1a5e11040758781108e0524695406f9a42080c29e80231a620aac3818d1700f61484764879d092632cc28385c92276153c5a389dd12120b2c042829d00de18bc1d7847902ee21f4229832704ea02e40d4814e80df14f40118d311a2e4304427879d0092148403d8cad19621d1428385c90176151c3c08d2b05be03b42c4806f191a1bfc38089a513a206844ef84430c56105c85b40bb8a0e02bc69540a9815234cc6938d1b017634c40a585070926233c4db8777028d02ee699847f0296349c68d85cf0a0e0bcc69080cd0a860d8c4dc8d2b01d61dec06740a98a7a079c0738d331a2e349c76480a90176052e32c8d2a817734c43bb8507017626e40a3c0cf1a5502ee6988777035a32cc2f1848f12be348405982d51a4a21940bb82d3079a10bc68f9193003202ec13a8fc30576081a054c53d1d92124c68b80490a2a06d468c81ad012a01ec65985e30c3604cc0f386ab0f52095469082191a3e430419f803104060aa40b68359083e25844b1855b120a262410d80a70152055c1d783ef07e610c41c7884b034a252423340e78a7a11fc1fb84bb1a2e34bc03d804901ce34aa0a1c2d50c65039e28384bf06e60b7a01cc003007103366908d1b03aa349201cc03903ce015c25d40b3816634c2041c84f068d011e39e8250807314f40f380390796147c2f48cb1195a345c0238d2b0106346c0738d1902c602ac2b9807913ae273c4e98a0b1e2e24ac8208435010a08cc0f88d311ed61ddc0f188cf1f4600c41da8497092a20b40668983068626ba073c53d03ce011c0418d1b0b9e3b2401c84791a2e147c28385e90302039c6988d2103e23dac00583470326211c0fd86791a69039e01c85e90465020e3a2853d1d9234ac32c8535007211e468b851f0a0e178c0da817700c606b40a381ab089a0f348c9842f1a3234841d781f51ed619e444c85730e0a0b54101829f020a04b41d48d350c8a25844ea895f0e7a16144e189f7140a0c7c2e0875d05420afc45188d71a61002e37e800a808f17a429e81e7007208cc69887770dfa34bc2e48ec908f2345c04a8cad19620f2c28f850703e23dac69082d5068e0aac1018847109a21145a38d35092e12540d8400b85aa0aac1018b470016253a01cc0470a7a435c01c8d191a3634ac0418d20808f14f486b80390a0e34640b680471a621ddc4278d2b0cb215cc30089d713fe02ce11a8d20808f14f486b80391a3205b468b8ec90a0e02cc3b98549035634bc2648ac3008e1724690856d1ed617e415480e6816714f486b8d170aae3b240598d2f010214d42f18515083606b42f48b2115861ea40a58019209234d443681571096111c5d940b38072346429e90d7016634aa073c9d9201502ce325816d1a2e147c283853d0ae644ac0a189d7097a242407380b31ed507560088d1e835732cc3bd814b1a6902ce1ac8d20807314f4764853d0166435c01c8d1b0a3e02c46904039836a155c3bb853d1a5e34ac0ea89b913ba225425e823d032606a40d581f90072166c7b5830d163a0e5a0eac175016a34ac0da8d2f010200ec4e8848f061a0e5c2b68d1f107603c41e740b39cd634c2001c003016500ae2648ac30d5630ec37c40038476000c3bb851f012235c46b6823513fe26fc1078d768007) (ReplayFast.packedGroup 6 0x142415580cf13722b948c14079810601e4117408380f2004c04181cd000600dc28984d7093a1cfc03b841323061a4475e805919ba03846b98dd11b12381c0258de481070c1403cc00303d2004a025c35903da0c0a009c0131c7e012c00980791af2000c0a086e720fe000c29e8089010600846eb40839bd638f43bb86fd081633c402484930a7a000c04482ab068e0b544328203083e2ab44ea895f168e1ae44fb8a0509ae287c41487cb1f46363c34a8627015a061a03cc1410026386a025c013003f14f476d4013802641fc00140138026392400980030a7a050402581cd0112007c0018141039a14f40448e210042377471b80030a7a05040e680890042135c50f835504ae014403b8289097e19647098d95109e077419f8c250ee6308420a81d0803f000c02c80791d0e124c28d8d09006e095c01084d7143e09dc00f803f1cda394c1718e71031e397a03cc00300b2388467f803704ae008426b8a1f04ee007c6ee8d9505c637c45d08dae8027050402581cd002635f4001853d011201ec0018e1f0926026c01084d70512287c03c8e351bb60d546c98e11097e05b419f8b7f0502308203cccfb0a3e000c02c8507006e095c26b8a1f04ee38d400f8d9305c637bc6d687050b9e16ac03c40138106050402581cd013e14f40018089028235cc0018021002635aa04fc1410096073429e80030112020c6b987770a3e000c02c803704ae135c50f801f000632f46bb8277097e0b8c0f74083813e050402581cd000614f404480a10006008400182890eee147c16383d101de020c32f82fc81df373c6ea816b1b95020e3bb850701de26e40678de90106382a077c48f12be0e5c66785ba8143027c0a0804b039a000c29e80890042000c29e808900b200dc12b84d7143e007c28f877701de000c07f864b0cb202846c68de91742369a077c003199636146ea8277097e03bc1718d9a81ff124c03d87770a0e000c07f89b9019e33b46c68de904ee2e841718da681ff1bf428f85070006257c18e913b01423674155813c81430b8c1698cf704ed027e0a0804b039a000c29e80890042073400180a119ba1ddc28f85071ba2027c703884f072e27f44ff8965137e10fc2a58da3097a04546c4816d0c0215cc70c409f813e0732050c6591c31027e6e88cdd0006016401b8de50556402c12b84d704ee287c4b18e19003e36244b282e300f2368a025c09f037a12e40a0804b012a35ec6b980950a3e35b403f81891aed012e0de81410a7a3b047538095037a1bf46b98493197a147c58a8507000600dc26b828904ae3cac1308d3d00ea01440508d6b0556080c0b28d810f6607441d6801300a2007465e8163064e0b2c07f8b4707f6012a0b2c3ab0a81058e23a8a6a8283050400180530a7a095c04441418006014c12b8350827b359c6cd900b1b3903ae075866115b903ae4cc8dc0800714f41c2800281cf1e7473e4097812e0bba054c7a903b101f638180a88007000c147405d8a2627a402e84c9002a0074408849d127206ca037c18506b5000e001807d02c634b40f380e706da14f40118d3106e2124c28d8d17009201bc0758d2f0aae1e742848d2b034a0d143c08d1b02ca34d2075cd1700f6155c3ce85090a2614e433981af01d634840d087811a3604f468f83e7088a34aa09ecd19015619cc01882ab0406082c7308afd1a4a04f40a08479030a25045b9845f168a0eb4518406f862a0d5c0378d1a82cb19fc2428861080d039e001807d02c634b429e8ec90976079c0738d3106e214f421590db065a2b0407590d70ef6124c68b8d211ed6346402483b7041634bc1f48d1a81cf12ec23f8d270aae1bf43bb85090a26039c0b281a1034b345c69580af1a5d06860bc8673035a448449b82af03f505960b284930a26345c68d8d191a42012405581871a3e1ac4695915b068a05243398d2e830f01ec10182ab201600c484241658a7a435c37e87770a12345c68d8d191a420b541d8816101560ab44b88f15053627dc697895f1136243c3398a051a6a210c3ae84850f66163a073ca9f097a039a0b1c1e700ae01f468b853d03ce01f40018d2d02c60594764417d95861ea430380ba82871c140a141659cee34c46998d2b1a3232cc2898ae715821aac56187a9065a347c692857b21a21ce469a833f06ba181c3bd841082c714f403e80031a5a3b2469981631a5e348416a87770dfa14845738d1f05560d1c805884312be28143ae863310fa34d433f84850f6623ea0b1cd330a6a348416a87770a42144c2648ae71a3e0aac8058aad13aa1adc4fb84b7166a26320a7c2ab0581052e15a833f131a405c0004091867e2d4a03ec07d000614f40f381471d9214f4011822d0a120e1c0a583ed012232f46bb8d7b1ae6124c47988eb0ee61e044d080eb081e121443084071ace174410a414b812235dc28485d70a7219cc668853d0f3a06bc07587810cca2c9c1f385191ed2210c0b2414783ce015a091c7a908f20afc0c2876110de0a1c21481871a81039e2848ebf01ce1a8c35789ff1de626fc4688eee81cf3afc0c186a30d5e3bcc0a3409d9bb221946f6407d800602740918387012201f429e8d731afe35f4249804308563b246b583570c7235946b88d6d03be0fa46b3407d812214f41b48d7f1ada01f47b48d6d0a7a35cc76483571aca00b433984c10a261ac413e8d7722b6)) (q (ReplayFast.packedGroup 6 0x16a2056c0031ba638a46708e09015a05f433f8e2b1c5e1dd40a540ad800638a405687a9065a030c71740ad800638242648e290e8a38ac0568e2f10fe194c4248c731fb631c2056c0031ba6382471582b51b160cfc26484850f6621841ae80ac8113000c7148d29021635d4020852d19ca1d142528589092214ec4d389a51352282c4e489df12322484245825d011238bc32981bf01d22acc2df8a730b8e38ac042856d1b4a145c09b86170102076c21581230e621022044c4850cfe1ecc19382cb026e1cbc8aa40178006021c07c80891c2e2b9c00185350ce6175c7128d291b16042c6ba804119c233943a28dd30a26005c2648e2b1bce068416a82ab0406369420f80ab0326061c31e8acd14b61cf47af40898006129433980871a52362c0168e25021635d4289808905e600f43588e2b0946379c0d0856d02920b546d28e0902c20ec4156819717e102260018087092619cc6c58d751a52010403d8dd301ba02245608479089a069471540898006124c2528e251c1202246f383e904163692044c0031c1238bc28984930ce6175c016810b1c561dd415a884901720d6c30a856d0af621cc0448835125e249c49680c113fe245c6d28727091602ac54140b980060ad419f802d02b205e46d280ab01720314497892713fe2404106872681bb000c6e982e9094a19cc30d8d8b005a3894085804119be338c4508485087a1ecc07e88611c120d746d2833f02c202e4055825d04ca097c0628327124e0b2c48d899f22aa11640ce819b1206090c4f3866b183d021e0d484d91a9619f41b386eb154a06ac08d81830066047c4478a4b0746352404380dc83571d146bb8d731af6220c6c0411b89b219f42ac87b50dd60d9c6a58745023638647118e1d1bee21fc32982d1180a0d4c639411b89b219f42ac87a70f6a041c37583671a96082418780370386057436f86db00e201d40288413035633b46c68dfb1baa03843df82c90236382a0d5c745035606bc070837d19ae33dc17282d10b12300a0d7c2c901460b7413841ab8e8a37645498ddf0b12194c55441a9800635d475e804b8006012c6c540eb800624bc48480ea834b369405581871bcd0226001833f081a02246d2404b800600146708ce50a2600dc01084d72306374c03b849d0d22104c0708e090096379a0c6cdf70313023c693416b85aa37820b2cd071c0103fe07f8dcc82970edc6f3414199d608aa09ec08f1a3904de001815902f23694055819f2066286a095c52d123a28140458fa3032621f44aa411585aa379a07fc08f1a3d03e60018dbd000a4542077c87f1c0903ae1ac8de681d31bf43ba8ab3010a18ca06fc65318c5033e0018e26819b33ac6e040a18006385a022c48521962864022408982f219cc66181ad014e0c6c0fb40838ae62ada00fd0af16d5004e1bd8fdc800714f40018083000614f40098023003e0ffc044401f8006004c1ff80d90006135c14480130f3a29a400f853d00b2015c01180a11ad635dc6b9851b097e095c03a82db007e013c0b18fa701ce35b41d682cb0dee219435b8961134612b2050c00300260ffc02c805705b102562b98322803f000c00f80a101b1007e29e80130046028400f80899d5a371200fc0a10026016402b81cd019e022405080030a7a01640098057003e3a4442781cd0f3a0a2426b80eb00460b1c066809501be2f8c5f488ed0651033e18280950755033643b868918e103262b9833f02120322050c00307fe004a044c00300b2004c03cc4d705121e74534851323061abc01b849d0d463af41ff82571e5601d400e804f0e8e1f4c1b583ad074a1bdc3b380e6802714f4044800320fe01e425c80a10006016403c8013006e144c67f873f09ae127409b80768143028403c84b88143000c009873f014101b678b89d500da0632057c3b1055a1c0c4af80f9010a0a6a050c013000601e428980a101f63882050c013000601e471b84bf01d2026c7248d951bba384c19f84d7056a02b203cc00320fe01e429e80898006020e002835080f3000c0098ebd0006004c39f8083000601e4009809b01121ddc70885470a92129400980030a7a03346ed8ec11b26073419f84d70cfe308204dd07306ba15ec8b44089810601e400980030512135c03a8105006e144c24e856d23061a4404480af01360b1c05083d11baa19946ef40a180060a2416383d1019e199405040cf9c2a37cc0258d96815f000c26b83551aca35c46bb8d6b1afa0ad419f84bf015b0b1c5e6409b8006144c8c18691006e135c24e856d051201d4082808900060a2416383d10136373c6ed8dd51b96377c25f82ad03ad026e04f809b097e02867058d8d009637a204fce111b26012c6f7409b8a3e142437e854b1372123c3e587251bc621246f940898a7a04ac7768e91012a3b040b3814b1ad5020e00180130e7e000c02c8079094a004c04187730a2600dc26b828904ae3cac24e807514d20074028841303a203841ce825a8107020c00180370026144c26b849d00f20a2403a841304ae013c0288059094a026c0e68479024a022204dc0950cce35da041c079094a004c0018083039a11e402c8513006e135c12b8077093a0144027812508260226070837d05ce332c406880b06fa33ec54e8ced197a14241a382d5097e02bc6048c0b05ae2ffa041c513000614f40de80951d4e35dc6be8d6b0e0a) (ReplayFast.packedGroup 6 0x306067809f8f6a0e32012c0171b8235e4012809f018237f483f8ea08183033c2888e1b1c6202ec1e484e31a5a38ec6eb88eb134226944af89df018239040df8ab30b8e17440c9900f1b51030606785110d0207ac27c82311c1a0d646f5409f9c3638c46e080c11bfa3a8471e80cd1b82033c6a5811f1c820e8c04f40cd819e136475040c19c7a386c71880cf0f6a02ec69684c309a6143401d8a01144212747208e3b02ba1dd485140bb89b2287a012c0171c3638c46e08d79019e363c0128d2d0986023c6fe80bb1c7a14441e484e31c76375c2c488eb134226a44af89190916030426986ab0f6e057463240c18426168205dc0cf1c62363c70d84c3011e37f43da810b09a628045108e411c761dd42c48b5b1556319a012d07f002e37040678d4b1c82386c6bc8e3d0eea00946fe81c31c7a38c4067809f9dca027c0668e3a813f0b443ba86fd0a5a033c2c4887f0ca618cc5028a07091e277c187862b0d2213747924025819e352c72084d91c3638c403b87b50512047409282cd0ab2165471d81f30b1221fc1938f8d1929005e00b8025013e35a405d8db7027a012c09140bb824612f4297850f1f05027e0128dbf1b76130c68e907f1b8a1d1409184bd153e006c6db87791ad20b4410486eb1b8605742c4809f05c2304204fc025097a048c3758dc31b7e36ec2618d1d20fe37143a28a9f003636dc3bc8d6905a2070c6d9852d0f62372443f85ad1b6902463da83c6804b00946b44071811e36da012ccc51b7e331c09184d3153e070c6c18db3004a37143d3907f0d56347409487b7011e042c2bd90d11b6e1d546dc835d0121009609184d3153e360c6df80250a5e038c6e4877500963474094808f02162d6c3da8db68097134c287830f045639ec33786cd0aa1009609184d3153e360c6df80251a3a04a4047810b1b6e1ed45ad87751ab63722012cdbb0dfa048c2698a9f1b7e1d14104801b1b6e0b443bc86eb004a370c33d8491046e3722012cdbb1b7e048c37585591b8605743d8858901be372200dc4d305121ed412b807500a2013c53781d0802f005c25e801b0cfa012c3f980248097006c6bb804b1a2e130c6b08d72809732f46bb8cb9003619f425e8d4b06ce36046b986eb0ab235ec3da86530b1235bc104830f006e057436f827714fe2ee422780da804b005c00d8025003619f425e80711ac2012a043c2d102d501c66958067a35a1562025c1c30cfa143c25e87450dd62a942ac87b50f6200fc02581850c22044c0ae80ef031219f425e8aa509861624043404b80ce0b2402540679a62130c70f404b807e007c0c687450986162469a887f0ca62fdc5048bec807f34bc2618e1c804b12f433e85590f6a041c37583671a961d147468209061e00dc0e1815d0dbe01c403a8051024a104c0128ced1b1a37ec7198e351baa038416882b10592382c05d833f09be2ef2012c209038612f433e8559061e1b7c03a8413006e01c401f86eb06ce057474687b5020e1dcc5528d4b0a1e1d14012804b030a03840898cdd1a062a0467b404b8d220b24025809f0a5a1d1400f806705a202ec0c981e10116185452b891c81772e641a9861e80cf38145d2865317d9012e6c88dff1c86383c158833f17a2167c5e740259bb637646ef8ccb1ba2194c07085890592007c5f6401b817202b40a18227004a04dc26180a100962c8456186ab003615d42bd8bd30fb6216c05d87a91edd012e7b784c30142052402580e915ce031403380ed01fa1dd4060811480cf12f454f80dd0986028457380c5029200b40d2833f056a0454101835912c2019c581404b8dfa12f454f80dd005a2b9c06280410a6a045416a8203055640ec4b0895f0ab604ac04787750186019c07e80ed04360cfc0d24025897a001450f804a802f005c6af802481df2e946ff8a7f1c09028e2698984810f19f43a28d35022629fa012c087035e070c6b081b3038e00946bb8d6f1aca35cc6bd8d6b11d6098c4d48919091500960d981c71d4a0adc15c867d0a1e1d142698d611dfe2a942ac87b10f4e028c0c28a4b1f8a044c543815d0b7203d40d891931a9a1e7c012808f01dd03d62dc8133033e03dc07a889e81473a9415c82c9069607340d8817923260ecc54385951426028a0e6c0ab02c20a4c0478df6838f06cc68b8d2b1a5e348c33e84d31ac2156469387b10f4e124469a8d31134e21fc50585008367134c37541138cfa292c08981e503f506c60478d9e835f19f43eb400380060d320d5c00307d506a60018400814b000c05241a5800638220d0c00319bd065e0018e2c8297000c6714149800638aa0a1c0031c4904de0018d288247000c6de411b8006369208ac0031bcd03f60018e2e81d3000c71440dd8006362a062c0031ba5030e0018df88173000c67240ad800635d200bc017010e0d5c07c80031a52389456b80031c5235d418a8da5033e17440568647095639dc70b40ad800635d486d80c3062a36947148745015a38bc32980b8815b11e43d98867037602b447d40c3800638a46ba80c30c8e0c5473b8da51c2e067c73340c38306030c289857d1d7e176c7e284f50aee1fda061c003030633843d98088815b1aa43ee4089858e011200bc003010e38946c580f91aea005c0448e1715ce000c6e98e29015a2b040768e2b1c5e1dd46f380c185aa0aac0a18a0d0ea502e60018041022a))) (q (q (ReplayFast.packedGroup 6 0x124c872403f8a5a01ec01f8e1d1c86391c249850b0dfa211c3ba8c7b21ca02dc08840778a1a1ed40b84039802e004401c87af09a61aac07a8a01230a139c53a805582620afc8244039802e004400e807700f614343da84d3039e15645108a01007234c470f8e431c9617240df40398c8e142c37e8055007215cc6c48c191b2100e628586fd0c8e015405488470eea1d1404b803f10fe00e429440a99c46306472340978eea211c62f873318f5015637e850b1a32349c6978d350ae6124c02a40778e8a01ae0a084d5041200dc500807709d21ed4144825b04390156423852880532c7411f401182460044002c0050186023c09b4011803a03140548017002200a411380b915b100a60a486fd003a142c0548017018a00440c08479167e04dc0208227017201ec01d81150406398c155841f13aa064c4fb8a4d01fa07ec0fa867902420464074819f1832046c0508081016a05ec04b806b05c613dc0148054818317fc2cc85fc802300440d28b3f026e010411380b90076145408a82a904060d6420f89610326268c0608175016a06d40a880e9214e23ac24f84c9014103060d2835912c625944c489611346245415480410406107c28a802f05d2089c0d080b90a5a06ac08d83b10336067473586ab014213fc261912f230215b42c0857920f203041f881030cb6168c12180688183210c42587390f5a03f2008cb3f026e01040d28149056a1bf4285852d022a0b1c16a82031cc600444a789d50236064c4fb8175016a094c0a8810f046a20fc1e1844714bd02a6091801701f2031400e80c1026e032c06e80df022a080c38282d5057e11e43d48573044e02e429686ab06c643b439d80fd1086196c075810302b202948c983cd0151040e30084dd0bf503ae02089d7139e274c484891b12560a7c04587a3075e064c0a9811a81bf03740858573034a03ac06f40cb81ba04dc0858041003a15cc06280310342052c29687450292142c37e80f7079611e408a82d50406398c155841f12c2258c4ea8193125625944fb87a3149a046c07e817703ea07ec5a286470cf203a481b85c9168e17dc24b800f092a210c422884d019626bc19c833b132a108c0e083bb05ce2b2a07bc6fd0a1606a40d280df056a0cfc427892f125627fc484898b13a61cb473183f507e617fc34a8693085a173c2e585cd0f820ee2060c0c5018241fc0a440c181ba030414482270172135c01b8ff11a7a09dc050811505c62e8408d40c181ba15cc26b8077020a037c060892e81bf06a41c581a481231ed4287803309d20a2426c809100a2037c03a4043800a3db2012c28909b2143c3da809100ea156406f867d0f29005e2f48016803b007401280431d1237f2077c53101c7134c8c24043803a35e40128043003a033c0128d79013e038a076c52f096e355400a917681c7033c3da8cef1c6233cc0de87451c36143426980e3098634b4144825704120c3c00d85550ab228a469e8051009e16040ae86a314e21a1424081d10ad60c9c46c88e5088e2102071c0cf09a6143471d8e311c361624024865503321ed42968491011a26944d485551a5a277c49084fb086600dc318808b02061d3c07640438086033c29887b509b21812021c08d1a59007600e81c30085012e0468d2280870074012804b008502663d384d3230a156435580f50c0e139a021c04301c635bc04c8d1681c702340498d228087010c0718d771a2e03dc6b9852f099a03bc87c40f789860f6c6bd858911d626944e483090ada03d626986ab0f6d038e07180e081df01640be40e38086023468f850f09a6357c3558ac11a32348424d8d25021215b406640438a1e06f43a280ef1aee35ac68b8d7d021a0a946bd8655008614bc3da84cd01c636043ba887f01ea39dc09440439af6345c0178d770e8a35cc2618589008623ac4d289a90f6a272448c85c300d2204c12e84d31abe0744094837f0b2a2d5a077c50f06ea03ba07aca630ba62dc2077c0e1054a1ed46af808d037a04a46988d271a5e34642c481990caa042407787751a6a19ec5a6909f16c503be5b2909f169d03860468d2a8097007401280e120fe012c0778d6f1afa1de46b58cbd1aee32e40de87451ae614946af8209061e35942ba869102123f0c07a8d7b02ba19542c481451ace03dc6c0887f08ba35c40bf83bf12661fc48b081b90c322da207bc7b10cf6322207ac66f043e36043348d6f1ad635f415887451ada0b8416182cf178903be83f8093009637ec70084d9037a357c1048d87021203bc3b98775024e38146ff8ba502ba19ec0cc8655047103be18786af19ae334c3518ef3041215d47e186911abe361c6e681c51bf6380426c850f0e8a03bc07191151066381441e866908ba0b846f08a13058637d416a8bc50c120e6a077c2090e8a14c45d2815d05c2378450982c305aa2f0a076cc670a9a318a070c01d1d1a00742878025037a1d1426c80910f6a0a2403a879501bf07441d68266803b00940de8341004a06f4764873f004a02b475e801c81b72994050401da0fe0072066c167067e07fc1ac40c19212398c08a401d8292144c07d80a10092124c289803709ae460c34880dd018a0a240de874504ae01d47958d3d003a01443a383ad03a21dcc3d980fd08ba069408a82030556061c20f80ab0326297408d4025802e35e46e08025018237f47508141019d) (ReplayFast.packedGroup 6 0x3a0c0038013811a34ca008c08d026d00362878d990021002616d8a70800f00340048015000e006c0778007003600343a287a709a6038c07a86ab0a5e139c04c85590f8e1a1447280f2800f024c00d80070386373400e8d871c0215cc08486fd0a16027400980208037001c0068340802b024c00a8007001a00fc1a04015803a001c00d800d0a5a1d142f4865d0682380469186fd0a161434187820909aa00843fe856d0a6200542a98d9f0cea3b9c05b81c305c2021c50982c317950086003801b1a46030c2968dff045600c46fb401b811a001c00680708027087c702400f85120ba40f3800f1fe2006a008c0910049002609181c30021001e003808d001200340e181228013001c0468010800f004c0e1801304fa001c006852d0d62180c00e8123026e04548c18ebf034a04bc32e907f09ae1c1416a84f105420524195807d0ada008408d814d13ae273c484891b05320a6c00483af072a022a009c007003a004c008865d0bd200343a2850d007601642698597093a069c2b6800f1a3e32cc698850b1a42398c4b18965029a1ffc69283991a3500c6249807b0332193a007c4d30076143424e85790b2e1a8c35787b50faa0a2427483c71452156429880751a7a29a4028804f01ca15ac3428a7103a2222c2408415001e210200ac15f032a2ac43ff4013803a001c09b803320fe135c1448149018a045473182ab13aa27dc52680fd0f66036c1558e6313aa27dc52680fd1212247c4b382d50bd2000c05c82e903ce08a48aa85c70b9e064c69e8a710236055c238800f888e0c9a003c0070386001c00e813704f617a400687450246037432e810920fe135c358832b022a460c01082d509e2003c15d8034801f17a409881150292048c06e8169034a064443c884f00fa2df45a4811b0e7a1e542244007803a001c009800d1a3a347c68c85730212003c35584d31a42033469282bf14ea068a007c00d1a3a34640b481090ae6347c018852d00f634c437e850b013a34d410f8d2f21aa40dc0079098802700343a2850d01f6006a003c01d026e41fc01b82e903ce17a43a280110292031405c814b0342037408a865d000615cc018810902d20b5443282ab0406005407b809d12c2258c07480fd1256259423d816f03a617e405380070236171c20f8081032607243cd8157077610145df8013008d02760b486fd0eea211c33189d713a627fc4958a4d0e4a085c00040978ae61e8c84b8102801b06f4006400b8a5a002a04ac79d08ad020e01690cc80ff197404a40778a16020a032c52313e5016e26380ec80ab144c059403d8af61f4a014c07f15f900862b280d2801b00440e1801101f200f4006814916420bca006c1150e0a008409b82270172007401e852d00f6142c0068603034a02c408d8081036a05d405a80e91832028408b80f109e20f3a006c01d0a1604543828021026e09f43588227017217a401e807b01ba15cc085802d001a03a460c8029002a028408d81590352045c15d834909e208141e68246801b008409b80dd021600742b9827d0d62089c05c85e9001a06940f880bf0142046c24985cf0f4624c402a400d826e0374016811505aa007429687450162003408d87730eea06b407e84850cf207f4193873d002604b202ac50b0661005689589cf13a600543904029833e0f5a00bc5e302020b4a006c23502da0ab44fb89fb13aa24ac00640159256003c0634011802a36cc00e80290022134c00b8d1d00aa37140d380f5007604a46c1810b07ba370c6dd815d0b12130c5ab4055802a01ec00e80291b86142c0088db3002e347437e8c191b76143404783751b6d005e6e185c90a5a01ec83f822b1b8a36ec28586fd0926238c4b38016805300442988015003a038c6d9821f1b92371428586fd0eea211c6da80651da6398a00bce631b6900560148011002e015400a402b8f56261200ac01d00ee134c02d809d012e069c07a87a7002a00ec04f852f096e12d4364905900560dbc146409f803a025c07a81a7007604c43d38745013e05740518897011e349c69a85890efa2a62051c7a70145025e16884d3015214bc04b809f011e34c469a86fd05621de43f440a98a5a01ec04f85c90312124c04781650a160ac44118847190a34d204fc08f1a5d027600e807700b6134c6ff85c9013a1e9c1ee8dff1a4637dc0df89851c09027600e8dff0c92172403b805b1a46134c296807b1c02142c37e8c191bee14bc04b8e051dce1dd443f80ed0d6e1d645028a0713a2277c4e5823f0c56167446540978d022a6a02dc4d300f60504187820920fe352c34887fd0d4615b474a8097013e016c70e8e1f0562193202dc77d05a241fc01b852d0092016c2e4858910fe16a431589dd13c227444e6823f119a33e467d8dad1c2209dc36e83cc80b70b4402d8201103e27dc4ea809c813f14b403d8e4b1c8e142c15885c91b42124c71140979bfe38046fb8ee70a161bf4249852880ef007407f8dd90c921724296807b028208246e8856d092641fc6a58ddb1bbe142c1c4405580221434269813880731ed407a904700aa2be2014c011002e00e4014803f8076069a014c01d0176027c286803b00f601dc3da84d30b2e1564500849d0d221abc323856d007e172404b80a91c3e388c014881e8153172447581bf1342392c2858134812f14b403d8d311a4e34d428586fd108e)) (q (ReplayFast.packedGroup 6 0x340048015003600742e4800509a6000c00f80110b12130c3a081bf134a005c4e487b10046008403f8309000215b401d8f4a8047261400240159d060012006c005001a3a0c00d400d800e0054009800501de002c158821f002e00740068a4c802b001429887d48007000c2f48005098e1bac00e80150035000e002850d000e000c1ba8013000a3a0c1c683dd00361ec400586fd002e0ac4816800d93ee2754151800c800300046b24021800235a200fc0011ae5006e0008d7e8033000468b401780023602009c0011add00460008d76801b00046b6400b800235f2004c0011af5001e0008d6a800b000405640039af2000600380030002007471b4003800237a400080091b7e004471981990b92000c0038e371c6a142c0028093001600346fd8dd51c320a440704011800a070c0008dd51bd200140008003000e38dc71a8e63055627544fb8a4d043e38e2004c0010006001c71b8e350dfa142c002807b001234ac675822b061e38cc70c8691036e27dc40f8d4b1c7100260028001000638d42858007002238cc2e4800909a6004a004c0010a1a191c340808f1bf600047198e371c7221fc296807b0f6a073c70c813513ba281431780850011004e000806680230014286813909a60012001c001002237ec83f80028023000483f8d2b000a17a4269803f011a36fc015918509f200e2004c6fd0011003616a8173045100263ba8632800f3a0c002c0010285000e0478d2a8003000c000803f000900060088007000236542b9800d0216000c002800900c21ebc1e4838d1c8a3884324858911d6130c06a4011800a000c0008007013238fa006c007000234cc83f80058002001c7248001000a001c6998061000600240008005000e34cc286807b09a61ed409c83a7039e391471f8e210a162a8c60c40058002001c7248011001a0014004800100060504675820902ba15b418784d5000e004c3488e451b2a384c7018e3f023e0acc32680751c9a1b8c34085b8802700440068005001200040018007041215b4187869109aa33ac7228d951c0638fc08f8d49089637746a582b10c9a3932008c001000e39240018209061e02f4006800900020504675815d000e004c0e190730021004e0018209061e1ff400280bd0b06158c3ec804d001213546758141006e09dc1e68001000e38847228e3f13ca36ba006c009000201ac00140058002000c0038e8d1b2a00040038e490012000c7468001028233ac104815d000e001400681c3013600461648e211c8a3774709801f04410036004800309aa19f42ac81070002001c0c28cff126500160068003800e065c000c0130002001400486770a1a056a000c1490012010c002801b00820ba40a3879d0012001c03d80a10a4e130c0088003019e008407e88470cb6000408d8019002e033c08d85cf0006124c0d281ab127e045200bc5cf05d2051c05084930c0604540628703216624940178203055639844bd89a1139e2424060813b2249000606780030986124c0d081b501ba00b40858573022a1c0c87285cb0b9a005c0d281a9055a01dc4eb89cf13a627fc4cf891512561cb48c0848b00021fb446940178172005c1698063018a029c1d78203055600a2010c527092619e4220811500e6046c3818224802300241ab80dd0a7202e43398011023602ac289811505d2079c04a80fd028e0284249801b00821e7401081a502c20ec410582ad00da031449390d30ada020a010c6730a260ba40f3847900de250449c825b1f0d006e00483ff026d005e0d682e903ce005a00cc11b019e03740528096800b3a0c0a48e8300090056362805a80232ba40084005802a001400440159d060054285800905d2079c03d80e900ae0ffc05081370036306200ace8300120ba40f380e9019e144c00c80fd0ca6005409b804100ba02842498589098623ac4d089a513920cdc08d831501ba042c2df856d21a603140bc814f0229006600a80090cfe1e8405c80e90032037402a81bb0041006609b800905d2079c02e80a111d626a448c84c30f4202f4245824f04ba3ebc0d281370082002433f87a1090a14ac05c811512ea008406e810b005a006408d819f02c202bc489891d00d226c404540198cfe144c17481e70bba276c0bc83b302aa15d40228a8b10b2006401382c701a20e7c1d4818a804319fc17481e71492060c04440118a2602044ed80110e2200f200ac3ff0013001c0048dc700123a0c091401181021774281400980220024009ce8300450046003801320fe002604980110096002400880c30a1e001c701853319ae0714669820909aa072c2a94011802200240038013001a065a008c0110012079c03c40119d063b22004c009018600240038e831c0500260088009019e001c09f8e3e801300440038009029204fc724400980220054004401b8e060452004c0d9003602e4003819703ce135c144879d0011006e05c8007032e142c0f3802101d2006c13d8539006e135c3ce832b04c21ac406b91830df222342798c3b1042017c32286192281008606e857302d2001c0cb865d033241444e78021136601940504021806e132c02982231fad006e06e865d018a03240d280b9000e065c0f384d705121e740a382610142124c293804904ae34f416d804f02c6039c08a82cb0e06063c10182ab129e046c0c98a94802b04fc00740118022) (ReplayFast.packedGroup 2 0x2070c0024001800a005400d801d0bd2000400c8003002601ac00740038002006483f800b000a134c2868a3f0d22000c006820902ba15b40048015003600742e4801f002216242918493000e0ac43bc8db10c9a2c8c3d880168003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30138 : (runProg 6 (evenMask 217) (s30138,get4 s30138 0) p30138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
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
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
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
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h6 h8 h52 h70 h71 h85 h98 h108 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s30138 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2982 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z830,Z3817,Z830,Z830⟩,⟨Z1532,Z5538,Z1532,Z1532⟩,⟨Z2355,(R (R Z6979 u6 6) u70 70),Z2355,Z2355⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3233,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u116 Z1030 116),Z4174,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1650,Z5788,Z1650,Z1650⟩,⟨Z2481,(R Z7126 u71 71),Z2481,Z2481⟩⟩,⟨⟨(R u91 Z557 91),Z3317,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u8 Z1217 8),Z4542,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u101 Z1903 101),(R (R Z6098 u6 6) u70 70),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u37 Z2708 37)⟩,⟨⟨Z709,Z3589,Z709,Z709⟩,⟨(R u91 Z1392 91),Z5141,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u98 Z2163 98),(R (R (R Z6900 u6 6) u70 70) u71 71),(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z2873⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u116 Z3096 116),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,Z3854,Z908,Z908⟩,⟨Z1548,Z5610,Z1548,Z1548⟩,⟨Z2389,(R (R Z7007 u6 6) u70 70),Z2389,Z2389⟩⟩,⟨⟨(R u8 (R Z374 u6 6) 8),Z3264,(R u8 (R Z374 u6 6) 8),(R u8 (R Z374 u6 6) 8)⟩,⟨Z1095,Z4242,Z1095,Z1095⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5851,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u116 Z2568 116),Z7338,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z603,Z3390,Z603,Z603⟩,⟨Z1249,Z4626,Z1249,Z1249⟩,⟨(R u37 Z1962 37),(R (R (R Z6718 u6 6) u70 70) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2768⟩,⟨⟨Z744,Z3644,Z744,Z744⟩,⟨(R u91 Z1424 91),Z5221,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2229,(R (R Z6921 u6 6) u70 70),Z2229,Z2229⟩,Z2894⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3155,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z941 27),Z3881,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1584 91),Z5704,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2432,(R (R Z7026 u6 6) u70 70),Z2432,Z2432⟩⟩,⟨⟨Z475,Z3280,Z475,Z475⟩,⟨(R (R Z1142 u70 70) u85 85),Z4358,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1825,(R (R Z6038 u6 6) u70 70),Z1825,Z1825⟩,⟨(R u116 Z2621 116),(R Z7585 u85 85),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z634,Z3447,Z634,Z634⟩,⟨Z1325,Z4719,Z1325,Z1325⟩,⟨(R u8 Z2026 8),Z6748,(R u8 Z2026 8),(R u8 Z2026 8)⟩,Z2804⟩,⟨⟨Z780,Z3697,Z780,Z780⟩,⟨(R Z1494 u85 85),Z5421,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2246,(R (R Z6940 u6 6) u70 70),Z2246,Z2246⟩,(R u57 Z2929 57)⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3196,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1000,Z4098,Z1000,Z1000⟩,⟨Z1628,Z5760,Z1628,Z1628⟩,⟨Z2450,(R Z7067 u71 71),Z2450,Z2450⟩⟩,⟨⟨Z508,Z3300,Z508,Z508⟩,⟨(R (R Z1197 u71 71) u85 85),Z4446,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u37 Z1879 37),(R (R Z6070 u6 6) u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u116 Z2687 116),(R Z7780 u108 108),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z677,Z3521,Z677,Z677⟩,⟨(R u27 Z1364 27),Z5025,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u121 Z2093 121),Z6877,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2837⟩,⟨⟨Z804,Z3755,Z804,Z804⟩,⟨Z1512,Z5465,Z1512,Z1512⟩,⟨(R u101 Z2316 101),(R (R (R Z6959 u6 6) u70 70) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u57 (R u27 Z3015 27) 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z883,Z3823,Z883,Z883⟩,⟨Z1536,Z5548,Z1536,Z1536⟩,⟨Z2368,(R (R Z6984 u6 6) u70 70),Z2368,Z2368⟩⟩,⟨⟨(R u8 Z310 8),Z3240,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u116 Z1034 116),Z4190,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1654,Z5819,Z1654,Z1654⟩,⟨(R Z2487 u108 108),(R (R Z7152 u71 71) u108 108),(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨Z578,Z3326,Z578,Z578⟩,⟨(R u8 Z1221 8),Z4562,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u37 Z1908 37),(R Z6164 u71 71),(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u37 Z2720 37)⟩,⟨⟨(R Z718 u70 70),Z3602,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u27 Z1396 27),Z5155,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2175,(R (R Z6908 u6 6) u70 70),Z2175,Z2175⟩,(R Z2881 u52 52)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u57 Z3111 57),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z920,Z3861,Z920,Z920⟩,⟨Z1552,Z5625,Z1552,Z1552⟩,⟨Z2401,(R (R Z7011 u6 6) u70 70),Z2401,Z2401⟩⟩,⟨⟨(R u1 Z408 1),Z3268,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1100,Z4290,Z1100,Z1100⟩,⟨Z1786,Z5871,Z1786,Z1786⟩,⟨(R u116 Z2578 116),(R Z7417 u85 85),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R Z613 u108 108),Z3413,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1253 u72 72),Z4662,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z1972 37),(R (R Z6723 u6 6) u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2776⟩,⟨⟨Z751,Z3651,Z751,Z751⟩,⟨(R u91 Z1428 91),Z5276,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2233,(R (R Z6926 u6 6) u70 70),Z2233,Z2233⟩,(R u116 Z2898 116)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3173,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z956 27),Z3890,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u91 Z1591 91),Z5728,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2436,(R (R Z7034 u6 6) u70 70),Z2436,Z2436⟩⟩,⟨⟨Z482,Z3284,Z482,Z482⟩,⟨(R Z1147 u70 70),Z4378,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u116 (R u98 Z1847 98) 116),(R (R Z6046 u6 6) u70 70),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u116 Z2630 116),Z7635,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z643,Z3465,Z643,Z643⟩,⟨Z1344,Z4919,Z1344,Z1344⟩,⟨(R u8 Z2031 8),Z6778,(R u8 Z2031 8),(R u8 Z2031 8)⟩,Z2808⟩,⟨⟨(R u8 Z785 8),Z3727,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R Z1499 u85 85),Z5427,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u37 Z2278 37),(R (R Z6945 u6 6) u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2933 121)⟩⟩,⟨⟨⟨Z165,Z3201,Z165,Z165⟩,⟨(R Z1011 u52 52),Z4118,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1632,Z5765,Z1632,Z1632⟩,⟨Z2454,(R Z7076 u71 71),Z2454,Z2454⟩⟩,⟨⟨Z512,Z3304,Z512,Z512⟩,⟨Z1201,Z4490,Z1201,Z1201⟩,⟨(R u37 Z1883 37),(R (R (R Z6074 u6 6) u70 70) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u116 Z2691 116),(R Z7798 u108 108),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z684,Z3531,Z684,Z684⟩,⟨(R u91 Z1378 91),Z5035,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2106 121),(R (R (R Z6886 u6 6) u70 70) u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2853⟩,⟨⟨Z810,Z3763,Z810,Z810⟩,⟨Z1516,Z5471,Z1516,Z1516⟩,⟨Z2329,(R (R (R (R Z6964 u6 6) u70 70) u85 85) u108 108),Z2329,Z2329⟩,(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 (R u91 Z3041 91) 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z894,Z3829,Z894,Z894⟩,⟨Z1540,Z5562,Z1540,Z1540⟩,⟨Z2377,(R (R Z6989 u6 6) u70 70),Z2377,Z2377⟩⟩,⟨⟨(R u8 Z360 8),Z3247,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1047,Z4206,Z1047,Z1047⟩,⟨Z1658,Z5832,Z1658,Z1658⟩,⟨Z2541,Z7191,Z2541,Z2541⟩⟩,⟨⟨Z587,Z3341,Z587,Z587⟩,⟨Z1232,Z4586,Z1232,Z1232⟩,⟨(R u101 Z1934 101),(R Z6602 u108 108),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u101 Z2738 101)⟩,⟨⟨(R Z723 u70 70),Z3614,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u27 Z1400 27),Z5174,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2219 u108 108),(R (R Z6912 u6 6) u70 70),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u116 Z2886 116)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z3136 121),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,Z3866,Z927,Z927⟩,⟨(R u27 Z1559 27),Z5636,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2407,(R (R (R Z7016 u6 6) u70 70) u108 108),Z2407,Z2407⟩⟩,⟨⟨Z429,Z3272,Z429,Z429⟩,⟨Z1108,Z4322,Z1108,Z1108⟩,⟨Z1799,(R (R Z5955 u6 6) u70 70),Z1799,Z1799⟩,⟨(R u116 (R u98 Z2583 98) 116),Z7463,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩⟩,⟨⟨(R Z617 u108 108),Z3420,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4678,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1986 101),(R (R Z6728 u6 6) u70 70),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2784⟩,⟨⟨Z760,Z3666,Z760,Z760⟩,⟨Z1455,Z5291,Z1455,Z1455⟩,⟨Z2237,(R (R Z6931 u6 6) u70 70),Z2237,Z2237⟩,(R u116 Z2902 116)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3180,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z973 91),Z4054,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1598 91),Z5737,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2440,(R Z7044 u71 71),Z2440,Z2440⟩⟩,⟨⟨Z489,Z3292,Z489,Z489⟩,⟨Z1158,Z4398,Z1158,Z1158⟩,⟨(R u116 Z1854 116),(R (R Z6053 u6 6) u70 70),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2677 116),(R Z7668 u108 108),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z666,Z3495,Z666,Z666⟩,⟨Z1351,Z4964,Z1351,Z1351⟩,⟨Z2058,Z6805,Z2058,Z2058⟩,Z2817⟩,⟨⟨Z789,Z3743,Z789,Z789⟩,⟨Z1503,Z5436,Z1503,Z1503⟩,⟨(R u37 Z2291 37),(R (R Z6950 u6 6) u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3205,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u116 Z1019 116),Z4134,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1641,Z5772,Z1641,Z1641⟩,⟨Z2464,(R (R Z7105 u71 71) u85 85),Z2464,Z2464⟩⟩,⟨⟨(R u27 Z531 27),Z3308,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u8 Z1207 8),Z4510,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1891 101),(R (R Z6079 u6 6) u70 70),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u116 Z2695 116),Z7807,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z695 u6 6),Z3566,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u91 Z1382 91),Z5053,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2129,(R (R (R Z6890 u6 6) u70 70) u71 71),Z2129,Z2129⟩,Z2857⟩,⟨⟨Z819,Z3784,Z819,Z819⟩,⟨Z1524,Z5487,Z1524,Z1524⟩,⟨Z2343,(R (R (R Z6969 u6 6) u70 70) u85 85),Z2343,Z2343⟩,(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3076 u52 52),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,Z3835,Z903,Z903⟩,⟨Z1544,Z5582,Z1544,Z1544⟩,⟨Z2381,(R (R (R Z7002 u6 6) u70 70) u108 108),Z2381,Z2381⟩⟩,⟨⟨(R u8 Z370 8),Z3259,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1065,Z4222,Z1065,Z1065⟩,⟨(R u98 Z1752 98),Z5847,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2563 u52 52),Z7296,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z592,Z3359,Z592,Z592⟩,⟨Z1240,Z4610,Z1240,Z1240⟩,⟨Z1958,(R (R Z6714 u6 6) u70 70),Z1958,Z1958⟩,Z2758⟩,⟨⟨Z733,Z3618,Z733,Z733⟩,⟨(R u27 Z1404 27),Z5208,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2224,(R (R Z6917 u6 6) u70 70),Z2224,Z2224⟩,(R u116 Z2890 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z3143 121),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,Z3875,Z932,Z932⟩,⟨(R u27 Z1566 27),Z5671,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2427,(R (R (R Z7021 u6 6) u70 70) u108 108),Z2427,Z2427⟩⟩,⟨⟨(R u65 Z443 65),Z3276,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1121 u6 6),Z4342,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R Z1815 u97 97),(R (R (R Z6030 u6 6) u70 70) u71 71),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2606,Z7541,Z2606,Z2606⟩⟩,⟨⟨Z622,Z3441,Z622,Z622⟩,⟨Z1307,Z4710,Z1307,Z1307⟩,⟨(R u101 Z1998 101),(R Z6732 u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2800⟩,⟨⟨(R Z775 u71 71),Z3690,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1473,Z5390,Z1473,Z1473⟩,⟨Z2241,(R (R Z6935 u6 6) u70 70),Z2241,Z2241⟩,Z2909⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3187,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u91 Z982 91),Z4078,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1620,Z5750,Z1620,Z1620⟩,⟨Z2446,(R Z7057 u71 71),Z2446,Z2446⟩⟩,⟨⟨Z501,Z3296,Z501,Z501⟩,⟨Z1181,Z4414,Z1181,Z1181⟩,⟨(R u116 Z1863 116),(R (R Z6058 u6 6) u70 70),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2682 116),Z7680,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z671,Z3510,Z671,Z671⟩,⟨Z1356,Z5014,Z1356,Z1356⟩,⟨(R Z2062 u72 72),Z6827,(R Z2062 u72 72),(R Z2062 u72 72)⟩,Z2827⟩,⟨⟨(R u8 Z794 8),Z3749,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1507,Z5454,Z1507,Z1507⟩,⟨(R u101 Z2307 101),(R (R Z6954 u6 6) u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z194,Z3209,Z194,Z194⟩,⟨Z1026,Z4154,Z1026,Z1026⟩,⟨Z1646,Z5783,Z1646,Z1646⟩,⟨Z2471,(R Z7112 u71 71),Z2471,Z2471⟩⟩,⟨⟨(R u91 Z548 91),Z3313,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1212,Z4526,Z1212,Z1212⟩,⟨(R u101 Z1896 101),(R (R Z6090 u6 6) u70 70),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u116 Z2699 116),(R Z7818 u108 108),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z701,Z3575,Z701,Z701⟩,⟨(R u91 Z1387 91),Z5098,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u98 Z2152 98),(R (R (R Z6895 u6 6) u70 70) u71 71),(R u98 Z2152 98),(R u98 Z2152 98)⟩,Z2863⟩,⟨⟨Z826,Z3811,Z826,Z826⟩,⟨Z1528,Z5503,Z1528,Z1528⟩,⟨Z2351,(R (R Z6974 u6 6) u70 70),Z2351,Z2351⟩,(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 (R u27 Z3003 27) 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z836 1),Z3818,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1533,Z5543,Z1533,Z1533⟩,⟨Z2356,(R (R Z6980 u6 6) u70 70),Z2356,Z2356⟩⟩,⟨⟨(R u8 Z306 8),Z3234,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u116 Z1031 116),Z4178,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1651,Z5792,Z1651,Z1651⟩,⟨(R Z2482 u108 108),(R Z7127 u71 71),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u91 Z558 91),Z3319,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u8 Z1218 8),Z4546,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 (R Z1904 u97 97) 101),(R (R Z6100 u6 6) u70 70),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,(R u37 Z2710 37)⟩,⟨⟨Z710,Z3593,Z710,Z710⟩,⟨(R u91 Z1393 91),Z5144,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2166 u108 108),(R (R Z6902 u6 6) u70 70),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z2874⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3101 u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,Z3858,Z909,Z909⟩,⟨Z1549,Z5613,Z1549,Z1549⟩,⟨Z2391,(R (R Z7008 u6 6) u70 70),Z2391,Z2391⟩⟩,⟨⟨(R u8 (R Z377 u6 6) 8),Z3265,(R u8 (R Z377 u6 6) 8),(R u8 (R Z377 u6 6) 8)⟩,⟨Z1096,Z4246,Z1096,Z1096⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5852,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u116 (R u98 Z2570 98) 116),Z7368,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩⟩,⟨⟨Z605,Z3395,Z605,Z605⟩,⟨(R Z1250 u72 72),Z4633,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z1969 37),(R (R Z6719 u6 6) u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2771⟩,⟨⟨Z745,Z3645,Z745,Z745⟩,⟨(R u91 Z1425 91),Z5269,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2230,(R (R Z6923 u6 6) u70 70),Z2230,Z2230⟩,Z2895⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3158,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z945 27),Z3882,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1585 91),Z5710,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2433,(R (R Z7028 u6 6) u70 70),Z2433,Z2433⟩⟩,⟨⟨Z478,Z3281,Z478,Z478⟩,⟨(R (R Z1144 u70 70) u85 85),Z4362,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1827,(R (R Z6040 u6 6) u70 70),Z1827,Z1827⟩,⟨(R u116 Z2623 116),(R Z7602 u85 85),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z639,Z3449,Z639,Z639⟩,⟨Z1327,Z4722,Z1327,Z1327⟩,⟨(R u8 Z2027 8),Z6752,(R u8 Z2027 8),(R u8 Z2027 8)⟩,Z2805⟩,⟨⟨(R u8 Z782 8),Z3706,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R Z1495 u85 85),Z5423,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2248,(R (R Z6941 u6 6) u70 70),Z2248,Z2248⟩,(R u121 Z2930 121)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3198,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1001,Z4106,Z1001,Z1001⟩,⟨Z1629,Z5761,Z1629,Z1629⟩,⟨Z2451,(R Z7068 u71 71),Z2451,Z2451⟩⟩,⟨⟨Z509,Z3301,Z509,Z509⟩,⟨(R (R Z1198 u71 71) u85 85),Z4462,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u37 Z1880 37),(R (R Z6071 u6 6) u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u116 Z2688 116),Z7785,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z678,Z3522,Z678,Z678⟩,⟨(R u27 Z1365 27),Z5029,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2096 121),Z6883,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2841⟩,⟨⟨Z806,Z3756,Z806,Z806⟩,⟨Z1513,Z5466,Z1513,Z1513⟩,⟨(R u101 Z2317 101),(R (R (R Z6960 u6 6) u70 70) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 (R u91 Z3029 91) 121),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z885,Z3824,Z885,Z885⟩,⟨Z1537,Z5550,Z1537,Z1537⟩,⟨Z2371,(R (R (R Z6985 u6 6) u70 70) u108 108),Z2371,Z2371⟩⟩,⟨⟨Z326,Z3241,Z326,Z326⟩,⟨(R u116 Z1035 116),Z4194,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1655,Z5820,Z1655,Z1655⟩,⟨(R u57 Z2490 57),(R (R Z7153 u71 71) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z580,Z3327,Z580,Z580⟩,⟨Z1228,Z4566,Z1228,Z1228⟩,⟨(R u37 Z1913 37),Z6348,(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u101 Z2729 101)⟩,⟨⟨(R Z719 u70 70),Z3603,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u27 Z1397 27),Z5156,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2207,(R (R Z6909 u6 6) u70 70),Z2207,Z2207⟩,Z2883⟩⟩,⟨⟨⟨Z35,(R u57 Z3112 57),Z35,Z35⟩,⟨Z922,Z3862,Z922,Z922⟩,⟨Z1553,Z5628,Z1553,Z1553⟩,⟨Z2403,(R (R Z7013 u6 6) u70 70),Z2403,Z2403⟩⟩,⟨⟨(R u1 Z411 1),Z3269,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1102,Z4306,Z1102,Z1102⟩,⟨Z1787,Z5872,Z1787,Z1787⟩,⟨(R u116 (R u98 Z2579 98) 116),Z7426,(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩⟩,⟨⟨(R Z614 u108 108),Z3415,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4666,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1973 37),(R (R (R Z6724 u6 6) u70 70) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2777⟩,⟨⟨Z753,Z3661,Z753,Z753⟩,⟨(R u91 Z1429 91),Z5285,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2234,(R (R Z6927 u6 6) u70 70),Z2234,Z2234⟩,Z2899⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3174,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z964 91),Z3891,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1592 91),Z5734,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2437,(R (R Z7035 u6 6) u70 70),Z2437,Z2437⟩⟩,⟨⟨Z483,Z3285,Z483,Z483⟩,⟨Z1148,Z4379,Z1148,Z1148⟩,⟨(R u98 Z1848 98),(R (R Z6048 u6 6) u70 70),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2646,(R Z7660 u108 108),Z2646,Z2646⟩⟩,⟨⟨Z644,Z3488,Z644,Z644⟩,⟨Z1345,Z4923,Z1345,Z1345⟩,⟨Z2032,(R Z6780 u85 85),Z2032,Z2032⟩,Z2811⟩,⟨⟨(R u8 Z786 8),Z3729,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1500,Z5429,Z1500,Z1500⟩,⟨(R u37 Z2281 37),(R (R (R Z6946 u6 6) u70 70) u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z2934 121)⟩⟩,⟨⟨⟨Z187,Z3202,Z187,Z187⟩,⟨(R Z1014 u52 52),Z4122,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1634,Z5767,Z1634,Z1634⟩,⟨Z2459,(R Z7081 u71 71),Z2459,Z2459⟩⟩,⟨⟨(R u27 Z518 27),Z3305,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1203,Z4498,Z1203,Z1203⟩,⟨(R u37 Z1885 37),(R (R (R Z6075 u6 6) u70 70) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u116 Z2692 116),(R Z7801 u108 108),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z687,Z3539,Z687,Z687⟩,⟨(R u91 Z1379 91),Z5039,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2112 u97 97),(R (R (R Z6887 u6 6) u70 70) u71 71),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z2854⟩,⟨⟨Z813,Z3776,Z813,Z813⟩,⟨Z1519,Z5472,Z1519,Z1519⟩,⟨Z2332,(R (R (R Z6965 u6 6) u70 70) u85 85),Z2332,Z2332⟩,(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3052,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z896,Z3830,Z896,Z896⟩,⟨Z1541,Z5568,Z1541,Z1541⟩,⟨Z2378,(R (R Z6990 u6 6) u70 70),Z2378,Z2378⟩⟩,⟨⟨(R u8 Z361 8),Z3251,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1051,Z4210,Z1051,Z1051⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5833,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2548,Z7230,Z2548,Z2548⟩⟩,⟨⟨Z588,Z3352,Z588,Z588⟩,⟨Z1234,Z4587,Z1234,Z1234⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z6604 u108 108),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R u101 Z2740 101)⟩,⟨⟨Z724,Z3615,Z724,Z724⟩,⟨(R u27 Z1401 27),Z5175,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2220 u108 108),(R (R Z6914 u6 6) u70 70),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z2887⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z3137 121),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z929,Z3868,Z929,Z929⟩,⟨(R u27 Z1560 27),Z5637,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2414,(R (R (R Z7017 u6 6) u70 70) u108 108),Z2414,Z2414⟩⟩,⟨⟨(R u65 Z434 65),Z3273,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1110,Z4326,Z1110,Z1110⟩,⟨(R Z1812 u97 97),(R (R Z5956 u6 6) u70 70),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u98 Z2586 98),(R Z7473 u108 108),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨Z618,Z3432,Z618,Z618⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4682,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1987 101),(R (R Z6729 u6 6) u70 70),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2792⟩,⟨⟨(R Z771 u71 71),Z3668,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1468,Z5308,Z1468,Z1468⟩,⟨Z2238,(R (R Z6932 u6 6) u70 70),Z2238,Z2238⟩,(R u116 Z2903 116)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3181,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z977 91),Z4062,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1603,Z5747,Z1603,Z1603⟩,⟨Z2441,(R Z7051 u71 71),Z2441,Z2441⟩⟩,⟨⟨Z495,Z3293,Z495,Z495⟩,⟨Z1160,Z4402,Z1160,Z1160⟩,⟨(R u116 (R u98 Z1856 98) 116),(R (R Z6054 u6 6) u70 70),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u116 Z2678 116),(R Z7671 u108 108),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z668,Z3496,Z668,Z668⟩,⟨Z1352,Z4981,Z1352,Z1352⟩,⟨(R Z2059 u72 72),(R Z6806 u85 85),(R Z2059 u72 72),(R Z2059 u72 72)⟩,Z2821⟩,⟨⟨(R u8 Z791 8),Z3745,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1504,Z5439,Z1504,Z1504⟩,⟨(R u37 Z2294 37),(R (R Z6951 u6 6) u70 70),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z191,Z3206,Z191,Z191⟩,⟨Z1021,Z4138,Z1021,Z1021⟩,⟨Z1642,Z5773,Z1642,Z1642⟩,⟨Z2465,(R (R Z7106 u71 71) u85 85),Z2465,Z2465⟩⟩,⟨⟨(R u91 Z541 91),Z3309,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1208,Z4514,Z1208,Z1208⟩,⟨(R u101 Z1892 101),(R (R Z6080 u6 6) u70 70),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u116 Z2696 116),Z7810,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R Z697 u6 6),Z3568,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u91 Z1383 91),Z5069,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2130,(R (R (R Z6892 u6 6) u70 70) u71 71),Z2130,Z2130⟩,Z2859⟩,⟨⟨Z822,Z3786,Z822,Z822⟩,⟨Z1525,Z5490,Z1525,Z1525⟩,⟨Z2345,(R (R (R Z6970 u6 6) u70 70) u85 85),Z2345,Z2345⟩,(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3077 u52 52),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z904,Z3837,Z904,Z904⟩,⟨Z1545,Z5583,Z1545,Z1545⟩,⟨Z2382,(R (R Z7003 u6 6) u70 70),Z2382,Z2382⟩⟩,⟨⟨(R u8 Z371 8),Z3260,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1066,Z4226,Z1066,Z1066⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5848,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R (R Z2564 u34 34) u52 52),Z7306,(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩⟩,⟨⟨Z593,Z3382,Z593,Z593⟩,⟨Z1242,Z4614,Z1242,Z1242⟩,⟨(R u37 Z1959 37),(R (R Z6715 u6 6) u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2764⟩,⟨⟨Z735,Z3619,Z735,Z735⟩,⟨(R u91 Z1421 91),Z5214,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2225,(R (R Z6918 u6 6) u70 70),Z2225,Z2225⟩,(R u116 Z2891 116)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R u121 Z3144 121),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z933,Z3876,Z933,Z933⟩,⟨(R u27 Z1571 27),Z5680,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2429,(R (R Z7022 u6 6) u70 70),Z2429,Z2429⟩⟩,⟨⟨(R u65 Z450 65),Z3277,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1132,Z4346,Z1132,Z1132⟩,⟨(R Z1817 u97 97),(R (R (R Z6031 u6 6) u70 70) u71 71),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2615 u52 52),Z7544,(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨Z624,Z3443,Z624,Z624⟩,⟨Z1321,Z4714,Z1321,Z1321⟩,⟨(R Z2009 u71 71),(R Z6734 u71 71),(R Z2009 u71 71),(R Z2009 u71 71)⟩,Z2801⟩,⟨⟨(R Z776 u71 71),Z3691,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1476,Z5402,Z1476,Z1476⟩,⟨Z2242,(R (R Z6937 u6 6) u70 70),Z2242,Z2242⟩,(R u57 Z2915 57)⟩⟩,⟨⟨⟨Z141,Z3192,Z141,Z141⟩,⟨Z985,Z4083,Z985,Z985⟩,⟨Z1621,Z5751,Z1621,Z1621⟩,⟨Z2447,(R Z7059 u71 71),Z2447,Z2447⟩⟩,⟨⟨Z504,Z3297,Z504,Z504⟩,⟨Z1183,Z4418,Z1183,Z1183⟩,⟨(R u37 Z1873 37),(R (R Z6066 u6 6) u70 70),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u116 Z2684 116),Z7726,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z672,Z3512,Z672,Z672⟩,⟨Z1357,Z5017,Z1357,Z1357⟩,⟨(R Z2063 u72 72),Z6854,(R Z2063 u72 72),(R Z2063 u72 72)⟩,Z2829⟩,⟨⟨(R u8 Z795 8),Z3750,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1509,Z5456,Z1509,Z1509⟩,⟨(R u101 Z2310 101),(R (R Z6956 u6 6) u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2945 121)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3210,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1027,Z4158,Z1027,Z1027⟩,⟨Z1647,Z5784,Z1647,Z1647⟩,⟨Z2475,(R Z7113 u71 71),Z2475,Z2475⟩⟩,⟨⟨(R u91 Z550 91),Z3314,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u8 Z1213 8),Z4530,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z1897 101),(R (R Z6092 u6 6) u70 70),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2700,(R Z7822 u108 108),Z2700,Z2700⟩⟩,⟨⟨Z703,Z3577,Z703,Z703⟩,⟨(R u91 Z1388 91),Z5111,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u98 Z2160 98),(R (R (R Z6896 u6 6) u70 70) u71 71),(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z2867⟩,⟨⟨(R Z827 u72 72),Z3813,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1529,Z5504,Z1529,Z1529⟩,⟨Z2352,(R (R (R Z6975 u6 6) u70 70) u108 108),Z2352,Z2352⟩,(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u57 (R u27 Z3012 27) 57),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z859 65),Z3820,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1534,Z5544,Z1534,Z1534⟩,⟨Z2366,(R (R Z6981 u6 6) u70 70),Z2366,Z2366⟩⟩,⟨⟨(R u8 Z308 8),Z3236,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1032,Z4182,Z1032,Z1032⟩,⟨Z1652,Z5811,Z1652,Z1652⟩,⟨(R Z2484 u108 108),(R (R Z7138 u71 71) u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨Z565,Z3321,Z565,Z565⟩,⟨Z1219,Z4550,Z1219,Z1219⟩,⟨Z1905,(R (R Z6118 u71 71) u85 85),Z1905,Z1905⟩,(R u37 Z2716 37)⟩,⟨⟨Z713,Z3596,Z713,Z713⟩,⟨Z1394,Z5145,Z1394,Z1394⟩,⟨Z2170,(R (R Z6903 u6 6) u70 70),Z2170,Z2170⟩,Z2875⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3105,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z911,Z3859,Z911,Z911⟩,⟨Z1550,Z5615,Z1550,Z1550⟩,⟨Z2392,(R (R (R Z7009 u6 6) u70 70) u108 108),Z2392,Z2392⟩⟩,⟨⟨(R u8 (R Z379 u6 6) 8),Z3266,(R u8 (R Z379 u6 6) 8),(R u8 (R Z379 u6 6) 8)⟩,⟨Z1097,Z4250,Z1097,Z1097⟩,⟨Z1765,Z5869,Z1765,Z1765⟩,⟨(R u116 Z2571 116),Z7376,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z608,Z3408,Z608,Z608⟩,⟨(R Z1251 u72 72),Z4650,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z1970 37),(R (R Z6720 u6 6) u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2774⟩,⟨⟨Z747,Z3647,Z747,Z747⟩,⟨(R u91 Z1426 91),Z5270,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2231,(R (R Z6924 u6 6) u70 70),Z2231,Z2231⟩,(R u116 Z2896 116)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3166,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z951 27),Z3883,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u91 Z1586 91),Z5713,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2434,(R (R Z7029 u6 6) u70 70),Z2434,Z2434⟩⟩,⟨⟨Z480,Z3282,Z480,Z480⟩,⟨(R (R Z1145 u70 70) u85 85),Z4366,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1836,(R (R Z6042 u6 6) u70 70),Z1836,Z1836⟩,⟨(R u116 Z2626 116),(R (R Z7605 u85 85) u108 108),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z640,Z3452,Z640,Z640⟩,⟨Z1329,Z4726,Z1329,Z1329⟩,⟨(R u8 Z2029 8),Z6759,(R u8 Z2029 8),(R u8 Z2029 8)⟩,Z2806⟩,⟨⟨Z783,Z3725,Z783,Z783⟩,⟨Z1496,Z5424,Z1496,Z1496⟩,⟨Z2249,(R (R Z6943 u6 6) u70 70),Z2249,Z2249⟩,(R u121 Z2931 121)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3199,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1003,Z4110,Z1003,Z1003⟩,⟨Z1630,Z5762,Z1630,Z1630⟩,⟨Z2452,(R (R Z7069 u71 71) u85 85),Z2452,Z2452⟩⟩,⟨⟨Z510,Z3302,Z510,Z510⟩,⟨(R Z1199 u71 71),Z4470,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 Z1881 37),(R (R Z6072 u6 6) u70 70),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u116 Z2689 116),Z7789,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z681,Z3524,Z681,Z681⟩,⟨(R u27 Z1372 27),Z5032,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u121 Z2100 121),(R (R (R Z6884 u6 6) u70 70) u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2850⟩,⟨⟨Z807,Z3757,Z807,Z807⟩,⟨Z1514,Z5469,Z1514,Z1514⟩,⟨(R u101 Z2320 101),(R (R (R Z6962 u6 6) u70 70) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 (R u91 Z3038 91) 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,Z3825,Z887,Z887⟩,⟨Z1538,Z5555,Z1538,Z1538⟩,⟨Z2374,(R (R Z6986 u6 6) u70 70),Z2374,Z2374⟩⟩,⟨⟨(R u8 Z358 8),Z3245,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1036,Z4198,Z1036,Z1036⟩,⟨Z1656,Z5822,Z1656,Z1656⟩,⟨(R u121 Z2516 121),(R Z7158 u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z583,Z3337,Z583,Z583⟩,⟨Z1229,Z4575,Z1229,Z1229⟩,⟨(R u101 (R u98 Z1932 98) 101),(R Z6442 u85 85),(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,(R u101 Z2732 101)⟩,⟨⟨(R Z721 u70 70),Z3604,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u27 Z1398 27),Z5165,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2214,(R (R (R Z6910 u6 6) u70 70) u108 108),Z2214,Z2214⟩,(R Z2884 u52 52)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z3118 57),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z923,Z3863,Z923,Z923⟩,⟨(R u27 Z1554 27),Z5634,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2404,(R (R Z7014 u6 6) u70 70),Z2404,Z2404⟩⟩,⟨⟨(R u1 Z415 1),Z3270,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1104,Z4314,Z1104,Z1104⟩,⟨Z1788,(R (R Z5953 u6 6) u70 70),Z1788,Z1788⟩,⟨(R u116 Z2580 116),Z7442,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R Z615 u108 108),Z3417,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4670,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1974 37),(R (R Z6725 u6 6) u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2778⟩,⟨⟨Z754,Z3663,Z754,Z754⟩,⟨(R u91 Z1430 91),Z5287,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2235,(R (R Z6929 u6 6) u70 70),Z2235,Z2235⟩,Z2900⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3175,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z967 91),Z3951,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1596 91),Z5735,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2438,(R (R Z7036 u6 6) u70 70),Z2438,Z2438⟩⟩,⟨⟨Z484,Z3288,Z484,Z484⟩,⟨Z1151,Z4383,Z1151,Z1151⟩,⟨(R u116 Z1850 116),(R (R (R Z6050 u6 6) u70 70) u85 85),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2674 116),Z7662,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z647,Z3489,Z647,Z647⟩,⟨Z1347,Z4930,Z1347,Z1347⟩,⟨Z2045,Z6782,Z2045,Z2045⟩,Z2813⟩,⟨⟨Z787,Z3739,Z787,Z787⟩,⟨Z1501,Z5433,Z1501,Z1501⟩,⟨(R u37 Z2284 37),(R (R Z6947 u6 6) u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3203,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1016,Z4126,Z1016,Z1016⟩,⟨Z1635,Z5770,Z1635,Z1635⟩,⟨Z2461,(R Z7093 u71 71),Z2461,Z2461⟩⟩,⟨⟨(R u27 Z522 27),Z3306,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u8 Z1204 8),Z4502,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1888 37),(R (R (R Z6076 u6 6) u70 70) u108 108),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u116 Z2693 116),(R Z7802 u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z690,Z3563,Z690,Z690⟩,⟨(R u91 Z1380 91),Z5041,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2117,(R (R (R (R Z6888 u6 6) u70 70) u71 71) u85 85),Z2117,Z2117⟩,Z2855⟩,⟨⟨Z815,Z3778,Z815,Z815⟩,⟨Z1520,Z5481,Z1520,Z1520⟩,⟨Z2341,(R (R (R Z6966 u6 6) u70 70) u85 85),Z2341,Z2341⟩,(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3074 u52 52),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z898,Z3832,Z898,Z898⟩,⟨Z1542,Z5571,Z1542,Z1542⟩,⟨Z2379,(R (R Z6991 u6 6) u70 70),Z2379,Z2379⟩⟩,⟨⟨(R u8 Z362 8),Z3257,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1053,Z4214,Z1053,Z1053⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5834,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2559,Z7263,Z2559,Z2559⟩⟩,⟨⟨Z590,Z3353,Z590,Z590⟩,⟨Z1236,Z4594,Z1236,Z1236⟩,⟨(R u101 (R u98 Z1937 98) 101),Z6618,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,Z2753⟩,⟨⟨Z726,Z3616,Z726,Z726⟩,⟨(R u27 Z1402 27),Z5187,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2221 u108 108),(R (R Z6915 u6 6) u70 70),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z2888⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z3138 121),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z930,Z3873,Z930,Z930⟩,⟨(R u27 Z1564 27),Z5649,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2415,(R (R (R Z7019 u6 6) u70 70) u108 108),Z2415,Z2415⟩⟩,⟨⟨(R u65 Z437 65),Z3274,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1113,Z4334,Z1113,Z1113⟩,⟨(R Z1813 u97 97),(R Z5958 u71 71),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u98 Z2587 98),Z7477,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z619,Z3434,Z619,Z619⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4686,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1995 101),(R (R Z6730 u6 6) u70 70),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2794⟩,⟨⟨(R Z772 u71 71),Z3670,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1469,Z5378,Z1469,Z1469⟩,⟨Z2239,(R (R (R Z6933 u6 6) u70 70) u85 85),Z2239,Z2239⟩,(R u116 Z2904 116)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3182,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z979 91),Z4066,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1606,Z5748,Z1606,Z1606⟩,⟨Z2442,(R Z7053 u71 71),Z2442,Z2442⟩⟩,⟨⟨Z497,Z3294,Z497,Z497⟩,⟨Z1164,Z4407,Z1164,Z1164⟩,⟨(R u98 Z1857 98),(R (R Z6055 u6 6) u70 70),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u116 Z2680 116),Z7675,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z669,Z3508,Z669,Z669⟩,⟨Z1354,Z4984,Z1354,Z1354⟩,⟨(R Z2060 u72 72),(R Z6817 u85 85),(R Z2060 u72 72),(R Z2060 u72 72)⟩,Z2824⟩,⟨⟨(R u8 Z792 8),Z3746,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1505,Z5440,Z1505,Z1505⟩,⟨Z2299,(R (R (R Z6952 u6 6) u70 70) u108 108),Z2299,Z2299⟩,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3207,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u116 Z1022 116),Z4142,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1643,Z5778,Z1643,Z1643⟩,⟨Z2469,(R Z7109 u71 71),Z2469,Z2469⟩⟩,⟨⟨(R u91 Z544 91),Z3310,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u8 Z1209 8),Z4518,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1893 101),(R (R Z6082 u6 6) u70 70),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u116 Z2697 116),Z7811,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z698,Z3570,Z698,Z698⟩,⟨(R u91 Z1384 91),Z5077,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u98 Z2148 98),(R (R (R Z6893 u6 6) u70 70) u71 71),(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z2861⟩,⟨⟨(R Z824 u72 72),Z3787,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1526,Z5492,Z1526,Z1526⟩,⟨Z2348,(R (R Z6971 u6 6) u70 70),Z2348,Z2348⟩,(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u116 Z3089 116),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z905,Z3840,Z905,Z905⟩,⟨Z1546,Z5591,Z1546,Z1546⟩,⟨Z2386,(R (R Z7004 u6 6) u70 70),Z2386,Z2386⟩⟩,⟨⟨(R u8 Z372 8),Z3262,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1067,Z4230,Z1067,Z1067⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5849,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R (R Z2565 u34 34) u52 52),Z7335,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩⟩,⟨⟨Z596,Z3384,Z596,Z596⟩,⟨Z1245,Z4618,Z1245,Z1245⟩,⟨(R u37 Z1960 37),(R (R Z6716 u6 6) u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2765⟩,⟨⟨Z738,Z3620,Z738,Z738⟩,⟨(R u91 Z1422 91),Z5215,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2226,(R (R (R Z6919 u6 6) u70 70) u85 85),Z2226,Z2226⟩,(R u116 Z2892 116)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R u121 Z3149 121),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z934,Z3879,Z934,Z934⟩,⟨(R u27 Z1572 27),Z5691,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2430,(R (R Z7024 u6 6) u70 70),Z2430,Z2430⟩⟩,⟨⟨Z459,Z3278,Z459,Z459⟩,⟨Z1134,Z4354,Z1134,Z1134⟩,⟨Z1818,(R (R (R Z6032 u6 6) u70 70) u71 71),Z1818,Z1818⟩,⟨(R Z2616 u52 52),(R (R Z7571 u85 85) u108 108),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z628,Z3445,Z628,Z628⟩,⟨Z1322,Z4715,Z1322,Z1322⟩,⟨Z2011,(R Z6736 u71 71),Z2011,Z2011⟩,Z2802⟩,⟨⟨Z777,Z3692,Z777,Z777⟩,⟨Z1477,Z5418,Z1477,Z1477⟩,⟨Z2243,(R (R Z6938 u6 6) u70 70),Z2243,Z2243⟩,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3194,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z989,Z4090,Z989,Z989⟩,⟨Z1622,Z5752,Z1622,Z1622⟩,⟨Z2448,(R Z7060 u71 71),Z2448,Z2448⟩⟩,⟨⟨Z506,Z3298,Z506,Z506⟩,⟨(R (R Z1195 u71 71) u85 85),Z4422,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u37 Z1875 37),(R (R Z6068 u6 6) u70 70),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u116 Z2685 116),Z7771,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z674,Z3517,Z674,Z674⟩,⟨Z1358,Z5018,Z1358,Z1358⟩,⟨(R u57 Z2074 57),Z6861,(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z2830⟩,⟨⟨Z796,Z3752,Z796,Z796⟩,⟨Z1510,Z5460,Z1510,Z1510⟩,⟨(R u101 Z2311 101),(R (R Z6957 u6 6) u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z2946⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3211,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1028 116),Z4162,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1648,Z5785,Z1648,Z1648⟩,⟨Z2476,(R Z7115 u71 71),Z2476,Z2476⟩⟩,⟨⟨(R u91 Z554 91),Z3315,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u8 Z1215 8),Z4538,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z1901 101),(R (R Z6094 u6 6) u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2703 37),(R Z7826 u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z704,Z3578,Z704,Z704⟩,⟨(R u91 Z1389 91),Z5113,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u98 Z2161 98),(R (R (R Z6898 u6 6) u70 70) u71 71),(R u98 Z2161 98),(R u98 Z2161 98)⟩,Z2868⟩,⟨⟨(R Z828 u72 72),Z3814,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1530,Z5506,Z1530,Z1530⟩,⟨Z2353,(R (R Z6976 u6 6) u70 70),Z2353,Z2353⟩,(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 (R u27 Z3014 27) 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z866 65),Z3822,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1535,Z5547,Z1535,Z1535⟩,⟨Z2367,(R (R Z6983 u6 6) u70 70),Z2367,Z2367⟩⟩,⟨⟨(R u8 Z309 8),Z3237,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u116 Z1033 116),Z4186,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1653,Z5813,Z1653,Z1653⟩,⟨(R Z2486 u108 108),(R Z7143 u71 71),(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨Z576,Z3325,Z576,Z576⟩,⟨(R u8 Z1220 8),Z4557,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u37 Z1907 37),(R Z6162 u71 71),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u37 Z2719 37)⟩,⟨⟨Z716,Z3598,Z716,Z716⟩,⟨(R u27 Z1395 27),Z5153,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2172,(R (R Z6905 u6 6) u70 70),Z2172,Z2172⟩,Z2879⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z3106 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z918,Z3860,Z918,Z918⟩,⟨Z1551,Z5616,Z1551,Z1551⟩,⟨Z2398,(R (R Z7010 u6 6) u70 70),Z2398,Z2398⟩⟩,⟨⟨Z406,Z3267,Z406,Z406⟩,⟨Z1099,Z4266,Z1099,Z1099⟩,⟨Z1773,Z5870,Z1773,Z1773⟩,⟨(R u98 Z2577 98),(R Z7412 u85 85),(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨Z612,Z3412,Z612,Z612⟩,⟨(R Z1252 u72 72),Z4658,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z1971 37),(R (R Z6722 u6 6) u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2775⟩,⟨⟨Z749,Z3649,Z749,Z749⟩,⟨(R u91 Z1427 91),Z5274,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2232,(R (R (R Z6925 u6 6) u70 70) u108 108),Z2232,Z2232⟩,(R u116 Z2897 116)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3172,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z954 27),Z3886,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1590 91),Z5716,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2435,(R (R Z7030 u6 6) u70 70),Z2435,Z2435⟩⟩,⟨⟨Z481,Z3283,Z481,Z481⟩,⟨(R (R Z1146 u70 70) u85 85),Z4374,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u98 Z1845 98),(R (R Z6044 u6 6) u70 70),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u116 Z2627 116),(R Z7611 u85 85),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z642,Z3460,Z642,Z642⟩,⟨Z1330,Z4730,Z1330,Z1330⟩,⟨(R u8 Z2030 8),Z6764,(R u8 Z2030 8),(R u8 Z2030 8)⟩,Z2807⟩,⟨⟨Z784,Z3726,Z784,Z784⟩,⟨(R Z1498 u85 85),Z5426,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2276,(R (R Z6944 u6 6) u70 70),Z2276,Z2276⟩,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3200,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1010,Z4114,Z1010,Z1010⟩,⟨Z1631,Z5764,Z1631,Z1631⟩,⟨Z2453,(R Z7071 u71 71),Z2453,Z2453⟩⟩,⟨⟨Z511,Z3303,Z511,Z511⟩,⟨(R (R Z1200 u71 71) u85 85),Z4486,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z1882 37),(R (R (R Z6073 u6 6) u70 70) u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u116 Z2690 116),(R Z7797 u108 108),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z683,Z3525,Z683,Z683⟩,⟨(R u27 Z1377 27),Z5033,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2102 121),(R (R (R Z6885 u6 6) u70 70) u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2851⟩,⟨⟨Z809,Z3760,Z809,Z809⟩,⟨Z1515,Z5470,Z1515,Z1515⟩,⟨(R u101 Z2322 101),(R (R (R Z6963 u6 6) u70 70) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 (R u91 Z3040 91) 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z892,Z3828,Z892,Z892⟩,⟨Z1539,Z5559,Z1539,Z1539⟩,⟨Z2376,(R (R Z6987 u6 6) u70 70),Z2376,Z2376⟩⟩,⟨⟨(R u8 Z359 8),Z3246,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1044,Z4202,Z1044,Z1044⟩,⟨Z1657,Z5824,Z1657,Z1657⟩,⟨(R Z2537 u97 97),(R Z7162 u71 71),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z586,Z3339,Z586,Z586⟩,⟨Z1231,Z4585,Z1231,Z1231⟩,⟨(R u101 Z1933 101),Z6464,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u101 Z2734 101)⟩,⟨⟨(R Z722 u70 70),Z3613,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u27 Z1399 27),Z5168,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2217 u108 108),(R (R Z6911 u6 6) u70 70),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R Z2885 u52 52)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z3132 121),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z924,Z3864,Z924,Z924⟩,⟨(R u27 Z1558 27),Z5635,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2406,(R (R Z7015 u6 6) u70 70),Z2406,Z2406⟩⟩,⟨⟨(R u1 Z424 1),Z3271,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1106,Z4318,Z1106,Z1106⟩,⟨Z1791,(R (R Z5954 u6 6) u70 70),Z1791,Z1791⟩,⟨(R u116 (R u98 Z2581 98) 116),Z7462,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩⟩,⟨⟨(R Z616 u108 108),Z3418,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4674,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z1985 101),(R (R Z6726 u6 6) u70 70),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2779⟩,⟨⟨Z757,Z3665,Z757,Z757⟩,⟨Z1447,Z5288,Z1447,Z1447⟩,⟨Z2236,(R (R Z6930 u6 6) u70 70),Z2236,Z2236⟩,Z2901⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3178,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z971 91),Z4050,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1597 91),Z5736,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2439,(R Z7037 u71 71),Z2439,Z2439⟩⟩,⟨⟨Z485,Z3291,Z485,Z485⟩,⟨Z1152,Z4394,Z1152,Z1152⟩,⟨Z1851,(R (R (R Z6052 u6 6) u70 70) u85 85),Z1851,Z1851⟩,⟨(R u116 Z2675 116),(R Z7667 u108 108),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z665,Z3491,Z665,Z665⟩,⟨Z1350,Z4933,Z1350,Z1350⟩,⟨Z2054,Z6785,Z2054,Z2054⟩,Z2815⟩,⟨⟨(R u8 Z788 8),Z3742,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1502,Z5435,Z1502,Z1502⟩,⟨(R u37 Z2285 37),(R (R Z6948 u6 6) u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3204,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1018,Z4130,Z1018,Z1018⟩,⟨Z1640,Z5771,Z1640,Z1640⟩,⟨Z2463,(R (R Z7095 u71 71) u85 85),Z2463,Z2463⟩⟩,⟨⟨(R u27 Z524 27),Z3307,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1206,Z4506,Z1206,Z1206⟩,⟨(R u101 Z1889 101),(R (R Z6078 u6 6) u70 70),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u116 Z2694 116),Z7803,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z692 u6 6),Z3564,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u91 Z1381 91),Z5051,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2118,(R (R (R Z6889 u6 6) u70 70) u71 71),Z2118,Z2118⟩,Z2856⟩,⟨⟨Z816,Z3780,Z816,Z816⟩,⟨Z1521,Z5484,Z1521,Z1521⟩,⟨Z2342,(R (R (R Z6968 u6 6) u70 70) u85 85),Z2342,Z2342⟩,(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3075,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z901,Z3833,Z901,Z901⟩,⟨Z1543,Z5581,Z1543,Z1543⟩,⟨Z2380,(R (R Z7001 u6 6) u70 70),Z2380,Z2380⟩⟩,⟨⟨(R u8 Z363 8),Z3258,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1063,Z4218,Z1063,Z1063⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5842,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2562 u34 34) u52 52),Z7270,(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩⟩,⟨⟨Z591,Z3355,Z591,Z591⟩,⟨Z1238,Z4598,Z1238,Z1238⟩,⟨(R u101 Z1939 101),(R (R (R Z6713 u6 6) u70 70) u71 71),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2754⟩,⟨⟨Z728,Z3617,Z728,Z728⟩,⟨(R u27 Z1403 27),Z5189,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2222,(R (R Z6916 u6 6) u70 70),Z2222,Z2222⟩,Z2889⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u121 Z3142 121),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z931,Z3874,Z931,Z931⟩,⟨(R u27 Z1565 27),Z5656,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2418,(R (R (R Z7020 u6 6) u70 70) u108 108),Z2418,Z2418⟩⟩,⟨⟨(R u65 Z441 65),Z3275,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1116 u6 6),Z4338,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R Z1814 u97 97),(R (R (R Z6029 u6 6) u70 70) u71 71),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2594,Z7540,Z2594,Z2594⟩⟩,⟨⟨Z621,Z3437,Z621,Z621⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4690,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1996 101),(R Z6731 u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2796⟩,⟨⟨(R Z774 u71 71),Z3689,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1470,Z5381,Z1470,Z1470⟩,⟨Z2240,(R (R Z6934 u6 6) u70 70),Z2240,Z2240⟩,Z2905⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3184,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z980 91),Z4074,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1615,Z5749,Z1615,Z1615⟩,⟨Z2443,(R Z7056 u71 71),Z2443,Z2443⟩⟩,⟨⟨Z498,Z3295,Z498,Z498⟩,⟨Z1173,Z4410,Z1173,Z1173⟩,⟨(R u116 (R u98 Z1860 98) 116),(R (R Z6056 u6 6) u70 70),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u116 Z2681 116),Z7676,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z670,Z3509,Z670,Z670⟩,⟨Z1355,Z5013,Z1355,Z1355⟩,⟨(R Z2061 u72 72),Z6821,(R Z2061 u72 72),(R Z2061 u72 72)⟩,Z2826⟩,⟨⟨Z793,Z3747,Z793,Z793⟩,⟨Z1506,Z5441,Z1506,Z1506⟩,⟨(R u101 Z2304 101),(R (R Z6953 u6 6) u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3208,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u116 Z1025 116),Z4146,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1644,Z5782,Z1644,Z1644⟩,⟨Z2470,(R (R Z7111 u71 71) u108 108),Z2470,Z2470⟩⟩,⟨⟨(R u91 Z546 91),Z3312,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u8 Z1211 8),Z4522,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u101 Z1895 101),(R (R Z6084 u6 6) u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u116 Z2698 116),Z7816,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z700,Z3572,Z700,Z700⟩,⟨(R u91 Z1385 91),Z5084,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2150,(R (R (R (R Z6894 u6 6) u70 70) u71 71) u108 108),Z2150,Z2150⟩,Z2862⟩,⟨⟨(R Z825 u72 72),Z3810,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1527,Z5493,Z1527,Z1527⟩,⟨Z2350,(R (R Z6973 u6 6) u70 70),Z2350,Z2350⟩,(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u116 Z3093 116),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z906,Z3841,Z906,Z906⟩,⟨Z1547,Z5601,Z1547,Z1547⟩,⟨Z2388,(R (R Z7006 u6 6) u70 70),Z2388,Z2388⟩⟩,⟨⟨(R u8 Z373 8),Z3263,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1068,Z4238,Z1068,Z1068⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5850,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R (R Z2567 u34 34) u52 52),(R Z7336 u108 108),(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩⟩,⟨⟨Z602,Z3388,Z602,Z602⟩,⟨(R Z1248 u72 72),Z4622,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z1961 37),(R (R Z6717 u6 6) u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2766⟩,⟨⟨Z739,Z3642,Z739,Z739⟩,⟨(R u91 Z1423 91),Z5220,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2228,(R (R Z6920 u6 6) u70 70),Z2228,Z2228⟩,Z2893⟩⟩,⟨⟨⟨Z88,(R u121 Z3150 121),Z88,Z88⟩,⟨Z935,Z3880,Z935,Z935⟩,⟨(R u91 Z1580 91),Z5692,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2431,(R (R Z7025 u6 6) u70 70),Z2431,Z2431⟩⟩,⟨⟨Z471,Z3279,Z471,Z471⟩,⟨Z1136,Z4355,Z1136,Z1136⟩,⟨Z1823,(R (R Z6034 u6 6) u70 70),Z1823,Z1823⟩,⟨(R Z2618 u52 52),(R Z7572 u85 85),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z630,Z3446,Z630,Z630⟩,⟨Z1324,Z4718,Z1324,Z1324⟩,⟨(R u8 Z2021 8),(R Z6747 u71 71),(R u8 Z2021 8),(R u8 Z2021 8)⟩,Z2803⟩,⟨⟨(R u8 Z779 8),Z3694,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1483,Z5420,Z1483,Z1483⟩,⟨Z2245,(R (R (R Z6939 u6 6) u70 70) u108 108),Z2245,Z2245⟩,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3195,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z992,Z4094,Z992,Z992⟩,⟨Z1627,Z5757,Z1627,Z1627⟩,⟨Z2449,(R Z7066 u71 71),Z2449,Z2449⟩⟩,⟨⟨Z507,Z3299,Z507,Z507⟩,⟨(R Z1196 u85 85),Z4442,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1876 37),(R (R Z6069 u6 6) u70 70),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u116 Z2686 116),Z7774,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z675,Z3519,Z675,Z675⟩,⟨(R u27 Z1363 27),Z5020,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2086,Z6873,Z2086,Z2086⟩,Z2832⟩,⟨⟨(R u8 Z797 8),Z3754,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1511,Z5462,Z1511,Z1511⟩,⟨(R u101 Z2313 101),(R (R Z6958 u6 6) u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3219,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1029,Z4166,Z1029,Z1029⟩,⟨Z1649,Z5787,Z1649,Z1649⟩,⟨Z2477,(R Z7116 u71 71),Z2477,Z2477⟩⟩,⟨⟨(R u91 Z555 91),Z3316,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1216,Z4539,Z1216,Z1216⟩,⟨(R u101 Z1902 101),(R (R Z6096 u6 6) u70 70),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 Z2706 37),Z7836,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z707,Z3579,Z707,Z707⟩,⟨(R u91 Z1390 91),Z5117,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2162,(R (R (R Z6899 u6 6) u70 70) u71 71),Z2162,Z2162⟩,Z2869⟩,⟨⟨(R Z829 u72 72),Z3816,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1531,Z5532,Z1531,Z1531⟩,⟨Z2354,(R (R Z6977 u6 6) u70 70),Z2354,Z2354⟩,(R u121 Z2981 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30138 ok30138)
