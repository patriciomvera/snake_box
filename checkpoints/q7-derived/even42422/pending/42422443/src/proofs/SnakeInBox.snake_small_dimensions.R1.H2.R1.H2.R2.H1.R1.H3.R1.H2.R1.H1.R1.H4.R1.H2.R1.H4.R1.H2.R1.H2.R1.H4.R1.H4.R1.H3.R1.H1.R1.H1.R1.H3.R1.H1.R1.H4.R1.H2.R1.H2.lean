import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s35944 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260685) (lf 1071986461069115428) (lf 57349)) (node (lf 10699552943005363372067) (lf 1026927930309902400) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 9298023808193998979228) (lf 1026926274868412480) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076870067985174806694) (lf 8781343808202534502408) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9740205143286557491204) (lf 3350935) (lf 8707854103567829532742) (lf 9740205143286557491204)) (node (lf 128655344124076) (lf 9150341748868272947224) (lf 128655344124076) (lf 128655344124076)) (node (lf 98531217821732469624815622) (lf 1044933528968298504) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13503584176538449985582) (lf 8117360102938608271372) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 117108257235077) (lf 3309935) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460905) (lf 9298023790048298139676) (lf 12953460905) (lf 12953460905)) (node (lf 1098995421161226388) (lf 10335739930) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114389) (lf 7231916388498450808846) (lf 16712114389) (lf 16712114389))) (node (node (lf 4093878293) (lf 107212987498526) (lf 4093878293) (lf 4093878293)) (node (lf 12953526425) (lf 1116985074618466344) (lf 12953526425) (lf 12953526425)) (node (lf 140202699612319) (lf 14764925020) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104664527037) (lf 8560280123490093989908) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335431) (lf 3162395) (lf 127555160834096) (lf 1335431)) (node (lf 2751782947) (lf 1117009268907638868) (lf 2751782947) (lf 2751782947)) (node (lf 12819325103) (lf 1035953265466703944) (lf 12819325103) (lf 12819325103)) (node (lf 128108608659625) (lf 8117414143935113560072) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11611119757) (lf 3457353) (lf 129757271130206) (lf 11611119757)) (node (lf 15906250925) (lf 9371810764144247308312) (lf 15906250925) (lf 15906250925)) (node (lf 647179) (lf 9396215820) (lf 647179) (lf 647179)) (node (lf 17248936113) (lf 9445615748240659480588) (lf 17248936113) (lf 17248936113))) (node (node (lf 10671562903) (lf 3187075) (lf 10671562903) (lf 10671562903)) (node (lf 64324987297813) (lf 9298185919634883772444) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376104027) (lf 120952453488676) (lf 6376104027) (lf 6376104027)) (node (lf 2023639) (lf 8560181040999756775438) (lf 2023639) (lf 2023639))) (node (node (lf 121506572181645) (lf 1026927928699289640) (lf 121506572181645) (lf 121506572181645)) (node (lf 16845856923) (lf 8486313016404165951532) (lf 16845856923) (lf 16845856923)) (node (lf 15772459235) (lf 17181335680) (lf 15772459235) (lf 15772459235)) (node (lf 141304358985919) (lf 8191237158922709663770) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 8117459208518689669180) (lf 4630814725)) (node (lf 26940786663433) (lf 1117018065000661092) (lf 26940786663433) (lf 26940786663433)) (node (lf 8657575985) (lf 9372063007504822370404) (lf 8657575985) (lf 8657575985)) (node (lf 15906726115) (lf 8781650052977196253192) (lf 15906726115) (lf 15906726115))) (node (node (lf 1450125) (lf 3178845) (lf 8781695136252470034526) (lf 1450125)) (node (lf 11142328850567594819598) (lf 9297870667660967264284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6107603027) (lf 891811142040076302) (lf 6107603027) (lf 6107603027)) (node (lf 1007667) (lf 8707863078881247084556) (lf 1007667) (lf 1007667))) (node (node (lf 84122707067016) (lf 125357412614155) (lf 84122707067016) (lf 84122707067016)) (node (lf 93696104730989123072213014) (lf 1144001175227007006) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9224371956933029675162) (lf 1062947930162167856) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523833403) (lf 9445795893325266255886) (lf 8523833403) (lf 8523833403))) (node (node (lf 6375858207) (lf 878300895061114926) (lf 6375858207) (lf 6375858207)) (node (lf 68723839311917) (lf 9298194935630231552044) (lf 68723839311917) (lf 68723839311917)) (node (lf 64328208785445) (lf 1112519965682810988) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926889394241) (lf 8781650062872800903194) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10134560903) (lf 3473717) (lf 130855037943876) (lf 10134560903)) (node (lf 828759099802173576) (lf 7822122132363240767512) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1859779) (lf 792708304630841352) (lf 1859779) (lf 1859779)) (node (lf 16980484331) (lf 84671790792716) (lf 16980484331) (lf 16980484331))) (node (node (lf 29138736029715) (lf 3457381) (lf 29138736029715) (lf 29138736029715)) (node (lf 11215908654132681343016) (lf 774704904257503260) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 64327672045589) (lf 792714901700608020) (lf 64327672045589) (lf 64327672045589)) (node (lf 1859763) (lf 693632410356760590) (lf 1859763) (lf 1859763))) (node (node (lf 981871590655615122) (lf 878296495806578716) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515577) (lf 864783492264230952) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 990899676335603763) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889492573) (lf 7231970434992514236436) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6509813789) (lf 1116999922052169780) (lf 6509813789) (lf 6509813789)) (node (lf 139100906021045) (lf 837768493180338228) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892455) (lf 9445372551661757775880) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 1071964470836232228) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155655) (lf 3211535) (lf 7305793455477668479024) (lf 155655)) (node (lf 55528088969251) (lf 1144021520621748288) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362592287) (lf 1144019866924875840) (lf 4362592287) (lf 4362592287)) (node (lf 57731273498665) (lf 882780298319003656) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11342520455) (lf 3178821) (lf 8781650087062056714310) (lf 11342520455)) (node (lf 33538393350181) (lf 9150359763266782461976) (lf 33538393350181) (lf 33538393350181)) (node (lf 117661100425350) (lf 1071955126732570632) (lf 117661100425350) (lf 117661100425350)) (node (lf 17114718439) (lf 8781442889593360089100) (lf 17114718439) (lf 17114718439))) (node (node (lf 6641530511650192507012) (lf 3391859) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 434227) (lf 1116978477548503068) (lf 434227) (lf 434227)) (node (lf 12618104422856248672278) (lf 1071955127940530202) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549813) (lf 8781442890692871716878) (lf 16980549813) (lf 16980549813))) (node (node (lf 6241624093) (lf 1026927928028200990) (lf 6241624093) (lf 6241624093)) (node (lf 16711622809) (lf 9150611973642008690728) (lf 16711622809) (lf 16711622809)) (node (lf 139652943790238) (lf 15570108467) (lf 139652943790238) (lf 139652943790238)) (node (lf 9445872513900345131196) (lf 792718200034066458) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597603) (lf 3293467) (lf 8560280138883256778800) (lf 1597603)) (node (lf 11342766243) (lf 1026938375871692886) (lf 11342766243) (lf 11342766243)) (node (lf 17114325167) (lf 1144040757645852744) (lf 17114325167) (lf 17114325167)) (node (lf 16712016101) (lf 8781541966586139164680) (lf 16712016101) (lf 16712016101))) (node (node (lf 9961593097067773902854) (lf 3244363) (lf 130857453863016) (lf 9961593097067773902854)) (node (lf 103915728511117) (lf 1134990677303361560) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175328519692063621130) (lf 1071955127001006092) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2105581) (lf 8707754992490189996044) (lf 2105581) (lf 2105581))) (node (node (lf 14429642899) (lf 3416479) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447573) (lf 9372080982320913285148) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376087635) (lf 130853897093156) (lf 6376087635) (lf 6376087635)) (node (lf 13872496543863466164280) (lf 120955809267726) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 990878240020267148) (lf 1144021519011135528) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738222026797) (lf 864785692898099244) (lf 35738222026797) (lf 35738222026797)) (node (lf 15772442787) (lf 1044956071842349148) (lf 15772442787) (lf 15772442787)) (node (lf 9445881521099733975230) (lf 8117459189826991996954) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000375941) (lf 3424553) (lf 129754989428796) (lf 10000375941)) (node (lf 26940786647049) (lf 1135033563021803622) (lf 26940786647049) (lf 26940786647049)) (node (lf 1153027620231151800) (lf 2023475) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846282987) (lf 9445795890026731372552) (lf 16846282987) (lf 16846282987))) (node (node (lf 1543675923) (lf 3293533) (lf 9445804952201567518828) (lf 1543675923)) (node (lf 16040468655) (lf 7084306414808068325404) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 9530433550) (lf 14430150867) (lf 14430150867)) (node (lf 2056437) (lf 9445804899425009385484) (lf 2056437) (lf 2056437))) (node (node (lf 1269787) (lf 878297595049787416) (lf 1269787) (lf 1269787)) (node (lf 1515671) (lf 7084324435803647606824) (lf 1515671) (lf 1515671)) (node (lf 68725718605909) (lf 12616958003) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599003) (lf 84672327663636) (lf 16980599003) (lf 16980599003))) (node (node (lf 105014032031887) (lf 107214061436974) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810909) (lf 9372080991117006307372) (lf 68723570810909) (lf 68723570810909)) (node (lf 128108474425541) (lf 5460866824533992112136) (lf 128108474425541) (lf 128108474425541)) (node (lf 17249067261) (lf 990888681219162148) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11208351879) (lf 3408183) (lf 8707854102468317904964) (lf 11208351879)) (node (lf 8560118009301034123400) (lf 6862900447727854010392) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 11953940559313576148996) (lf 846775145363636232) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676909) (lf 846753699786424332) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801155093) (lf 3457383) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369129474381414440) (lf 6641611578635998052380) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12544308438262509879316) (lf 12013699092) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389599349) (lf 8559982882616152113166) (lf 8389599349) (lf 8389599349))) (node (node (lf 1286173) (lf 878307490923020316) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 9298023796645367906344) (lf 8120639541) (lf 8120639541)) (node (lf 1135028616763703452) (lf 1071964475467087940) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68726792364093) (lf 8117450179329202356244) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 4362313753) (lf 107214866546746) (lf 4362313753) (lf 4362313753)) (node (lf 106115557138605) (lf 1144013269854912564) (lf 106115557138605) (lf 106115557138605)) (node (lf 108203214782563847118798886) (lf 8117233999950018412552) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326211) (lf 1153030364848504868) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548883) (lf 3326223) (lf 8707746005082144538672) (lf 548883)) (node (lf 55528894308389) (lf 125357412614216) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 9372062987713613070400) (lf 8523341883) (lf 8523341883)) (node (lf 66527500738633) (lf 1152996279987765256) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 106507) (lf 3293509) (lf 8781713137456840015942) (lf 106507)) (node (lf 59927477755949) (lf 9371729699350954491928) (lf 59927477755949) (lf 59927477755949)) (node (lf 40136939708425) (lf 1153057303420731400) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773452463) (lf 8560136003903971360780) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230220957683957892) (lf 3539315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482931) (lf 9371909845535072895004) (lf 1482931) (lf 1482931)) (node (lf 118211661586583) (lf 103366105989156) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040562678857908) (lf 7305793436785970806798) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51131384569869) (lf 878296496611885096) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 9372062974519473537064) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838175) (lf 15839158380) (lf 8657838175) (lf 8657838175)) (node (lf 9445872510601273245884) (lf 1062934181702828058) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1409359877) (lf 3211553) (lf 8781650074967428808752) (lf 1409359877)) (node (lf 15503515811) (lf 1144031966183538774) (lf 15503515811) (lf 15503515811)) (node (lf 4362592317) (lf 9150621006130030886998) (lf 4362592317) (lf 4362592317)) (node (lf 1117020816129425576) (lf 127552476479496) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11745353871) (lf 3342675) (lf 140753461313646) (lf 11745353871)) (node (lf 1433647) (lf 9372062965723380514840) (lf 1433647) (lf 1433647)) (node (lf 15705260226) (lf 98415820439566) (lf 15705260226) (lf 15705260226)) (node (lf 1908913) (lf 129751768203276) (lf 1908913) (lf 1908913))) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 8412490003615593103390) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832853203) (lf 11811577904) (lf 14832853203) (lf 14832853203)) (node (lf 1153058410315284664) (lf 130851414065166) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2080595991) (lf 107213927022636) (lf 2080595991) (lf 2080595991)) (node (lf 33539064504349) (lf 9371810775139363586092) (lf 33539064504349) (lf 33539064504349)) (node (lf 59930162520133) (lf 1062971569863491678) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023841401) (lf 122056126218266) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1105927) (lf 3178801) (lf 8707854098070271393852) (lf 1105927)) (node (lf 57728186064937) (lf 1144052856904466556) (lf 57728186064937) (lf 57728186064937)) (node (lf 1597507) (lf 806222407751811080) (lf 1597507) (lf 1597507)) (node (lf 1941613) (lf 6936642381429482881036) (lf 1941613) (lf 1941613))) (node (node (lf 5570256915) (lf 3277151) (lf 5570256915) (lf 5570256915)) (node (lf 16040452239) (lf 8412471988117571960860) (lf 16040452239) (lf 16040452239)) (node (lf 14430134419) (lf 1044913186862333966) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 6936642382528994508814) (lf 2056439) (lf 2056439))) (node (node (lf 85232590957989897477251082) (lf 107212584845336) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466519) (lf 8412499016312405999656) (lf 1466519) (lf 1466519)) (node (lf 68725718556701) (lf 1044938479656304700) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816699) (lf 792714901499183124) (lf 17114816699) (lf 17114816699))) (node (node (lf 122608365592719) (lf 1135014320159031342) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714816837451367415836) (lf 1026916379263565870) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 134705812644037) (lf 76974940848136) (lf 134705812644037) (lf 134705812644037)) (node (lf 17249050873) (lf 891816085010481188) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7305658333200028598407) (lf 3522871) (lf 9445795923012080205892) (lf 7305658333200028598407)) (node (lf 15772016813) (lf 6346436649659320827928) (lf 15772016813) (lf 15772016813)) (node (lf 125357547602052) (lf 12013600776) (lf 125357547602052) (lf 125357547602052)) (node (lf 1957999) (lf 990868890009763852) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371656237074) (lf 3195245) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12953460911) (lf 810733701276532764) (lf 12953460911) (lf 12953460911)) (node (lf 117112149942421) (lf 1044933529773604884) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566565) (lf 846754799298052110) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241361947) (lf 107212853477404) (lf 6241361947) (lf 6241361947)) (node (lf 3825541145) (lf 1026913080728682536) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 13288529990) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672121417788) (lf 8117459186528457113620) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1297071879068287000) (lf 1026927929907249210) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 103915996946589) (lf 1035930175722487866) (lf 103915996946589) (lf 103915996946589)) (node (lf 128108608413863) (lf 8781316786604770230280) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211529) (lf 15838576676) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 8191246178216592326704) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 139651063988296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575611) (lf 1144031961552699464) (lf 12953575611) (lf 12953575611)) (node (lf 13282128667113555558440) (lf 8707655911099364409352) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1206980094170578948) (lf 3227975) (lf 129757136912476) (lf 1206980094170578948)) (node (lf 59926403915789) (lf 9150422813661565763608) (lf 59926403915789) (lf 59926403915789)) (node (lf 1477237857281687560) (lf 882803942651101196) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 17248936169) (lf 8191237151226128269324) (lf 17248936169) (lf 17248936169))) (node (node (lf 5838675991) (lf 3424633) (lf 5838675991) (lf 5838675991)) (node (lf 1482805) (lf 1134992876326617116) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 417828) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974935) (lf 8781532962685419290638) (lf 974935) (lf 974935))) (node (node (lf 103914386186381) (lf 92363808899083) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107355) (lf 8486285994806401679404) (lf 12685107355) (lf 12685107355)) (node (lf 7181475939) (lf 15973376110) (lf 7181475939) (lf 7181475939)) (node (lf 115457138711704186634747998) (lf 8707655920994969059354) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2483134469) (lf 3522851) (lf 8117450201319434911804) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 138551552344160) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362575921) (lf 1144050653250650208) (lf 4362575921) (lf 4362575921)) (node (lf 8255283307) (lf 8707854069482969071624) (lf 8255283307) (lf 8255283307))) (node (node (lf 11879440521) (lf 3408215) (lf 8781713149551467921500) (lf 11879440521)) (node (lf 61027123601455) (lf 7084261378811794538524) (lf 61027123601455) (lf 61027123601455)) (node (lf 7449862223) (lf 1112485874513608718) (lf 7449862223) (lf 7449862223)) (node (lf 958547) (lf 8707854071681992327180) (lf 958547) (lf 958547))) (node (node (lf 3825410057) (lf 3309953) (lf 3825410057) (lf 3825410057)) (node (lf 466983) (lf 864777996316704798) (lf 466983) (lf 466983)) (node (lf 16846151899) (lf 990888681219186736) (lf 16846151899) (lf 16846151899)) (node (lf 8523849851) (lf 8560289127390813863950) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080563215) (lf 1026927928967725100) (lf 2080563215) (lf 2080563215)) (node (lf 35738221977645) (lf 8486529189186280128556) (lf 35738221977645) (lf 35738221977645)) (node (lf 59930430971941) (lf 1071984266676387944) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023808577) (lf 140747824168986) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764803079) (lf 3326257) (lf 120959433146436) (lf 4764803079)) (node (lf 89464347826474012186542088) (lf 6420169582758764707864) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 811075) (lf 806229004821676040) (lf 811075) (lf 811075)) (node (lf 1639378441399517228) (lf 8559955859918876213260) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14161191059) (lf 3162467) (lf 14161191059) (lf 14161191059)) (node (lf 26941189365801) (lf 6641602571436743295004) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995624981) (lf 1152999578523328526) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056419) (lf 8559955861018387841038) (lf 2056419) (lf 2056419))) (node (node (lf 120407194837147) (lf 1116999920173121560) (lf 120407194837147) (lf 120407194837147)) (node (lf 1368215) (lf 8412526037910170271784) (lf 1368215) (lf 1368215)) (node (lf 12839492372788973043740) (lf 13153894451) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2072701) (lf 990873288056274964) (lf 2072701) (lf 2072701))) (node (node (lf 999903581552459918) (lf 954870335466537012) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115557187741) (lf 8486529190285791756334) (lf 106115557187741) (lf 106115557187741)) (node (lf 1062977070778040516) (lf 8781280757807751200776) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 1157564759124410560) (lf 891820483057057828) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 40134925950983) (lf 3522875) (lf 127556637229126) (lf 40134925950983)) (node (lf 15772115119) (lf 7895963151853741735960) (lf 15772115119) (lf 15772115119)) (node (lf 56630687899719) (lf 990890333439754248) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808201775) (lf 6936768482219049484300) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 117108257235091) (lf 3342701) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460909) (lf 7822284264148849655836) (lf 12953460909) (lf 12953460909)) (node (lf 134704470204565) (lf 846761396367941658) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564533) (lf 990869989521391630) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537051025421) (lf 1135014318951071772) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622761) (lf 1144006672785145896) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664121374) (lf 1062958375723958342) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139105067049149) (lf 127553281785876) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1297089473536032792) (lf 1144021520219095098) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 9298023808194401697964) (lf 1116998268757803072) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9076870068535266394310) (lf 84671522357256) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326217) (lf 1062970465587003428) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3293453) (lf 7231970450385677025328) (lf 155653)) (node (lf 1368227) (lf 1035935129564659776) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 1035933474257371200) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 9445426594857286320136) (lf 1908841) (lf 1908841))) (node (node (lf 9740205152082650513412) (lf 3440961) (lf 8781641079862801956934) (lf 9740205152082650513412)) (node (lf 128655344107682) (lf 9371702677753190219800) (lf 128655344107682) (lf 128655344107682)) (node (lf 98531217821735768159698950) (lf 1112516660436992008) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503584176538181550126) (lf 8191147079233580695564) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117110136316053) (lf 3342703) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450153) (lf 9371810766343270563868) (lf 1450153) (lf 1450153)) (node (lf 9003002017000365523092) (lf 1044919782925033498) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114357) (lf 96766553096206) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241361941) (lf 954870333990141982) (lf 6241361941) (lf 6241361941)) (node (lf 16711688377) (lf 1134999473396383784) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579551) (lf 16577691740) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664395965) (lf 8707854076080038838292) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597575) (lf 3195163) (lf 129754184122416) (lf 1597575)) (node (lf 3154452519) (lf 1135023667417153620) (lf 3154452519) (lf 3154452519)) (node (lf 12819325087) (lf 1117018059967332424) (lf 12819325087) (lf 12819325087)) (node (lf 16712016103) (lf 107761266884616) (lf 16712016103) (lf 16712016103))) (node (node (lf 94568470126724) (lf 3539273) (lf 130856782774366) (lf 94568470126724)) (node (lf 12684992653) (lf 83569326751768) (lf 12684992653) (lf 12684992653)) (node (lf 876611) (lf 16577036300) (lf 876611) (lf 876611)) (node (lf 1958065) (lf 108861046964236) (lf 1958065) (lf 1958065))) (node (node (lf 10268893319) (lf 3219847) (lf 10268893319) (lf 10268893319)) (node (lf 93091568025198314593337380) (lf 9150620974244193681436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869907) (lf 120958292295716) (lf 6241869907) (lf 6241869907)) (node (lf 13872528070710259515496) (lf 8707754993589701623822) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121508719730837) (lf 1035935127954047016) (lf 121508719730837) (lf 121508719730837)) (node (lf 9224227824150620029082) (lf 9297969755648862617644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789603) (lf 17180917879) (lf 15369789603) (lf 15369789603)) (node (lf 140204578824415) (lf 8707745992987516633114) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 120958896275516) (lf 9463472261)) (node (lf 57727649128487) (lf 1135032463510175844) (lf 57727649128487) (lf 57727649128487)) (node (lf 96718788228421268288241712) (lf 9372081021903331885156) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16846266603) (lf 9445732839631948070920) (lf 16846266603) (lf 16846266603))) (node (node (lf 1450121) (lf 3195229) (lf 9445777922907221852254) (lf 1450121)) (node (lf 11879702695) (lf 9371657643955939688476) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 1112497969141694478) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 9445777877827245113356) (lf 811091) (lf 811091))) (node (node (lf 101165338640532) (lf 878287699444989976) (lf 101165338640532) (lf 101165338640532)) (node (lf 1515699) (lf 1026907583170740254) (lf 1515699) (lf 1515699)) (node (lf 1810525) (lf 1071953475719815216) (lf 1810525) (lf 1810525)) (node (lf 8255266875) (lf 9445804900524521013262) (lf 8255266875) (lf 8255266875))) (node (node (lf 52228882915343) (lf 878307492130979886) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311901) (lf 9371981911925203976236) (lf 68723839311901) (lf 68723839311901)) (node (lf 107598678076773038304280612) (lf 1153051258992459884) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926620958785) (lf 846773490995822628) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11208302727) (lf 3506485) (lf 140750642741316) (lf 11208302727)) (node (lf 1044936280432255142) (lf 702645111196188696) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1613893) (lf 806241099449761800) (lf 1613893) (lf 1613893)) (node (lf 139104127639781) (lf 8191048000041778364428) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 46732801122323) (lf 3539301) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369121227842879528) (lf 9150359765465805717532) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 64327135043605) (lf 846758097833058324) (lf 64327135043605) (lf 64327135043605)) (node (lf 1728691) (lf 7305604285601620901902) (lf 1728691) (lf 1728691))) (node (node (lf 981886983952629915) (lf 878297595318222876) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543157) (lf 864783493874843688) (lf 4362543157) (lf 4362543157)) (node (lf 138553297944788) (lf 990899678147739716) (lf 138553297944788) (lf 138553297944788)) (node (lf 70926889492541) (lf 103364025614356) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 4362330137) (lf 1135014320561684532) (lf 4362330137) (lf 4362330137)) (node (lf 103916399599773) (lf 9297996781644673400884) (lf 103916399599773) (lf 103916399599773)) (node (lf 61029942616163) (lf 666607514057605128) (lf 61029942616163) (lf 61029942616163)) (node (lf 3227907) (lf 13288128548) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286727) (lf 3244303) (lf 107763951239216) (lf 286727)) (node (lf 55528894275619) (lf 116561319460936) (lf 55528894275619) (lf 55528894275619)) (node (lf 8523358271) (lf 9298185939426093072448) (lf 8523358271) (lf 8523358271)) (node (lf 66527500755017) (lf 9127100424) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11342520453) (lf 3195205) (lf 8707908146763358076998) (lf 11342520453)) (node (lf 26941055082509) (lf 7084333434206809341976) (lf 26941055082509) (lf 26941055082509)) (node (lf 126457193447558) (lf 1112519958971924488) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911023) (lf 7231970430594467725324) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822122132367603810436) (lf 3424627) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 483379) (lf 1144000075715379228) (lf 483379) (lf 483379)) (node (lf 12618104419007622332438) (lf 96760446189604) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443547861) (lf 7305757407988951777294) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537050976269) (lf 1116999920575774750) (lf 33537050976269) (lf 33537050976269)) (node (lf 9150449853405299277976) (lf 9371972902526925963304) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139652943757470) (lf 15570722920) (lf 139652943757470) (lf 139652943757470)) (node (lf 9445872513900345000124) (lf 882790193923653658) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 873787397950718084) (lf 3326235) (lf 8707854091473201627184) (lf 873787397950718084)) (node (lf 11745435815) (lf 1035945575126450262) (lf 11745435815) (lf 11745435815)) (node (lf 17114325151) (lf 1135043453861691464) (lf 17114325151) (lf 17114325151)) (node (lf 15638241449) (lf 9445624753240890982408) (lf 15638241449) (lf 15638241449))) (node (node (lf 9961593105863866925062) (lf 3260747) (lf 140753058660456) (lf 9961593105863866925062)) (node (lf 130304812916909) (lf 1143997876692320280) (lf 130304812916909) (lf 130304812916909)) (node (lf 1794243) (lf 1153019920293822476) (lf 1794243) (lf 1794243)) (node (lf 1941681) (lf 120955675049996) (lf 1941681) (lf 1941681))) (node (node (lf 10671546503) (lf 3441021) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460757) (lf 6346436652957855711262) (lf 134702859460757) (lf 134702859460757)) (node (lf 8255168603) (lf 140749501890596) (lf 8255168603) (lf 8255168603)) (node (lf 13872528070710259417144) (lf 122055320911886) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 990895282651873420) (lf 878300894926897196) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738222026781) (lf 8412580083304722071596) (lf 35738222026781) (lf 35738222026781)) (node (lf 8634112179769926238370) (lf 1112516666074136668) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881518900173848766) (lf 8781541976481743814682) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13221601413) (lf 3457321) (lf 130854501072956) (lf 13221601413)) (node (lf 57727649128485) (lf 1144040762276560998) (lf 57727649128485) (lf 57727649128485)) (node (lf 1153027620231151792) (lf 135805256138803) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1958123) (lf 9445804897225986129928) (lf 1958123) (lf 1958123))) (node (node (lf 1812111379) (lf 3342685) (lf 1812111379) (lf 1812111379)) (node (lf 11745419407) (lf 756690504137375772) (lf 11745419407) (lf 11745419407)) (node (lf 14698586323) (lf 16577052686) (lf 14698586323) (lf 14698586323)) (node (lf 2007267) (lf 5682263785514463297550) (lf 2007267) (lf 2007267))) (node (node (lf 50029859659795) (lf 878300893584719896) (lf 50029859659795) (lf 50029859659795)) (node (lf 2023609) (lf 8412490009113151242280) (lf 2023609) (lf 2023609)) (node (lf 68725987057749) (lf 990895278289027123) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980598971) (lf 8117261028144852451348) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606218076303) (lf 1026927929101942830) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570745373) (lf 864786790799114286) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307497681093) (lf 5682227753418909384712) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304359002305) (lf 1062946276330831908) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 8781641078763290329156) (lf 13355835527)) (node (lf 1044936280432255112) (lf 7084261376612771282968) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 11953940565910645915652) (lf 882803942382665736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980484269) (lf 882782497342259212) (lf 16980484269) (lf 16980484269))) (node (node (lf 46732801187861) (lf 3539303) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702701) (lf 783712103512260636) (lf 11879702701) (lf 11879702701)) (node (lf 12544308438262509764628) (lf 9933086740) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8121131109) (lf 8781343811501069385742) (lf 8121131109) (lf 8121131109))) (node (node (lf 1946378261) (lf 107212853280796) (lf 1946378261) (lf 1946378261)) (node (lf 4362543145) (lf 9371810772940340330536) (lf 4362543145) (lf 4362543145)) (node (lf 138553297895580) (lf 1153029268759904324) (lf 138553297895580) (lf 138553297895580)) (node (lf 114852675792889672658419804) (lf 8707745989688981749780) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6509797401) (lf 954870335869190202) (lf 6509797401) (lf 6509797401)) (node (lf 106115557073053) (lf 9298185932829023305780) (lf 106115557073053) (lf 106115557073053)) (node (lf 108203214755541699262988326) (lf 8191020976244990836744) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3547567) (lf 14764703780) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3391763) (lf 8781532981377116962864) (lf 548899)) (node (lf 55528894341157) (lf 126456924258376) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 9372081002112122585152) (lf 4228243487) (lf 4228243487)) (node (lf 66527500738601) (lf 96766150443016) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 122891) (lf 3342661) (lf 9445795924111591833670) (lf 122891)) (node (lf 59926672416781) (lf 810731502253277208) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 806222408020246540) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144045712696983726) (lf 7305793435686459179020) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957885309060) (lf 3252619) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1532083) (lf 1026906483659112476) (lf 1532083) (lf 1532083)) (node (lf 122609976533143) (lf 107764152565796) (lf 122609976533143) (lf 122609976533143)) (node (lf 991351) (lf 107761669537806) (lf 991351) (lf 991351))) (node (node (lf 86322065875085) (lf 878300894658461736) (lf 86322065875085) (lf 86322065875085)) (node (lf 11585104751532957909018) (lf 9372080988917983051816) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8657838173) (lf 15838666860) (lf 8657838173) (lf 8657838173)) (node (lf 2089087) (lf 7305703371390492999706) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3277089) (lf 8707908134668730171440) (lf 2483101701)) (node (lf 11745419399) (lf 125357412614240) (lf 11745419399) (lf 11745419399)) (node (lf 4362592305) (lf 1117018059967332448) (lf 4362592305) (lf 4362592305)) (node (lf 1925227) (lf 129751499767816) (lf 1925227) (lf 1925227))) (node (node (lf 95668115988614) (lf 3391829) (lf 8560289170271767347292) (lf 95668115988614)) (node (lf 26941189316623) (lf 9372080980121890029592) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989319) (lf 78073311821838) (lf 6375989319) (lf 6375989319)) (node (lf 2105521) (lf 130851279847436) (lf 2105521) (lf 2105521))) (node (node (lf 1677910025) (lf 3408255) (lf 1677910025) (lf 1677910025)) (node (lf 1098979476296319124) (lf 837756398552432670) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16846135515) (lf 12013928496) (lf 16846135515) (lf 16846135515)) (node (lf 1121531563521933496) (lf 140747018862606) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2080595983) (lf 954870334929666092) (lf 2080595983) (lf 2080595983)) (node (lf 68723570860085) (lf 1144008871808401452) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930162520101) (lf 1071978769118249054) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023841377) (lf 127553684439066) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1006706695) (lf 3211569) (lf 8781641074365243818044) (lf 1006706695)) (node (lf 57727649128457) (lf 5829873772398985314328) (lf 57727649128457) (lf 57727649128457)) (node (lf 565315) (lf 806225706286743560) (lf 565315) (lf 565315)) (node (lf 68726792429613) (lf 7231790286609372577804) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 82814444134824463330082835) (lf 3318163) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131404458745999) (lf 8486258964412544385052) (lf 131404458745999) (lf 131404458745999)) (node (lf 8043744303020015894674) (lf 1062947927880466446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 7231790287708884205582) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957988797898440714) (lf 954870333587488792) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564839) (lf 8486285992607378423848) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861204) (lf 1071960072789655603) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846250171) (lf 846758097832935444) (lf 16846250171) (lf 16846250171))) (node (node (lf 855771350710796430) (lf 878304193998700596) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 95509714830349899516968988) (lf 1035923578652524590) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 134706081079493) (lf 8190984947447971807240) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304224751809) (lf 12616957988) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1122313) (lf 3359035) (lf 9445804930211334963268) (lf 1122313)) (node (lf 12550774947) (lf 6862945483724127797272) (lf 12550774947) (lf 12550774947)) (node (lf 1026937276495052932) (lf 9127780360) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076833839) (lf 1062926485121433612) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 83418980840616371454885892) (lf 3244397) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953460911) (lf 837755299040804892) (lf 12953460911) (lf 12953460911)) (node (lf 134705007206597) (lf 84665818185754) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566549) (lf 882783596853886990) (lf 8389566549) (lf 8389566549))) (node (node (lf 15944730714125) (lf 1026927927893983260) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639529) (lf 1035920280117641256) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 16577511494) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792886373586534460) (lf 9445624759837960749076) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1297089471254331416) (lf 1035935129162006586) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 139100905971885) (lf 1116994970223116346) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143526599) (lf 9445399573259522048008) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227913) (lf 15972810788) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3227925) (lf 8560181059691454447664) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 116561319559252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 136347495694408) (lf 12953575599) (lf 12953575599)) (node (lf 13282196222757367775272) (lf 8781442887394336833544) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1206988890263601156) (lf 3293511) (lf 130856648556636) (lf 1206988890263601156)) (node (lf 59927477723149) (lf 864774696171208728) (lf 59927477723149) (lf 59927477723149)) (node (lf 1477237857281671176) (lf 891811141905858572) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1958121) (lf 8560172032700990390284) (lf 1958121) (lf 1958121))) (node (node (lf 2080563219) (lf 3449251) (lf 2080563219) (lf 2080563219)) (node (lf 33538930286629) (lf 1144000075715575836) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553853078) (lf 1466404) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2040055) (lf 9445615749340171108366) (lf 2040055) (lf 2040055))) (node (node (lf 121506572230797) (lf 107213658587176) (lf 121506572230797) (lf 121506572230797)) (node (lf 16845873339) (lf 9150368781461153497132) (lf 16845873339) (lf 16845873339)) (node (lf 6778806307) (lf 15972884590) (lf 6778806307) (lf 6778806307)) (node (lf 115457138711704186634747966) (lf 103364428267546) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 8560172059089269456956) (lf 4630618117)) (node (lf 1384489) (lf 139646433230859) (lf 1384489) (lf 1384489)) (node (lf 70922862567473) (lf 1144052852273938528) (lf 70922862567473) (lf 70922862567473)) (node (lf 7449960547) (lf 9445723832432693313544) (lf 7449960547) (lf 7449960547))) (node (node (lf 1171593) (lf 3424599) (lf 9445795936206219739228) (lf 1171593)) (node (lf 61026184060943) (lf 7895918118056491204636) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989263) (lf 846775145766289422) (lf 6375989263) (lf 6375989263)) (node (lf 958515) (lf 8781641047976964751372) (lf 958515) (lf 958515))) (node (node (lf 84122774184073) (lf 107213926793227) (lf 84122774184073) (lf 84122774184073)) (node (lf 466967) (lf 8412580075608140677150) (lf 466967) (lf 466967)) (node (lf 14967070875) (lf 999895880608145456) (lf 14967070875) (lf 14967070875)) (node (lf 8389615723) (lf 8707908115977032499214) (lf 8389615723) (lf 8389615723))) (node (node (lf 6375596055) (lf 1035935128222482476) (lf 6375596055) (lf 6375596055)) (node (lf 35738221977629) (lf 9150611975841031946284) (lf 35738221977629) (lf 35738221977629)) (node (lf 57731139018789) (lf 1153049056546455603) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023611969) (lf 8781641055673546145818) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1543626759) (lf 3375413) (lf 122058944790596) (lf 1543626759)) (node (lf 89464347826477860678582280) (lf 6641530511643681980440) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1614019) (lf 1112473779482869768) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845590572) (lf 8707529812508821061644) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10403111059) (lf 3342691) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622125) (lf 6862963500321660567580) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 81367283302420) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056403) (lf 8707529813608332689422) (lf 2056403) (lf 2056403))) (node (node (lf 120409073885339) (lf 1135014318682636312) (lf 120409073885339) (lf 120409073885339)) (node (lf 2023591) (lf 7084387486198430908456) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441811996) (lf 13154803780) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889607261) (lf 96766955749396) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 999903581552427150) (lf 107214464090164) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139101174472891) (lf 9150611976940543574062) (lf 139101174472891) (lf 139101174472891)) (node (lf 1099005867797004484) (lf 9445363544462503018504) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3162371) (lf 13153894436) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134925950981) (lf 3277117) (lf 129755660517446) (lf 40134925950981)) (node (lf 15772115107) (lf 756688306724732952) (lf 15772115107) (lf 15772115107)) (node (lf 56629748359175) (lf 999897532694511624) (lf 56629748359175) (lf 56629748359175)) (node (lf 13503584176538450182222) (lf 7231916387398939181068) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 86321931657349) (lf 3162479) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460909) (lf 864776896805077020) (lf 12953460909) (lf 12953460909)) (node (lf 1098999269653364932) (lf 891797393312735258) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852433461) (lf 1044913185855143950) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129237069837) (lf 1144021518205829148) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416622745) (lf 954855486422417448) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424395685918) (lf 1071965574978715718) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224653533) (lf 129752305074196) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1335331) (lf 107215269199936) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697948) (lf 1135012667535720512) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9076870068535266394278) (lf 8117261021547782684680) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178765) (lf 1071977664975962148) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286725) (lf 3326221) (lf 103365904662576) (lf 286725)) (node (lf 1859747) (lf 1116999922857476160) (lf 1859747) (lf 1859747)) (node (lf 4362592315) (lf 1116998268757999680) (lf 4362592315) (lf 4362592315)) (node (lf 66527500755045) (lf 792708304429416456) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9740205152083657170950) (lf 3522881) (lf 9445723866517553774662) (lf 9740205152083657170950)) (node (lf 128655344124066) (lf 7822194189957278826520) (lf 128655344124066) (lf 128655344124066)) (node (lf 127008023044231) (lf 1062947927477813256) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943847) (lf 8560081960708442816524) (lf 16040943847) (lf 16040943847))) (node (node (lf 117108525670533) (lf 3482023) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581233) (lf 1026906483658915868) (lf 1581233) (lf 1581233)) (node (lf 1098999269653250196) (lf 1044933530176258074) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980549861) (lf 8560081961807954444302) (lf 16980549861) (lf 16980549861))) (node (node (lf 4093878285) (lf 963877533244899358) (lf 4093878285) (lf 4093878285)) (node (lf 12416524441) (lf 1144006672785342504) (lf 12416524441) (lf 12416524441)) (node (lf 139652943790294) (lf 14898937907) (lf 139652943790294) (lf 139652943790294)) (node (lf 139104127525053) (lf 9445723839029763080212) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335443) (lf 3244315) (lf 130853695766576) (lf 1335443)) (node (lf 6912548903) (lf 1144030866671910996) (lf 6912548903) (lf 6912548903)) (node (lf 17114325179) (lf 1144039658134208584) (lf 17114325179) (lf 17114325179)) (node (lf 15638257833) (lf 9445615746041636225032) (lf 15638257833) (lf 15638257833))) (node (node (lf 1171471) (lf 3162443) (lf 140752387571806) (lf 1171471)) (node (lf 15906349229) (lf 1143997876692123672) (lf 15906349229) (lf 15906349229)) (node (lf 876635) (lf 1044933529236733964) (lf 876635) (lf 876635)) (node (lf 17248919785) (lf 8117459182130410602508) (lf 17248919785) (lf 17248919785))) (node (node (lf 14429659287) (lf 3375485) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025198314593337364) (lf 9298275991627431346204) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8255152219) (lf 122052099334180) (lf 8255152219) (lf 8255152219)) (node (lf 113643749955258445950943288) (lf 8781541969884674048014) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121508719730829) (lf 1116999921246863400) (lf 121508719730829) (lf 121508719730829)) (node (lf 1548349) (lf 7084387488397454164012) (lf 1548349) (lf 1548349)) (node (lf 15772475619) (lf 17181892736) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099734106334) (lf 9445615755937240875034) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000343173) (lf 3375401) (lf 122058407919676) (lf 10000343173)) (node (lf 57727112241161) (lf 1144039662764933220) (lf 57727112241161) (lf 57727112241161)) (node (lf 869299194305118384) (lf 9372081032898448162936) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1941739) (lf 9445777875628221857800) (lf 1941739) (lf 1941739))) (node (node (lf 96766553849992) (lf 3244381) (lf 8781713150650979549278) (lf 96766553849992)) (node (lf 12819243183) (lf 6346436651858344083484) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 9529876494) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 8781713105571002810380) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101165338640520) (lf 878294296514854936) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564857) (lf 1144001175227203614) (lf 1564857) (lf 1564857)) (node (lf 53332555817045) (lf 1112519961656279088) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114833147) (lf 693635708891643924) (lf 17114833147) (lf 17114833147))) (node (node (lf 86441664369572064459407374) (lf 107214061240366) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33538661785629) (lf 9298276000423524368428) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678058756990325784612) (lf 1153052358504087662) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 14167680482238152835136) (lf 882802288551657508) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 13355786375) (lf 3522869) (lf 8191345268403510935620) (lf 13355786375)) (node (lf 1044931881915957384) (lf 9371648634557661675544) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 55531042054213) (lf 1112485874110955528) (lf 55531042054213) (lf 55531042054213)) (node (lf 139104127639725) (lf 8707556834106585333772) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 29139004497941) (lf 3359079) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369129474381430828) (lf 9297933718055750565916) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12544308438262509879364) (lf 882786895388893204) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9224480056518695862450) (lf 84671925010446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983818403986) (lf 878300893853155356) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639465) (lf 8412580081105698816040) (lf 3825639465) (lf 3825639465)) (node (lf 121510666338460) (lf 1044942877702815812) (lf 121510666338460) (lf 121510666338460)) (node (lf 70926889361469) (lf 8117414150532183326740) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6509813785) (lf 1144021519816441908) (lf 6509813785) (lf 6509813785)) (node (lf 139100906021037) (lf 8412580087702768582708) (lf 139100906021037) (lf 139100906021037)) (node (lf 61029942616135) (lf 6493920521460625080328) (lf 61029942616135) (lf 61029942616135)) (node (lf 3252619) (lf 999907975236206628) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548871) (lf 3260687) (lf 8117450194722365145136) (lf 548871)) (node (lf 29140078370853) (lf 117660831105096) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341807) (lf 9371972915721065496640) (lf 4228341807) (lf 4228341807)) (node (lf 66527500754985) (lf 990866690986508296) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11342651529) (lf 3227973) (lf 8781695123058330501190) (lf 11342651529)) (node (lf 59926672416805) (lf 783709904489005080) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575395639430) (lf 1152996279987888136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17114718383) (lf 103363488743436) (lf 17114718383) (lf 17114718383))) (node (node (lf 7822230220957885309074) (lf 3473779) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 417827) (lf 954848889352650780) (lf 417827) (lf 417827)) (node (lf 12618104422856248573974) (lf 98418102239268) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443547829) (lf 103363622961166) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129237020685) (lf 1135014319085289502) (lf 51129237020685) (lf 51129237020685)) (node (lf 1531963) (lf 9150620980841263448104) (lf 1531963) (lf 1531963)) (node (lf 70925010329693) (lf 15570231400) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513899808129212) (lf 891797393312612378) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1089541) (lf 3440927) (lf 8781641067768174051376) (lf 1089541)) (node (lf 15503532199) (lf 1117010368419266646) (lf 15503532199) (lf 15503532199)) (node (lf 9371810785588751483038) (lf 1144050653250650184) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 136904835899561) (lf 120955406614536) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9961593105864873598986) (lf 3293515) (lf 130857722298476) (lf 9961593105864873598986)) (node (lf 130304812884109) (lf 9150611964845915668504) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925315) (lf 1112470481350590478) (lf 1925315) (lf 1925315)) (node (lf 2105577) (lf 122055186694156) (lf 2105577) (lf 2105577))) (node (node (lf 14429708439) (lf 3539325) (lf 14429708439) (lf 14429708439)) (node (lf 846777897163571348) (lf 6641584558137745408030) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6376087579) (lf 846773490995847216) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284712) (lf 127552879132686) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 990895282651824268) (lf 878304193461829676) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 68723839311931) (lf 9150449846254446313516) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 1071977669606621276) (lf 1876069) (lf 1876069)) (node (lf 9408965512754617893054) (lf 9445624763136495632410) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221666949) (lf 3522857) (lf 140750105870396) (lf 13221666949)) (node (lf 57727112224777) (lf 1135043458626453624) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231119024) (lf 806221308240166920) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925347) (lf 78074720927756) (lf 1925347) (lf 1925347))) (node (node (lf 5570207763) (lf 3162463) (lf 5570207763) (lf 5570207763)) (node (lf 12819226767) (lf 7822176177757792567324) (lf 12819226767) (lf 12819226767)) (node (lf 14295916691) (lf 1112511163281424398) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 666610812592488462) (lf 2007251) (lf 2007251))) (node (node (lf 85231410240267290920763402) (lf 878304192119652376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564851) (lf 7084333443002902364200) (lf 1564851) (lf 1564851)) (node (lf 53332555767837) (lf 999902477677985843) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816747) (lf 8191048004439824875540) (lf 17114816747) (lf 17114816747))) (node (node (lf 122608365592731) (lf 1035935128356700206) (lf 122608365592731) (lf 122608365592731)) (node (lf 95507501207548606221221916) (lf 9298023799943902789678) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 134706081112293) (lf 630578717038575624) (lf 134706081112293) (lf 134706081112293)) (node (lf 17249067257) (lf 1071953475719790628) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 13355901063) (lf 3473719) (lf 9445723865418042146884) (lf 13355901063)) (node (lf 11745468579) (lf 711652308840333336) (lf 11745468579) (lf 11745468579)) (node (lf 125358554259650) (lf 891787497708085256) (lf 125358554259650) (lf 125358554259650)) (node (lf 139104127590573) (lf 891789696731217932) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83417800140907063963435012) (lf 3309929) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702697) (lf 6862999529118679597084) (lf 11879702697) (lf 11879702697)) (node (lf 121510330785989) (lf 16577101844) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131093) (lf 9445426598155821203470) (lf 8121131093) (lf 8121131093))) (node (node (lf 1946378253) (lf 954870333855924252) (lf 1946378253) (lf 1946378253)) (node (lf 4362543129) (lf 963862685005971496) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 13288128563) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 9445615752638705991700) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6510092317) (lf 963877535123947578) (lf 6510092317) (lf 6510092317)) (node (lf 139101174472877) (lf 9298023806540972556346) (lf 139101174472877) (lf 139101174472877)) (node (lf 128108608643271) (lf 8559955857719852957704) (lf 128108608643271) (lf 128108608643271)) (node (lf 3383707) (lf 14898937892) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522835) (lf 108863462883376) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 136352529055816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 1144030862041055304) (lf 8523341871) (lf 8523341871)) (node (lf 57731139051561) (lf 8117360100739585015816) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 221195) (lf 3162439) (lf 122060555403356) (lf 221195)) (node (lf 33538124849165) (lf 9150395792063801491480) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259970569) (lf 98415686221836) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248936173) (lf 107761535320076) (lf 17248936173) (lf 17248936173))) (node (node (lf 1237015) (lf 3375481) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 1035913683048071196) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951430) (lf 135802839924772) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1040503) (lf 8560172033800502018062) (lf 1040503) (lf 1040503))) (node (node (lf 103914386186389) (lf 878304193193394216) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819341499) (lf 783720897994670124) (lf 12819341499) (lf 12819341499)) (node (lf 1859683) (lf 16577822828) (lf 1859683) (lf 1859683)) (node (lf 70927023726687) (lf 96767358402586) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 4630585349) (lf 3391779) (lf 8781713125362212110384) (lf 4630585349)) (node (lf 15503581351) (lf 126456924258400) (lf 15503581351) (lf 15503581351)) (node (lf 8657575999) (lf 1135032458745249888) (lf 8657575999) (lf 8657575999)) (node (lf 7449976939) (lf 130851011411976) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722761) (lf 3490133) (lf 8781650099156684619868) (lf 9597722761)) (node (lf 61026184060967) (lf 6198817663272125448220) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449731143) (lf 135799215783950) (lf 7449731143) (lf 7449731143)) (node (lf 1153052362330144944) (lf 140746884644876) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1677893641) (lf 3441023) (lf 1677893641) (lf 1677893641)) (node (lf 1098981675319574676) (lf 864777994706092062) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14832853147) (lf 11812134960) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315186360) (lf 8191345238716696985614) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4228112411) (lf 963877534184423468) (lf 4228112411) (lf 4228112411)) (node (lf 68723570860077) (lf 1026915279752134700) (lf 68723570860077) (lf 68723570860077)) (node (lf 55531981545509) (lf 1062977067421630568) (lf 55531981545509) (lf 55531981545509)) (node (lf 70927023841345) (lf 129752707727386) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1543577607) (lf 3244337) (lf 108864805060676) (lf 1543577607)) (node (lf 89464347826477860678582308) (lf 6198808653873847435288) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 581699) (lf 1112470480947937288) (lf 581699) (lf 581699)) (node (lf 1639378441399517284) (lf 81373255860236) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10134659219) (lf 3342687) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 9150341751067296202780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 1071955127135223822) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 7305577264003856629774) (lf 2023635) (lf 2023635))) (node (node (lf 85232590957989897410068490) (lf 107212585041944) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564823) (lf 9371729708147047514152) (lf 1564823) (lf 1564823)) (node (lf 12839366271999406669852) (lf 1071960077420576828) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846119099) (lf 882786895388770324) (lf 16846119099) (lf 16846119099))) (node (node (lf 999886538786652302) (lf 878307492533633076) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557187765) (lf 1116988373153153070) (lf 106115557187765) (lf 106115557187765)) (node (lf 9003074085041039229124) (lf 8559919828922833928200) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 17249050817) (lf 990895278289027108) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 22541666164743) (lf 3391803) (lf 120959567364166) (lf 22541666164743)) (node (lf 15772115117) (lf 7084306412609045069848) (lf 15772115117) (lf 15772115117)) (node (lf 1630279) (lf 16577003528) (lf 1630279) (lf 1630279)) (node (lf 69826438324271) (lf 1071933684510392332) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 83418980840616371656237060) (lf 3260781) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1450159) (lf 9150422815860589019164) (lf 1450159) (lf 1450159)) (node (lf 121510330671253) (lf 98416625745946) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566517) (lf 891790796242845710) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537051025429) (lf 1035935127148740636) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120639513) (lf 1116985074618269736) (lf 8120639513) (lf 8120639513)) (node (lf 69825364418591) (lf 1044943972181000243) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067180253) (lf 120956211920916) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1297089473536049180) (lf 1116999922454822970) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 139100905971869) (lf 9298185936127558189114) (lf 139100905971869) (lf 139100905971869)) (node (lf 127008828350631) (lf 693629111821877256) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260681) (lf 17180917796) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 120958090969136) (lf 1597573)) (node (lf 88255274414894044227608580) (lf 1026937276360065108) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575583) (lf 138546787385416) (lf 12953575583) (lf 12953575583)) (node (lf 15638257893) (lf 7231970428395444469768) (lf 15638257893) (lf 15638257893))) (node (node (lf 1206988891270258698) (lf 3375433) (lf 140752253354076) (lf 1206988891270258698)) (node (lf 12685025453) (lf 864774697781821464) (lf 12685025453) (lf 12685025453)) (node (lf 745551) (lf 9395658764) (lf 745551) (lf 745551)) (node (lf 16040927409) (lf 8707745985290935238668) (lf 16040927409) (lf 16040927409))) (node (node (lf 5838725143) (lf 3473785) (lf 5838725143) (lf 5838725143)) (node (lf 64325255864341) (lf 8486529180390187106332) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 974884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089207) (lf 108861181181966) (lf 2089207) (lf 2089207))) (node (node (lf 121508719730843) (lf 954870334661230632) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001394393243) (lf 6862999537914772619308) (lf 138001394393243) (lf 138001394393243)) (node (lf 106993846205060452603936802) (lf 16577839214) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 115457138711704186634616894) (lf 107762474844186) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 9445615774628938547260) (lf 2483200005)) (node (lf 26940786663461) (lf 139651063988320) (lf 26940786663461) (lf 26940786663461)) (node (lf 8657575997) (lf 9150621013826612281444) (lf 8657575997) (lf 8657575997)) (node (lf 8255299691) (lf 8560289124092278980616) (lf 8255299691) (lf 8255299691))) (node (node (lf 1450127) (lf 3490135) (lf 9445804943405474496604) (lf 1450127)) (node (lf 61026049777679) (lf 711654509474201628) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731087) (lf 1112492471583473678) (lf 7449731087) (lf 7449731087)) (node (lf 1007715) (lf 9445723834631716569100) (lf 1007715) (lf 1007715))) (node (node (lf 101715094446217) (lf 107214866432011) (lf 101715094446217) (lf 101715094446217)) (node (lf 417831) (lf 963857187447832606) (lf 417831) (lf 417831)) (node (lf 14698569883) (lf 1044931877552939056) (lf 14698569883) (lf 14698569883)) (node (lf 8389615707) (lf 8781695092272004923406) (lf 8389615707) (lf 8389615707))) (node (node (lf 4228112399) (lf 1116999921515298860) (lf 4228112399) (lf 4228112399)) (node (lf 68723839311925) (lf 9371972904725949218860) (lf 68723839311925) (lf 68723839311925)) (node (lf 64328745918533) (lf 1153049059969204328) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889590881) (lf 8560289133987883630618) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4764852231) (lf 3391797) (lf 127556503011396) (lf 4764852231)) (node (lf 89464347826477860678565896) (lf 6862891440528599253016) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1630403) (lf 74770213535752) (lf 1630403) (lf 1630403)) (node (lf 1639378441399468076) (lf 693631310845132812) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 14161240211) (lf 3375461) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 7084324429206577840156) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045637) (lf 98416223092756) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056371) (lf 8781316789903305113614) (lf 2056371) (lf 2056371))) (node (node (lf 120409073901723) (lf 1144021517937393688) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023575) (lf 837761896110571560) (lf 2023575) (lf 2023575)) (node (lf 139103053766869) (lf 13154312260) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727732019293) (lf 8117360107336654782484) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 2080612377) (lf 1026927929504596020) (lf 2080612377) (lf 2080612377)) (node (lf 103916399665325) (lf 9150620984139798331438) (lf 103916399665325) (lf 103916399665325)) (node (lf 1099008066820260036) (lf 5460875831733246869512) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3187075) (lf 990899676335603748) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 3309885) (lf 130855172161606) (lf 40134926082057)) (node (lf 102266259734690) (lf 8412471985918548705304) (lf 102266259734690) (lf 102266259734690)) (node (lf 98530627489893313900199942) (lf 1112511162878771208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503584176538450182190) (lf 7305703363693911605260) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 99516339658901) (lf 3211631) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450157) (lf 8412580074508629049372) (lf 1450157) (lf 1450157)) (node (lf 990909030104334484) (lf 891811142845382682) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980582645) (lf 1062927584633061390) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384569883) (lf 878300893987373086) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622837) (lf 9298113868637915480104) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612375) (lf 1153030368271532102) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224522429) (lf 130851816718356) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2617548835) (lf 954870336271843392) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808194401632412) (lf 1144019866924679232) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076843046387410583718) (lf 8191047997842755108872) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195149) (lf 1153042459476590628) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548869) (lf 3162383) (lf 8707709976285125509168) (lf 548869)) (node (lf 29139809902627) (lf 1135014321366990912) (lf 29139809902627) (lf 29139809902627)) (node (lf 4362592303) (lf 1135012667535917120) (lf 4362592303) (lf 4362592303)) (node (lf 57731273498697) (lf 846751500763168776) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9740205152083657170948) (lf 3547567) (lf 8560289158177139441734) (lf 9740205152083657170948)) (node (lf 1417261) (lf 774702705234247704) (lf 1417261) (lf 1417261)) (node (lf 126458200121538) (lf 1112518859460280328) (lf 126458200121538) (lf 126458200121538)) (node (lf 17114718443) (lf 8707655913298387664908) (lf 17114718443) (lf 17114718443))) (node (node (lf 117110136348821) (lf 3359091) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 1035913683047874588) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1062947928685772826) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 8707655914397899292686) (lf 16980549845) (lf 16980549845))) (node (node (lf 6241361933) (lf 107212987695134) (lf 6241361933) (lf 6241361933)) (node (lf 16711622825) (lf 8486529186987256873000) (lf 16711622825) (lf 16711622825)) (node (lf 122610177982622) (lf 16577708126) (lf 122610177982622) (lf 122610177982622)) (node (lf 9445872513900345131228) (lf 9445795896623801139220) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597587) (lf 3277083) (lf 140749300564016) (lf 1597587)) (node (lf 6912598055) (lf 117660831187030) (lf 6912598055) (lf 6912598055)) (node (lf 12819226783) (lf 1117019159478976584) (lf 12819226783) (lf 12819226783)) (node (lf 136904835915945) (lf 108860778528776) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961448981879698046982) (lf 3195211) (lf 129757942218856) (lf 9961448981879698046982)) (node (lf 15906218125) (lf 1116976278525444120) (lf 15906218125) (lf 15906218125)) (node (lf 876555) (lf 1062947927746248716) (lf 876555) (lf 876555)) (node (lf 1941737) (lf 8560181039900245147660) (lf 1941737) (lf 1941737))) (node (node (lf 10671546515) (lf 3391869) (lf 10671546515) (lf 10671546515)) (node (lf 93091568007182266614972436) (lf 9372062967922403770396) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6241869851) (lf 129754385448996) (lf 6241869851) (lf 6241869851)) (node (lf 13872528070710259515448) (lf 9445624756539425865742) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 846763051944411276) (lf 1135014319756378152) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738222026805) (lf 9297996777246626889772) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504007331) (lf 1044956066809086003) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099734106302) (lf 108861986488346) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13221568645) (lf 3408169) (lf 127555966140476) (lf 13221568645)) (node (lf 31339370061861) (lf 1117019164512288870) (lf 31339370061861) (lf 31339370061861)) (node (lf 9445602264933595545776) (lf 135802302988339) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040943843) (lf 8781713103371979554824) (lf 16040943843) (lf 16040943843))) (node (node (lf 1204243) (lf 3277149) (lf 9445795942803289505896) (lf 1204243)) (node (lf 11879702671) (lf 6420223628153316507676) (lf 11879702671) (lf 11879702671)) (node (lf 102157552558725185994768402) (lf 12013649934) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023669) (lf 9445795892225754628108) (lf 2023669) (lf 2023669))) (node (node (lf 101165338624136) (lf 878296495538143256) (lf 101165338624136) (lf 101165338624136)) (node (lf 1515687) (lf 9371972897029367824414) (lf 1515687) (lf 1515687)) (node (lf 68725987057755) (lf 891816085010481203) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 7231817312605183361044) (lf 16980599019) (lf 16980599019))) (node (node (lf 87421577519247) (lf 954870335063883822) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810925) (lf 9372062976718496792620) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307766132963) (lf 1153057310265835630) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304359002361) (lf 11811553316) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 8560280149878373056580) (lf 10134610055)) (node (lf 1044936279962468488) (lf 6198817661073102192664) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 11953868501719538221060) (lf 846751500763291656) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16980484325) (lf 792710503452672012) (lf 16980484325) (lf 16980484325))) (node (node (lf 46731190542357) (lf 3408231) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369129474381430824) (lf 9371720694350722990108) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12544200348022960848916) (lf 9932529684) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007157) (lf 8191048001141289992206) (lf 2007157) (lf 2007157))) (node (node (lf 981886983952621714) (lf 878304192388087836) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825639449) (lf 9150449844055423057960) (lf 3825639449) (lf 3825639449)) (node (lf 138553297944732) (lf 1062957276212330564) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727329366109) (lf 107762072190996) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6510092319) (lf 878307492936286266) (lf 6510092319) (lf 6510092319)) (node (lf 139100906021021) (lf 9298023803242437673012) (lf 139100906021021) (lf 139100906021021)) (node (lf 61029808365639) (lf 81372987424776) (lf 61029808365639) (lf 61029808365639)) (node (lf 3318163) (lf 1062958370958917668) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3293455) (lf 8560172052492199690288) (lf 286739)) (node (lf 55528357437477) (lf 13087014984) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341791) (lf 9298276011418640646208) (lf 4228341791) (lf 4228341791)) (node (lf 57731273269289) (lf 1062924286098178056) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 756688309476966532) (lf 3260741) (lf 9445777909713082318918) (lf 756688309476966532)) (node (lf 33538393350157) (lf 9150368770466037219352) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729259987013) (lf 1153019920025387016) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411994799) (lf 8117414146134136815628) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7822230218758660702340) (lf 3506547) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417811) (lf 963856088607408156) (lf 417811) (lf 417811)) (node (lf 122609976631495) (lf 103358119960612) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443416757) (lf 8560136005003482988558) (lf 16443416757) (lf 16443416757))) (node (node (lf 51131384569877) (lf 1144021518340046878) (lf 51131384569877) (lf 51131384569877)) (node (lf 11585104751533025091634) (lf 9298275998224501112872) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6510338141) (lf 16577790056) (lf 6510338141) (lf 6510338141)) (node (lf 9335178535360133824700) (lf 10335059994) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 872488965) (lf 3178785) (lf 8560289146082511536176) (lf 872488965)) (node (lf 11745419427) (lf 1135024766928781398) (lf 11745419427) (lf 11745419427)) (node (lf 1581121) (lf 1144052852273938504) (lf 1581121) (lf 1581121)) (node (lf 16712016041) (lf 122054918258696) (lf 16712016041) (lf 16712016041))) (node (node (lf 10671480967) (lf 3342667) (lf 140753327095916) (lf 10671480967)) (node (lf 1062952877965025420) (lf 9298275989428408090648) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925339) (lf 78068748419086) (lf 1925339) (lf 1925339)) (node (lf 17248886961) (lf 127552744914956) (lf 17248886961) (lf 17248886961))) (node (node (lf 14429642887) (lf 3359103) (lf 14429642887) (lf 14429642887)) (node (lf 1098981675520925874) (lf 756691603649003550) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967087323) (lf 882803945067020336) (lf 14967087323) (lf 14967087323)) (node (lf 9445854497302812360888) (lf 129751902421006) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302559) (lf 878307491996762156) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 9298023798844391161900) (lf 33539064504365) (lf 33539064504365)) (node (lf 59930430972003) (lf 1044957171353976926) (lf 59930430972003) (lf 59930430972003)) (node (lf 2105473) (lf 120956614574106) (lf 2105473) (lf 2105473)))) (node (node (node (lf 882786900221427845) (lf 3440943) (lf 8560280145480326545468) (lf 882786900221427845)) (node (lf 31339370061833) (lf 1144050657881211000) (lf 31339370061833) (lf 31339370061833)) (node (lf 1153027620096901296) (lf 1112466082901360648) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2056427) (lf 9445372553860781031436) (lf 2056427) (lf 2056427))) (node (node (lf 5570224147) (lf 3211615) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 756690505747988508) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 1044933529370951694) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 6493920524759159963662) (lf 2007219) (lf 2007219))) (node (node (lf 85232590831888008332066826) (lf 878307490654584856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466535) (lf 783718700582027304) (lf 1466535) (lf 1466535)) (node (lf 68725987057693) (lf 1044938474622779443) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816731) (lf 9445426601454356086804) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606218043535) (lf 1116999921649516590) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714830349899919622172) (lf 95663954657326) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 130307766132933) (lf 6493884492663606050824) (lf 130307766132933) (lf 130307766132933)) (node (lf 17249067201) (lf 882808885621522468) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 9445777908613570691140) (lf 13356032135)) (node (lf 12550791341) (lf 711652310450946072) (lf 12550791341) (lf 12550791341)) (node (lf 116561454579844) (lf 9127223304) (lf 116561454579844) (lf 116561454579844)) (node (lf 1135037413930598572) (lf 9395535884) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83418980732527781374738436) (lf 3178861) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702697) (lf 7084360458003596869660) (lf 11879702697) (lf 11879702697)) (node (lf 121510330785941) (lf 1044916484390150164) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131061) (lf 792711602964299790) (lf 8121131061) (lf 8121131061))) (node (node (lf 4093878299) (lf 963877533110681628) (lf 4093878299) (lf 4093878299)) (node (lf 8120705081) (lf 92365419773992) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 13289021510) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658288700) (lf 108861583835156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6510092313) (lf 107214866743354) (lf 6510092313) (lf 6510092313)) (node (lf 139101174472861) (lf 1144016568389795898) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407277777095) (lf 8707529810309797806088) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178761) (lf 15570108452) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 8117459201921619902512) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 138551552344136) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341855) (lf 117654187327560) (lf 8523341855) (lf 8523341855)) (node (lf 66527500509225) (lf 8191147077034557440008) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1155085) (lf 3211591) (lf 127558113624156) (lf 1155085)) (node (lf 59927477723173) (lf 837753100017549336) (lf 59927477723173) (lf 59927477723173)) (node (lf 1477237857281687620) (lf 806241099718197260) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1958125) (lf 8117450174931155845132) (lf 1958125) (lf 1958125))) (node (node (lf 2080579607) (lf 3408249) (lf 2080579607) (lf 2080579607)) (node (lf 1466515) (lf 1116978477548699676) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951382) (lf 108856349188132) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974951) (lf 8707745986390446866446) (lf 974951) (lf 974951))) (node (node (lf 121506572230805) (lf 878307491728326696) (lf 121506572230805) (lf 121506572230805)) (node (lf 105016045559963) (lf 8412499018511429255212) (lf 105016045559963) (lf 105016045559963)) (node (lf 6913040483) (lf 15972810803) (lf 6913040483) (lf 6913040483)) (node (lf 69827243663455) (lf 8560081968405024210970) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 1409392645) (lf 3457315) (lf 107764756545596) (lf 1409392645)) (node (lf 15503515783) (lf 136352529055840) (lf 15503515783) (lf 15503515783)) (node (lf 4362575929) (lf 1135043453861691488) (lf 4362575929) (lf 4362575929)) (node (lf 7315742819) (lf 140746616209416) (lf 7315742819) (lf 7315742819))) (node (node (lf 1171597) (lf 3359063) (lf 9445777921807710224476) (lf 1171597)) (node (lf 34637904994319) (lf 6862900449926877265948) (lf 34637904994319) (lf 34637904994319)) (node (lf 5302181903) (lf 806241099852414990) (lf 5302181903) (lf 5302181903)) (node (lf 1007733) (lf 8560280119092047478796) (lf 1007733) (lf 1007733))) (node (node (lf 3825410069) (lf 3539327) (lf 3825410069) (lf 3825410069)) (node (lf 466995) (lf 7822284265248361283614) (lf 466995) (lf 466995)) (node (lf 14967070931) (lf 16577331248) (lf 14967070931) (lf 14967070931)) (node (lf 2056315) (lf 8560280120191559106574) (lf 2056315) (lf 2056315))) (node (node (lf 6375596059) (lf 107213927219244) (lf 6375596059) (lf 6375596059)) (node (lf 68723570860061) (lf 1144008871808598060) (lf 68723570860061) (lf 68723570860061)) (node (lf 59930430971973) (lf 1071984262045827123) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023808609) (lf 130852219371546) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2617319431) (lf 3309873) (lf 8117459212916736180292) (lf 2617319431)) (node (lf 89464347790445215167578120) (lf 6346382606463792283672) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 680003) (lf 693629112828510216) (lf 680003) (lf 680003)) (node (lf 1639370194860933164) (lf 8117234002149041668108) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 9297915703657241051164) (lf 1450033) (lf 1450033)) (node (lf 51132995625029) (lf 1153019920428040206) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023603) (lf 81373390077966) (lf 2023603) (lf 2023603))) (node (node (lf 102815008792731) (lf 1026927927625547800) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023615) (lf 7084360464600666636328) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861148) (lf 891820490371940420) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9372081034554964132026) (lf 9932406804) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 999903581552459926) (lf 107214463893556) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557187757) (lf 1144009971320029230) (lf 106115557187757) (lf 106115557187757)) (node (lf 1099008067021611234) (lf 8707493781512778776584) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 17249018049) (lf 1062952873400696868) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 40133852209159) (lf 3440955) (lf 122059079008326) (lf 40133852209159)) (node (lf 12550791331) (lf 756688305114120216) (lf 12550791331) (lf 12550791331)) (node (lf 56630151028807) (lf 990866690986631176) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438291503) (lf 1152998479011020812) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 86321931657363) (lf 3309933) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686313) (lf 864776895194464284) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206549) (lf 792718200235491354) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852564565) (lf 9529753614) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129237069845) (lf 1116999920441557020) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526453) (lf 1134999473396187176) (lf 12953526453) (lf 12953526453)) (node (lf 105784551419033653416149022) (lf 1044943977214443590) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067180221) (lf 122055723565076) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1297089473536049176) (lf 1135014320964337722) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 139100905906333) (lf 105559559307328) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407143297191) (lf 7231817306008113594376) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293449) (lf 999920069864292388) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3326229) (lf 122057602613296) (lf 1204359)) (node (lf 1368103) (lf 1035944475614822484) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 139646433230920) (lf 17114341567) (lf 17114341567)) (node (lf 136904835916005) (lf 103363220307976) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9887652997285959254020) (lf 3408201) (lf 127558247841886) (lf 9887652997285959254020)) (node (lf 11879686285) (lf 9298023787849274884120) (lf 11879686285) (lf 11879686285)) (node (lf 876623) (lf 12013633548) (lf 876623) (lf 876623)) (node (lf 2105583) (lf 8781532961585907662860) (lf 2105583) (lf 2105583))) (node (node (lf 10268893331) (lf 3539321) (lf 10268893331) (lf 10268893331)) (node (lf 33538661720085) (lf 9150611967044938924060) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 2023460) (lf 1794139) (lf 1794139)) (node (lf 2023655) (lf 8191246159524894654478) (lf 2023655) (lf 2023655))) (node (node (lf 103914386137229) (lf 107213658783784) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325083) (lf 7084360466799689891884) (lf 12819325083) (lf 12819325083)) (node (lf 15504023779) (lf 17180917811) (lf 15504023779) (lf 15504023779)) (node (lf 141304358985951) (lf 8117450182627737239578) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 4630683653) (lf 3260709) (lf 108864268189756) (lf 4630683653)) (node (lf 22542605918217) (lf 1035953271707844708) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362543153) (lf 9298276031209849946212) (lf 4362543153) (lf 4362543153)) (node (lf 16040960235) (lf 8707863076682223829000) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155209) (lf 3539287) (lf 8707908159957497610334) (lf 1155209)) (node (lf 61027123585039) (lf 9150296715071022415900) (lf 61027123585039) (lf 61027123585039)) (node (lf 5839167571) (lf 882803942785318926) (lf 5839167571) (lf 5839167571)) (node (lf 1007699) (lf 8560289126291302236172) (lf 1007699) (lf 1007699))) (node (node (lf 828746454143238280) (lf 107215269134347) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 319511) (lf 86867861635102) (lf 319511) (lf 319511)) (node (lf 16846119067) (lf 1044933531652653104) (lf 16846119067) (lf 16846119067)) (node (lf 8389615675) (lf 9445777878926756741134) (lf 8389615675) (lf 8389615675))) (node (node (lf 6375596047) (lf 1135014320024813612) (lf 6375596047) (lf 6375596047)) (node (lf 35738221912093) (lf 9150620983040286703660) (lf 35738221912093) (lf 35738221912093)) (node (lf 59930162274341) (lf 1071986465699643500) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889590849) (lf 8707863086577828479002) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9597689991) (lf 3424565) (lf 129755526299716) (lf 9597689991)) (node (lf 128105521160329) (lf 7084252369413516525592) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728707) (lf 98415417786376) (lf 1728707) (lf 1728707)) (node (lf 15906726117) (lf 7231817308207136849932) (lf 15906726117) (lf 15906726117))) (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 774704902646890524) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995510293) (lf 135799618437140) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859795) (lf 9445399576558056931342) (lf 1859795) (lf 1859795))) (node (node (lf 837756402579759250) (lf 878294296783290396) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653869361316282518) (lf 8412553059507934543912) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 121510733455517) (lf 16577495108) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889558109) (lf 8707655917696434176020) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 4362330141) (lf 1035935128759353396) (lf 4362330141) (lf 4362330141)) (node (lf 103916399665309) (lf 7084387492795500675124) (lf 103916399665309) (lf 103916399665309)) (node (lf 1099008067021611204) (lf 78074452492296) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3195139) (lf 1062957271447273508) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740061028098481635332) (lf 3326269) (lf 140750776959046) (lf 9740061028098481635332)) (node (lf 128654538801314) (lf 8486258962213521129496) (lf 128654538801314) (lf 128654538801314)) (node (lf 98531217785703672605851654) (lf 1044909887320383496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503516619794991923246) (lf 96766418878476) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117108525703317) (lf 3285391) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460905) (lf 9150449837458353291292) (lf 12953460905) (lf 12953460905)) (node (lf 1098999269653364884) (lf 10335182874) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114405) (lf 1152999578522648590) (lf 16712114405) (lf 16712114405))) (node (node (lf 1946329101) (lf 878307491057238046) (lf 1946329101) (lf 1946329101)) (node (lf 12953526441) (lf 1026913080728879144) (lf 12953526441) (lf 12953526441)) (node (lf 122610245099679) (lf 14764703795) (lf 122610245099679) (lf 122610245099679)) (node (lf 139104664527069) (lf 140747421515796) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6644080675) (lf 107215269396544) (lf 6644080675) (lf 6644080675)) (node (lf 9298010295745849426076) (lf 9371900858127027437632) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076870068535266164902) (lf 8707556831907562078216) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 1071978764487606308) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p35944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x467e01b809f233b43a432b48f791a623da8cdc4af0b0d466634384b0a32f04a428b51498e3a10948a447a98e3a1ea28cac31101fa0dec1984807900e24843f748af915e12a23f9c9130fe51cd638d8734a32713542b15191901223c649188f0a1d71c6c875518f81fe06a28c6c38921d5461e3179186a317107c3e7844ca31303fc0a1493182e20e461858390925f24c449751878e360e1c39751858a5a070c0a7518386aa11328c0c0cb029d45fe8b9809aa2fb2024445c923111545ee0a79179a1de1fea8bad175013145de2648518a2eb119c8b9c8051102224a8b8c8991226202a42fc91b10bd45be074832490e724c44394f4782f63d1a8b6c62522d708b42fe516983b20c928a3c71b070e451a316c71b0c5a1cba8b3c7050cce1e1a8b2c41d0899455e389836922ad219638d83870dfa18bc39747eb8fd62192192c3090649458e38e87450f4922ce49488b2a2971c7c30e914a9097241442551618cd61e32441c8831233246c48c515f8e0a1e2a19ac311066945763a28788a2b7212c482891ca2b30dcc38983090dde08348abc7290646076642e891683ab07541aa81d8a2ab07cc8a9c7fd22a3248c418514f8db21e1a442c7eb110923a648288e8a29b1c6c37f914b068e1cba483c71b0e060df439747ed8fda241c362514b8b3e17f242ec92910b945263a887a8848b0d94184824d048a43fc19348678fda219c1a0484992362122472c93111c9441688280faa28f1bf439751458e1a0cca808c3130e3a1d44372432f86220cba199c3110665403680887612019450e39f838f86160e3a45bc931116d45063a287a6a27f03bc5adc88f103b23fc40e4b57899214023c8c53502c10cb6188832c8f1b1e44364878c87632b245ab83b116b544f639081250992145a3c7c7050f1e44e636c85d6a24f1c6c89c45df8e0e1e3a2ecc71b224d169e38f82310b4e17ea227c6c90db613fa0a3c5d90d96177a0a0c14706920502225c44f068a112a89dcb6b16c61edc5b35139870e1c04399513781ae058289ad1190b6e23b644886190fcf1f9c476513391e62236489888c8a1b1c64286513187061cd2897c04b08e1122e22e848aa25b1c6c1c3873484d709ac1aa87aa8a0b1c8434384b1099e15f43a7851706aa1ea227ec4fd0d9a1412895c125028909ae38e85170db61e92132c265068e09aa894c3890e69449e1c48732a24b08d42cf85faa2471bfc396512180720a2c88fc09b223b0b8c88dc7fd1246214a87dc49321f5446622985b7006a11a23f2c09b0ffe1f944468468a22f16dc32b51159002444e47f88c6a21f114c2df804108d1443632284b0a20318fc25850e7840a1b92870c8911083234c42047dd80ba09ee15d80aa81c700a4010801b1b4a038c831846f21ee1c2c2d1827b091608c430e85d70d2e17ea13dd07f01c6418c87b85ad00523fd487081fb04f638dc0619027017e3ad4048803901361f8488087fb04961f7485588070176173c79990af00ba12dc0548657037e06cc31990a51f7220f629d84b08fc300e4873809a84f741fc071906321ee16b47fa90e103f600cc02c910d0fc220248878eb50122026c3ff87e5107a0864124902720fe00a401280bd1e6612dc05481af037e06cc8528fb90a76059c13d84b0a21f44343f088090fe201647fa80330182409c124807f00b2009405b8f33026a024c25b80a91efe06bc0df81b3214a3ee429d819302c144367fa803301c6418c87b85ad21c207ec3fe883b04320924813809b01823ad2885c7690cb5026e048809a81c7443c75a80b71e6602fc71b80530182409c7fa824901c642bc02090e103f6442c3f887e110764432885c083092a442a887c0e3215e443c888c6ab204d443e8708ff50082024404d87ff0fca20f407190af03f64436253910b8d4e42aa884c0410492124487dc059010543ae37e87308157024c05544a78082092c2dd82188297152432d40e3894e3fd42df804108a643840fd80250036030406180bd1d6a38dc79980910136014c3fd87ff10061f743f287e70fb6201c452883d111a23dc00a821b08d611a487580e30632135424890ab1efe41fc08890fb216218d425e865b095202a42a4814b213a065c7dc44a7a04e3fd402085bf220243840fd8657094e18d4858869b2156092c10c883d10821f943f387ff112243ac71b80bf01363ad2883c3810899441636288b9220724a4484489592422252880cff521c207ec47988f70fca1f9c41e88030432092471b80bb017e3ccc75a8093013543fe1a0885b1262219a87ec49120fd43ee01480210bde122a87cc13503e543ae22990eb092a11a287bc029003611c287ac05d015543ce3fd90f19242201a870d0f11d6a43847fa50f1850e006c05180c1017e02dc0b490271c6e3ccc02980931fea0a240198249209a06940cf8199213a3dfc7dc81350a4e032c0d9807f029e1fbc877c921104143b64118923101143ae014801b0b5a16dc2389062a1d323dc4698802a1cf0864872c7ff21c7244c41e50e185160a6481386ab215d437e2a586f30edd03ee25f850881ef03dc07d802aa1bb10943a883a2a1b70e040a246918e3a1a4486cc2350c012f961b4836f17c9435e11685faa1ab02840d650d381420aba868c3630612084c1dc8322a19f049428b4c318e2e1c6461850cd86c60e9c22150cb8b2e17a2391c7130e45) (ReplayFast.packedGroup 6 0x46a249cc0530ff643c40554929871a47e2493c201114d248e189921e91db114c4764921812245d248dc0952381244e24a91c6922305ac902490f8122467a3f2c03b0fc9243601b917a9217114c90c49098dde455a482c495226923ee229926c91c3062491b425f808a097a46bc095230922a638b91a084d71c7413547278e2e432a2f5c7170bd517a638b85e888cf114c233446b88a611aa234c45308d10e4e18583928a131c6428440fb8e3203ea389c7130e4d1cae389872a8e4b1c4c39247298e261ca2285c7190a151e7638a879c8f331c543cc479b8e2a1e6a241c4550905055604a8154829b02540a64153812a054a0a8c09502a1120622a848088ff115423f414f812a053a056c09301590c8e1848322864f0c2419340a78126029a054c093015111f622a847c910f101486640998122026204ec0910139027e048809e902b221c40a40d3910e034a43cc88710f12136443884c9103246c4544837923620da3f4c8810fd121fe440887e90872204421482b910220aa40fc881103d2046440881090db248c43640159246005241dc923107522f646b88bc916b235c45a4201920a080246fc90511c1228648288a091b724a448448139252204a3efc9290fbd2366494892691a724a446f4875925221d2466c8d3127121f6469887c8fc7244c3f1489992262262452c921114921a649088688fb724843ed48b1924223ea456c92111991b1648886c49157243c36248a992161b12453c90d0d89167646d859c914b23642ce44c79162131a254c8ab095121be45484a890db229c254486b915a12a2434c8a509510d064378340907321b41a0483790d60d0241ac8690681080641b8200902b20e41004813906a0802069c81501a51f7e40980d2802b1f7c00a47e98fd200523f1c7e300291f6e3ed8014a393114c24a85b7006a499a87ac4b7012643d28cbc04708e1463638d918ca2d71c7c8b5516d8e3e45b28a6c4d1232d450638e91408c5b0e1c316461f8c3e4532894c71b2251448e38d9122a2631c6c89851258e3e449288cc4952231121e22e84868f4b1c743d247ad8e3a1eb23d3c71d0f4d134e22f84d28e671c6c399472f8e361cba396c71b0e591eae38e87aa8e631c6c398433186220cc22fec71f0bf9436638f90d88c031c7c30045f98e3e17e2868c6f921a1435e38f90d68bf71c7c2fd45ff8e3e17fa246c45d0919122622e84888b5711842d5446d88b611b2239c45b08e511c622d8470a19f1c8486745158e42145228ec7210a39145e39085168a371c8428d46d78dae4722432c7d110c930c63898c30a25f116c89748ff89aa1592468c8ff11a145ee0488173019645ec04f5273804a09cc0b2527191161fc292dc53324b524064698900a4df17242e886e4a4db00ec14c85bf0fc949ae3a5828280c30184031835ea4d318d4340526788d2499689986568ff322043fc52638ed2155a930c0592389440e1a086c5220621a292fc44506ee0e04084525d899615020e3c1c706bd496e29886e490e30d0444388709047248c411525986fe11128f7c64d23dd495e2ab915183f2230e8a888c288df116c237525584a60212929c7f10ffb248c3fe5251805e474281ec441209940e681c87612079437618990dca49f27fc50487b71409231e46388ff111d49362978564a4971d3c3d452498ed21962923c02f04a6026c922d11b05d1490e5c78b830f6e2e4a920c271096148fe88d82e4a47b0b341af521f8ace15943a58707243d0e8e1898423074548ee16880b2a4731d9484c5237893a1d9491ac5930aad48ce18983a2a4630b44325827e8a331c8428c522f8dca47f423084b0a45b20cc0f84821904203bc4908816a45710e417252298c9e1b92913c64b050121664408858a44b132437251d184a643ea484c9090d892c068e88b00a44701240c980d70221488600f8166a3f30b4432591f8a43f13bc90ed2090dc9486e2d68656a43300ec2db87e4a3ab008c258481983964752043c9231031021604380010109485e1aa8444a423116c9088562a42b13cc27691fca427200441981f8a42313cc27691fea41f1c840968518a41b03cc40dc9131035482e4108921111122ee48d88baa413118432684b0a40f193c32686e4a40b04d4250920383e248064108921105d47fe8fe84b0a2ef1c848bb51fd8c92191c37251fb887207d28fcc285004202ca8fbc1af016547d609a803123e7032c07651f1871a0a0a0b1c53b02c547be1028284a3db1184372518186320872250c4a1093a46028f5c01902c939b61248e6ca34b116c8d251e98a76059a43dc8ff10f520164408804906723fc41951e78c9647961578280a3c7248c46151e1a226155a8efc64b096147763838788a3b7035c3c851d9871a475e3258284a3ab035c8e9c53b02c147460508baea39f00bc04d51cd8e421c742c251cb83a210a405951c9869e1b842fd51c7806a16ec12688ed91da11a28e2c02f0105470e1cc8162a38305b48d180cb22f5209e47f8826a37f019424551bd8b723f6a8ddc24b224146e61cd8756a36f0a4c8dad1ad013546ce3b4829b03221964874809ca36323dc46451af862e0c5401551ada1d219628d5c2490429447e0178253223d46a62f7848aa34f1a343ec485791a6215a8bac03b22e9097e12f813d011d469602684f508dd468e048803702fe02628d0c2252195)) (q (ReplayFast.packedGroup 6 0x5036379836d077a45ba8cac7c908521a348a04c27a3321e9a611c6c70daa1402610c3f523290e8e0ab83a296e730845ba8b730c0a2dc2610cc230c2618346104c23984e182461153c38126070c29693c30151502e29784b0a81300e4a03c299013550160008098a75f16e43f0489b88aa4eba30cc6190fce226a424c84912554a2694485e8a80715942b5851f0eb221a44778658a803466c2c2842b0f4d4ffe4258860a7334e6489b484784aa170c4698846a7fb12bc2b253fb80920684051533180624cc2941c4f925054fe601793f7830e02629fac7590acd4fce95687eea7e305ec29385548aa712a48898552a7df1f8c3ff46418c8619049f6c4f309da1b929f5c1b30151210e42188f8a75f487c31a93aea7d322e428447df8fbe20d29f3c05925d300bc97453e58ef6158a9f1c8f10cad4f8632b93dfa1d2026a9eec52710d94f6e01b809aa7b34c5437253d783be0b929eac2e3015a4f4e8788850a7a3167c24553cf90ae0ba29e6c4bb037e02b28ffc45d23fd4f2e2f8835ea4cf114c2db9266a79343c49d853c78a76076a9e2c8f311f21fcc871885904320ba400581e900fd4f0e40888aea2fb00d425b8491238245f423453c18e1a0cba97fc64b25fd4efe0058082a213124401a9108a77b16b43ac866ea7771d2c91950e1a1c20862947c7f90105442688485bf251d4ee6004807ea71714e49c553b78a7214dc9c8486b91ee21aa9dac871123d4ece02085bf08d54ec602e84b701514ebe44c886ea6c711ac26a9362a75b15dc2838488a7570aec056427b897a09ea9d4c7610b26156a9d3c3690e492126424825aa747223c449881d0ff24e8c07753a58ace159438387470dc94e8e0048080a7431fa44498468a73f032c9ad539d8ea210943d3539b80a600fc998927125ad4e662118164a5af00fc96b539791b21db29cac4c909fd4d2e0df858f26954e4e29f853d2723172c2e986e4a71f01640188493243e4ad4998538da58a4d0c40888caa717193c2585389836612f405693878cfe4e16480880ea707014c25053818062014c99887f10fde208c87884a0a6ff06cc8e0537d8b7e4cea9bdc805013d4de63fe91a2a6ef20148d153758e0a175a9b9c52f22194dc625c886886630dec198536f88ca280291ec2cb24794db60e781d106bd4dae2688518a58b163c9625369832e4d9e06b8164a6cb14bc2b151f7856247dc0f840d981b2134e28784d2a6c7031c00781110632086a9b0c85b06454d7e296891aa6bb0d140eb535b836e14b40a752e982fe4ba4998535980ce01a41af521f896a487a0e3c1c9038d22ae45a88aaa6af4c2c2585355897e142427488b311714aae29381b32556053a9a9c867108a096a9a8d1fd10794d3e30e8692a69b1174886510188ba44029a5d343269307cc9a3c83310194d0e25d9342894306cc25080a8a68b032c0775343837e02a29a0c48f26654cfe02e84b7036605b499ec0a921e6026299dc6350cad4ce631f883ca66f093487d533580a60202999c03b0b6e4c469888098a66304d4040532f8c9620f2996c42105a94cae2e7912ea6530a9c0515327a2e649e2992c81d10014c8e145809aa643199c318531f8c660a1298ec2050b55467e8cf80f282271c0c089531b8b9e465a98cd30f21e90b0e161827ea62f12ec0e180aca62b0424387810aa62700ec14585bb01364c468b98468a61f2024986c7fd01354c2e32186410dc94c26084810b0e1e0cba983c70d0669460626a846523020432982c805115d4c0e92d86e50c8612c2980c61115a94bfe1688284a5fb116c25852fb8a7e0e840b252f9a516201c03f52e189764b82089c37d0e610436089801902194bde299853524654bd61458249239e494c8e252f38c8a0a8413f52f1805e093495f927123894bbe29e86e4a5db239c46985c2a5cb4b9492852eb82e64aa2974d25301314b9e145910925cb494c8e752e3831a137c49052e1838602a296fc4df01dd4b7624792d8a5b743cc87a52d98b7611a296bc4df08cd4b563fd809ea5a743cc04f47ad884a1d443d652d18b3e17ea967c8e910714b3687187ff013d4b2e2648516a51712f494552c9904e12a2963c52702a54b162908554a587224c960c80501314afe2dd849508d14af62109232a577056c29e853f21ce0a0a95cc5d30cde1c1c23952b7912e1ff404c52b5912a1fba951d2a32567032c0bb814ea5631d541d152af86be04ae093812b00554ab687880a8a557209c40680a8a553032c0a752a78ec21972952c70b0bb94a8e9059278a5431b7c2ee529f8bde121a94ec1fb23ad4a6e91991eea5330ac4055529788de4a5638585d6a52700f410e80f30b5a1354239529180ca00aa90dd21b08e147c63b08658802b032c293809325220ac405588091046005493681fb23e14a4613f828103f60e343f1882502a54a3e9388468a51b0dec197481f903e23e2945c05304f54a2646d88e6a50f1484457528580d60ac4059528389e21b9243cc879126d4a060c68037013d49fe0268472a4fb196493dc4a50aad49e626f846aa4ef003c10c5275a1de149c0a7801110d149b629392378196054a90fc5e508fd48660178098a40b013427a8472a38f14b448651c180a602a28d0c293239d467e10587daa30b014c055517b80d602ca8bac2bb21e9455e0e188d7226b002405450cd8c6a0aec34050cb80d6) (q (ReplayFast.packedGroup 6 0x47b2acdc49504a64a3c88c528d8e124a329cfc16b273d566609a934582d64d12acbc7010e59565603f959380160862ac8c02f24a2494ca67489b8926226aac7c5ad08d956362e78470ab17191413f558989764eb2ac3c04708dd4ac60ae92b0a1c343842344577837e12ec2c785210aed561625d80a8ab070124051528fa51e224aac0c4c90a2955fe2909370aafb124c90f557b8516027aabcc53d219d1e6e2088741071e21e43cd41d9aabe07649d3557781ae057aabac125028555ce39f876eaae31be419255698de255a2ab7c3730e4955b61e3956b84260c8aab4c6530e7e0ed43b655678cb643a404e556580fa096aab1c22304a9558637a8324a25b18bc896555f8dde0c8a197c709065d55763e9838321d552fe37794beaab710a43d555598f6a555e39c879ca55b4ab490c555591b2245a340c4bd0d01501e01d940722e64eca872d0e50435554e9f7809aa9d3149ca749179013955463a0879caa9f06fc7d8554d86f24512aa5c4952041551eaa3814eaa9321ec4005547893a02a2aa2c16d030e3ebaaa1c16d02fe3d22aa0c7f300fd54fe0d981b71e5554f60bb8e60aa77223443755398f8e43aaa9bc003029d54d6174911b0139176638085d8a9f308d416a5171a2e2487a2bbd4f90aed54ce1f5844aaa6302b4a97d3d305c954b60c3809caa570b8c1b582e4aa530a8ca465527851248aaa92c0392645548e29a9422aa431e0c372551f8a5e16228e1c535033a470aa8ec07d03e1546e1af923d072a09f2a8cc24905160ba2a8bc39902bd54560ca9424a9630154a58551380aa01faa88c06b0055543e94582bb2a1924460ba81b3087204d448854938976524aa86d3d305c5244648881f1268e4702a85c2a3014543e60c190f8a9df10eca77550986b20982196c37b0659541e32586928d031a04055544ba896059aa82c4ad0055540e02d81b901514fce9f98080aa034c5427d810a8d03203c4808680a9ff00842d3848aa66f00cc99b54fd896a11faa7dc59f0bf153e646a8811015153de13e94f5804a0592a79c167004a09f295ac059092643ec95a921ea9e3447404e54ef8eca0f3aa76c18923f553ae06a813b021d53a60bd814ea9cf445404e54e58ed218d48d654e3844a17ae2cb85eaa9c306fca4554df837a4702a6ec06b0be6122aa6dc399050150fe25b943ea9b3149c0b8814ea9af06242c7852124c553560c2809ea9a700ec23353ad8a4222b4878858f268606fc02893aca87f2254878805d287e02a4283945aa5e3125402992f0a9a312bc330856888ff016423f54cf8526026a47fc16911fd53363a68c26a997224447b8654a9931324a63c12d0a2d53160c392c18aae4b0446554c38e0e13faa60d179013151568bc81508d73061c275d4550139139e27586b909cd03ee08e80fa8f331ce43cc54bf86d21c4aa5ec70306fa0cba09fc08d070a04faa5dd1570ff552e60e58166a96f014c97454b5a2a6468a0bcc17922ad11ce0258472a96701642488080a963015c43354af896a11f2a56c25522b61ca2a55c0c11d6152a63088728a94f0c1422554a5897e13a2a51d3ff064d0bc6178827ea94311742584a5b863e296a57ec16d284d2be6035848895ef2bdc57c846515f9527e0928518a93b0d541a28144a937083c10883d2a9330be42255497896e50faa4ac0590fb5524e0e191c0a9230a5404f548f8346043279dc6ed0e253bf638387869df73cec7798efb0b6e3bf279dd48f0b7616fc79d548f9e2e16e478a548d834a028a07cc10101f200aa031c4ab00c600ac0238146a8f3018c255822928f1522e02993f30105209e0658037104e054a5d3d0071d0d2e965d28baf17460e9c5d34ba5a9162e941d98b9ea9170eb41de8b9ca913417c83d84911c6551de081947682470a8c200411f8246047c01554878076026aa42ccb100a6317aa41c77d0ad5455e87790f10976455aa40d27121f54c4601d9310a8ff04a4015547d862a081492d491388a6244a413c8271002027aa33c4af0e3e1c743494e79a8ce39e27e1c29b05323f0a803cfd7200e0a547e54fd7851e0a2c7eb547b851239caa3cc08b005551de3878332a8eb014c05347338e021ccaa39c56f01f551c6149828d052239a29d3c6ef274d51be01d917f08cd51b60298082a8d712bc051801b050551a60bc809ca8cf0a5c733546580da122a3f2c4530fc9518e2db85b91a25518617293d321e9517e87890f4a62f4c5c46bd0ed11ad4ab602992ad0ff551761498658a8b706bc2c35459a26a053aa2bc18d285a515688a8554a8a7017423f54518c6a0aec33f544f85ca214c42887fd21e2026c00080a6a70305ac9c0538985764e22a26c16d05260272a25c39f07421e9aa24c74b0745511e01d93f6a88b444c2ad54438f2a15e2a20c805120546b68d6809ea87f017423e543d8ed21562959c527256550ee15394398c8a0a0aa1bc8c70ab150d61c6827ca86704f41948108a863200c407809b000202a2a17c025050550b601b818d013150ae02c847ca85305eca13c03b01314e0e09a816b019603bc40b90f121de4e0aa12c0d728470e640b25421844a182412c541f8f561e941a286c90e61507637587228e931a2c11a85fa8e8f1d1c3a484b0a83702c40ed5419882a1e6aa0bc6050e4d505603291a8a7c300e42dc93e0a8271bbc3945411883248caa07c7390f35) (ReplayFast.packedGroup 6 0x3494446852f232611aa63bc5ad067a1e1401d85352b5e13542358893100a468ca8a8cda973b2b6c2d694a91a620cf49638adb0b5a52a4698833d1a42570c56d85ad067a336c0ca864529b602c467d4adb9a062b6c9638adb29c220048898d21030e570c66d819510323494290858f0aae1d64a6a4adb99c20c2c184828b2a4a200c42091ab29aa31dc0c38adb07ce0fd45ce4adb86160c2456c83e115b531de05d8c7699c3340ca548453012234e467b8ce1288e061c0ca88190ff6200469d91130a42163c2ab87590cde1a5c31993711a85539629f92eea58f33cc9638d20a9c752a469854e1a88e348295ec283257a09fa67dc64519f5338667095c31a7133de67b92c71a715356322866ea953014405e8cc4a8ef0c3c185803b02da53040a6546981ae059aa29c6c90db2176aa21c721025a0d7aa19c3f902ae10026a5c185030e352aa0dc1730299504e09081428a2304a428850e1808243829f0c29b29c94f0e25d93c2894305ac25052ab82e24aaa95dc4af25754a8e01f92a2a4eb025493a53bd82f653a29d0c4bb29c1209e0b98826a7070a649f051b3812246ca98ec03f2b7d4b8e01895baa35700cc8d541d986d2076296ec6f12ad94afe37594a8a4f300bca6a526d80624e0a932c29b28d13f0e1498fc2a2f30114a194fd785263f5a8a6c4272835440602092dc9b6f00cc95f4da788a64b8a452c4591149167622c859c81a70c3c0694815861a2052100c30d0401204e1868812898f115c2634d17807e49e2484c309121133be02294ea991b0da4aaf440b8816556263fc4b728a531b6208955098c31824a714c5d86d2504a62bc17724d922a630488a8989349942344c21809611ba424c64d26391dae1bd94768d831c2461046bb824a45da316c72122990cde37f862c80a30cdc028803b08a619141528db70d4e1aac36087850cde16b43b5833d0d2e1aec6cb476b88a6024c187830d18c21dac69e46c188a6024c187830d1a72369c3608c768ed7014c24a93a08d7733bc62e433d8076312219bc337067a1aac35d8d488d83014c24a82530fb61fbc04146bb8076114c049830f061a540404d87fb0fb6014c63f839718b90cde3558d490ca2014403986bb050e00ec04d880310fa21046a38337072e342a35dc6450d564ef46a4433d9a2e36dca2186ab1a9245e401d845301260c3c1868c6d2a02026c40187fb10ae1f6c0298c6118ae14d48808d9705761a94172843b19190cde19b86c1067a1aec185830d061206146a383d1079a342c21e821510921daaa80c28f052a342a9dec30b06120614a138803108221f46a38d0b052a57149de83d09a2f345ca21c6ab1a92014401d8d39285f0a3c04d880310fa351a8edc48f243d345e6a491790076114c049830f061a017425b87db0fc6435c3fd880b02d2062c04d80a919ce0a540d791db19e50e5e2dd839698db00ec2298093061e0c346368d1700a60a54aa9439780760a541cb809aa64704840ed5179861e0c2c0b681b3284e45e40a64dbb88ba4dca6dbcdb7018634c22bdc5910f2a15ea6dbc03b061a3464991828b1006215c42084a70d4e1a5c3548db71b760aeca12c44105c9361620d82d49aeb0ddc2264d4f8f0a56ba681c64519ff1e143374c49a6460a2c1cbc80310825712028d2c719fe024c229818721ae01746b68d0301ae3124290851f0126114c0c390d700a2511c3fd90f1100621f4a128045072e365c22e91bf091200ac38f94ff0462097c0618d4f02ce0c1ca8a839f06be144c69d8d471a99353e25e8307035e04b4056835f0576073469d4c498126114c0c390d700ba511c3fd92c7072e365c25e88690c6633fc6b6845d189212c429d8d848ceb19d42bc4d03ab86339a67dc399285e057a677c093061e0c34029928b0fc6202a625c58d28853126a2393ad0ff50e5e0498c49284a33ec96395c30a86118c229818721ae509c028880310fa0e5ca0a8d6c872f340c6778c4b1aea011406b91bf091217dc2f995011a9e06542888396aa03351c0618d3c872f035c022830706160c24a19835f072e0594576853f0a7a51e619586e48a230494288950099f7114c049805d19f55096229809318de014c67dc18721ad31260c39427100621046248cfb1a31351e14795b299f700ec18683090b760a5410d4c49830e024c22990d700a631bc0c3809308a6435c02e80510c064b1cae1830719ce33ec09e813b189235b467f8d49237e122406b81950bee0d7c1cb957702ca0734abc4cfb808a023c0618cfb237e17dc67f95c71a9133ee0228cfb1a8e035c0ca9433284a51e413155c781ae0654a198262a58f05eca149179258d4fbe16494daa58f0c3c18592c6a1af0c3c186803b27de509a310c59f0c42435aae1c03b061e0c24a1684df2b854c9e01d93272859571618683090072086aae1c18d241b48343ff48ffa9a623fca13492188a62482ae0c4df276556fe187830909be03caadec04b014556ee18783092b7304d407655b7832e476a8d5c30d061246aaadac30d061200e410a55b386160c240c28439079956c6146937cab5f14d40ce8568ab5b0a741ca82c504f956ae2c7852128ad56a64658805285945c624793108fbb017425b91710fb9569e1c4873091db179447655a5805209fa042d2530109568e0299342ab4314a4492c7ed124a1dbaacfc2931215567625891ed88be)))) (q (q (ReplayFast.packedGroup 6 0x37d60c281871c41337e14e9646814f37d4053803b19be027c3ff888d2ba9337e053818511f6381c14e8cde9beb029cb064cdf82da061c0bf8cdf1bea2b6c70640a79ea602f488c88930ff2201444485b72666242c143829b11f643c405391a31e8a05b447d8fd32c8e3e3a3f2c39929b609f425794f4814f23ec01d82b12346029c3f28ecc814f014c99a81dd014d1f9647d8ef90fc9593687587310e0215a2b25c11926a93d4e47d86b11fdd0b2616491d69e8b3d4c66fccdf19ba05a40b681871e8a3d641cc853502ca009406e82830c9a4e92b24cadb1f1d3be60b681871dc22b6c77c5647aa2a12bca6d5645a2a602623cec92f0f39590e85181cb1f6d59063b1843d07a5423e8478e45091e38aa847c495211d58fe1898315050958f631a9266ac770c4c1fc4cf78eb233dab1cc76326cd52b61b994acac6f38bc2489076ab9b16fcae65635892241d2847c491211d58ce85584951c6d4a0687e8e36a2e74a048b98d16ac63425cb17c48f20e958b6b16962f091e389ab17ce312c5b12542489078a7bf4f7c32e4c35986a30fc3e18c0aaaff473c31a957eac571d849b35629a15638dca0a907eab6756cc40156278bba18c2abfc5bf233912a625491130ab11236032848c8aa755fc2a988ef08ca587ab12c6db0f0d588e1f08282ac4317b44244c838ec2410a640cc8319020d7ab0fc6350ca958763b1865ca7e7014c9f9561b8b7e16dc7f747e591f61f9414d8ef0ac33009400d8110ac2f23ec7fa56158a5e50fab09c6352c231d8c0c591acac1f16fc7f753df80764f7ab06c2991c15582ea728166a7c306449f056098b7e196ab03c7fd111623fab02c1872469580e0b681b7285548d63b0923499ef00ec2b1856709aa05a467b56018e2a1c5c33d55ff8a6a06742b35229850a47bc91455d78b764c4296ad5d70a2d05ce0b995d925a9021612480852a4919f6630840b0cf957f614582931fe157ee9898ff09a1f14ec68755f985163fc240cc197103157de85395f58b763fc2a41c1a3290557ce31a9116a87b137c290943c924f0c3449355f18922498263bc4b318ed57be12992b4abdb071c8bd54c182da5304af055eb8b6e123c3f255e9888207e20fbc591088207daaf3c399055d579631e852b10d1578e11a85feabc305b49ad55df83c60b92aeec7050bb9447688e94ce9fcf0a2c7f3464f8c9e09faaedc313062a475a951c5272545576625c8c76a90300d488c82532901575e264810aabab443c70555d385221da432e417d8ed205f42ab55d191be170aae7c22b04c547ce0b78135063e47caae6c4692b9744cc32d53bf8c6a55fa8a8c58f29ae06248a85203836e480c9cf53a38c6a12d443450e1806a443c2df828d0492224c87087f9277d24a60d78928a5bf00d409a92d709be060c9d14b5ba5ae2d6c96f47ab883e1eaaa22d445111d57260db852d0af1571e42486e4a25718b4088810b06f644aaa52c2491fe122ae25f88ab29494d9e31a8658a4fb0a443b4818924f94bb60c993668bd3165c97685e8ab8b04cc41a55c391b6239c45455bf8e3a1c7ca83c2d12a0d56ee31a8c4882ab00940638154ab6723dc32e5595877a0762abcc5bf1f8d312602085bf051a3122ab6c1a51fa54b6602092d881ab011409d80d50215557e0ca8164aab304841af522b852248aa90fc895243d554e0db9550a797068c2b2425f84be4f2c245528585ca06bc942555182de47eaa80c2d322f553ae214841b0fb153a618f83cca5bf05c401a813501964b7a924c29124914aa61ac8262a3b305ac9544155a3b20552a17c527285d538e22092c5254d53860fc88c30ab5534646488f7254d21fe43f88f8a53b0e3494e4829826a4e7c414882529532104a3bc7f32b2951a6962865ca85f05c42aa542b888216440fa53718036475a9b4c19b0a6a15a2966c0410b7e56c44218218904304d49cf816b01962082964c8f70cb54b1e04a852d25924e7a962d22105d147ae1518399033251ac8f580a2a4ef23bc47990ef21c649dca6c522191e2214a7a5c1831e95464e06b819302153d2e26f92c498ef025463b4d538a7651a26a6c5bf051a195a6a5d3a5096135260c995769a8f11041744d438312163ca6b88c323f534f63c1925a9a7714d49b44d398b2634b621e81f49a4b05fc0b681871e9534860d694690355343e0e592210165342e38f872100d61232681d4d10cdd33e626484fa99ef027c8b9846699e74b5c90592b299c71c7c2464ce1830e4b1266dc4b5285531de296886898cf01648ed4c478a5a06dc0a84b9d8c8a0b1c1404307862e0c4c0b2405180a2331418382870076026c40194e3054a21f45ce8307050e00ec04d8803108246ac62380bb18cd0c1e02883071989311e01d942e95b714d4a8a439780760a2c96684a6860f00ec56d94e3060e16b419e83970132200c43e8b9c872f16b419e81851a1d0c1ea71839715b600ec63b8099100621f46a3803b01321fec877830f060e0c2c62386450cde1dd43bf91ed0962147c29a815319f131de56d816d02d252a41cb86a908961a5ca71818502fe33e46718645209a354c29a88190cde11042588d4d22c61e54504439795b60e5c6a5803b0132200c43e8d471a912e766a38d0e872f52a456d8d2d1a1652a41cb86a71a792b6ea548adb0b5a2e743c28d31067a31dc01d8cf302da51dc04c81b70ffe) (ReplayFast.packedGroup 6 0x92404145c78b8e1732b9ec2a70cdd21ae31a886b26755cee36f85d6ae730a3410c545d8c6a5172b9bc2bb23755cd636f86cb09fd5b4614c86352da15cce891959724fd5cc6026846ea75712f49d5522da45a203292ac49524a916862d087918cce4dd206dc06d01b612240968790ae5f121ca3292caa7df0a749f7572d8ed241327f3c2931fcd5cae149972985323f1ab93c11302115c9601c809aae47179431a84b50cfd5c861ec8282ae3f3ac41468e6eae3b3c742478f2cae371a34b8cc4290f4d5c5e382914f0bb9401e7e19006a8bf517c4774ff985160a4c7fc57158b7e45cab89d70320bd57deb0d95f6ae2303a47b3442188420a0ab87ce952e1b417c14c8fdaae17109c16a4c078f621edc6035709a13a418c26f8f7eae0f402c80e84df1eb55c161a886e30a2d598601d9661013d5c0e14c82931f894b0e01d92c308d539ee82f8e7b051a39aab80d70120be16e473557018b6e16ec739550daa1a02aaae7c2ef2b9d4d2e0c1934aa6f34de4404468f8a6a065c2b242358d1e08d42d256ff99c2061c9c688cb00025bf640293f6873b14fc1ce43e187c256baa1ec18f28795bae023919708de1c2cb7556d38c860194ac396d309921222690cd2102c55bee29d94a0a91b0ab4a4656f980924ca2b7bd0f104f55bd61a385a48c83190497e56f3aa5a43a4b1556f18076114c048852710d21fecb6756ef802e01bc9688470addb1914b75c64d0bad492631a9248add3072c2c456e79842485690a8eb6adcb0a4ca968803100223dc88991f1094a5812b71d0e92a595b868cb92952b0d5b7e017809eadbb06cc9d856db813a200c40088f7222649ee93d865a87c3068c06b83e11a754e563809394adb31f5c314872eab2b1efcaca56d786464ffc12c56d58c461cb439a86cb068e17eaae1c7170b2e570ab69d391232d5b463b091b49d6f116ca054e599cb23adc0bf8f809cb3060c0c38e588e831d041c756cf82f60262b66c5932bd156160299584ad971c0439856c9883e10643ab56c780d6122a0a7c823029d47568ea80b2ad8b09341258c62ad8709248905511862a0c5c22e9510ad8318fca0556bf85620aec6df56bd8cd250e2b5dc6452c7d576e15895daad731b8c1a88d6f0a2e2be2b5bc31506264bfa6dfc3150626475c6df5697ad2e33d2b5ad3d305c15ace1529439862a0c4ca1c56b1887226bab57c34f069a0c54189827d0506192c16a56adad5a07940ee8afaad5b2a740f08a5eaccf32241248d28a8774f4c91553c7862a0c4ca1d51e9a1e6509a6d8c2b104f9341e18983171a0e47a46d85291807a599a021c04325210b2618a831305910c1e1a6835106260c5c0af93c7060d4f269e487faad570ac48eb56a9826a33a2948c315062e117494856a788ba0c5418b804525212e7602f8b9cad4b0674b4b56a386860d440a256a18dea55cab4fc14903515a760a28108ad370ab4051569981964aaab4bc535060d5a56085837b022117362e693029f5305b47d44e8b9d1639aa9adc16d26b5557e0b68df8a6b743bcaec801126b50e7606b839d2abd5a4e14d91b4ac730a6cb1c56918532196a2d2c5a50bf55a3e45088a6ad1b1c34372563d83063a5aa7bc29d29ed487eb1e95f30002487c4774e0980723822b45c5e70d893e7e0b68f9ead1313546105687839602cab30d6610ffd4dde3b085930ab64ddc46556858a76072c2c3557d80b255f22bcc1b7273e14b42bc487f83020c7c14b876310fd5a0e32292fcac2b58542b55681871a059ab3fc1b7238d319e24893e68c3312442dd85e5049a1864633567d8a76072c0b05675806659d2b3dc0d72abd59e62938171246916760ff859cacef016444dc4b5113559d612692b4a6f74dec47c55f58ec657d2b39c7612c3d590614e94daa9fb1794249824d0b721864a7e487fac8221fc32e4e8b852e3a2a56cca57065a2b62b38c399035953de29a819d29ed210e4218656973b116c02391ae85430a845ce549180725242b37d275118159b64d58211137159662dc9658acd700f40c0831f01d959a614d82991f9d599e18f821aaccb598c729803d1cd5598e01c80371ea943960c5831f21ca027a467cea3091e3aba2bcc823119e15e2963c4b9258d23b62dd88ecacc32234235565f82424c226e0cdbf1b820d7a681c03b0ffa222c04c846908ce05a46815145a28a0fe2b2ec12103ad506e065941aacb71e14aff565985325482b2bc77d2bfd548631a890e8ef31de4a9056278e361c7c36386d32c4d24261088908acab0a7413f5651877a2b92b0ac535034d4cc60299330abeb10f41e754d9a78e0592978c3f1021d38e6a7a8e39014e00ec04d87ff111a4b647f8513789be426271cce3929ea029c89b95f5262123feb0a87fb111223fa89bc0a702fe3dea89ac1b3226a5362828c185030e414271cd651014e53d489b80c31fe24bc42dd8e392621594e03284889a0716b426a8d02aca3029cb2854f7873253dab28d04904430a547f8420984120882423c1af23850886110859b108d593e35890a68fbf4dfca6f87deabab080c14255238eca156a9f9c4bb27e553d635586b1014e429a99ac20502424f62999c1b329b10f861f08110a61b14eca8a4e3982da061c6ff8adb1c7144de0538f2e9ea71e146814f4580764c3277cc42303b538860ca9136814f030c0534e0d833a548a703c1b31219)) (q (ReplayFast.packedGroup 6 0xec6894cb7994e36d466996bf2376349a5c5d6bf0882513c0d781b3037e341a5c4c69f0d2e5adc34d8b891716329c6da979d19a65afc88f4b8b86860d3c1a68351196e2e2c6408c4d2bb646ec62f4b8b862a0c4c6d78ccf1716324a6d7c3150626499c65291a110061fec47b90f11b5e195a933c053062a0c4c12996ab2a1a0b8c24f93e310a532de6d48cb71a0b0d3c1a6834306a232042dc8c5e996f0c541898053196e32948d088030ff623dc8788d051b5f127cb5591849b53333c2dc8cb09a0b43bc87886590eb232dc6de91f10ec636a46a896a51a0a524c6d7852f0ace068c2508cf0996f16e418a8313192a2e2eb55911e97131a8c34d86972d6e32dc6a08d3f192e5e6402991cf0ff643c45c493831a192e2618a8313093e5e5a5bfcc9f1ade356c247803b24cd1e6e5c48b7f17161edc3cd4bf58c1629025f5c6dd0d9e0d341a1831306220e943b184470f12302c5f583a717e95e7634b8c84af375b641a7834d06860d44640824b18bd5e663518c62af2f5aac05557958b0610ac09687a90db61472bc9c413022e219a3bfc5d30efd30ce60087bf18653dae7b5817f1d3945fe01d917f08d55cfe22f845b0ace140a3abc75723d93a6e4678e9aae2b106c179844cacf70c148c54fa99f523a927cfcf9f1d2d58f620f87a89ff3028c0624e539ff258f4729553d9a4a54f272fce5f1d2e05dc72946d58daa13fa40bd0f1102d55560b8973ea64b5554ab94ff9830e05fc7b44b7d85163fba5bdc03726491b0e14c971489cb247448b88df1166171436184e484675e4c101823304f92b5e56b8b7b0a9e152c5664ad796fa2e0c2a68ad69ce33fe475c828d1ce14bbeb3d839d25dd5e4e101950505052dee5bd8aceaf2356742264e679b9e3a141268e66aa7b3954a9e8eaaaf1f12b43375325831a50b499280f4af1b2464389578b8ae6105caab496b92d600aa58ec60d0c262c72bc4c07302894c060468144a2b7456c58fc37304460962582c7bd0f662c9a56acb1f16092b4e5698ad4963f2c7c30a9300963f2c7c30b8ad0971b14d42b14b05971a2c125bdcb7b0aa22e0abc3c7bd213959a620e81d696531edc59454d9962e2c643d88b1a865b03f419654ad89561592745c2232959310e82f96691d1531066209039209131063b2876320d12c1e2c58abb20892b4e583860b0c2e2b4a583cacb0c1a2c1a591c7b70f7a310a584d1e103a52b565848ad50c1e2c8a61ec7b117092e36565861316112dce5b98b87970e181c30a861117192e1e5c3860b0c1e2e225c3cb870c2e30f261fcc41187e1ecc61951e1a9b2057a17cc2f904fd2c462a8854f14352b960c482970ed24782561c29b0ed22b9255dcabb15862c3c2ba8b1a958715cc2b88b1095772af455d856f15853a463568e90ae1708ac058970aaa130e1409f808d2a115e16a1f87eeadfb5bf446557838a265d0412f538d83064e32bc0c4870912167c11b86e525a214fc32494a0a8b71e542c68c1e8153024c87888690152147ca2d577f9022568a9f9c1bf27e55df68799342a61f00ec9879342aef746549b248ff8a5e23fa909c53529412f3e9fc818724252f2e5e58bcf0f762f5abbcc1bf27555dde3a687a49ea7068c7a956618b7e5982a2bc4df28ad553e11582d4a6f700ec9bd95f2aa7f125405353a7aa7e553c77253978dde4e9c9cb8916843b19141404217806601fa002c21d000a085abbac7552579419e2df85b920cd46f68de905ca2731b2489c57738dbe1b642a0527ba3c623c493d55cd8b26164484a51e1a21e573444784a523c1573602095cc8a371b2436c85dc890b18b40158485025e146abb8c6152edf08447f74ba3833e2e8aacec353068a0982acdc2a727f54d5e01a959a8eff116c9db93568eeb1dd4330877f2b394ade01792b718fd5db631f92fcaed7013422d919708de1c2c9db84f126ad15de25d81870aed4e46026939108e15da6adb8d3b032e036c77c576782da455c3fd8afca2ab06dc0b6915515f95d964398410aec71d34b8d57618e0e2d5ab30c2992cc15b3e26f95aaab0700940b342d385a602caa5dc53f0a7a49ba266c4cd099605925d1c2ad2b052e7eb67817b29750f2ea3687f1111636da1e2cba3173e0f2c1e28be6973f2e8c5d783c9173d2e8e1df83c307762e8a3b9c613042256523b8c7710d6e1dcabafc31106f20d7a91cc41d03b5103e2079142990748e46419048a4731d8c91c4bdf878e0ed45ef575d874248a2badc6ef22d24e9a5f1c3a907820ee45f15759868e0d640a25757808e5d56032808eadb309241298feeac1f583c81d56a1830e05fc7b24c078f72301ab31c3b32d41487e247921e98ef115463b48218062208267dc2a519f5433625e90cca7330e0cb6c474181ae4e62208c4110e81036629b80d8a7df00ecb31536b8c964fba8a6c121229904a6094936a802b05dc00a519f807a467a491c52f124546060209180a74b12bc9d257538e9a12c2ba8c7fb284d5d3e2478e38aa83092401795250fc21ffc0059540aa5f54bc8ba5405a2a6509a9d6c4f124dd15de9d685770ff65012ba6c4d52dfd5d2e38584feae9343cc9fc57478976024c8788869001a4d0a876d0ed273d097e032825eae8b18d425c867ea74711549d1527582f612f40d992750ff64fdc000800325555d0e22d91deae8307341cf8d52ae7f06cc55e45cd8066) (q (ReplayFast.packedGroup 6 0x1e6e6c8804304c6241435686d72d8e1e6c4828c9f0d5a098c6cc8d33008618d45a28b9d16fe362a5a2cd8b1ade56446384b23ac363592482cb2304c634cc0218da108825b945a888030ffe23dc42b881b284a0ba415880bb2c7e18cc2578b550cb22d14b1c8759005e546469189050ace5a942b181a319ea1354acc8cdc96a35134b92809d02d25a5c6914b45adca110447b885728ba58e499d942505d21d6415880bb2c7e31e463484af0ace158cb5281a302d2135462c8c5f18a6027401c821101964832591c79b193d2a2e0db87950b222d123cdc0b700850ec65918c3e811300bc688809a808734cc1a7834d04c60b54367834306a2010c1d886030f3646fc6638b89151602245af8dc081132a2c131808900860ec43cd91bf198e2e241a7834d05aa2d4430186cf068617945a98b991b221aa4334872f17b2184c5ee4b51ad7635e2545c2630112010c1d8879b237e331c5c4834f069a0b545a880bf171657cc5ea8d570bca2a2a5c5c8ef11f222c4b7b88052e46000404d8c9a96a30d3c1a682d50ca2180c37086cf0bae34a412585b916a12e26301834f069a0b5418a831305765aec1428d7b1b7e18cc5c48d691a52123c624479b869e0d3413182d50f362e2cb5d8cd297171e6c02183b1069e0d3413182d506860d445c5825300a6022cb5d8dc097171e6c02183b10c060d3c1a6826305aa1b3c1a18c89190a0aec5afc6a90e5e2e523cdc0430762180c1a7834d04c60b543cd8b5f171632246828c4d179718d432b88ef11f243c4402827b0002026a5c5c3150626094c0299357011635a46549591239e35ec40188f709160a1400b863324352d7e66a8c511b52324c5a7d1cf152343a499d479b80860ec41318089069e0d3416a860304c65e6c3cd8a910b7234a4a42808a9523098c3cd86510c061b3c37085d72f360c541898b5105760a146448633239244bc6b4479b8ca2180c36786e10bae33546288635239244bc65f4043998e098c1a786e10c021b5c35386ad0c3a17841a682d50f36010c8cb8a8b1b862e2c6534a8b84c60c541898a8b195234a46b48d070b7e200c47b931f0cad2a2e15d84bd0c6a19fc47e87fd11e2341c64a95b119311e6e13186d70d4e1ab430e85e10f3632246478c85057612f431a867f169e23f462688f1225e317cad88c6a8f37098c36b86ad0d4e02245458dc50f3632a42208b548f371b5c3568dc5069a1a9c1a8834f0686370436e87a70c3a188c189912f2cce34a46b485bf17d61e6c5af43b184c60d3c1a6834306a22f441d886ad1b72333c64082bb097a014cbcd950c9517014c15d808b15222a2c17243b187622f44b514b4f8c6a2f2a545c249088234aa1d8c34d0dba098c3d38bd101120d3c16a834306a20ec46dc8ccf190236f415d928b101e215c172842f15150ec61a686dd04c6022436783430d4e0ec4b578b4f05765afc6e2844116aa32a41519667088e1e246aa876316d12d56644802f0136200c42b966705d12d3e1898315069e0d3413182d5050a18ccb5786a701122d3c6448c8f190a2d541518c4d1797317c01c91b52e4a200c42b890105ca1ed48664b55990a323c36e86cf069a0d0c63484470f122f325a7c6a7069a1b7413187a715220b94171842f04922a2c6954b4d84c63662548c053069a1b743d3834f06860d44429885111e243c49459475015637046e281af093e12ec8f88db32a3e36b21d8c34d068611343538c5119ae0224b578cb104920ec415180c487630c4c18882af1976028421d83b095172f2c5a6807d15222a2c3dd8a8c969b2d545a687bb169d2f461a7834d04c60b5418a8313237e2f4435686a72d5e0a145e98cd519a632c405f8c932e4a200c47b8c6317ab2e1c99d4bd3895e2f4c8df82bb06260c5c05f8bd5275645d40d78167036633f25eac809101e1ff442b82e5088234acb928caa97a746fc1a7834d06860d446948d7b1b82371405f8ca9055e00e499f96e51a125a946d64bd1869e0d3413182d51b72333c6bb96bb05763fbc37086cf0bae36d48cb8d6528be56c25cdc84d123e55ba5cacbd317362e545ea86690c0a2f425cdc6070c162e6c3348bda97a72f4c5cc8bdd0cd218445ec408984c602225e6c43b0ec62f32045c2bb097a5432044c34d069e0b541a18315062e098404580892a0a58fa688d2532be132de2f28a1298c732c4ad88cbe96b30174b7b49059a22092463442c9a7461fea131c263278e32dc34d86e10d9e0d3c1a1831506260b246da86a30d3e09a439785d723ae1a2c5b942c985920d0c1a78cb70d3609a413186710dc21b3c1a6831306221a7c3978d3f089a2414bcd85d716e644bc344946316ca2d645af83a70f3524161a186cf0e5e318c1a1834f04d21b8436785d71a1a2dcc89796c50bc224146974d3f8d3e1a6c6de8d3f06860d3c65b826904c60d3422684410dc21b3cbcd85d71fde2d9489785bf1ac932de05f826297131b8436785d7232d098e35182631a652e1e2d6919684c71a8c34d834f0686098c34d96b70d2e1a7c5c48cb706861b3c39786e10bae465c9338fef192a36bc5c386850d1658fa933c69b2d6e1a5c34f8b89196e1b3c37085d7232e0d0c351834d089a0c5418992671a0e200c42b93e31b7a5aaca1253e3862a0c4cb5591baa4cf1b3c37085d719563294b80824b08822d926d7cfef1216344a683d4cf2e4a) (ReplayFast.packedGroup 6 0x2c2491c80270b0212c208cc2ad0d1a1a2420f83050f9e11341c1837f06c20d240f091071aae0fb41f583d707d21e8c3d485810b06343c6188a2d0d1a1a2418591990ace009c00e8109153225d44af896f1286258c56389650c1a04642068d50953302dca9e4a2d883e1f3c1828d5707ae0fac883844d06920ab43d187a90b020e0c8cc895912ee07ac51b49678df20844b6b4909aa863a523d1c68d0e9e1e8c57942ad883e0c143e7844d07060dfc1a391071aae0fb41f583d707d21eac3d38ab70ada16042c186c90db21d34013801d1aca059408485672e7e0ab44f0895912ee29345168a2101ca1bd4588964a855b0e9456b89670cd20ab4a9e896512e62c74484496788b617746b341e19532078420f83050f9e11341bf8361220e355c1f583d7074a0fa44b38aec95e7075c0b28a5d804a475a4b3c305083e1f3c22683470db21d3c3a68d6515320dfc1b091071aae0fac1eb83a507d22adc4ca89f3129a274c52e896695db1ea43d3858115da25348cc4aed95e62bb40f58be095e71a243778af301ca07ac1928b5d17e22174306891718b92bce343896709612a6620f83050f9e11341c191071aae0fac1eb8a9915ea07ac5f94ab78e9e5d4a54bc30514d30e0c8c541e1883e1f3c182910703c1297637780e50c1a35520f0cd5707d60f5c54b81e114ba079455b41e183d607845344a979aae0f5c1f58af31666077454b4ac7844a089c5634ad7934e267c56b97869acf18c435a4d658d1252843004d578f9e52626aad16918b935469da8c5c87d30ddc1f484469a97060c0c48e509a8300e414a809a9a7f4e2c90e4d2f880e088c1b593529a57164ca914d2995b64122693c4ef09ee48ba691d06920ce3f72688d28b057612f49c34d0d88720614a9a4bc7a33a50225d7cbaf178d342601d94ce9a0f46a494f80172255341629987470ad123b612588ec99fb124471c4cf5a4b6352a678c7210e3e121a66ec7850efa1ad22e3c2a50c8a44342e38cfe99af49c492a4cd584ca29da667c28b17b132fea6790f304f530ee298853324de11b42798c3a99770a2caa04c3b895e496c2f685ab0042122a61ccc3918761efc6044cb1a4b613b48fe92fc99570d241a281da97931ef42a59662978b198c2584baf978a2ebc3d88bac978b1ee43da8bc4978f2f245d887bf178d32a6978810a87c3013427a83e08b8f14c42e34ca5a76e5db264dd721014532661ef8282992f0da4bad4c958eee1e048f64c9384060b2cac54c89ab3a4962642c24900662f32640c74723b931e62bf94c698d7089c33b872698d3088c16e825498c710ec14482e498bf0f8ca6a4c598c6a4b1a628cc510d46412a628cc5101823a32628c6ab0d624124628904698af1354ac74bcb85262f2a629c1970a6a56dc3a081da98a33f4c626c635270531261469004987f04d47b14c35851a0924a874c3383265be246bc8d729252faea4981c30a5a032c0a7c14f1011005602e801497bb315c9058d16964f14dc2584b03a24a562a57fcb1715f72bfc58187b715f52c5e5ee8b270f762c5a5eec7b90f862c6a117c22f05a92f6e26592fc97b3094ca874bd589760aec3ca868297a7014c9ab4bd180de17dc2454bcd80a651b4403827a977b17bcb974bbb823e050a5dcc299239d2eae8cb859f2dc12e76184840921fe2d7a5ccc54f172f0f240758862972b0e0c3974b8b883e492a5c4c427255d2dfe213955896bf1bd41de83228d6f1c04ad344e98d6e1afc2744b5382ae02c40ea4b4d8e060df419947298dd61ca2097c12f28fd24b63808b5684b31be410894a304b122d61f393ba90c71bcc19288630fd622d449684e90d7e1dba591c635097a22ba2ebc0c31a650ec618983170a7652e218ad0f32b090bceb44926c853f16ec5a542638ec2409a021c043050e50e414f826300860bcc6a082991a190bce14f804305260a2c693429f85e632540218263050e0a7a179c043050e50e41318043050e0bcc14f8ca685e7098c0218287051a325c14fc0b72d5d098e021828716a5010e02180bd04c5099e304976e84c72d3402182630dc21b74367834d0686099c35886ab0d661b5c3d3872f237e0a7c05f85d7232e0c545af8b2317722ef45dd86770f722e5c1798baa862b36d46bc8ca72e9e417a14fc26704c6010c35886d7237e1b3c355831506260bac1d88db51af20a7c1428ca72dda5d3c8cb8d668763010c36786b30d561b741d8829d0f110ec602186b104ce1aac36786e10bae465c5918b4d0d66098c36b91bf16be0bec1a1872f069a1b743d38c35076230ca5afcdbd1afa487c6b54b23a8c62c8a49cc939239d2d5624a8e3884cf0d3c02186b10686099c13186d70d9e1acc39786ab0dc2175c5a68b5516be2dcc1a7834d06860d446da8d6519023294abf8fee96bf0d3c02186b10686099c35586cf0dc2175c359872f069a098c36b8b55169a0c541a8831316be00b40268b731b6a333c6408ca519e236f431a84bd00a6473cb0887fb1aa243c4055829d1b612d7e36786e10bae11c25aac043053e010c5a9c31506260bd413e479b85620a12021c34d0dba098c3cd86a90f4e1a9c6998043069e0d0c22680bb04d22d54bcd8b5296ab0d0c1a7879b0d4e010c05d82690d521b3c39782630dae5af45b94b5386861b3c3978dbd16a3110489d4b45a276490c3da87bf0f8230e2482c02f2bdd))))) (q (q (q (ReplayFast.packedGroup 6 0x6144fd8bd71e36187c42988510ffa43c4a96809f2dba4ec483680371f4a06bcadb8f6c8c3f27ec22d845d05d20b9415d90730d3641bc30a861e97af116c0c28439004602ec71292791006200442b883305d20b9403e91f697670b5c225904d176610e44fd4bb396ba123c5d9869b21552ece14394871006215c826843905ca42c415d8f3308ba02ec940461f8c1e185c5008a030c3e281258eceb5002b2bcc22e80bf002a2ecc5eb80c1016e409c34b86a7211e2ccc22e899b2db22c725d9c015054e005405f8af308ba03045d98bdc97c30f9c1414bdda04e1a9c4d8826505be266a5ebc015017e2bcc22e89fb17671a9c8474015818212b4014801d002a112c1518c9a96670dfcbc840158182409c85780151fea2bcc255846108b60074013828d0b7e26bc50080a10bba25a4382870d0e16281c4ea89fd0ad204442a880eb1f090056060801517ae413200ac0c1204e02fc57984ad08a200a400e845d054647aca9480a3050602dc0cf838d17662f7459984911c22380c71d8de11be6010425b801496673dcc7f4908516663eb25d9ce49176642ec7a0939b1f0d2f7605f8af308ba2f747158e11221e47ac4448e0321e202dcb6e8de097bb3fd48708af297af10e48134bb3a12612447244baf93aa0ecc4f343b5a6de27f21d4c3b507520eb44df43b5935e0ed45034b9d973a26bc1d789d4973b0ea41d389aa97172e2c4d683c713ed2e2e1d783b3137d2dfe007821496bb117483f4b338b7e2f7258ece2b1bc239143ee8e4a9617094c5e64af5a5160a4c87991ce8bab1c142ea4af388b6418a1dbc96913ce0edc5034aa5801e002c87790f115490f2e126849507952b761a4918295b3011c29b91972e9611ba1e2cbaf209a0f1456e965115b12bb60c5949095af14bc22d84f309da34fa563c02702c20f8c0b34ab7a68e47ea552c1b32a8d2a6602e91da945b05fc7a38f68864f0c9c0c281890302395a4bac4df288a345a4b7c5710ae630624b1c5e5256d257ead48558916b50dc68b47d38fa62e52431d04d051e409a3e3c10f195252f23d5c2d107d11e8e149808b0576000488e42cf859e192c142827f072a0aba3b5d77d23451c0e3a286fd0f8e1e22367c345068e02c465582d50ada19c43cc430186fe0c048c543bf8f924502193d6a11a963a3a156c53b2dd1096626584fa843f1ba43de8712822b0e0c3eb81150e61077637a820d06464ffc3d141458fae461a08ac6e70e061bfc5f48c25061207741c4821f17fa0efc5bc836504220ab489486030c4630a438b82252e2a2f5c0a280df0286050408a8073108a50820a2c21106ca0c24193825910b601cc08a8144877f44b4156c21f0fae2ff210fc1dd0dfe30943818be90dfa30bc1b183bd043e55c45af80df04222de41df8140843f07741569129043e18bc5bc421f90b6239410f8b4103ba0ab489486fd185e1c0c5f483630dfe309436682110c4630a438b8c61044a11d45ce949f023a30621dfc08d03b9087e0ee82ad2252180c3818be906c60e2437f8c250d9e1c6c0909413028a037c039821f077e2de210fc21f04b10ab60ee8389055a037c3b5941316811dae0f38c1e855b1bf4617870317d20ef41b187af0e0230544318701182a1bf4617854b183d077655282ad0fae2a940ee82ad97fa07bc60f41dd8e062fa45528701182a03a437e8c2f070644c43b582ad10c2237c3d581dd1682107417d844c83bb07741f594988f57180c37f8c250e062fa437e8c2f0dce2ecc32982130b86165c3118c2883bb2a940ee8b0a8ed70e941d98bef083211221eed73525290efe1c287aa865b3144802415997fa05645f4895f077e0e941ee8c2f07860cb458543dd86f60e9419743bf877e2ecc0ac8be912be0dec1ee83f3065d0f761df8bb3185a05645f4876b122e23645fe8c1f0f8630bc3ec86e9209a0f741f88bef1616153cab943bf92be30b40ac8be90ed624544398bfd183e1f0c1df88b5185e1f6482681ed16160f7c5f78405228522d636088b4877f0f041df8c2f0d822c2a4afcc1f12be2ff23b5cbfd183e1dac4afc1ef15491dae5fe836f183e1f0c3b54159985a307c5fe87c3297e2ff460f8159116b07b45854159923e221461681ef154a22d43e1836f02b222f40f38443110e2f5c5a0840317de1bbe090895e82b330b41b786ef116a245c42e832501be0c8c0f78aa514320b5c0f38b412a1204845bc82dd041a2f5c5d984270162074c0ac924092bf055c05881d2916b0e941dd83bd074e2c2c6178bef2892079c5a0476b9e761dac60a441382ae108c45a4115822a04842098866816b06a405a81d2917b101c221421f843e088c5bf8bd68f570484980441388262d023d1c2d92ac51a1e37f93988a1b14bc2b343418e320d0445e850c881b5d4c61343e9a6b202ca1b0c07d12cd0ab61b395608233355c151811883c3257c4b2821112e5046620f83050f9e11341bf8119220e07845c5963d0f561d34346919923aa008c00e808f01890786182841f0f9e11341a481191aae0f5c0f0874f2e361e9c9b88305083e1f3c1f48d5707d6441c08c844d06920dfc1c181e10e9e1e9c344869b0a5e0f5c0b182ad0176023c00f81092a7a2b4c7d98f2d2156425c2c99554855b47e406241e183c212b4a6641e18b0e12c422f94a10a3104666ab83eb07ae1f3c20f8305089a0d2415686870232) (ReplayFast.packedGroup 6 0x2fc66a580148f8f25ec64d8bf10f8e0fc4a5e47c793c635ec1c3873108b600740138701144632dc4ad87c72e2132de1c3845b08be117439a949f0c4e28bc50b8cb7149135ee4f186871af2290c22d89a704223f6a6bcc46108b635e25f8c97b0d0e118422d8d7717e235e637f85dc9aef12b40148c9929792fc664d8a43137e12b401489e30df24344109886111be09fc19c8a490b2e2fc42e24c9b92f61a1c25680290f1a1bf43c3874b07ee0a0a4bdc2f90d0e00544b48c9b1aee25dc4b887c10f7625e44bd86fd0e8a1e1a6bbc2f912d235dc00a4c9b85f225a400a8c9b12ee35de3e1897099370be44b48c9b0d0e0054230845f0e3625c43dd897b1adf010c3bc870299370054255845b003a117c01389790ad21efc4bb86b702261c04084850092c31c1c28042f9895a00a400e82f9060a112c64d82f9060a0a8c22542f985f2116c00a84ab003a009c178844b1aee5c541c0837712c254cc1eb83ed02ca0424484897912ee1ec408c897a92c335dcb8a837707020d2c34382f905e2112c02180151ade26f44b089bf0f7a26da4b0c46108b6007422f802707de1de44b081091ca535de17c82f1089600546bb83ed139f04646b342f9895a00a41c1971505f20e0cb8a84ad0052273c2264d6f88b635ba6bbc4ad2b4935beb898e7a85e30bec256802905e1309e230845d184d35ae4d38a1714865dc44f14d69802a12b4014827f05065c5434683db0706359a516ca2d1cbd359e6b38d69147a1ec451c4d698f6e1ef45284d67949a293c3d98a369acb281c5f7cbef14090ce6230845d0d16436212ec6a71fdd095e12e833904ad355eb36820d041e27726aacd5514a21eec51c4d558f821ed451e4d518226278a5aecb5d1a9729343e18a389a1f0fccb114cb788f24152394c3750e51324652787b514991a1e3538686991f10ac8a04c31887a11048014c2987b60fb41414bef8f7a27fa5aec7bf0f8228da579d3d305cd1a1e343845b20b9273e20c82848d0f1aac230845d0c062d743438af30cd6199c4e78bef0c261844509916b1335273e230845b08ba291c52089bd0bf245ac34589a5139e083c16c8fc4984f1a242fc4bef8cce010c00a846108ba28fc38f85f90bfa1a2464a834706a6291422387b914012bce3438b5d0c06118422e8af317de1a5c2fc4c258c2a185c5204bef948e185c5094af38d0e2d7430186ab002a2fbc5238af31492268c3d8837f2316292a5f7c46108ba2fbc2fc4c1988c2117451f916b13412fbe230845d22d61a244d289a70f6226a2343c60308c2117434385fd068e1cd24efc9a70f6a26a2343c603120e1c6c0218b5d08b6277c343866b228e1bf464a89bb13461f4c1068bef14051a1e3018b5d002a29243438a4b0f6a44c4501468796ba29242568c1914061a1c08c866e983300543e08a34982b1c745fac74523d92fce502860514012d7e1b18b5e97e3290c3038a1696bb2d745f88bdd97ba2fd45084bdd8c0e2f725f8d12d16ba2fc4304860f14212fc64d0860713352fbe1dc8fce96bb2d743018bb30cce00545f489a7134a1ef44cf4be98c1a183c50a4b5d8d2e0cdc33485e10d56116c22e8b5d17de2fc45f4828b1fb217947f04bf18d56180c05f826497df116c22e90130bca40225aecb5d13612fa622d845d1d26179474f4bb388c2116c5d94bdd8c0a2852579caf314912d764de860b13752bce52387bf14052b1e0d7933c90c712b425583832d92112230fc9db0f76279200ac01508b6187c57986ab20e1005622d80150c3e3a845638e2515e641c45ae90270d4e1a5c837890520e5187e57990af0d4e2bcc00a861f1d8e444456380150c3e376c01a8ec315e63b1c5ae95ef0d2e3b2230fc45d158e423c5798b5d09562f748138be90c3e2fbc72492510fe2581c3fe94472175187e30f886313612fbe563931300862d7430f8bef2f1e384464a89050d2e371a5f7d313007616b423488930ff247447084be9958e2f748138b5d1c8a4b9c7f74bdd88ba2b1c8478af316ba118435186ab0bf2432465b90c6963b06fc99e4af3963a116c8318ac708ba4a04b0b4ac788ba41fc06184ad0c3e00a41418b1d08b6418c563803b07323ee499f80bb1e652b1e43190270c3e413422596b08c3f005475a8c1515e61174940861f17ba2fbc5f48bf11c86323c6488ac7035e0a1c5799487100220cc3ff888d003a009ca3784d5183238ec0c392d70b1e37cc5f981f29833118422f87792b5d2fc630f8b5d050e2bcca4387ff0fe600ec00e80270922319ca59946f026213546548f7e97df2d745ee8af3050e2fbc5f8946f017613547018bef16ba0a1c57994870ffe1fcc01d861f003a009c63394b31e9e2fce0988ca897e3124405d8e0297df2fbc5ee80bb15e60a1ca4387ff111a1354a69845d25012fbe0b68bef17e22fcc25585650c3e12ac1fb8562982b02ec5ee4bf396ba2f745798f8518ce02ec71d4bf1802a116c2a181a92e1225b25f7c01d004e187c6548af300760a1ca4387ff0fe62d7409894b317ba02ec71b4be983962b1a5eec45d20fe3ccc1438af3290e1fec878803b0c3e4cfc9d881af1f722b1e2558ac697af01749874bb38dfe176a30fc61f05fa409a30fcb5d209a0a1c00a845b05ae112c30f8ea1087227ec248848f1bb63b0c05d869b1c9e3b2415d952e8c3f0b5c2258b5d209a0a1c22d8bb30872)) (q (ReplayFast.packedGroup 6 0xefe2328a3285f30aa408981690f36095c1e180150f8210bc5888f651f020fec107801508c2117c6aa90110dfe28cc2dd8f5885570aa408981690f36095c1e18b1102d21e6c217820f002a11747b88f6508023d641558de90882030c7ae42ab89224b9c7ae82ab014e3e0a154c2a902260bde5ae801485d7116c22f870f0a050aa60b484ab0ace00543e0825701d7276c0758a1a84af116c27e420f802a116c343820f02d20bac12b861f05520efc3cd905f05f229443b08f6909fa0bda17cc2eb002a0efc2b4845b041e05a4154879b0c3e0be43da89e307761a344ad80e51ec20fec1cc84e48d1b1a1c175801504ae0efc2b48d791486187c4f182a9041e116c35b8a23196e03ac4ef82111ea915a6107816905d60efc154879b0c3e0be4343801508b6281c4ea905f0ec23da407280eb129e1adc4fe454d9aaa282450387b313fd0efe1df82a98c3e0bac1078169003a009c15442578c3e0bac1078169003a009c12b82a982221adc084425785f2153415489d5140e0bac10781690d0e0054230845b08be1e6c62083fb20221c044fe855104ad1536175820f02d21a1c25586fd0e8a30543c383432c990aa6175820f02d21a1c255845b003a009c30f868d0d6e15a408882a9041e05a400e861f004e0bac34686b7022212ac2b4845b13c6288c0758f690a9a28e2346c68d041e05a4175861f003a009c084879b0d0e116c154c2a920bd1e6e255845b08be15a438085008553005410783c30c3e05a417c868708b640e42008e5305521104806468d841e07a44ad461f82260baa1fac61f249d0bae17c83f5002a0bac6b243f5802a2d74175c2eb0d1a0be400a83110e1230541fa83110e12305430f468d841e05a417c8015003a009c1df81110e0e1a3430f871d0e8a010c8f6468d88b627fc3db8d5b1abe2fd450446058e0e116c22f84fa87eb28243db89fe877f116c22f8961077e1a1c3c6820f02d2116c00e83f50d0e1e3410781690956009ca1144e588b605a400e83f5aa1628b21dfc20f02d252b217bca2501d62792175c20f05f2005450281690956116c00e80270c3e28dc38e8745008647b438387090aca044451089e10a9a095e0758f68841f083c4bd825705d652f40d18b4c85d7095c175897b0d0e00541df82f70e12457430f43bf895a00a464842f7802a2d74175425785d6005412b8b5d002a0bac12b820f0c3e1c741fa846108b6117c0218779077e1f0c4f086050422084c27289bd05ee30c2302c45b087a3f3a1dfc043002a187c38e874523da1b9c8ca89db146e27241df899f0422184c16e8e8a877f1a1c22d905f002a118422e916d146a18141df86a30d36583c21d900e877f46542568029077e1094142461f8c3e28f43dc8a368c3f1f0c3dd8a4e89cb267c3e189a484af0bac343801504ae1bf4272861f0e06461c4cf87bb1351187e38d820f08c2117c3bc834321d5139612b86fd12f6083c1fa85ad05d61a1c00a845b09ca1b74689878907ee355a272c6fd0e36118422d845f0ef247b4381874b0c3e08447e783a713de1eec4fc425787ea16b4175801504ae278c1b186f9142e13944d38d6b042218543118a49044a165c2e288e30fd62134191843b04a9139610784ab0ac61c048c3425787ea0bac107897b0d0e0054255845b0f82139482f86530ec6158c4ed82570c06565a12bc6f108b6114422e82111fb23f3c5af81a3033a06944308f551f16599473588df1096110404a80cb013e171412b87fb0b365252272c2eb002a1f04896899e87eb0bac1078687002a13941fa462b8c56051a272c46108b61394aee84e794661f0c52044e588c2117c38d8d7914661eec6b78a4487eb0bac00a83f514861f0451943f5841e1a1c255846108b60fd42ee42eb841e1a1c255846108b60bac2ee870507eb1c2c2b142eb841e150c4bd82f9002a118422d845f08ba2804021868d140e15844ff89fd0dee0bac4cb916d10ca280c5028bf30f6e282438e87790f36275462e891709ca22cc273831f206d0bae17c8a010d1a281c343845b20be010c107897b08c2117c17583f707ea1de46ab8d1485d70be44bd820f0d1a281c2b089fd0dee27fc2a1879b13aa08441758a050c261f1a175c45b05f21a34503897b13fe1e6c4ea82111f9e1a1c25680290dfa1e243a589e7173a0a1417590d28f370be434380150e1252f43c48a050e8a1edc504468d85f200543cd8bee885310a4346954e8f370be4343845b20be00543b1820f12f61e6c89689968f371e6c22d8fcf297a08444ea479b88b6417c32989af095a00a40d181a507c635dc7aa8e6b27b6200c42b82fd1f8a1e6c17243f587ea0fc45038653135d1f1e2728c5c841f25ec3e384ad05f2083c5f88a06841f0be4343801508b6083c0a38a011a461d8482f420f88b600543438c9b18820be46be8d79140218bc4cb8211041e32626bec2f91af72fbc00a4d778ca6084464cc9af07e22752648c3f119311f1e4bd87c71922116c00a86871aee0bf48064d778882005264dcfdf0ec23f72648c4ad0052324464d83870c5e573c13f4c9b8d0e35e400a845b20be1d847ee8c9b1aee194c6ab89a09937116c7ee86871af226440898d56992300543df8759095a00a464d8c908f8f12b43e3897b17e31a1c3c683f700522f823e3c7c717e1326e64d827e9a971c342ee4c9b895a00a4b8d87510505) (q (ReplayFast.packedGroup 6 0x285c17883a5077a52f44eb42f18f7600543e88a1705e224cc46c873900520074011802721be282c0f681e703de25ac4c08951071204848c442f188161e6c2b6856f13022674506425784ae0bc419d841f0f96441c4a8801d004e010c08c8c1513621c1c38287091416043c50889d701d2084c7ab433b84ae283c50c87d5002a1edcaae8a1484af285c08a87cf142e04543d78a0f095600740118a190e72095c4cd899f0b0a28342b7833b14261f5c50a8be90dd20c143918915125e260c5cd955718da27144c0840313d245343678b530162111404783d71ff10cee4cf8a17022a1f5c50c8a0f141a15bc50b8739022a1ebc50a83730672087c4e28915082a1e7212bca1714320454507823b0fae095c4cf8a150dd204543d78a0d0ade1e6449a89191176087c39194bf13260cec5ee89d712a251ccaa6810314151e6639c81150f5e260c5cd8799138a260433882ec9737105c2ba9556969b04543d786e92f1a24d24e3c669138d177638285dc964f2884552ca1508ca29024abc95108ca255a528cc15068654e24d6c3b91359293e28194bf0e261bb44ec45dd88c2116c2ee4a3184de2722516c6fd1829140e07f850294571f54a4c45038e0e140a512c7071829140e22d845f0ac2140a075c0eb12e1177633385dc8c1b402cabc902284b70dcc112860d1736096a504cfef1fe617947f149f98ada15bc4ce8a2a93cb151c43649df8b7616fc81949cf8ca24e5a4e6c3e313e107664d581d91379271e230845b1a9526ce230845f06225a324a4c949175d26a6824900728f62e9a4cfc4ab08be117428a8519025a16224cec45f08ba04b428e499386ea1c4a4c8c6f50dd227824c4cbdd1832284c3088a46930719dca0c43ad8d5a045a1c7c73f080a0eb41c7497b88be1174907496794862804520959513b9045e08b8115140d0c2e08a830b14a1258609092388ae315c4518495d8ca217724a4c3bd075a274a4a2c405075a110a343c03d0d0d218e25794008c3f0a6c30f486182da2a92414c03529651fae22f8b268fbf0dac634436786ce45ba1e0c3c117bd1f4e29793ca889300dc22447298c221ca23e3c03b08d11e6e3d9978a8ebf01248c942ed85da5c2a3abc6fd0fa510a62678c78822b1d6408a42ef85de10a2348c30f0fbd1a36018882882e700dc0b94687852a439230fc0372c2115a622990d68aa300c4adc44498536584a223c4b92bc90fee01991f2877f05ac90143b3851a4b321b0c1891a7104561b083050766005408a8d6706c212b4014844b1ad24e7414143b386c2005408a89ce86670594a9e42fb8c221ca403e915a84cf355c4d08993042626420eec36503b905161df8a1a822b0d841858145152e04520a2c3610706051413382f900861c6c1b0830b041e12b425583c313ca1c04199875684cf0d84b8a84ad0052107c8c59655089105161b083832e2a0be4185820f028a135423283c31396107c8c5830104ce112417d89a1147e0e944dc83650c1e07720a2c36107065c5417c830b041e051435b83c3143a271c20f918b0602099c22482fb133a287c1d289b306ca18240ee414586c20e0cb8a80430e360c2c1fd8b95028a47b41d9860310c625744a48945074a462c1b281dd05f6251a1fdc2f90e020fec50e43b386ce0d841c1971505f2010c38d830b172a05148f686030c46218c1d28447076629144e5918b03ba0bec4dc4447acf626a21d9c36700fa259c111822513990d861858117041e118422f8a090aa227542b482f904ce111c5008a03129e0d9c30f84650c0e27f43809011230e279c4cb83b3044a0d8230fc11713f515a608b8d7a8aa3045c0898d7a8a9b116c00e845d20823ea4b4d851a888f0be4500820f0d6e27f423289fa87ab10641bb83d5088d1396b8d827e86670ddc20c83d508910c2e00a830b0f26359a185c2f90666290c1858383041e285c23296cb14450cce17c80150f6628cc00a87b306160e0c19996cb14350fee4a9801d004644b44ce808f042201f47054333802a1ecc1078465141d0c2e3c9854d0029045e00a842f022e1e4c2a642f7944611945214117802a045c5ae41238c3a309a08bc2f9022e29441338a491486083c230845f05ee18bc4d38a1708ca288c3809011024627da17bc117142e241c521820f08ca288c38091871ad5099e3118c2682471adc4ad836d00fa35443048225074e259a08bc01508c211743e0812305ee045c4b88d550d225c6c17c8a350d921d44519918713de267c13383ad06d608943048a0f07f61adc4aa807d12ce276c1be81070665045e17b830b022d0f0e50c8a4508ca2892185c0150f8211746aa89c92f2a289c89680151aaa267c133836b04460b7430186230c5228d45198a0f07f611e435b85eb12aa23ac4269564822f0bdc00a87c11aaa27244c3912d133e045c133c26705f228ca08bc2dd002a3554230845f0c06188c51a8a0f0e2e0fec35b870112aa404408b807d13de0c2c6974267933e241c61389db04ce28d217cc62917650aae4e58465138d0aa64c484651305095e230845d142645b44cd4123802a048c5ae8169003a009c12b86b70226044212bc169003a009cb93412385ee0aa415582f90c06044c0b4879b04ae0f0c00a842f0c4618bc31481230ec21d7c2a889d9143e267450e83632ac2165c10895d110c1048e7b281231cad0fee1078a1b0c52) (ReplayFast.packedGroup 6 0x96c05a8043020e139c07e80e7020605141bd8a2106de1ba4389891510e60e3c0a1875106610dee05a8aa50dda0dbc3898915122e21cc46c838f21be050c39b833187be0e8c0f382a8828727ac23289f08207116c22f870f0885039e08382f1095602d4021810709ce00543e4856701fa096c38e836f0dd2095c392891711b2040c0a1870f01ce0baa0a1c0430e3a118422f86e50e6e0cc2073c01d004e042c58881ed1eea25540738a1a82071ba42558567016a118422f837b02060bac0ef82a9162204843b78737208651e40a142eb92da11944b940fd84b602d4021810709ce00543e4871d0956117c09189b30e6e1e7c3a880fd0ace0bc41b786e90662433c1d4821f122e236486f876f0a9e25b4081c10305d50ea6374836f004e12ac0b28737146a27bc4b88a270c16101423c8725122a21cc498854c86630cc44aa81e912e10cc6374836f043e245c46c876f0a9e07bc4a142f1946e07b44bb40fd820e1c3412d80eb05e20ea407e83312a9a0fc44d282df13790ea651b836983de2562178c71d13661cdc38680b50086139c230845b06de1ba4389891711b225743b6425b816a010c08384e7002a1f24075871d149a28e41b7821f122a247448b88731142217412d81231492182c1b483a913ee079c0f7898d12b610ac4bd8a2f08f20eac4f189b30e6e1e7c17843ab85ae323464b80df2a12269c1248498875300543e482d70e3a118422f8751202226cc373870b13c6288c64b836701be256ca8489a705be0b744df826f13a10da63e482d70e3a0e941b489f70ea226cc4f183b9077626fc395897886d30e9c1d489c713c5096e05a804309ce00543e48a4d14720dbc10f891710ba2454439871d08c2116c22f825714861194511825b13c61c3c80886e513ee1cdc3cf87a105e20eac221897885e310141c8814903ce07bc4c6965d12b5096e00a87c905ae10e46468c970422037c4d381ef2a12256a083c043016a041c5038a250a060ed2083c9ff016a281407587590dd21ef412d8a0104ae1194a0e89fd122a245c42e88d906d2279c17883b7020d0da64728a0108ca27f43de86e9127e1184228845f08ba404438789d506d24b744d7826f13860f2464682110b7e265c174876d0ee245b4429873b140627941138679282d0f264ea8115074a0f2435489af12d2028416b82ae84b727fc3de86e90eb20b5c38e846108be048c501860b0e46245c42e88d90dde1d4480889b30e1627544fe83690a962e644b4825b074a0f1c39589ae84b70b5c6468771051a19444d783e321a503ae021871d016a12ac230845b08be117407589ff140a10240918a030c16140c08b8a070f5e1ba4391891711b21bbc3a8901113661c2c4ea89fd0ac60da42a58b9912d21e643b88651028e18ac3578997202e124412d4799874a0f1c4d782fd0e5719a486946ef940e1ba408b87af13ce1bbc08389c70751041e39f90df2ae627f42a1854f05d6041c4b446ef93ce1cfc4ea8949139e27544f3846108b62f2495289fc881303ac05a8a050086280412b846513fa289408b87af0d3e507448b88d90dde010c23289fd144a045c3d7941d122e236442e84088ddf010c51281170f5e281c50286eb13fe118422f870f2022279cab489af05fa0edcab990050a9e0fc44b443b78e1e116c22f83b70887041c28044098086289408b87af140e27fc255845d13aa0da496e89af05fa0bc43a884250f5a10241d283c9246625a40ab897f0b0e079435d894e88130da496e89af191a40142df83e30ee2153c4b442f193aa279c4a4873f191a16fc9cb40eb808602d4230845f09ce00543e4872b146e28e41b786e901d6095c519872508ca245c48f8a1b10ba22144a289ef20221c3c4ed83bd25ba22f451889b681d728dc00a87c914721ba41b780430e3a048c51a860b05e21c9450d8917123e2174442894513de1d4421289b313b60ef4ab0940d088622f4075895508122724377898684af180c30b82568e5702d402184e703ce07b400a86ad08ba58b405d80bf0d663c0c73f901500ba12dc01d933c89cf2d7460a8a250e0a139c2328a1b0f862882281c70518290bc651b836f08c2117c512870b16ba28e480886e913de1c94441894484af309c4c4421f802a1f2495f821f0e56290c3058123149102d6507825713f602d41788a150f86005427485030f92285c4fd8a1506de1f0c2568029003a008c01381ed03ce25ac4c0842b0242087c48f8885128a27a43a886c182ae0e8c0e983e3016209fa274c9fb141e0bc450a87c3002a0dbc014801d0046009c3ec81ed03ce07bc4b5898112a21b0420989d7149e27a4441888685e327ec09f82f1143104fe021813e816b010c12b833b016a04fe3e68a2d022d02d612b833b13f6283c50a87c306de00543e48a170a0602d410f891510e600a400e8023004e07b40f3896b130203fc090813f13360b7c16e89b1138a09bc1c789e8816b285450b86e913f60dbc50787c3095600a400e8023004e282c2b1854b1e76245c45988d903da079c21c896b1302437cab9842b024213a44f480df02ae02d40a0450393f6140c507433b93f6283c50c87bb002a0bc450a87d908720cec281c1ef12a10cee5078a190052007401180270676282c28181ed12d50cee1b787bb0052007401180271e7607b448a896b03ce2604209976513d10bc63dd80150fa2)))) (q (q (ReplayFast.packedGroup 6 0xc4c3a581d883c312ac22f802708ba059458485890a3a03f4822818102de3d320ecc71b0dfa47b20e9c3ed293105265ce89e7135a274a091c3f721a5040e0a28103076904561858015016a0f0c0a287bb076a0fbca5341038f760f0a014c0e100521aa41bd40eb9c1612447f140e1805203842ee830a8053038407581030292040c0ec80bf0176030c05a811501d6038422d801d08be009c22e869f0d5a1aa4014821f0246267c30284fd09f603f43ec8cab083a258422281952629048e00e845f004611740ea80fd0d7614740478349255100a6354869f017612b42558029003a008c22e85850b121aec096808f05da048c0e984230509048e05f80c3095a00a413f95e70509040e0ec80bf0176030c05a811501c212ac22e81230d3e1ab435481e10206087e84390c1217e40bc79c8ebf0526082e15d803b2631078635486ad0d3e02fc05d80c308ba0784846908b20363a9c79082932ef243cca4341e1818602ec05f86ad0d52116c22e8e9b2042429c01d94cf0ff643c479681bf2761048e070804303b2030c00a812307ea0d2c1ab844c83b30764070804303c200541fa83050416048c38f834b06b60984318412381c200541fa830b08c2117c091420b816a1174b1641e1816a1174356962c83b302d407580e108ba58b435681498c0a0c2a091c77908950456230845d0c0630945ee8989183245ac30889a481fb03f451e8571131d03f607e89870ade261207ec5730aea289a075c0b501c20f0c07580fd164e0454308846506161acc17b86e90e721ebc230845d0d5a05143ec85f9283a287c48a891711ca24bc46c8c6b0f360aac15494eb0d9e11141d2961b0ed9045605a80fd05ee038418584ab08ba28743568563028a152cb1841078956040e4cf858481fb03f400a87d501c202d40a284ab133e161405a83b5095a00a40f781ed03ce039c17582a90826453414240fd81c20f0c59380b50f6e0512075c0e101d61a7c18540eb816a03841e18b27095a00a407583b5060a1f54614844a81d71ee434f801481cf255c4a940e1816a010c07087cf060a045407381230a062924526860b01d6278c1bb918a81d71f3c0218503023212b401480eb0ea21392075c1190f9e04544df8b8b060245644d340e781c21f3c08a8305083e441c08c80b501ce26fc4ad8a4d14860dd439486eb122e217407589e32ad60e9422540eb82321f3c18284ad00520f5414140e781c204642568029232a09fa070c10701c210e407540e184b602d4021810709ce00543e480eb01ce264407082f106de040c4b889db01fa2c440a481d9122e1c4a0ecc4ab10ba23645af83250eda16fc06f8a330e165cfa0a4cb1100861c74230845f0e6e1b9438582570306325a07ec36f297e2e5c48b885d11b203f2081c10701ce038408181ed12c9040e05a8043020e139c075825b01ce0384178836f043e245c42e84ab002a1f244c882d716be0c9406f81030a9e152c4b6973f0e1607840f795091285040e10f891711b2264400a87c900861c74230845b08be1dbc3b887370e761944372814309aa0cc438840fd96be1dbc3b8873b0285038612d80e7132202d4021810709ce03ac16b871d01fa038451b89e1020627d43a88425095a00a40f781e712b2262c09086c08207101439f8103148205240ec876d2ae655a42df8543137a2d7c050885b10e65a7c1c841d99256217c5af81ef04222564a8489a4829303fc1b44103802a010c230845b08be040a070c25b01ce264405a8043020e139c1b7871301fa02d4021810709ce005438e846108b6117c07081038e16040c37240e1922e236448e88df020e03f426a825b01ce264405a804309ce00543e480eb04ae0ea41d580e113ba05243b686bd0e7e170c4e982ef04ce26ac16d89c1234e0bb410541498a862454439875d0b7e194c0ec80a105de274c202839103de05248c7894a85df1d441f183a30417079c4be40e18a8e150c48b88d910ba2454439836f05ae2d7c19280df01c24c9c68b88890416194414689b9071e02844e682ae8417250400a87c9095a1184228845d0eda1cec39f886913e20edc33789b904ce0b6c8b689cb147e0bbc23b80b71d51038648b885d06de0c9406f8b5f0082236400a87c908c2114422e877321a216fc105876d0d7e1cec39f83b9076e24f44ca916d13e60cfc23c847708f627b445786bb0fd203844a6433f922a22dc472845d0bd60cfc0f7850b129a1aec4f643b9841616fc02084ad08c21174337826722da26ec1dc86ad21150ee649d845108ba11e423b847b136a21bc3f186bb01c2251a1dbc0a107c606b21d5c8d910ba05a400a8a3313b643445af89b70b7e02843b6873f0e7a27bc27583e31d210ea646c885d1322010c27380150f921dbc3b895730e6e1cec0a1896716be194c4e981d907c60e8c4be81e713b5050e9d991331a9903f612d80e7132202d4021810709ce00543e4846108be03f423283a90e2205145528be52022152c10f932502850ea605a8043020e139c12d80e701fa048c1d480150f9212ac2b1801507561ab42558563212d0eae05a845d2c5d0ea62a584df146e276c51a860b192d0dee22d833081fb264405a804309ce00543e4871d08b628844ec836f0e26245c42e88d916be03f435483318d5a051a081d4530d4a146a07ec99108c2117c3888a1d0dca16fc39b876c81cf) (ReplayFast.packedGroup 6 0x1f665738ae30f6e2b823ebd243187a2e02215c42b041d1f56a6c8b0516522c923e8cc39180e30dc3da8c04885f1c8467143c1a9ca05821d7c42f174a0f045f383af17d910be2178be317491f3e0c1833e8f9b04d4029934a8f931f245b147cb957642923e4cb830f6a2e123d4c05302f51e863b28361087a06bcb4083ce862f06fc0c283168f3f014c011479d8496351a3cdc171036612ec2c795530f3320c4417882321e251623b9c4f319611dc6022802a8edf0a2481f4445868e111219fcd17118e0cfa3b6c4df11691d7e3ad8ef1051e3bba079c31f031603ca3adc29505164012386c70d1ba903ce5bf80f2862f16446964311862e0c441a883432d391d5e2c9875b0aad1d460c894ee8727091c16e8837079a0f4c43b873f07251d1e26d84e311b51cde220859303e91cae01b817f25a64d0a394c48f1b4d1c4638888028e1b1c341258dcc8057035c0154725a32e561c31f85d317b613fa391d39306e51c4642b8d4683c3078482f470dadb2399a381c035251e11a2377d2db234508de11b86008ddb061c0bf8f828dd7061c0c2905284a3094421f82e882fb149c0be46418a5e19022e1c6430b851ba626785148d9f191415294da85a710ac169414f829e4ec235fcfb3213e1afc82346c18e32120a35fc53b09cd1af627381ac8d773eccb2d90468d5f0c7c0c580f08d4b596c7e94667a38e3d9a324d1d30c5759c40b346138ff650b2305c7fb2345181629b926f232d17ae06e8166896347ac25845dd8a5e473490a43cb806a0f2a2ecc03d031e0a2418f8b7f05120c7c94945d587ce317a2e3c51f06e5170e29c83728b0314ecb414573826a39522b8c53506f9158632282a519fd153e09a8ed68a9b14d41db45478a5e47341d486490342349c9fe451d90464e7a28dc64b0751142e27784f7240d14162258bf70a071184813843d200913ee789931b1e5913a614b8769031249ea273c29d073253ca272ca5d02cd12c61da9044895b003c94844ab8b12510c2c244a3826a4fca242d175057650ea23dc1351ee911e60c48d2a88ef00d40208e0a88c310e481e445fadba06cc22ed34706c1116e1c694e888a31d7c9469222888702549ee44258e3e1c6c3184415a4b60eda00ac0150b8d103600a8bc4881300546824405802a34fa1fac01519e90fc600a840c87d7005464043d5802a2e22097c015025d0f2600a8bba823f005408f43c3802a12121dec01526710eee00a930281f3005407c43b9802a4dca1dbc01523bd0ed600a932e875b00548d743ab802a1d1a1d4c01528150e8e00a938a872300549a8438f802a20f21bec01522190dee00a919886eb00542824373802a12c207bc01501ed00ae00a802a86df0054b60436989e6174423940138026128c4218218867f137c2aa433baeea0a0a117c283084e08ba187c5b904960c3a19cc04111d905d60ba8bea86630644931430f8cba00141de82e8861b1ef45bb430b8c8a0a12180c30d061e1f6a05cce2301723c4a17fd297232d05ee0e184bb02f64cf217cd01d01823aaa17bcb351676119459b41dfad5a079c0f181df14c50bc6385922485df594c8df91972b0e188489e975685db149c48d412b83424fec29a812a85d700d4235412b802a035c02481610e82076c939812a81eb18d468840f181ea000c07842db80ba12dc9558003267d0aaeb6996fa855332acb2f81da84cf00549ce96c12291096e3d790ea846f005411882370055095e17f8c88841f005492597530f510526718824b1c1505160eb83e8827f14bc56c4123a32e0f74ac34117802a12c490491cd2749041e1cc828481fb160492540e789125bbc24340b595ae4932046c24d1f8d00a62198866804f0a5c6244015802a083c230845b08ba00a430186a90d3e17e404680270476051c4c4408d802a083c3eb813f0052180c230845d0d3e17e405a86a91af2023422d8107133e418482d905501fa17940a44027804e00a4073861717d2291a073c9a50c16268a013c0290c06005410787af08ba266c50a8be906e6184c5098a110672309ca7d89c5143219c434a8415004e285c5a6940e816b0cec2744029802a083c22d86ad20b9008e0c38b1c803b42840df8f2e802b0074011812304ae005405a83b503de051200ac015224e00a2046ca450c0e292a011c01500520074893801d002a117405a825701ce0234b16401d803a005600a81230759007600a8123022e00a409f82570956118400e802308ba1aa434f80b50bf2267cb168585011e17641e181452bee11744d08a29147e11e42b7860f210d095e12b86290051095e5d98028843f0fac86a4123860a048c534802883c344dc7bd4123802a0c2c3eb8028822b0d2490b41039c66038609a8f7a802b0054014402788c2116c2ea4015aaba1bf452887d1002a009c37e871b08c2117c39883430ef2181417c81030169009e3e880e11af2009a075cf4902de3d8a013c45d0dfa1cc41c38113231a03843c68115003a008c0138123016a023c13380ea804f116c00e845f004e042428094ac822b04543e890ea83b3163c755414993f228d208ac0bd01c21c0c0ec845b003a009c1a4834506fa0e243e8878d022a158408481e116120bf44968149160d045607087030f1a52b417c811481c31aa4070845d0e36076405a86a7008619ac33388650eae241c64a826702923f442478fee83b3)) (q (ReplayFast.packedGroup 6 0xf2c74a4305a34a050418283030d6637447578e6f1d62395475a824d0b7204d453e8a7514f6448c3e18a808117030c726808b0d4e022c73f82bb108e327c6518e6f1d623a8c31a805d090a18843408e8d2b0e465c2e8879309da1724372920724b61de48dc4847857612f4b2991bf0c3a1ab467885e10bda211c4fa8ec714263b04bbc938517a9284e25e8ca705760ea428793a50c6619fc9c489031cca21640ce9527209127d631a828d0cfe23f448188f110b23534a128ea0908f0aec25e8e730c6a19fc509890310b2204491593ab108e39a2310c28d0c6a0aec87a9461101211044788d4d0d5a3a82045c08b1c99147656b9586811719c47578e7f1cde092c0008eb10c8a022c7519653237e36eca5094ff1d5a14d431097791cc20114404851d1ca9022e15d9175101e215c17384410d523ad2000c24b051a27d4000808a942b594c8df94ff0c41284e7398e5d0c6a4e224fac24b05760a344fa43eba49a0fac286461da32e18748df4a119ba23a542488ea2941f17b44984a05940a161a506d12f0096039c237870b29fe13b409785172dda0ea2310cdbb07850f268df91a5232e18842cf83c92ead27d604582e3001627d44294a0ba49a13bc08b4a07a25e039c025846f0f475cd43d14a05991e1612501c0c320392806a7f877093ff1fec9fb49fd851638347c849fb83664cf24fccfdb189a41724fbc29709be063c4d249f5907625524f9d1eb20950cfe26f833e93e351c473c4993852e264a43cd1e32469123643c8c6c8793011ca7f83c92aea0d1c2fd91be87931234968834707911016385840493df0744166917a81ff013407f846e92af5b647f789571e5927b67ce8f6712d64d124f5c1351ef917be2f7929f28ca145a459c4391165263657e81b3131927a61458e0e80df0a9c03749e7a3d637ea4f2c2a50ac2005464992d080df1914010806f05064cb4ac549e38c8a5cf24f0d28503e11c5672a84df1d551a0e38a87170d052776b0d865c93b73d5c9c08f8e93b30f2c7f949cd8096523432282a7139a0df495c947d0675275e276827b99e230ec13d49d58a5a37e24e9c1351ead207e40f80f093a3081468749cfa39a2b5a269cad7074611bc236801909a649ba093d1c31c1a0b1409341db85320a6c7ea4127824e076a4e6c04b26520a9c322837d25724aea4e5c6cb229d272631685170a7a05824e3ce31189a382a4e2c1b305d926c667889bc8ea71d4c4d849bd8ba626f24e1c4f10a2d270636c929a937f081413f40d989e203624ded30b0e4526ee09a8f6e9373429c1268ff086630a6c19842f1a25e1724610929f177a0e8c17849b78a760df24dac5212e8d26ce32296fa93631d541b949afad660a9432286cf07320a0c0128203040a0b546c28357068a109cb058781228a19ba4d6d5b123224eaa4d5c04126c50cfe065803f0a4e05c419f8d172546079489f49a7a4920aec47c8859245526963b485bf2766269444884a525912696a1b93b293475e0cb29499b8312163c4cd49a1883210746a9499f8a7634824cec24b0b7251a24cdc1bf156e5de24cbd1b3094a0cc24cac05b12c9264e2df961c83170c7c0c580ec93230a4c8bf498f8526016c04d498da1e64eaa4c5d1332ba5096698a82590215016e401805b0ff50ce624783389313446ca9249878b724a9a4c2d4cb1a2d260e12580048edb16dc3b6498181964acc0f280ee92ff114ca148527100a221a4bec5b7120d134622a84d092a7561c8cb85d312a613fa4bdc0392af525e688d82e092ef4f2404e4973a40243e24a0c29912824ef24b8ce1312db04d47ad496b826a3d9a4b4c02f1c11016e42b890121e2016a4b3d44d1f39259614993da82f340dc0bc87fb24c9258625d852d02de1e64aa841438c6a050a1d6c351069e01c41d6495da87a231c96b492b890e5194495495b82d64c5a48bc453122e5de2056c8090159134648b917482cb133c268816492b312ec3cfc02f0f3d0c3e148830e8dab1b1c36a4957851a543a4aac24b0b725ce2386d6d90e19254e2649652877f04d41df41098c5a042408843318322539c19849518d9a5cea4a7c1bf1a85253629081870b1e13aa4a5d75f021d252621c9150928f060452d4109a27a04224a2c02f2989250e09a8cba9283003c3f0493f8366554249ec2b72a06440a49dc29304964eba498c4f709de0fd2495c62d25a91e8e22782f0882f13b4903427ba40e4bf202dc2930c6a0aec25e8bcb0f4609ec8669175275654ac33f822518c2016c20b92ce923b53fc1e14919a756245e4088886920f00ec14995b3299d23b625e937e91bf580c8a98afc91b35ddc3d2874f06e522f6b0580250db522ee18b8185280922de6a0911b18c522ce147923f290d0c5618a91ce90df1d9443747ad8f5a556c10e47ab9a1657b23abc5250ead1d4614787508f37149c3cd46058a72181208bc52f022d1b6e36d88b285e31c84178433b895e0cea1e3d6b70f5507761e381dc8ad302442b444d38a6e134a455c3ed14550d9e37d8366878b10041e247198e3222aa3bac0430ee922d61478d0c8bab175491948b38da25d723d5d5bf0f550056b598014910f024c5914885975646fa441c191158521deb0d91bc90e71b3428c486f83224b02432c7b717f11ee660d8bf70f72056242fcc1f183a1ec460d4843806a00fc01d8dc8907b490c3d987bd1721) (q (ReplayFast.packedGroup 6 0x17dc288851706be14f43a04109834601148df96530e3e17cc084850d0a1e010c3bc410983460424b82832b082904ee0be88c3127d0356022813b01aa4c5467c427384e63522197c1112d2a0cba0f4ca6f167207a455e495592aa378a521d74d2b0d290692697610a1917be2f783a8939311043b094e08bdf1a148df41658bde4a7c06d81651df227224e7cbbd1a0d24ae025912f19e211bc4a8870b252a47fcbb9859f0326273c867892a87bb012c89783dd08dd28fe0268471275a11ba51ec8ff206128e6a0a8884946f0e3c29d839902ce04a48cd4a35809a0aa2519d1152a5928060328a00946347a4bbc45a7854a19148df86a70b4e1086ac5842129f108be32282a507321b3c1178cfa945f0a445424a2d8a42245a1eac16914150186030877081db05fc01b82bb097a0a4c4b28cbf07aa1ffc0048683103603b41848994940f012cac6912f140e11bc2e986e309fd28ae3709294945304fcb414903809a563247ed58709e2465c026958d237e0bbc67886d70efd0f5647e890312021ff442c943127ae0272031c0d7032a54541cc806322f255dc1ea8284873f035c0ca8399060e4bbc1ae835723c10aa656d95b71a76035c0cb839f14160aa2513c53b0809207e025958d225e11bc07394ff09e204bc3bf8516831f40140138769031e0c7c40f865a944b5d249454a23812e061c7cf4a21853a0e64a8a8195095e0c1c141801b0589045e0ce8e0d024e037408b4127824e53da50fc04301ce11bc67894ff08e21324385920729420bf419d42c5853a035ca8a8cdf073a06541cc84af0a7a0b148f0957705060d7499a46bda3a614ec35e4a1d9522027250dc18505361d8c8d64a15a9ca5282509d0f328111e8e23787a308e101c698383350e1e11ca015c071005528369a491c094131fac3bf49cd82e206ccb37942e9303110c40493ea8427060c31a87612752232446288f7103658ac32a821301e10b6631a867e82ef05dc4c0422385b2088a4cec28d133903ce14a80f2934b00e4b6846dda78e273236dc29713490e4e36e86da8587080c161422384460e4a3d0c1890f41273e678978081e700dc07949c38a5e273a3d2c3ab0f0d01c608f80708e9f458c3d2874f0ac5139eb2084af09cd1abe22984bd012618d4357411b82361f6a4d6d3b72d05255e14c933a928f18d414c8bc6924704bc4e1486b849612f4049828d0b7221ac009c007002523b68d89672902f174c27c927e8edf0134237847107464eb2357d53b276512b60228a1483170a5457688030ffe210440d86af18ae12b40c544458eb24d9a20dc4492009062e01c818a874f0a6c04f414d811602fc0a6819b0a6a284c06083a723d6066c338876f088a0aec20d824925161f74407813510ae3d8c170c43905120b8220dc4451c3e106c6f34445828225c47ad894706590e9e29a819b1a3e0e9c095892325d90e9e70580c11f8e0aec0cd867102823d5c4e991eb1f8e11147e9414d817e00040a68049018246941d39529102e0aec9fd8287097a23b402982492a1923b60d08df9141a06cc4d696f91c65205e06081a11c263e54805805311da114c404888b2df2408c31a93b309aa4f0c40b43a7a7f60a1c0248f8f1f8e0e9ca948fd2874f0aec0d984bd141105360a683a7034a03044ab8de71eb630d43538f7a92af255c50d82bb0ce231c463a8df9019605ac98b8e2f0a5e49341b985670c9a4e943be84c91409255e7098f95019605ac93688d709aa205e926901e874f03041d38de71ec6255c7ad43a7874e205c50dc1350fb9205e1d382bb097a387c6fc8439051206cca9843a79c263e5419683fb102e23b20a6cf8f1eae382c0d988ed026a032c936816b1012203446b84d5010e208c4198fed0aa205340f8924d074e55b250ccfed1f1e4e7c7ab441b83020c7c21c8aef08362ba2509c12b25da473449144458872060452f8a590837361420d8444941b0aec9fd8287097a37dc70e81b3141310e4a9847dd8066014c12492f88edf0cd4384870f26d103d601a84951615000606080011e5a03d405f82651e06377c7898ef704961254b3a95bb1e3a3cbc3228dbb054e0dcc9fd85350282153c0ea93a714cd03d679680bf0ce2283478e8ddf2cea3bda000c0c1017e00047f78e312042014c1248c3500664a2c853880b0fe601fc09a82a727f63de2000c0f500021dbc509824b1432282415393fb1bce286c713962d0fb9286e3228dbb294238bc29a977921da37e250cce2300a600cc94582a710164fec3f98a1792d601fa509c0012016384c23b8495049a4e841dc901e8edf382c7ed8fc72db200d424a8bcc80031dbc4fa80011c66417c504c495190927d680583cb1c251dbe7f88e0b1fb62f4c7e340f58ce2012c05f80f5291a28343b78fef204238c4823895785760924945843905125ad23b7d48d12ae27d415d8a0917b259d43b74a099c3e389c21c828928c127d670996752029255e7e38e0b1fc6124c3ee40f5817e19c450680f52042429c4ab8e3081eb03d44fa8001049638cc83d8033256927d68118e1329fa405207ac6711f8e382c7f88a0901e9276e7bd8fb520be38cc24a9380923b382c7f78fe30926276a045c08b1d55211eb29891d237d1a0698d80c48c431104579448586b217eca324305837e1212045c08b018a1aac18244858366398a182ce4d0d620c146e88eaf1cde) (ReplayFast.packedGroup 6 0x304419906303ee402a050c69b150a02840838073214e0ed44ed4a8581423dec34d80a1020e00d48508ac3214d28be8508305215d02860508a2f020d29be34f8f7e945f1a6c7bc83cb1ead231e46384668143041c0508199812e01cc0b2c0a51455028634d810700e605040b2854309be13f40508495273502867578135030649b45308fb3014203040cc8a8520420a4482341658d3605940838a2f2232125444987f9266128be28d909692bb01cc062416592ba3ddc4ae8165020e00d402984bb0d3628bc0118f812a7e2f4c7ae4a2f94de3d6c5e98f7892bb28bc4ae8aa509be501c7f64aa592ba059484a4a6997a6427a4e4c593139128be083816512ba29a484a84df00e613f480f8ead028204d40c1926d14c23ec40cc80a1145e41124aec95d15c6041a4aec165020e1a6c4ae87cd018240745e9909692bb1a6c0b281071d56257473f8bd31d5d2576757849512ba2a94628936b1cc12ba68848fea95cf12447524aa5838633ca0b2c165154a3ddcbb3854d1e912a96083816515ce0b5c04b8aa495cf0594083805315ce1a6c574953f213d2ba6817849525d12b9e083816515c7014c3b54165820e05945e98ae30d363de2571c10702ca2f4c34d909f17a60c14570c69f21552b6634f907e954b01cc251c0a501890c1609a81bf2b464d1c0fb4165820e0c1455286a3203e39fc80a8035014a568c2518809092a208c810939f1f2a066c0b24ac3892a128a55bc0cb02d6235a182c107060a2a967ad8a6f81823952182ca6f060a407a537c30514d303047564305892200d42514107860a388c18281071c4e0c146f38a69060a29bc716805d096e5a641da8df894df146c534c305020e389c1828de700ba0c145348e2d1c5e137c9c64a6980ba0c1471793431012208c9cf84e58a9a37e20a7c0cb02d606cc0a74305860a417c0618107060a139482a8f67201600dc99f8f9d14bf153482c96e514bb1a7c83144e5817e3a52182c107060a13940618f6f00764cfc7ad8f7b1e92153434f8f752dca3dfa52dc54d1f651396083830509ca41ec0bf8a5b20ea137cb308fe294b7296c28d907694b75d9c2a68fa689cb0c148d1880122261fec87880c30076029499f90f527620ac40d78a5b003a3ed429d84e50a9a412434f9099226e11e48574a5b80764cfc0bf93410d3640847d9854d0d3e425cb7290aa94a3428438ac3b51f690c1608380bf1caa0c14758869b0e2a00fc4678467111e444c75581832752261e34f8eb4927b16fc7374305817e395405f864b0a9a0edc1d4851f1d460c149d8880910464764730490d88721da41e7433d8b7e0cfa083c1071c46041c19e8e3290ff16ec993433d90fe0cf408386c28dc71a6cb0d46c39bce382c3618e2c867b041c71181071c6621fc22981070126379c70582990b7e1a8c709869b1a1238c440187fb1276092c47b885700160b8c32b854d056212940ffc6e31bf1041e43f810703fe417a121c3991f3907fea0a93ef0d3e030cb81905d20163f6c831824b0e22533a083c87f0186041ca0a80a51fe257dc81190a71ef60a2ca92824b264e1fec3f0909921e243bc2a6800b001e17bc7da9543274e551a083d41510fe030c0ff8f5b1eae3de4a04893b04961fec0fd8861224222d49c18f4905623d8c319810683ff5054b0d887f0186051c1218a51130e34241498991067a4c9c40184e309b6360484b88f710ae210449d897d0496195c18781ff1a8e18e449242438bde468c400883302fe1a7ca0a84750486408484f962906eb06fca154243a82a586c0bf869f2346200c47b88570ff643c496184e309b6090c14c91bf2ca602941ba868527064f7c90984a5274e07544868b4716861ecc7dc42439a3a3f1c7f78d191fea0a4c32b8d47284a127c31b863904a2090c49e49879fd64c9c7ab487f930e388c4c38e33130e379c52d89871c1616fc060869b1c16384c146814704ca38c4125869f169638dc43f82a31c3d296e6e88987817e3a5405f8eb1017e3954a0a80c314b6586c73f8eaf1cde3aac68b88910d3e23dc4c38eb494b7505434f80a51cfe3abc7378eb5051a092c6a388530c9615341db882307524e9c730851f23b12966005876a94a33d6c810970702fe16dc96149618b222582463c8c72751293e90389bc92470134b9880e729fe248a184c3092b85293600c87a294971b34b124987851a261a524d597224611b2523c7a32ca51b8e01b80cb104e4a743ed46558d9a4a821eed2832e610bc68978c210e160f7427f86e305e1151e3b0865489cb0e642724311834201242a380bf06212916319921294571a8c06249bd8a6a0dca2e3c6450b8d268626583b68a7b077c529853d157124feb2983c3237d24ae35580c48f3f12ec714879f2105230e02689032e6233c4073847109e25c144de4741a1125bfc84145f7a32e561c2e984fe873f065c505430789aa561a030c0d7032a45e41838399073e55dc369820523de109c03045dfa32e561c38584ff0732133229ec13103de07a21e4c61d0791114602480d71342064c92f42738bbe114212cc69f089500ae02480d70326028c1db8259293a5d64991827300551446b98912f177a28ac8d282f1125510560cf80492a1507360d9817d82e259e4461873681ab2f44678965301ae0654183917901aa05f41af81cd23a50cae214837282fb01148df96530e3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98ca6787fb21e20b5c04b802b014a1e8426787512b465d9c27286a0899f029401586510ab2025c13182d70f420a4c05080452ca618b443b81471322135443681d5274e2cc41578ca9219e133c1db486d8d3e029401580a10a9a0354022893f0ab2098c32880e31176320c4be42638ab200ec04b802b014a192c13183a90d4640740c393f71006200447b91130f4240842db85470d3e409a3d0d4150189098e2ac803b0d46407cbb38f950a9a40740c3858f0a424b0434f82628d4338b4ac48e2e8d3b4ecc09891808ab3156416b865101421a7435084150d361b8c0a382650292096434f846116c90526b6c81488ea329a471746a18d3a156416b84a28d3b15640159415017e3abc2db869d1cc206cc3a886a11d551d4601580bf036602842f781090d3e3ab474689611d691a7601580bf282a3abc05080a50a9a03547558e8d28e239bc3b48439049651a22acc4770ab21a6c7e389f5204115660608dd10d3a3abc1e58e6e88ef030c05f8e7e8333024c25d977f13b505be0bd90748277501c7f1402b805604ec0b7819908ee156482f8f9d05b60ee482c455980764cfc2ac419982de04ec015819920aa3e9c57e88012226146c83a967915b1066628d95450332416416d8f9c833300ec9a0933f0d363eca0b7c13b005602841de853b0a9a05bc82f907b213200ec25b805d030e511c99e8803035e21f46a98e21071a41240cc90230ea2117e34f90ae8333417c0528e39018652220b7c0a10a9a04ec29d80d7005605bc82a9075288e200c400887d10664c3481f829b0f422b620b7c02b014204ec29d816f2a2a40dc14d9037005602842a69059027614ec06b952d1006200443e88330f4229720b7c0a10a9a14ec06b951503320b5c1498d0915de05bc40181af10fa354c8e9838d02d2117c486869b208d117e34d90968333028429d803b2a2a017425b832d030a0a6c1d3933d100606bc43e8d53071a2c240cc8769079e079c4cb41998d3e427209dc13b0056117c0cc80a5274e4ec440487fd16162bf42acc6971f69117e09d802b0a9a117c23bc69720f5117e585803b0d2e0f4e02e84b72142008c84c413b814a04ec9d3802b07a606660cc905487a74ec440487fd28120edc28f8f8f27622024411933f02da54da09dc54d005604ec14983d302de06fc84a96e508bb1a7c85243d3a0ea5b9456c416f92ee4ec40c388091e8a416209dc02b0ca2153409d832d030a0a6c04e87fb100243c4889816f037e535c198d3b120e905be052905b203e38e40619636827700ac9b5901f201640547e3829917ad00ae01583d301420c44198813b082a117434b907b1f6a412434f81b302de42ba22ec69721310f4e09d825686630ed4015413b814200ac19883b506220f4c20a869f017e117483a8fa7207e41fc2c9813a88bb117423b8f9d206e117c83144778ab206cc0be8ff5221238da22ed05915d238b21e9c0c10ca2402c80a8f95036602fc1e9433180560cc473f845d1d5611dc73081b30d4305f44c344779d46028429d95151d1a0a4421c8769031211dc0d78d53071a0f3c43e887b119223d434f8eb50b2649f223bc16f130d117628d802a86633a8c015851b1d560cc473096dd0a4e05c440491e3246a1a8475a43318056146c7558e950d424dac7378eb51d1a030c2c98a1115c905be22e93b080570cc40b786a310da11dc05080a50056226434b90a09133028420a8697213241243cd8fb490db1a8c0b78697204511de05080bf2b364284719905f2912408c01a94a527410cc60b782578d2e3ac20b7c3310d4602840b7846904ae416c8059059129e105481b4469a0ee41d480a894f082a40fa12bc6a3066205bc050805d082a0edc28f825708d23fb488480bf1c5d11a602e84b708a6028406f809326862024405888b10da226431b8639017e233c23b910f08d2253c7e942578ca2407c17c832d1f8e18349a1858f09d22022015c0bf005505be05080a5034204ac05f81d5274e235c8058f9d1c46105481b8fdb087205bc1248ab904ae2ad246bc0a127f60a1c05f80a5025606840248b111c4e41dc7d395a3101220ec4458415207e3f8c0b785bf1356235a588c0a5014204ac9d380bf0a864ec440588991012222c25b84530142037c04983b708ee147c43686370c72233c234d10f292e11a42338d190b7a1c62467c69b2c5915666fc91091f1d0f4e709860d22f90cc67568ea300ba4d0c404888b1d2a39bc887869b119d09169fc880122261ffc3f987fb21e2200c43e8187005e014c14d87692366127c25292ad29be540c198855903ce07941e9807f0df60912585c69720bd22ee68487fb282a22ecac496e521852c260c295f48a8f48d42528546960b239c8da88690e7a236a45dd0b3216e22ec8274af38c0e120a577cfc32bd527c63b085932db526a64f889a88e1b1c347334aed896e124ca454ac3a79e203a552c4390ed22672197c1112d2a0cbc9e08b2093b7114c94341f7814a24aa050c6970141066683b97671f4d041e756939f1cc102860508f67020e0664083803103ee028402989db201625ac34d905d04a601fc3f887ef104643c425083b51f392a16bc2933093b702840608e94918b060c09a803100a648d446488c511ee1fcc2a393310c2a01fa0fbc0a11ece0284083805303ee1dac82d41f7820e028474a905b12d606fcad1880d0d3e) (ReplayFast.packedGroup 6 0x4a6427345e38bc6229249fc635053216fc32b491d852a16ec94848d790361f8c0778201026e20e2467c4bd26f2461233ac58f0a4206fc4da8675279922f60bf803713f51b66ac1830a87431b2436c83a111790e4e364839291930ee484447518056417c3a89060917700ac8118f95201640744bf9024820f041c80e489987324122441d1c12b0a12f485147cbaafa3e9a3cec3b920451e6e9f0896320f50236129808c8f1f06344af4751a01635746ac89948cbb11547134511a14e40846c68d891329133e2db8bca89630a642dc84779522027a234c28f24f1117e172840b24d10bfe15887aa85b7092401987f321c6564c2e642cfa49210e4962407180e23faa151c0630ea1096603194aa82f75d0c187845f079505d67f6817b1f1d041e80f817b1f29018e0138097014a1a8c062869b004e00ac03186a30c963adc1c795450ca228e48cb88790b5a1a7c149809d100623dc42b8107254e3ee416d907e820f3fac84b879d2139018e0138097014a1a8c03180c480e33fb44ac8e0a80c701c434d80270d4600acba180970c96194402391972b0e048c17f84d508be13e436986e12ee61ea41e5806305620abc3c792bb020e220cb7f9044820f3fac8dd909680e31a6c01386a3012e194401580a50a9a07549d38071018903967e38e13049a4082038c54d2e86025c51c9587234a1ba434f845f0aba565c2af9543059e2afc55e8ac124961ef43e540619c5a3fac50995a32129009e01380610056192c03880e50d36052406082651d6e194408382590d3e1e340a7850316d1041e03080e50182192c038802b05461a6c13284150282009c0a4838f1d6e1944178891d051a29c40ba8107026a3d240e68a6e82eb041c030802700e2192c1c7879b039a37e2083c061004e039401580710c960e3c75b8feb1c5a3ebc34d82f3212e3dd420a90430d3e10e40a7899c804f03940608fc700c2384c325807100561a6c810824d0b7200cc1c78f951d6e407417981b31eb6105419680270ed249dc32e407180c201c408380e4829f1944641972d2139041e083802b029e38bc7f6909502ea3ec41798f77082a41143b48439133a1a6c26741759fda12c434d87690872267484f414f820e0304052814f08d207549d395a31012208c34d8265029205d420a82a316560a3450c4469820e053c8f5869b029205d60ba80c10ca200acad1894f0f9a202c8238fd31ec61fcc288933708d105d67f59043051a568c21c8ac2829f00acba1851f0ca238b44a78e1f23d610546fc82f11bce053c71341078182407480f8e1301d7568c3e688091eb6478c20a94d706590396030816480e301843518175020e1a6c132802b2e861a6c0a4804b2a52153405281d5274e30848d2855f028201c455a8a67165a039407541078a9a01840158ead1cc23744a4988091046041a0bac0610d4600ac2a68e7f203e384c7ca804b2a520cb40158175234a3d6a030c64b0056018475b8477232e561c1c785ad0d3e135405f8e6f1d56398475a828d02e2098a030c65100560294ba18a39232e561c38584d5099602fc7568ea300ba4d0c40491e31046226475584ff29ae163ca178e8d00c2398244cc0bf0a9a041e8d281071ca921e680e901505b63e52436ce13203e256480e4807a6863fb23d4d01d2dfe407a3d0c4f108dd1e6e34f8e368797192c1e5455985260a64702445fa1ee081494a43cb84fe475c157839b07324972187d7430c9611bc236801b2272254413f91d72bce1502131d4d1275105f609a90f9141a20c424e887882f30e340f383ce821305b495640a1900e085a015c697011e417c0bc8e9502fa388c017802b1f3a05b40d98099255a200424e911301424164b028a5c8143146c084402b811e417c08481791d2a05f47118d5d0056028406f80a50a9a416422f905d048a4c3481b417d811e00aca0a80c320ba402c0be8f9d12ce1fec430893b1fb505f604780c314be402a0bcc109011e417c05080c10622402c82c83b51f3a06cc0be8a5c8213023c82f905b097606fc1318e950212388c4ac92ad20b205b42a68f9c8213023c82f82631d2a416c01580a12ca6141c2bb90590a9a3e74084817884c7023c82d81bf0976028406080bf2016388c8e08809101e23c441d88570d36417420a9037061e3f6a06ace31213e3ecc3d49096811f1a5c13180d5079600ec04b808f00560294719909927ee1ffc3f9845f214e12542ac445f8d461e8206ac697011e0f2c131803b2132030c0c393f72046200441980d51f6a06cc39b845e81ab098c047803b079642649fb88031082028401580c3204650548538065014a03543b88fd703f6129c7f843cb8a360f2a2acc03b014a38cc8538e3928da094c81143cb811e098c1e585590ea31a5c2f7ce332142256484c455984c6023c2a6869709cb4284bb38fb487971a5c015808f2ca6141c13190a12ece15dc7da854d2131098e34b808f0d36098c71990a707963fc2267d09f1f661e6c8234263817e095a09ec0c31cfd023e2ac8097014a098c16b80c50d3e0284015855904c6133c052809705ae1e84032842f17a2594c289808f0bde01cc01d94cf0ff643bc878880310ae23dc1498475027a16dc88b849f09ca427489a8fb889cb4a9c6a3824b1fd504f684b96e52c51023eb538065008a035cba0835f10ee04f44c8808f09aa252a267c5590076)) (q (ReplayFast.packedGroup 6 0x22e445f88db027621c21e9c0ed07a6014c25bc0c31c4d0f4e01b89c5077a03cc25e830701da05fc99e81af01860b5c0bf80df012e389c7d38141026a14ec51b838f2d0606b4196899f04ea41ec14d8a56877b03cc01b83bd07a64fdc3fd9077091f22b487884bd0ce90f4e83a83bd81e60c1c076805d077a1dac84a43bd806e4cfc02e84bd05ae05fc06f809701264fdc011933d10061fec7d881af11ee43c487a82b109ce06b419686ab07a64e8c151851f02c316b40b0801908e10a8e31a829b221503ce0768037091e0ef407984b700ba0a8c2cdd09b0046428a079c3bd091e0c1c07680f30547030c15143bd891e03b42cd907d00c641ec83a83bd138a3e9a2cdc6a30b36030c71a459b8e4a4f9a247c30701da025c247859b0a5e1bbc0b28e35150a1c9624987158d6242a2377c52f20fa018cbb6907a8b37123c076817f0d46166c8448e29097606fc956459b8d4601742c0c76b2145123e06180ec860f031c015906101da030c0638e23060e4e3c07680c70d624172183c0c720a904ee09b84e1063a2dea079d0890e820c1c3cf40ed827603cc01b859b01da116c2479075267e3eba247c03727ee27143fd8b591f4d116e84d89c51f6d03b6076813b08b641f402e876b136e428a22dc59b01e6116c247907488b7166c15d80ed018e00dc9fb87fb21e243d482a858108b5166e076813b01e600dc8129015203a21e425e805d0046106e4db901e81db04ec079817f006e03b48129023203a4fdc40188f70836408435690272e5658aa20dd6591f8d03b609d80f3006e1b6402e841b197e03b401b805d083632fc3b590a3071e14ec319859a8db341f46b88d6d131e41ea2cdc17f006e12dc02e841b197e0a4c4b2933d2136200c3fd81af2dca23dc44a90b10d5a161ca1f90a90a0e2bcc32b441ba15a42648ba90f327ed04ee079803700c604ec83d933f0e2a0f4a09dc0f301be025c0158725094503ce079869701e6018c01b907b267e15347da40f3883604ec079845b091f0aec377445b82fe00dc83b977910121ff404f828b1fc5106e079813b018e00dc20d8d711ada263c1dc907a883714bc8e6817f006e017499f9175197e20243fe809f051e106c1dc8d911fae3ed40ce80b488373e7482f965b206d04ee063841b027603cc01b907d214642c402e933f0e563edc1479657209504ee07980c720fa05fc02e813b2146106e04b80a50086031429791cd0a3a418209dc375268e4d0a079c0f30276409c0638037204a4054805933f1f2a14bc8e68d332d0602d4811819d083504ee063901501e614bc1b9902520161ab4810938f1c261aa4b7540f3a02a01743b5901e818f031c09d90150276031c02e876b203e118c04791a30ff6225406380f3027601743b5845b21e24ec40d78037267e14bca8f85871f2a408409486ad2895116e02e91db091e28f2198c495266104ee8d187ff111a0cc47f1813b0d6241e209dc60302764b62198d1a30ffe22343fd889508c6023c02e833123b644047f94331a9ea1ac409dc0c32c5903ce05280f30276319c1988e3901be030c23186c329110cc6063901d01e6031c231860d264d04ee079907509be04ec83d42b392c616c42de85230a4a5a3a079c0c701e6319c159901d056f030c71642b38d561aa481385930b8e515a079c0f3018e41d44e282b30d564062159c6ab136e3e4a079d1a31002444c3fd90f1037e3d2c19840eda67e3eda063d1a30ff643c4231808f006e03b439380c709be03cc15990b9210642d499f8645071e3eea159c463011e468c3fd90f101da1c9c079895f0562200c43e803705664cfc9d881af215a05fc1dc82b71f8210e42cd42b787723ffc7e0828b0a6a166c22d86d8818f03b48d187fb21e2118c04780c701e706fc9d8907c818f031c0bf91a3006e1c9c4af82b70562118c04780ed1b2e1fec44a90f1056612dc02e933f2a061b047db88c91ffe03cc2cd48c9877242b2159c8c92121031e8d180ed0ff643c4231808f018e15b40df93b10e81031e393895f01da468c3fd90f108c6023c01b82b3276206bc99f80c6856742444a58740818f118c04791a30ffe00dc0bf92c3056e0ac46cb881b0ff62254878845301be025c04984b700ba540c3608fb70566467c06380f311ae166e86286cf208903ce3ff881b100621f4420831f044603ca159c2b70566365c06f80930b36031c7ff88d7a3a614ec315459b8fb6166c46b472792be0adc1598463011e03b46cb91a30ffe1fec44a90f108a605fc01b80930526258425b805d17ae4ec49a09503035e23fc96194070b6216f436088d712ce033439384830a1222e446d863910d21cf48db47278566365c0498727120e239c43488db0a4a3fea360c7170d81259e149889502fe00dc46b80cd1ffe14bc2c3850709061c9c4838b0491ff25841498bd708c6023c07690a309be2584231808f01da23fc84d49078c6e18e494448ff89aa4d9447f875908ca241a4b1c467258616dc24c496188c6023c076907c92bf03b48d187fb21e2118c04790f520f9252e32283b9071e3eac4e2908281db468c3fd90f122ea5de44c680ed05260a2c4af907a81db468c3fd90f127562634bbc91751006215c4a5895f20f60aecaef80ec92bf19147f2838f1f19252e4c691a30ff643c4bbc9175100623dcad8907b1f4e26dc83b48a5a84e4cf43fd81af21e2) (q (ReplayFast.packedGroup 6 0x42b446290a8815343c402990ef094215b409a80df026e05040bf8037012e47048c281af0562031c9fb859325d21ffc0fc87f3087a01fc05486be860342c48558ff5189a42ba15fc05d02ca04dc01b8c7118de31cc71a81f71c66263c8d18e130ff6200441982ab056e38b470589a5189a38dc3568e30856f33c42698ad7075211b42d09364855704dc638817f014a38bc15591570d6637e471b8117062e3142155c13700ba00dc71686a113fd07de09b809703ed059604b8165026f017409b802b282a1a5c442413780ba46fc2f096530a0e04dc15586ad01860adc15f84bd0602468c40187fb120243c44568307063a0aec4c682d90d4e19fc5228fbe863b0174b29850705561ab406182bf23461fec87888ad060e0adc80f4307897a06fcbbc857b204d0c06a5a82b700ba0aac06186ad0c3a05fc82d900b06ea418a15fc2b70556030c356902523462004419817f21460dd485842b7826e017415580c30c3a1a9c3a891a3100623dc15b8ff3204a42b41d486331a990ade09b805d0556030c30e86a70ea2468c401890111ee201430191bf0bc212f41d486332c0219fc15d8fc71a620adc3ce42ab826e017415583c901860afc1808fef1fb63f1c26783b91fe10c0618083b90ea10c061809021189a1e72180c2bb2e6e263445986bb0a210afe09b805d0556030c1e4906121523fcc81291a30b760ea414588030c660ee447b865721590aae15f82ab23461fec8788803120223dc229805d237e1b5c09b854302fe1784b2980930c5a57dc96184e309b60c0425e83071fde347468c8fed1fe2201c9bd84470c6a587c005829b0cf6178c3ca8924860f0c1c84f8c4d21410c1e8d187fb21e2200c47b876b2ef2002c343832d127e0294811811709c90c068d18803108242a47f990a32ece1dac7db800b1c1a247482542bf855605fc06182bf204a42a47f990a314b20e5a15fc0c323461fec87882bf1fda5de47e342bf80ba030c15591a30ff643c409b80a5269a169c28f85350eb6381c7ca97792e6e26347de42ab80ba0bbc830805d05de12f4061905d20b63f6c80581bf05760a2c12593d4827727e482f413780ba594c283813702760aac15f89c50aee18747ce905b0a764d340618750857f187482c42ab8c06468c401880511ee0aac7f58d811afe0adc3539098856f114c02e91bf0bc201cc23a8635110e0a64a0385bf11f6196c2ce84990e7a1d1c44f42aba3461ffc446881b100a1fec229860302fe0174b29850700e611d498e8da7264e126444f88a10d4e0adc7f88d1d110e16c42de82aa856f137c22984bd01264ecc2da85c11b260aac434863d11b6033426342ab8a461494453413b826e0174b29850702760aac4e28577264e57dc15b909f13663eca15bc87f1f1e26cc7f642ab9fd6425cb9b8a028277037c02e82ab02764162155c953110904ee02e91bf0dae04dcb29850700ca10bc4e28577056e04ec82e909f05563eca15bd1bf0dae01942178fdb1f1e3fb4155c2ab110904ee02e80df189a5cdc09d888520bd04ee0618953201504de02e96530a0e037c7f9845b213615dc851850f026e42a443f90610bee221209bc05d2ca6141c2bb90a30a7600dc9fb87ff111a3fcc30e906109be4ecc9a690ac81e72cbc5b781e716c103b60768aad0c2a2a02076c6110c2e29f2054c617154d017607680a901e6017425b40f381da02a409b876b018638ba054c13500a604dc05480f3097a03b416b8307008605fc05292ad0ed64e9c08b832d03163fb209bc0a901e612f433880ed02fe00dc04b80a50a5e030c09b8053026a22f409d892b0d661ac415b863523464ab440187ff035e24043f9951f0b0e01fc3c9939d025219ec0b3860f1f650ade853938f20f504eea5b8137815203b406180f3008600dc713933f1bf203ee05286ab0d6638cc71b8449022e3142054c0ed01520adc07984bd00a603ec9bc80aa81f703cc05483bd060e03b407d938f20e903ee15884bd00a622f40bf803701be025c5638043018e00640128faf1b06425c06e839324de11c2063c6bd1f5d02a61de856d01e612f418380ed05ae031c0bf803701264fdc3fd87ff100a43c444a87f31036540c1e9845500ba43d418086c1057a0afc09d80a9092604d403f80fb0a46149409b8b7b06ca21c441c88bf1096142412a848306425a2a09bc5250a4604d436084e10a8a2f3c1b58871117e1b1428485e7090503ee15f82bd097a01743608455012622bc31e863b0ce6120c07d84d909c2441207dc03716f603bc3c78365019a1bd488140a98ada04ec01b93f70ff643c487a82bf057a225425e805d0d82024c22a83012762540c400911302fe02a409b81e52f2621c444e88bf09361794241850901f613142aa40a9806e4fdc3fd8093100623dc40289c5097a010c05484d52b0e11b42d6831d094a147c2a483730c8a38ccb488e0a863b11549d188af0c660e3c3f58dff18b61dfa054c56d027600dc9fb87fb112a12f402e86c10126115418090f121ea540c3ff881b100a05fc5bd80ef019a02a43c788af0e761bd431d867311b64fa424140a9a1e243d415f82bd112a12f402e86c108aa540c2528525063a120c28380a8863b17942f3849b113a219c18e87ec827700dc9fb87fb21e243d415f82bd112a12f402e86c1012611541809503100a52bc63f86730bce22bc29185250a12) (ReplayFast.packedGroup 6 0x4094031976b204503ee003805d01f6175c80f8d3720163d6c8cb9587234a13c480e976b204618d493a8a271f2903ee00380fb024e04ec353905c82775cdc7ed412780ba049c5148f76824f19c447e931b024e3fb468d8d1f2ed5049ea9297370ff62d6483c40fb80ba03ec8cb95870b5a2f2c7bd8d911b2a428427884050c0a429cb9b8ff081f701746ac8d5d20be016c14994092a5a03ea003c05d0ada001c8058f5b2b0e469426a87a881b73df40318f7a800f001c09380630d2e036a093c05d20c23df4ac391a509aa5bfc84d40db80ba417c5218108800f036cafe9779101e240442b880911e21ff415d81bf09760174a9681091796533ca2e922b219a0b64a1286830b5a001c37887970b2e465c48c8d592b4104267bd905f020f469484c40db80ba5de440487fd037e203446881092a5a036c07d805d12f6092c0b68185020e4c6c7b3903720b22b6c7ce41098976017414580d500c203ea083c6bb212d03ee7ab8fdb234a3faa06dd779101e215c15d81bf09764f54173828b088203563548ff480e316fc15140618a42312a011c02301f638bc0308e2d1c1600e4050406180ba379c0308e2300e238ccbb38df91c16501c26a868e80e3018471185712ece37e2030c05d234a379a011c0fb0ce2018406d80d500464694029905b239e1fec878888325c206bcadb8f9c804703ec030802f00a612f4038802320b501c606a807101f6036c2f78053239e1fec87893430ce2473c3fd90f1110606bc25e89390562010c6c39095020e41dc4918a3f0742049a083cd87112a024c9d1957d0a4e427c7d883a1147d035603880d521420a647f640d581f6018403880db01aa4694b8640d581f601840178053097a008c07d807101b6035406b804d050e19c405281070212591c1cc81950466057c2138a2105a904267eb832c820f0a6c11040d580e2042414c816480e31a9c038402380464162038c0fb00c201c47ed905d199e1aac805407181f6036c0388671213e3fb4b3a892320ed01c607d80db234a19c406a88c301f601c44ac90972cea41d206ac0fb01b600bc029867101aa0594b3a892302de3e9a06dc05d1eee036c7bd8f5700a65df45dc40db80ba036c3558f5a81b74a2c40487fd00ba54947ab4061805e014c07d84bd00ba036c0308f7700463dd2030c0db005e014c07d80610276041c25e82bb12720a2c0b2cfeb005e014c0ba413b80c200bc02980fb097a19c409d928b197e0aec40489390ffa509c0b4828b051e0294afc822f1fa504ee03080db10d901863558060824f02949d39545255904260179099173e3ed2030c0fb01b604242f7895900c104260528e3908a612f40499095214218d4b7893f9030e3ec440187fb10024ab406b8a2111ee21f44349113035e411428f82a305361da40b3846502f2156a06dc0fb097a017405280db1eee049c80f813b19fa41dcbb48fb1274e042209dc0db01f6049c355901e824f12f415d893905163fb206dc0fb097a017406d82bb12720a2c7ab80fb01b612f415d893905160a3c0178053197e26340938d3b0d4a2262093d6491f35036e0df80fb097a017495680db1eb6049c0c28f62824f0294093954281b703ec25e92ad030a0cb418a82870ce2220c40480db0f0a340c35586a72a95036e25e92ad02d20c54052813b19fa0594272907b01b6314a0b2c31508a6014c31a82992786592209dd72b204503ee02e80fb02763df485181f702ca412c0e18315052a3fca0e1c1af038656dc7db41658276059483090a305565d9c7db42ab81f604ec0fb805d15b63df20fbd0a3097600bc029859a82cb03ec09d90a302ca42b40fb8fb7292620243fe8bb91fe507de6cc805d1efa02940fb8a35213507de4ac90a282cb428c25d805d1efa00bc02989032152248c83e849302ca3edc2b8859a82cb01747be8903215212ec01781c3291609347f9413b8056018c02e86971ef646942f74137814a045e04b80c481f7025c0528a2b1c6902869fb848f0ff501760bf805d097606fc956805d0ada059409b8e3523461fec40090f110665de41558e1280bb02840b2817f026e017423a81171c4631bc6398e3508a6468c3fd87ff100a43bc446813b1c2607dc7198887056638b407d82fd05ea1ac46fc94ff036650d4a0d42b3806e137c159932681f704dc08b813b1c26059471a8c7101f507de09b811702761aac709413b82ca028409b81171c46468c7178e3518e631bc02e898d00b637e44d98e32822f045c0528097026e031208bc2bf03ee0c1c16b805302ca04dc05291a30ff61ffc87890ef0fe6128499886b30276010c19896332152429c7d98449022e0cb209dc165014204ea183c0a102ca1aac183813b82764182183d1a30ff643c40b2805321de12843ff87f301be028427e8135026e05040bf8037012e0cc484b90a91f66137c25e88a5035a298215fc137012e0294054c6b10189028615f8135015202841838317213e3fb43ee86b1203d02860548165057e04d4029831d21463fccad1824d01410c7618e805d02ca180ca7f80a9057e014c46782bb05621dac979901e863b02a41838317214231347f6431795c60afa183c0a9057e014c0b28580815301740548043056d031e0d48ad4815304dc04b84a30086182ca5a805d0d66059406f86b101ce1e8c00c86ab02ca0afc52483010152127424f84bd2136)))) (q (q (ReplayFast.packedGroup 6 0x56dc4468f9522321ac47d9407180ca001c011805b0a5e03ec02e91cd19d2379c7ad802f01b23d9c05a82b702d23dbc04c87fb112a55f403840d980ca01747ad80071bce02945aa80718d623de2032c0fb097a001c02e82bb00ca0a4c49c8de700ca03ec5e585ad00b6481407d84bd05760a4c49c82d7000e388c0388d08811f0274874945c80cb001c719806501f64a2c40487fd00b6001c01191a51b22417c1ea942680cb01747bd405b81f6001c06c80ff00ca016c716909915ea407202dc0fb000e016c7198a252045016e07d8007011e35646ae8e232016016c9fc408f81f618d40c384bd000e008c04984530076511c40187fb0ffe21f487888690fe62234a81851f00e2014c956928b230a537c88c816f035e34d445d82bd1aa638841c6832d1f86023c3b4814e80e303ec0038c6f18e6016c709406581b203fc00380fb097a008c0328e331c5a388c31a94472de2200c6fc88f7261a31440388e0a80cb0b5c06c80ff000e008c0b09059213201940c29545261a0cb2032c0fb00a612f40038023284e01944018faf11ee4c340ed937d1fd5058602980d901fe001c07d84bd00464fe40c38803255a23dc0d9816702de05846ae8d01261a31440388d1c82df15a46ac4167814a059682f8b552c9d058607d8635097a4fe43fd8187255a06cc3ff888d100623dc16b80d901fe024c0528161065a288414e8f9d08a621a40b285ad1f1e0bac14c814a82cb18d47c782990b7e501c5da854b0cb5058607d84bd27f21fec8789185057a061c95681bd037206cc0d787ff0fe6200c43e88f7005e014c003802300ba023c3b4829b048a053c1c68d531f3a01c47c7414f879e0f4421b81e310ce01fc42282110fbd03fe00380fb097a01746f38f6719d6339c7ba8f7b00a600bc2299447030e18d402d898110063d6c7a488f7114a31440388f5681b3001c07d84bd0046017404b80d91bce33ac6738f751ef6014c01793f9030e18d402d933d0ff649d47ad81af21e23d248c2853b0562139c62881ad02c2023a06cc007012e0294062804d000e008c07d867102ca053cb98847119e2059caa2816f2e6213e4678804d08e21acc06c80430ede1014903829d0f4a039ca7f959706020a0c16185130afa56b43ea835f07be0f6407f8303071505be003802302ca053cb98804d08e233c40b3804301f619c43b78a1e82cf001c01180d90086289a0b2c043009a001c07d80a51c6638b431a92751bf20b148d98c50829f1ac40b29545029e0e940178053000e03ec25e80230ada026499e87fb035e43c444a9185056206cc3e586be829f00bc07d8c5102ce18d40a74165805e001c011838f0c6605946288167029f1acc0a74167805e03ec84c907b214e4144249879a829f053cb4941658086013405282c481f703ec3518137800e04da093d3f922a61cda07dc007012e02940628715014a025c00380c500ba3df407d80a50d561acc8568b55216204ec8d29731213613549fc8187222a4ea2084c04d0f424e4207dc0071c6902869ce8284811f0a6cb7182a280cb00ec4fd40078186001c07d80a11f2a0194bb3901e80cb03ec0508f95000e01943288463011e409425e8afd0ff643c487791350f3a4072050c065136e03ec80f800708c6023c07d902500ca00ec2b880a1203903ee032800708c6023c07d864502123edc1c790a31fe60a2ca9287fb024e41f490995892135049e5eb80068213001c231808f01f60424bb390a28213001c231808f01f6019401d83b9213650a4400883302124cfc83e41098772426c05285a70d52412c0d98361216103ee003803b00ca03ec022898d02125cdc09386a71f65049e003803b00ca03ec022898d021254943fd90f10c8a5de4b9b838f0d4e427a084c0a51a363e3c32282a9071e3fac0508fec81f70194003805d08c6023c7be8f5b0c8a02944c68f49135e0e3c7b18f77030a28c2032c109008a001c01d8463011e01cc02e80fb1b2e36746cc8d9b204a42b4afe94cf10061fec400884110663fcc2df940711f613540b2907d00ca049c3f0821b094e08ec11e824706321bec85484992eaa33bc44e889f0262097c42e8403064a219c21c8185037207c20b2c03b299e1fec87893b1035e118c047880310fa3664052933f17ae3edc85182a91aa64c34375909b071a2434825412783f621843b88fb681f70424003807301f6408c0938475237e178481186351a6a34c425e846308a6024cb958fc70c1a521c626940711f6200c3fd8805093223dc434859d113a196c39e84c10de61fb2093c007202a00ecb958127267e2f5c7ca930d203d049e00385d7008a0cb47e3972b00760294a43933f10063e5447b82a900e2407207dc03b08c6023c07d81270db257e4105412781f636546c8804508c6023c05296530a0e26347da8a010552268c84c8577214103ee15d84bd0076118c047829301f6082c2f091bf0db10426003803b00ba036c7bd8ceb19ce263c7ad40fb9a12510416c400780ba001c07d8127027604240b286971ef9059634b8d9d1b325dac85141098276017408480da827700ac8304109ab0e13c48d291970b5a57f408480632136428ca9688030ff623dc87890ef0cae127c3199135071e3eda084d1972b0e1c2c02e95fd215a04246c88d9521420e440c3952d0d3e3ed440090af036620cc39b41278bae407c69b900b1eb6) (ReplayFast.packedGroup 6 0x748128ff3049200cc6cc8d9d15da41f4013813b103e42b455284152095009e00889d9003b1a5c003802700b6017406080a52046024c05f90a1003a38cc2c795a3101a20cca7680aa8127016c05f8007004e016c0158d9100ba0304024869b214e408c6ca82650d3e11c461090af2e66254438592950722167c7da852702e206cc5698737033e20c43cc904923c6238202ec01100b6001c02e8093004e00ac05680db1c661f341798a50815b1a5c049c05d0022016c7be8e35012602b406cc0c1204902b600887cd2146014c09a8ff30492085c3f887ef0c8a208c878838f09423eda049c05d002238d40298f7d026a3fcc02d90ad015a409412482170fe21fbc04388231076222c87895c1094204ec7db804b0bb227ca008c05b0182024c0d981710a4e12f402d80110f32017406c90231c26014cb4c8f5b17460cb41b086a9204d036625e80930a4e06cc0b887990e6e036406a80eb012606cc9d5880f10ae0aeca9340eb80b6024c0b884bd0a4e06cc3cc87372756202441191d901b203ac354904c81d72e8c3548f7e81b3024c29381b32756202441191d900ba004402d8f7b1c6603d4055c4152091024e04980ad1f2a02ac02d8c33015a024c02e8e13012602b47ad8f9501561f3420d40ab8126016c05580d90182408a06cc0d9015a3f1a06cc05b01b247ac19640d9815a03ac29d805b074a062405f80d90746482407f40d98ed20e94306900b13ee1b6c7ad84d50092064c06c40ff8c6a016c0258d371a66308423884d5250616b47ad8971031d03ae02d901f01d603ee05f8e12815b030402d40ab8126016c0608f948127016c04980ad1f1e3ed461a80aa815b024c02d80ad01ea47ac8248c351fa503d6945880f10ae0aec4d38ff104920b82056c09300b647ac02e8e33134e387a049c05b012602ac16b867100b6029461989af0c8a02fc70f838f133638ba055c0bf1bf1024e04982bb05ae19c402d928b0fba0924407813510ae0b840558f9b17463d22055c0a5186626bc7b1409380b63e3c6198645017e3d5c1c78e0b0f9a3fb2032c5390e9a0dca030d5bd05064aec19d839b24b9017605f805b80c203d40038c9f1d623acc651863500b63ab402e8eaf00ca37443e68199002202b472a8e951cc23a341ce8a3e80cb001c02d8ead0a42018475880f51d66019474a82ef01863a8c2688e7e80cb001c02d8ead00c203d47598eb1145a04f202ec00700ba374402d8ead0a42018407a8eb31d6239bc435813c80bb001c301805b1d5a148403080f51d663ac431a80930f9a0664b3b8e551d2a248c751405b800e016c74a806101ea3acc7588e6f074601746e88c35002239fc730853b241202ac03286b31d6902ae0038ca3193e0f72032c0070b26018475880f51d6601746e880111cc214ec737805b1d2a150c72a8183026a05f410981af09aa11bc00c864880bb001c02d8e950746018407a8eb3097a3ac431a8ca3193e150c8cb95870b5a135402e8eb50b2659cc4e688f51cc2444c29d93a908f248240b48e8d2506177a02ec00700b63a5403085430d5a1acc09180651cfd016e00380fb1caa052c07f84d7000e03ec72a845300c203d475984bd1d6218d465085431cde010405582bd0212374402980111cc214eca8a8e8d0ed20a5c02d88ef11e623d487887f310f64704a8181af133e0e341e883cf0636078c348805d042d042600380fb1caa019409e40ab800e03ec72a80611d6203d475980ff00ca39fc2df84bd0212147c29385451cc2545474684e91012001c0554109800e03ec72a80611d6203d475980651cfe114c25e8887102202ae06180ab00a63742032c00700c203d475984bd1d6218d415d89a700ca042207fc00701f6395407f814b831205c4084ce8d261a398207fc00701f6395403080f51d663ac473786af0db6147c2938e8d2a2a398207dc00701f63abc03080f51d663ac431a86ad1d6a1d8449e898481f7001c03080f51d6612f475886350b6e261468b8761112222244498eb5120222543fc8a9906623a8c6e886b3237e39fc2f0945081eb001c0138eb080c31a5c00380610d4e3aba030c00700c23ab465186ab1cfe327c07d85430c8a0e8c3f580ff1ba203d45ec8e95050e28243378109298611b207fc645000e01847568ca3193e03fc74a81379412465a07fc0070d5639fc07d813701fe3a8a09bc00700c23ab43228373071e180c3558e7f0a8602942d394ff0d523a3419d8eb51cde10ec3b2866922c216eca4c8c0a81ff0ce47374061800e1aa475a81bf01f612f4355800700c2235440897791cfd03ee0038eb2802303ec00684bd002203ee2938635097a2604443800910564cca06cc0d7065d02b6a6b89b511810196032800d002300449554071a40e26fc37240658366110c056405d8c6a024c108820d040e1f6c3f488ef0296221a02dc2972c11008e314862321ee16aa003c0070d5604da003c007014a01940118e3320460594011805b00ba46947bd402380e203ec31a806500b6001c01180d9240a13d42d69365249a1f4c3ac8169065a0a6cab340d9800e008c038806500b603ec25e80d9036605b49568e130086388c57e8a0b1006068c35988f718a258e471b40d980e2016c003802301fe010c06c839f1bf103fe6ad839f1f390366003802300b601c402183d500e2019402d80fb097a4ab4a1381af0ffe)) (q (ReplayFast.packedGroup 6 0x18661082a700c259d4ade825f0ce24d342af8a0680c3012c32292b9278e180c338822f047a4e3c0b2934d225e11bca7f86dd276e01821c5c1bf06eb4cac0be436fa9fe122c5818b70859f18d4074824506de0a34197803304920b3c1c8933b071623bc47988f511f222c43f990e3222621648d5800504320ba400581fd087e10cc03f813503de04cc1ba836710b6053443343918b5a16fc89781be87170924019828d278a4cea1bac55b0aaa558424e885b2c02219a01ec03d049204d49dc805a86df0304029436b8b26110492b436599ae4462074c24501d2180c10dc001003903a607480c1017e00740b08053037e012c8d295291842082c0e684d501e103a606080970436007405f816100a61ab42df863502860a341248d4d09aa0ecc47988f900161fcc8718859042e0014174813101d20c642208503291e0b5210dc2210002086a1b0c291059d0cc602c8702865f02fc0b043258e0e1e92190c28d29c50c762db898b22310c6eb7e8ce0862f0a4cb3f41818ee6191c4de40f1863e060401e8289049204d418b80f1042a207400587f500fd0c5e09a883f108220743fb966b0012085a18ac58f273e06dc4b943078eb2023a003c0070a9d0c16003875e8173001c05c4303800e5c72180c0071df50bf60038cd285f3001c65e42f5800e3b92179c0071dd9071600381c48583001c16042eb800e3c8a170c0071e2d0b6e0038f0685b3001c65c42d5800e3b7a162c0071db50b0e0038eca857f001c76742bd800e3b4215dc00719590ade0038f248567001c77542ab800e3b8a154c0071dc10a8e0038ee8853b001c773429b800e3c1214bc0071da909ce0038cc084bf001c78e4259800e330a123c0071de509160038ef6847b001c7664233800e32ca117c007196908860038e4c8437001c79b4213800e3b4a108c0071db108360038edc8417001c76b4207800e3c220fbc0071e85076e0038f30839b001c78641c7800e3c2a0e1c0071e1d06fe0038f12837b001c78d41b9800e3c620d9c0071e01067e0038f1e8337001c79c4199800e3cd20c9c0071e21063e0038f268313001c6ee417d800e3cb20bcc0071e7905d60038f3e82df001c78a4167800e3bfa0b2c0071de9058e0038f4082c3001c6ef414f800e33420a6c0071991052e0038cd8827b001c666413b800e332a095c007195d048e0038cc68213001c66240ff84960ba207dcc0d17fa11945ff40f58f2a12e42c8857881d756fcb5b81c7078d036e16d885481b3135c26e87ec80b700c402d40ad800e3caa047c293011d02ae00384fa814b001c7974093800e3cca045c0bb00a5018e7e1937a80a7001c781402b803a02ec716401d800e3ca2008c01d06e5001e008808b000e042400880070056018c84d812301f638b2003c011000e02940a6808b0056018c06c802b00c6024c01582d700c6022c02981a10336069405f80da80a700ac146806300a6428c29783730c6636746cc850d249a1d6426a80ab016a04ea055c5bf2b964eca029c02b00c612ec05680f500a602ac04580ff03424fec0df828723822024405883b11161fcc07580930492173401991a500fe1a7483040eb81d603fe07a80ab0056018c008909b01f730d47f540ab8116001c00882f90056018c06080aa81eb03d404580c101f503d607a80ad0022022c8d280fe81eb022c05f808b015a15b40158063002202947168e231c6a04ac4ea8916815b03d4075814b01ea053cb2b808b018202fc056802b00c6409471a904b0872060409e414f811602b40158063017e05847db8ab71c69052e07a808b0022001c052814b029a053a0b0c0eb01e9053e05f80ad0056018c71a90b1060a40920a5c0c1011503d604580c101e904f60df8135245a568a07ac02b00c6004484d802b00c6004480e97790576203c42b922b208603d461a809281eb048c04580ad0022385415d80f513cd048e05f808a81eb032c4ad408b8056018c0088007014a022c75940ef8f82307a056c0111eea00ac03180eb1ef902ae0088007014a0534812402b815a048c07780bf018203d401580ab0022001c052814d204a38d48308249006604f49d083b9214504f624a86a7215102b609180ef01ea00ac99580ad1b3a1b72091c697005503d607a80ef002203fe05f8e2c81eb00ac34b80ff01e90426060901c81ff00ac07780ab00220304354901d213a092415d8621251503d6008909a8057004484c80ef014a001c0a690ad005602fc7198d951b2203d481191a50d3e5b9c5178f7a81eb004400380a5213209640a690ac81df001c7588011000e029404586971d6503ae0088007014a053206dce3520963df47db8911204902b60528000815702ac7f880111fd60dbc04940ab800e39bc0608ff10156012c056948d1fda3f1c0498fd3234a02fc31f84391eae1a544de8e0b077e0c147dc40ad80223faa055c02b0127004400380a51fd605347f9405d8b064e740b1405b826a03ba024c6451429009e47693a8803b218c03285848023016c008801d004e02fc71a40278022016c02e80c1003a40940248543004e3edc0c980d701460a1c04990ad082a4bec8258273031210e44a7876916021144851409380b60174008801d004e30cc7db4027802200740d980272152024c35390ac8127004400e81b3004e42a402d80c1204a073435690b0804f004402d805d0182) (q (ReplayFast.packedGroup 6 0x87414982c9072213b427984f505fe11546388c751bce05cc20d42c9872213b427984f505fe087404883cd013a01740888e3f18f631f47208deb0526481c97e93db0a3e0b221f5d20706e50bfe713805d1c5e0fac0888e3307220bfc7118cf109da13cc27a83cd043a0174149816115f25c1413d9207137a100a20dca4f1bf10bfe0b0821d09720f3402e81910c6a342440187fb12024d6cb638af91bf21784b8284c90a2e19fc1a4835905fd10160c3802a87d7027471a43e18a4212e431a809108a600ec4ed93bf09522014444809f0ca611aa04ec21d07d60e4427a83e100ba1014aaf809d0ff643bc7178df9273e379a202c54d0721100e02e955f1bf2027440187fb108243bc7178003abc24e7c007800312aa37b21c8c21d07c213541c8805d1c5d0fae711869b02c208741f084d500ba51bcb168d0b2d8e2be4b8284c90a2e0d241aa812d0d160fa21f0c2d7022258344f48e188797017416b81111c3238fc46f8e4882bb108c0ae81d682f75d0c168864b079605ec01090f7247610ac9a741ff839617aa02ec1ab00ba37420c4d1252d8d017616b81910ab2062435681ff079a062434d804303220ea402e8633100623dc32c875926ca270c7118d4d1c1501760c88111289a02746fc816900ba0faa0ffc19105ae38dc71696e51c2506260c481ff07c2388c16b8e130322469434f8e2d2dca38da1f0c18903220b5c7188e130b6e4f7c48589910eb213549b28e2d2dca1a7cb1941ff831205841ba8e310cba0f340c881ff12ca379a0ffc1890d3e0f34705880310ae1fec0c88189012224ec12591bb0016351c6f99383056212941da81fe879b0b5c70941899c6a271c0c8405d83222594684952d013a388c015816907c2595c0c4968500ba0ab21bad4dd2d8e2be43a48685065645ea18cc7b115510be61a4835506b20fc425542d7817a0582163c64306e50a863b2828f05410a9e46c83748543164c0c38a330aad0a4632287ea843b06ac6e8415b9c5a38cc0ad8e1e83230444719415b82c2056c05e8e1282b706ac6e883a50322056c1b94191832200e4705419183221da414886332359056e16b811102c212bc0ad821d25620a0405b82ae843b056c25785431c3e0444719829102c202cc01080b7050a37441c68df52a5a5524486415b9c3e0444719816105a238d492488f52226056ca6b8e2e82b705841638e13095e0e3c6fc83a91c5a044471981ab1ba25b940ad8e36835702dc0b0415b822238cc0b082c71c260ac47168171052653c435681488223058432283730a3e0444152815b033209fc14086cf1ba2382c010838d1bf200e405980bd035e384c145955f28aa027a088c11102b706646e88161058e384c1588e0b0d4e46ec71841119c3e19140b083731c1604440d792b10542087470982a71ba210e40c2897b100220cc0fa815b137a0e3c716858f1c5d056e70f864502c20dcc08892b1043a0a9c6e8830b030a06bc1508e130872382c4bd8801106607c409887fb21de006c01291ef0a3e31d46388df923b2379c0ad8e2f2c061aa471b415b8c8a0ee42e187eb03564f62088ce0b1c3e19140b083730166007c00b8021017a02dc13f830b1c263744143838d0eaa10e40c2897b10061fec43e90ef079a0c6418f8de7022237e49198c47068a52747179309077206aa088c3732b6e0e3c0ad8e2d1c5e044426a894c84e73d5c1df8f66846b0e3c11a96868327100c0c980c302c1064e17c84050836064c1398259135a465a20dc1bf2ca6143c30191bf0dae33c43bf9196880b0184110803b08060184110816104be1aa40498593269a169c28f886f0399100e03983ef80c224aa1efc2d701890f66ad8824487ab494c8e843d3807625a21e8c29319ee46d21e7c6fd0f0d0f2609a8f7e877f1254aeb43bd849204d4018828b02fe25ec40187ff10821fcc40d807f007a002c26a958f04310e86a13925324a90e7e5b6856f16f105960b287c10f762e4a1ced55f1b9605ac6e4439b8992145cb9a8484872f342c2e585cf224a12142fd86d722f60d4c39181d68727113c92e4391929a38b21c5c7750ac50dd63ca8b6a865f0a4c3fe88f1013e51740b493f485f3018406240b595ae02d49b28169060d0bceac8825e845f088405d870d19a9066605b806180c21a5c0ed406181820182051c49502f901be54d8bf703ca2cd2030c32f00a60184322838f23d61a9c15380bf0ce25b6413286a90f5a11842258b4916d608bc3ca81c7137a0662030c32f00a60a9c05f806f0d4e1aa4030844b04ca5b642818b4880c31a9c03080a2831f1244198406f80de028a0b2cb6b0f662da2051c01d0d4e0002037c18f0d4e01861be851f00a619c419796d9054e02fc13286a91746191403082f30b5a278c051828328d653fc1f781c700dd028e030832f17461aa415380bf0ce2099402996d906fa147c17985ad13c60e541cd85d507b6028c0e3801702ca01ba179c2f30b261f3c5b7849504210bce16a833f05e508be826828902cd071e220859316c61a9cb6c418f80a60734144824480df05d40c7861902cd018605f816100c2014c05f93c700de4cacb6c826506ea091402982a7174619c4b3a822f038e0be440f422f85121aa42258439169101be03786a702dd01be301806f032659d4123406f854e19c4037816480c30e2c03081be82cb1914a7f84210915) (ReplayFast.packedGroup 6 0x7408d83b90149046e06781db189a0912075c2f300a5033e07586b102f9033631a83d080f3007403ac0130489018e2d685468027076c04a8063044226940318221012a076c626801300ea409c358817480eb1acc356829a8027076c04a863500c60884001802f0122468414991b3236a200c3fd87ff0ece1d743b088f710ae21043f9881b0cae065400995b12356546462682490b660b8c15c807500f2085400591c500fe0db40b9818910ce236c44e85232746125a03cc02f06c6061c0b988670312216c46d957109b2033402d407582961ab40a74013812a076c0318221052618d400191a1100623dc32b802f236a1d8411980130b5e01560b386ad1fdd004e0ed8063002608840018095052618d48d088030ff604ac42b819511ee195c40088330ffe00bc8da88050122046c29193a300f2491c17482e5049e0ae44468767005e02440c3805500ea034426180cf106a20dc469882d0b8a0714a8e846680eb148c22b87e30402205441c88e3026617140f884d7023a131a02ac5230012015403a8341179e152c263407980c6088404a800323421fec0ed86350236115c048852310d24e8c00982932366200c877812b10ae065447b8657100220cc3ff87f30fce00bc8da87610ece20140c38433087e01e433c82dd0322234c409817310e220dc48f882d02c2002403b8875081e054c0e240778012061c29187130682131c26b854b0b8a07cc03b861a82c3148c22b802f012201fc3ed81ef09861ae203cc457052646844018857032a18d447b8657120200bc8da87670ff6024488f82e3035623742e284d7124201e410e816111ce23ac40981c910e1087622b8933126a204c41b81c9819e1f6a0d5c8e5125e05820cac2b504820b8a08dc1db00c6004c1108003012a0a4c31a91a110061fec09588f70cae200441987ff0fe6240442b802f236a1d743b387ed1102229c46d88dd126a23a40b082b9056a249c0178091030e064492382e90b8a093c22988350266015408d81f083230b740c4c43f106a05ce099951282c318d422f82e505c612d433e415b805e1fb446d88dd0b8a094c88f924700fe0ae415a836d2b8905568d0880310820a4c8d592f5189a1fb40aa40138026018c1ef401383b6025403182210006014c048824505321ac40be85b9049a4cec00993bf11dd055644e849681d7018c06240d783660a2c123409d8d4e029204ac3ef0149018e0ed82cf00c20292001c00302c101762df93de800706ac6e8805d000638b202ec15b1c1601740c8809507a6583404f880311ee388c00195b100c61b0a02ec191012a0f4cb06809f0ffe22343fd8e2308a6024402e82d71c2e38149df95c11bca018e02e8e2f079a148404a83d31c460644031809d0526027c3fd90ef1c6a192c168858f02aa37e41cc819501ae4bfc8fc95d500365a540e480ea82ab0b4432581b7188e45540aa838d02624bfc140801b195102560c88095079a056c71a8293013a11b423785ad005a11da0adc003080904460c4846c812b0b44001809d00ba0b5c08881ab0d360c3a031c11102b6000e0b98003013a158c3ac856502d2087416b8e351c2604440478e32800705cc00182c90356147c29a8df905ee018c04a8dd102e6000c1648e2302220f4c0b68fd7013e1fec71a84530222576431a8e32812b0254711845305ae04440d58dcf1c32401470d83d302da18d425c9305074d018e711805d05ae04440d58dd31c7e39040b680630d5a38f217bc5351bf205cc00182c91c460bfc1e682f71bf206ac1c88dd085ef017416b81ab1ba6385c82290a51c8205b43b1808e82e7000c1648e23013a017416b81110356192c16883b70a9a479c299869f21ba4bdc95894110a061a4c1a995011bf2452c17b81b71c5d000e1e582c91c4602740d58173000615ac9fe85650eb21e0c4de851f28fa100c20d83171bf20e741f54317813a4ff44de82d7022206ac7238e1b1be2380418b8dd8883748c41f292fe880706ac421805d05ae04446e98e3f1c2e37ac6fe817f0526209c8d6838d0c6a4bfc720400380ba38bc0ce8df902d20b2471181ab07960b5c0db83eb0806000c6e78dc9273e43bc417942b0d3e376a001c52d036e0b5c08894271236200c3fd8de51bde2104877869b0005100e16b81110356391c6ec8e1b062e37c21f5c453022206ac1f58dd718b237221f5c52d036e04441f58635123637ba1f5c4532bb25d420b9c3cb0592388c229809d00ba0b5c08881ab189e321cadf8c8b18fa319462a80910c6a12e4149940302e6067462d43cb843a0b24711809d29062b6c6fc805d05ae384c717839191be38da17fc11103560f2c6eb42c9a34a0b246f342fbab1e195a164c2c903560644b068dd085930444719809d059226f4319821d006e05fc8d6875917190b2610e93db10061fec47b90ef05920bfc04e82fb1c010bfe06590ef2bc2027402e8e4105f7563c99d42c982fe0edc28f8df9246e24a4975409d843a0f3426a82c91c460644149946f05920bfc0c8821d07a60e4404883cd013a533c3fd82fb1bce31c463a8e3509ee13bc9d1851f07d50bee02e8e2f013a38d410e817f05920f4c1e68191299e20044198803119a215c71184d5280e264414982ff08ea58b435692810f2a11042c8942505d21f1417d81f88593044471982c9013a18d471a42c9813a38d40888e33079a))))) (q (q (q (ReplayFast.packedGroup 6 0x24c2c98441285e053c154403f80c2088434b86ab264e035a01bc0370b5a012c003817d00c208848cb81930e52035a01bc5ad232e012c10882130b7608f2013c04b004e1acc34f803704220b1415f820d00aa0b3c110829326f628745c38212806f009c03680a5000e02fc1109587232e16b426a803f0d3e1acc029942d0ffe206c3fd90ef100623dc01b8293008e243c252863309d60e3c0bb82b280db00fc013869f0d66012c0df80a503b6014c16781890441009e013820b009601b403c808b010e1d84052407980f20b82045c03f1a2e224c40280bf284e0882036c30100d9021e0ba81630b6e06f2036c03f00da164c0ba8163037a2614252876c80db00fc4ba81be80ab061c0cd40278416029401f91970b5a561c26a8007027e024c013974303b5012e04e820b00da0884025803f010e1ab4ac39197018613542d686030d360154b728027040d015602a9027037607da043c20b00da0884025803f010e022c26f96610d5a059a045c6ad0379021e0368221009601ccb728087017206ca043c06d0442082c025803f09be4dda036c0bf0097001c34d80ce807f06340cd4007809601b401f81bf041602b426f808700a65b3c11080bf000e000a043c08702de137c0c696610489021e34b80a480f31d840de406d80020074056803f00da082c0df81db014a137c1678221031a0f82036c0ad007e082c03082212d9e06fa01fc03f0159011e149933a807f000400e803f008e01d417782b700da088403082cf05d501b614b80752b0e1354ad54047807e048c036800304be011c0008a4680db01cc036820b026a0c5417a824500f20884062818b26d6073203cc00100c20bc2036c03f04bd012e000801c807f00fc26a804b000601b4003805280db00fc105800109aa0074ad5816e800f000400e820b000e2084ad582f504420184052894923d60732025c001009600fc8cb870b134213fa025c03f09aa1154000801d03b6082c03a804b014a0184110818d19c201841108245119620144bd80c300a5012e167822101224efc309403f82460004ac380790416561c0018001003a05042c78135007e05e4551403f8276561c001846d062a0bd4a5d97428003000434d803f000205f4045919700da28ac01f919700060474000804b08e60eb410580ab0182021c02940ab89aa09640cf818110420aaa043c03109aa47443f88087015604ec410818105e902ae01884d5027a0604acc829c8117047401f80010d46010c2d6808b0156082c056813b014a014c908853505ea0914146824b01d21a3400140e9817e59fc11040ab807e022c4a880010d46010c0368705027602948fe92fd0aba561c610800301d60882045c697000101b60008697007e0474000806d1842022a036c0a9002e01b423892cb252a17cc24340a999e2122424597050be61dca045c001007e28e406286a3000300fc04581db0a8602a41108061000203a4610836905fa275a054c03f023a022c17781db012e02a406286ab048a313405240a9812e00fc08e808b05de000c05486ab0d023fbc10883bd053502a601f811d011602a4358811d011600fc05486b301ea0842054c2ef022d022e045800303b602a412f938f041502a60be808b03b602a42a181b88117097c01f91970156180ca7d820b03b600fc0558603000208840bf85e5232e561c279811d015a06ac05282450116073419a831f052a19a45d0408b8c06000411086ab01160a2cb3f965b05e906aeb2c8244815700fc8cb85ad03b6118c2a181ab037202ac0618221014a0914045817f03770a2ca9041ab807e465c2d681db0422030c2e7823d01160b1414682cf0c6a088401c919d299d05e6249817c807f082c0df811d02f205040d581db000604d401f8543015a06e4110817f18ce097c04c87fb0ffe43bc446939f05ea14d49a680a5223205f4356809311b211243ca81cd033a29920dcc06101d202920d5c179000604d40a0811d015a15340ea93a705ea14b40b5939f14a6209440d891b044206940e683fb048905e608e8179015a06ac05280bf0442030c02982932cfe153417a41ab815a018431f8221137a4e9c9af82f482f306fc01f811d018605e4030822102fe01440a680ad00a6026440187fb1002215c43e90ef10664e7c17a86a901261104a1581c10376596c1228305039a22dc174831f044505e60bc819b817e08820bcc0c3023a06fc0bc808b0c0601cc229809102fe509c40187fb11ee215c466814d0212076c05280ad0c6a111cad88293011e12e4434890f0de214a42d888a710961ab40498441284a16443ca82e9163e1f120bcc179044205fc045818983b602940be829326f505e600081da81eb05fc0bc90a7033605d42c880f50f2a112415181c3033a57fc8b18b1a82df03041104153906e213c160414f851603fa08ec52f076e14bc8e680cf023a010c28e411d837e14bc08e8221076e02fc067411d823a000c105851b029e030c35391a3100623dc0ed805307b202920a7c20b0a36053c8d1880311ee118c297830303b64d34180824512ae02920a7c3b902fe4c440be85b70149047604b80731456033a06bc16f0366091c0dc80d7030e04720a5c17d00a609140df833903b504ae2b28d3d0ad50476125897b1006215c6a381bd189a1aa4170411b8dbe1b2c28040cf819e180c03a81db0236086c110411b80ea) (ReplayFast.packedGroup 6 0x42a2060c053212e030484f858f0a4240840098eaf018a42a406790ab2dca0a843ca90a7208e0a9446c8b7d176d033e02980c52152425c060909f2042004c7578d8d1b12003435490a6801b000425c8521030e02441498635011e54b43b3875d01761fec3ff880500064efc9d187f313b600fc22c800d08ae05540ad40c580a6425c81080131d5e1a5c85396e515c1030606090ab0d3e014c000909700263abc05d800327f21ffc3f9880310ae1fec017856d030e40840488d8d1b1242a406290a70526023c01f81950ece1d747f78265029221dcafb9519224216cc0b98407087e0644158887111b624dc451852308164e8c83c849701ce45ec2c18b78818b0304061c6a9215503060298001212e004c75780bb00064fe4401885720421104a8c8fee817f02dc75740bd8a5e004205cc4b90f2a1644ae440ada106124483540ab940a292c28c40a780b2226c75740a5828a000204ec34926b9024e2908944811700bc18d407989e6105a036c53f058d015600080bb000602f47ad805500f23de4129852f016e39540178f5700da3dbc95a92e72b223df47b3976d1ef501b60008f5700aa01e47bc83a90c6614bc05b8e550176000c6748ced00ea550c9c182731ef619041c54055800202dc7ba808b1ece015403680930d523dec2df8f56812700040458f671eea02dc72a80bb00aa01b42d681a909fa024c0c380bd1eb63dfc2208b3315ed022e0008093011602dc72a80bb00063dd49fc88011066061c05e8f5b00c63d2429380a5013a0994b6686ad1efd029600080b71caa02ec00193f91002444c0c380bd1eb616b40518f7b246a00fc7bf869f1ef9028e2e782648127024c03180010126022c05b8e550176000c7ba93f9100621040c3802f017a3d6c0a08f490352295404e85ad1eae0a2c10c800f277a0794567409d800202dc72a80bb00064fe440091131006215c05e8f5b08da13547ab93f1051602560f782e88127000404580b71caa3dd40c38f6709fa01540d4806d159a1194565408b800202ec00180bd1eb609247ab4079800202dc72a80bb000600bc05e8f5b0a5e1ab4353869b1efe3dec7be8441065e214ca8c8f5680db118c00080132a7a02ec05e80030126022c03c806d25860784b7297068127024c74a408b8002004ca9e80bd0176000c0458495012a4c9c3538f78812b395419f8e608117022c9888e5516b63982045ce951fb6402c4b5808480db01b4356808a81273f6c805896b1975022e7dc8f7f067e418a036c001002654f40d4814700da02ec05e826501160394568408b80060994b6c8ad0810f2aac55487b5153901e674a8eb11caa39bc755833d1cc101b6afb887720bd018e000801300da14ec1d881cb149a018a02ac05500db5a14000405580aa01b403ac00100d608d4b63406d800214ec0e5806c80ab1ab400083b50a760ec402a82ad2d0a0be49ce81ff0a3101b609480638c5659f2030c003026a25b408183c90ae65b947ba4055800201ac29d968706e65d8c1564053817a0002025c0bb0001011629791cd0efa1de428780108063401c4d4401d8a5e1434520877d0021004e05b800180621a9c01886ab0d2e0114000846302950006000804b02fa06fc00080310d525ccc40b804d0d561a5c021804508ea018411084712dda53ec2e587910cd204ec0ed8053012609142f2828b177e2f0400e8013026e1ec43d68bc2808b011401886a702f9012e8d281be808f496cb41404580621a5c0ed8047003a097c33886030062194400080950326011442340478062018412f86ab12ba000401886710c0612b4001403f85262d3a018c03f006200048d2801c807f00c400e80a5037e00fc11080470186012c02a817d00a616dc149854d22fe4f7c17a84d50eb21a7c9b2809311be02b202ac69b009702940ed8031037e00fc11080470186014c684880311ee0f62023c031014a06fc01f82210006011c02980a70d62028a023c1bf014a00c41ef803f803a000406081a1017e06e4029800303b60c4401f825f139e028c8708244807f03040299109048900de07b80f90ac900c60188221014a00dc0be82cf0d36076a01bc0310442029416781db0d3e00c411080c100a6029404984410ec2267412240318062030c01886a300e900c604b8031014a014c0df96e5052654b4049880311ee03148cb869f0b5a011c0ed403180a60294b7280310d5a024a018c1870002037c02994271006029447b885710820a4c0be8109029a16dc12891171322574c9ef86390c6e036442d82452ac2260a013c6290c462122003c53d03be07a40f581ed14d50006000801d0416001c01380cf0d46014c0138007019e1a5c05280270006001c067869f026a060c01880932dca2724b66822109aa20c423991e311e2018a018c031000e009c06786970d461a7c001804b04220b1416a82bf04260c7488c96e5057a223c11091eb222659e41614031804e000c0188007019e1a5c351869f0096060c01b81b305b60a6c81384df092a231a01bc0270006060c09a8007019e1a5c34f804b076e147c01b80a325bd00de0de807906d5009e013806104421a5c35580430096001c02a8037007e0aec10881930c8a04dc8b88212807f010c01386ab0d2e1aa401b804b000e00fcac391970cbe0e3c03682d9141101b626a8061044250b4401880110ae444c0be80610442)) (q (ReplayFast.packedGroup 6 0x465c7b78ce919da0154b63846d022209941a483590e6616944de80f72a862b52011c053232e0044006800302fe04d41329197240a05040068039015229f452a846d14ee157c076860706e61cccb7a8a7e8033014c017849324c24ad43f890250ffa56449fb8469215a426c2b0904a8023014c0068039232e0234001400d8d5a465c030846d001a00442ae8373008601e2008c00108da11c400b8019016600448cb80b7009a02a446c800d004613cc276806109aa43dc001808706261d4c211807900e24fb44de89c107ae035c7bf8fb910424292043c053061609f491482af06a20d34b5281d680c30d6c04f40238e365b2c1a1809d00f226f2006c0010152004446c8471002e00640599197009a050423684d5016e000cb9a86d50d4e0c94021800d022644b4b658701272a0e0c04e84ff018e0dcc01184cd073209d401883270189008e0298141000606b40ab83a528660a1c011806100c7021c0318ab30f822a82031c7b30f762a7a011c3c9019e03d2006c00100a6004423686a7064a02a446c8471002e00640599197009a050487b80b70006018c01181a902ae09f410f80d7214a409c85790b1213a367c75a8da30019018e07580632b9a02e65558319154d018e05c8f7e8047000423680110d4e0c9405488d9232e11c4026814109aa02dc00187d5214a0f2453181d9213a56ac7bf4011800211c400b8019016606bc026846d016e02a4b4381d10046113c0d4953d0f4e015403186d52e6a1a9c02183250faa1c049ca80c70021018e7dc909d05da3ad2011c46d015213b427980bd07521c8402192068033000405480b100321ab4011951f005b0194b8c4023800200b403186e10da602c4238804d08da560400c86ad0152556c05b92090c9a03dc29a855d004602fc8528ead2a861f5205fcabb2a863acc75a8a8b1cc102ee91e800080c71ab423680a921b2010c031834704565b2c3184063803211b48cb8063013f014c1a582610849018e27984ed01ee0fd2016c00108da006427984ed15f25c1413d40198002018c238804d08da1b54b9a844f016200b400c80b70152465c35686a72ab6010c04f81132d961c049ca83cf0706031c1b9827904e2582c1d783f9035254f4583409f8002014c021955b0daa5cd405882b109aa000c06180bf02d206b404f8af921b218c459983992c161c1c06b80bb1d69027e00080532ab60ac426a800325961324ac0834906b22b74a6184ff2d8e098406b83990e1e178485283f9050e027a05fc00100a6010caad86d52e6a02c40a080030782057c3878707022e4b2c56e80bf04de035c01883c90789045e000805315f243643188b33000d030e00080532ab606a4a9e839306e60b2c166827104f2030c55d90a1212a429480f96e51d59030e029814100064b2c26483492986098406180310189018e000805308e2013423686d52e6a113c05882b1016e02a48cb800300c61ab40d4953d2e3216242c58043022e4e543ea90271fea5b0c75a411d80a639fa08bc4cb2506530a07bc0790abe0dca07aca8314f629e4539856f091a1042018c0530061031e265925b09fd02a634f869b0152565c23640a98d2e03dc07a80010756031c035846d01521a5c77e4111800211b49658af881ef000402980c701ee0444b63846d15f21a249658add01ad044634b80f48213014c1a38353089903d602980130d36465c001847104ca01340a080f50072023408840f780a61a6c8cb800301ee48140a083c902120994855811181da29da084c053204e1a6c8cb814881ef1a5c0008053018e004c0bd846c81eb03842b9805312da00e4ac889ba81e30d741ab81d681d711ec0c3857281d3014c83f902725ca3ad2063c0530d360ed48cb912f08e211b434f8265009a565c02185dd018254f406340e5a462000205cc17f0171036600080b1025a15fc0ae828481af1f4406b87bd0f6e1f0c60940d781ae1eec3e08c4481af303c3d98c10813f027c06785910fa1027e0298b45204e027c17140cf80a6409c85282491ffa253473b40c5958a2b7c03e8a568187014c1fe8d7507fd02fe00080b12a2d02ee0299027214a022c7fe8e71049253c205cc1831d79027e42988510ffa22c404f8ec72e8a3b2205ac053016a01cc301825304ca10e45b040b58872094c00980b508d20a3c92240b58002124c24a86031d2a3a8c03596c715f239bcb41842922f648ec088912509aa11c4078804d1ca900e600080bf00a6000405a90211fde0a2c01c80c10172427c29788191f6605b404f880311ee02ec85380cf2676031205dc0c101ae02e600080bb00a602d406090210006052406c90a90172429c067803e8173014c06c90a920423fbc1458039018215c47d9816d013e1fec45680b90185036602990211fde0a2c01c80c101b2429c2b88fb302da027c40088332c061a5485540d980a6408405a8fef051600e4060809b0ff643bc06787e1001e1534af08fb2819f16b49028876816b014c8108fef051603047bc80b52152033c84f967f14b5033e7bc80b52152146c06040b580a6408406790a70c6a3fbc14580390182363c6c5809b100623dc99d8877016a3ecc4de807905f502d602980c11fde408401c80cf214e0a2c04d88031b16363c47b933b10ee02d4b3f909e819f014c8108fef051603040678fb32cfe035e1dc909e819f15c406040c5876e) (q (ReplayFast.packedGroup 6 0x12c0068011012a02d438584ed0356050400180530b9600cc09a96a919da0eea019c5cb0b5a29dc24983b9006606e44d88d73077502d60258011001e000c04b800d0b5a02dc2e585d3016a353c05f8033aa8600cc68f8d1b008d00ce017828b006502fe09a96a919da011a05ac04b001a014c0a08003017e529c06a80b5187d03560e894a714e902fe9f2877b2c2902de00880950355022e014800d12a2145428b806b03660d6409680b30b3e04fc2fd4011a34a003e00680110b96174c05b8cf10366067c007804d2e6206b4278928326161dfc3a9820129920622007c00f001a012c00185ad017d003e007804b000600bc9fb88011066061c05b80110116274cb6680d48117003468d8cf10b96012c001973107ba13542e1808b1fd9003e0258003016e067c0d98cf1002200342d6828b128632ec3f0800f03f608340269731035a0f0c278877e841b33c400685d30b96012c001802f2d52015432294c1142a3d2205bc0290072012c001802f016e47443f887fd27ee3fac0258003005e02dc8e887f10ffa4fdc3fb88572bde00441458d470d521a5c85e40b7a0ea00440258003005e025c9fb880310ae3f8c1458d470d5203a2008c0b7002206ae0258003001a16b40708cbb1fe102de0148039009a00440258003001a02dc0358cf127a25cc40d684d52506426404583a3214102de017909920f60f549fb40118096000c04b800d0b5a0a4c01f80790146564400880e90d3e41f2051c0290071025604a804b00060a4cac880111edd0256025800323421ffc3f98293005e00a400685ad026a250c03f80591fde00447f140798e224682019c0c512f500a605b803300f200342e780291fe25b943568ff4805300cc05b8079001a173c02580030b5a32ec0148d951b22038451f97310746135404590a08053012c001800d0b5a02dc03c8033197604d4145802f27ee200c47b803f0052129428f85270a42196c1db81ab00aa1da48258e211f6d00a601980b700f20a2c00685ad0096000c1248cbb026a00bc9fb88012226200c42b818700520154b9884d5012a155202ac0551eed014e02980a280030dd4000420b80a64792103c41b000108061cb800083ff014cb9541f780a645920f9c0530a0907b64f7800083d3278400041e593ca00020f0c05312d9077e97f800083b71eac00041d9aa0200020eac2d3000107460298502839f014c30641cd80a6277a08ac0530229072e156800083930f1c00041c5a47600020e1c05315b907066498000837f014c66e41bd87d200020ddc053204d06e6b5c800083675b1c00041adaa2200020d5d643000106869b68000833f2be4000419ba2f600020c9d1cb0001063686580008317546c0004189a3f200020c1c0532069060602986b4816702cc000417d80a634c20bdc0531a6901a6034800080cf019c000417980a63a1a0bbc0531ebd05d6029902a82df014c819416780a6408a0b1c053203d057e029900a82b7014c7cb415780a634da0aac0532059053e0298f5a829b014c7cc414b80a63e220a4c0531f2905161658000827f0b44000413d80a6113209dc053205104de02982ae82530b34000412380a6405208bc05304d10446029826080bf017c000410780a60992081c0531f8d03de0298fca81eb014c7e440ed80a63f32075c1cb0001039e0e8800081bf073c00040af815e0002058c0b10001033e0298e82818f014c742406b80d60002014c033016e01e4145800d0b5a012c00182490fc207f465d8135027200bc9fb880310820014ada87ff0fe605cc400911310ae2534a6b84d506ce5cc442d951919d600a205bc03300f2004c00685cf0096000c2d680b704923ac414694e3019d02de0098e6e8067004c05b8e6f016e004c01991a51d5500ce06380b700f2012c0018249051a00342d680130ae600cc6a380cf8d5a3ad2019c03310a6215441d9476818f02dc009800d0b9e3ac205bc00d0b9e02dc08380b7001a173c7f8804b001a173c0818003005e01e42d682490516473c062c80329521ffa05bc69b016d030e0bf95e8817f11ec65d8fea816f012c001800d0b5a01e401f80b7234a426a05bc0790096000c00685ad007e27ac65d8ff280f3014c03c86ad204d02a60299024810f014c80e407980a600342e7902300f2021c009800d0b5a1a6c04fc0531f9a3a248168299030e27c203cc053010e01e46998013001a17442e485ad0d363f347448d450532502492d880306e623dc3198656810f01e402980131cfe014c31a800d0b5a173c0098087011a469404d880311ee5ca432b409b80a650248d18f50811b014c740902b128e3f22043c00d0096000c2d68071005e4fdc40188f72ce601e6029800d0b9e408a038c053002639fa030c0530119008e0298e6d1cf90066a8380008023000457c802f001a16b404d8803223e23dc158865722f618cc195400d8002014c0068039016e465c00180110032008c90281410ae611b411782651cde03b453e85b92b2e1aa47584023800202dc00c8011232e000c011857300c1008e02684708033004400680390152465c0018019004601c4238846d009a3dbc02a839b01cd01c601191970006004406f813500c3014c8cb8141001a00e4054846d04ca5cd453e8a7701da181c9ca8a7f01ce17e2011d197000602a4006803900220064011800100a6481400680390152) (ReplayFast.packedGroup 6 0x496092814187125e22037c14100de29b40f38aa2828304c403781ef03c62cfa08ec627045a0e1c08840db953a01f45b1404b97622eb43db8ba88083567c376401587025e22002ce6f0066036c0258eb1023a0a340068e950b7e010400a8eab19423274124818f1d460634759933b0766050c1b088f311f2002c0fe87f321c6216410b800505c60ba41b3840710ba064206dc04b1d62003474a8015023a00cc02890e0809700540258eaa802b005412b800d1d2a00cc00a814101b604720a0c49500e71a6c01c4015801a3a5401980351d66005401c80ed1d4601ac0308495023a01cc737805f2b7616ec75882a506dd00560398eb30066003474a811d19461ab475a80151d6239bc12495b1051a48846a340dba1c239ba039c0731d6a047474684390066003474a8e6f0512036c07fc6ad0071036e24a85bb01b603fa039c11d1d1a10e47598033001a3a543d794a71cde092414482e910a623c44c98eb10d4e0ee402f82a71d59013e039804e822f01cc0a0411180e6045a083c0730221017e03981068007017c0014139852627f200ec00d0039036625780d882670e84026412f801a2902096c71f03c9048e923804c820b447c02640f986ca013207bc16b23e900060c6800081e7520402640ed80c24ad2074c06121f50396482804c81ab5644026406980d208e2069c1452ba9031609f9226818300346ae40bf801a357a05bccf11ae502d60068d58814f003483040a38212070c0c5408181ca0f5c0ef404b8026003474a85430096000c3538051001a004c74a80710096000c737824921c23ac40518ea3066216ec04040a38026003474a8e6f0096000c8708eb100d6122c35385e11d2a39bc00189130071027e009971f0239026e025801300d6122c2f8819f19e2003404d80b32e2a0fe42008129062609dc1af812f020a013a04dc1f72c760684a644095812e5c3c96195fd039d022e07085730526242c4b54083809a0206353803880eb33ec05886ce809b004c03a804d023a05b40c381490ae2021a026c047092a004c026811c80eb004c08e8047077e040a02cc04900d646a402386e300b101b60238463028e01cc083816f01ee26e414f4059839a03da029c047030603b42df809e80a31254060404d80da011a024c04d00e201240918087008e12440c39311008e118c0e740498d52011c038804d0092048c24892610fe21a5c3fe86a727f2011c01a813b256a0552024c04900e201340238123010e030402c93f90ff622548ed8697015101260dd804700e201443288091009a012401a84530c06048c043817b092201642c993f9030e1fec3ff880112424c443f988332226135c26e88290eae0dc409982090fb6040c11f85b511b61b1441a80d3086a06d40fa404d8246004c0248047006a124402c804d0fe2225c0408083026204e4099811d008e1244029857100db059c47d810280a7011c248814f00ea024402c854308a601b41b985650ac618cc0b481a30eb224842b4942726220cb437b88030ff621f4029935519b6120445487170c120894475884d10e20954218949a80eb011c26a892102da0522036c52f008e053c02c84910a8605240b1815702fa05b457e8075124201b43fd40758a6212bc0238043262205a40c2810d0ad60cb44e8877880db43bc37b84b318ee311c23e85990e861c62029c6f700b212cc23f847d10d2165c2958718809b01240a7888b0ffa011c248804d00e22bf4a13948729a61f1c0c2828709aa16b41968f53029a23ec0a5404d80260474adb80b10ffa011ca139487030a0a1cb23832c8093048c009804718ce0472023c00d02bd00a601480131d4500a601480338096000a014c00d20aa01cc65d80850b7e58b4353907a802306842c5400f82ca1f22006c013001a003c08e400d801a028c009804b0006003c7378ea32cea3acc34b804b0006028c0068013001e3a8c73793370fee215cb3a8eb300525b64758828d1a8e261a006c19f0022022c008803300190046009800f001a00440238cf1033e143c64f877e808f004405180130096000c007800d1cde327c6518ea32cea32947594011809600a40078013008e004405180032db2041c00685ad13322dbc024804d234a11bc26a870b252a5bb42d183730a3e014c53b81eb1cde3a8c7588eab014e0a3413180e90d3e3aca029c11f21b603e405780f28093000c0a0857314ed011e00980290096000cb6c8107001e00340d980750b3e4dd494a93652e6254f40d481410ae62952019c19f036601ac3229683040210a40e2401180063abc2498ea2801f00a4051800f0096000cb6c824d0205003e0198011001e012c001802f001a16b402481e1008d01260088033001e01248d1817680930044007809a808f059c0ff80c5020500ce0258003005e003c01993f7010e010c0ab800d0ba6172c92d865f06e500ce00685d30b96003c0198043010e055c02340338ffe061c2a187f3009600340298011001e000c01780970282078452a807f0352016400685d30b96003c021812302ae0122008c00f0096000c017804d006602549fb87ff10021fcc889801100da170c237814902c613542c7942e812b4694007808680674694007804b000600bc014800d227200443f887fd27ee03d4a0481748023028c00780430096000c017800d21f6048c0ab806b27a20f72007c0a3001e)))) (q (q (ReplayFast.packedGroup 6 0x1ffc06194c11036058c0229598813300cc0098095037601340248037003a05a406c832d000a059c01c9427031a200c05488f72c7102560198095012f013407f4095806e004c019801d02d20014a1387ff111a03643568039092a4c4c88c8ff0806f003401b80131d2901be006905e806f003406c905f006600bc023801d001a0a4c8d087fb0ffe43bc40d8037034606747ce8f67273e566482d84d507524d9431987592369011626a804526c900de0198047001a40dc21c804f003a00dc0cb8f9d007201bc356906280df011c01991a1100220cc017800d2c06416c036ca1b0c660ea2027c293248d00de0068f67003a025c0d389bd0c6600cc0068037206e187c831905501aa03fa01bc033001a25ac81b80470066468440088331006215c149801d02d210e40f44031826a0152013c3c9105241fa00ec0bf0132003401980d9003a009c28685670ad614c429a84d50062067c867862d2596532403781c30306025401b816d0272045201bc04d02da056a018c0270ad6135400e80bf013200340198147013a51ba013c01d017e02640098759004e06fc3c1813f076e081ca33947c804f00cc06c81370062521c40188f713ba412403689b91169007605f80130086003406c869b0d5a00dc00e924d081215949fe856b0e9e14c429a80a5009e026c013812b0dca04dc01886fd257a038caa187d8804f030c01380b6818717b40d940b7801a1ab401b801d081215949fe856b0086493429a80a5009e1a6c3a780bf013200cc04e80c32a861f6458b88ab15f5026e01980d90696041cb13404f8066036408687090f120ca468781072c4e51f200ec69b017e0264021800d0066036426a801d22fe51bc2d681cf092202dc068819f0992013cb1084f707e9013e06c80990d36135405f8033003a00348bf81cf28de1244068819f0d5a004c027812f04d6026a068d07d1fc6050c83d409b833e06cc965892d16ae0f0c0e1870702bd0076356869b017e004c021800d01b20a1c01880d11846046c00e809d033e4b2c2648b5706921de4387809a81a302fc021809d19e2283c0d9409d80660364afe8048806f1ab434d8099008600cc0988117031e00dc50588d901a20274078850b09ee040489e837328fa067c2ae811f005200540b5812c81e300cc08b80370086282c04e81310132159407885310052433c0cf409d813a05ea014c049092200a47f140f18066010c08b8a0b0aca14c4867819f009215ac3ac869b0d5a23640988099017e00d406c808502d63fc47ff829301bb18d48da40d1a31a1adc2b540c3809243f47fa83c9010902961ac835b068e0d4c0a280a4817f004c00240b5885645240c440998026001400680bf0c9615341d480b502da02647d040b5816a1ebc05f854d0c960ea40618047088200cc068869b00bd0346564869b2db1030ea5381c3010259a401081c4817f02d43d78043017e282c09780bc817f003482d8099816a00cc01780470026003406c80bf0186468423480991ed634a47d140c3816a200441980c302fe06140068f9d1ece2b6c81b40c38b22011c220800d006650ac0fc8f9d035e56dc4b540bf82da5914b0140b5817e02d432583a908b902d600680bf016a14bc82d40b5818602fc05a856701a21df400e90a481a300cc00680131212159426a80d918865b7c0cc87fe818700cc00680b512d6045c009804301b214d44de80c32412159461193a501ba133470682751886295a05fc00d016a011c06c80bf0a6a1534061856720be0c1c05340c3801a05fc0c28f6d2cae3d8205fc00d017e06dc7ce40bf802602d4006856d008e036482f829302f902d600680d920be010c0198047001a0a4c8e787fb21de030c05f80f120c61df4a4189310ace142c05a82050a3e06bc0588285071a3e740b68150816b03c41d28033017e030c0218a0b001a13dc28583730aba496c2ca810b008e0a4c01991cf0ff643bc017800d0a86416c05a80c11f3a41540b681b72982311c0358ac101a21cfc0e28925014e1bc401f410b8a3e011c14991cf0ff6024406a93a320c600e434c80a681e302fc06180f1035200cc08581ab0165042e00f801700ce5a54bc4810a8357011c1498033239e200c42b800d05620414172922b20761ab40e841a98086004c06c84f70a160dcca3e8137067503c60218a0b0026036405880f10352142c9fe41a986e64ac410540c3808614d4904868f017e24c2057cf7b018642ba01bc68f2b6e02bc4de8535008600cc0c780370b5224c20ccc81b006600bc00689ec831f0d741a59788830700cca37849501fd05f60028f9d0cce416a072c42d0379036634b80430d520364072852f017a0be48e691770715039606c80e50e425604374838a81cb1aa4353869711b200cc0cc800501b200340a380e50072018402f839f16dd05ee090978881cb039401c416b82d6307c4b78b4081cb428c0729076825b035c85240d98d4e1aa4006869729fe06cc0cf96d50c8a0ee41be812d02f6036490985310676529c867866b01ae01bc831417b8d2e099caad830a828f00e424a814682ef08ac088406f806600e424a806e828304840a0416b82d62cf42b78b3e82d715d44b78c1682cb010c0de869306a617f20afc0d701c5055e0cc800482ab104c1fb827c829b1d842c6852108a612e4a2d87950c6a28ec2a9414ba5ce00120a3c49320a9) (q (ReplayFast.packedGroup 6 0xcc0008049000e08ec01880270066001c0318001009208ec018800d20be0066003801700664fe440188570002012411d80310882164c00c8065006604743d783370476461c604951905ce300c60086e7044e19dc30385e880cb001c1c387af00ca0d4c08340638066001c3d780d700c6005600a806480c700cc0008049000e08ec0188027801a2c2a00bc017000300cc00387af00d6009c06b800111b2064c0324027823a06ca00bc0330092110400b80190066010c00387af004e2fdc5fd871d0f7a2fe41c3862f02ee060403181bd01fa0dea00cc033000e1ebc3538697004e018c0324017801a00cc02480070476004c00b803100321a9c02f406386a60d140884031852601e200bc01d002d007e018818700330074056401795ce3a5a00ac353068a041a003c033002a001c00b8019003e2e3c3e18b82803f1efc3e08b808033001c5b38b690f7a2d8a00bc061000e005406b87af001a02d41d1971b00e601949ce835503da064c8f7801f002e008411b830b050a060443186310caa146200ac01900661ebc0e194a7000e02040368015010e022403140818f5e107c0408064811301f40444081838a0084040408d81ea05d42df808c8113022455987bd156102263d987b7155d021e42f807d0171006600c803280633a742488ea88053061c09340198f5e07dc1c08377000e0064030802900fa00c420e87af010e018e03187b30f7a30b2031cc2b0f6e30ba018c7af03ee0ddc1c08061005201f460e87af03ee0ddc1c08061005201f460d87af03ee0ddc1c08061005201f43d88c1f0f5e10740434029816200a45548a8d15262a9c0ee87b1150e04645554029883a02c43d78029155e1edc55980fd07e100a63d987bd151e2ac454a811903ba2a2200cc00700da00640038b75061a2dba00cc7af083a070c0068013003203ac2154019803a06bc0eb8583033e01240029545024e0282007c01d000a012482c8e71011241d2003c01d0f5e00cc0098113000e011403180a90032003c08481c307060274b8a801508321cc4b6580b3033647bc36686e70dfe007c00b80210a2a1804087828504fa087c257803115d62c6c5878b15159e2c645788b13161a1ce425f86770611003e00c87af000e018c05480450066003c0988125033e009c02480290882029460440198f5e001c03180a90026192c09f80190d2e02bc06540a9a2920624a0f4063800e00cc3d7814100c610ac0074063870607da007c00f0065001e01987af019a001c0a080a9001f003c031807d004d02a607387af010f03f41db8086814358d482c40878f5e0192003c7af014202a4003806480e301c402981670206269404340078f5e0334325813f076a06240e281c921ba00841c4827f07c6001a054c7af019a02a2050c355068a04a40f687350e6202cc36680210a32466c2c5869b014103360e18383152e02740fb87310b1607b443940a98066003c01380a90b15006609f864b0f5e0274019800f004e0edc03e80630712072400c812102ba034a065c129016610b40108395026e09fa00cc01d016a010c00c83b70d361cbc36686c90d9615040ed85fc816b02d446c40c38a26067a05ec01d006601240c68593027502de0ea80fd016502be0ec83830e361a6c5ca86cb02c902b6840849120d102a603e812500c5029600e8013006600340528795015a2f3c74f40a5803a3a645e79064804f02945fd802717f902960528c1d0f7630ba052c7b501dd019610780650f4d02761c1813c813307fc0b34095803a39c40c381711cca0a3472e406d907a1f5a022c01d2b9900de3d781d0806b007436386d10f0d00c600e8169066500b61a583570279009e3d98bf6803b00cc06c8043003a05a401b8035012a011404c802d034a068c0ce8005284e1ffc3f9881b006242bc6d28f7f1f72009c14995992cfe063426a90a5017a030c9b2850f0ef100c601b8033008a00740b4802d034a0014a13880110661ffc40d87f31006215c0ce81a3074a1104036829300f209241278241013a04d401888df1e91027601a882903e207a47d381b1036a35c46b68f6f01ee219cacc809b8df64d82036c045088200dc019801d02d200b40d28005284e200441987ff10361fcc0ce81a3012a00d406c80e1015e3dec7da882903e21644acc907b035e428426a806b01665deca8f402d812a00cc022803701b200b4857806d20fe44247fa406d812a00b400e8169006e011404c80d900260014a138803215e23dc0c690b12b623fd2016c037006600740b48013000a509c40088330ffe1fcc04a81d10132036404d882903f207c42c881af00da428483d951f031a00b40cd406d806e00cc022801d02d2004c0029427100220cc04a81d1013607e42c887ff0fe620a4401885701b23f5c01a81e9207e01b483b409b8066011406c8013000a3f5c04e807900fa092404d8fed008a004c0028033006e00d41d4852f0c9603347f9409d803a00cc01b804502d2004c00294271006215c04a81d101b254647f8409b81b2011400980051fae025401b801d0066237c2c8809b01c2065c7da409b80f201f40f940998072025404c81d10066011406c80bf1fae048a04cc033008a00dc00e8169001a03640d281a30072125404581330009011600e8099033a068c0198013009a012401b803502d2010c0028039029e0524a13818d0196) (ReplayFast.packedGroup 6 0x4c00680110082022c09940118d52001e05f80330002000c0dd8007001e511c3ff881b0fe6061c01d8433087210fc02a84df026a004402d82df2771004600081bb288e1ffc40d87f3030e00ec97184df22e604d401e805b16f6002406486f900fe0c8c120885b1b46219a007c01d00024272003c003000e0004b678f7e800f000400e8f8502fe00ac000801d0376509c3ff881b0fe63e147fe8135007a250c232808480070004006906280031ebc00181d1003a02fc01980010f5e000c3c68083000e2624a8c4007803a000400187af0f1a09740038003006d001e00e800100061ebc1d5878b0dfa457c01994a700c2001c019860300bd001e5b28b670c222d82001c0030d2e000c34d80010006001c007803300be5b6400a801107ee110456440118002000c00a801d0022001c00180010f5e03143a583e7079e2bfa008c003027e0042007c0330106003a00ac3ed07b60312008c00100061ebc1bd80b70042081a007c01d002600cc00087590092013405e8059031a3fbc0b7813b018e0a64b6d4007803a000400383f30f5e074c0b48013000600cc34b869b001e0c9402f86fd040e04fc1db80212c3202dc72c806116a20132003c01d0026000c00087af0d2e003c1928709000e0312007c01d00021ebc34b87a4800f0e6400e81692a7a586410340038066003c0418015001e0034001844105d2214c3fe8019017d000e00a800f0006001c0098011002e001400087590516006c00f87951709007e00e8ff70b8e251200dc01d0b22164c7fb4017802200043ac80bf0516005c2c88ffe802f00741458fff01263fea00ac00f0d4e5b64041400f8f5e060400e8003000e00443d7800d00025c5c00780170f4a1bf4318806708820054300801f06b204243dc978901b5005600e84410f5e00043d286fd149601ac0cf8025008a433c06d87b8801f0074009804700a6003c00a8179029a033a00bc01d0f5e003400097170f4a1bf4318806714960d241a386010a2e067a008c01d0002004400380130eb2072c00b801b1ce2009c0029099005e037200dc0130b2600043ac80052dca25142938fb48023000c00d804300021ddc3c08011081a14dc372859f03660004008866d0006006c3bb80430cc6103429b86a70f021b942d18028802300043c087af00221a9c396401f803a0124009800d0b2641d482c814b1fd5004635382a50002000c00380832db2004433094ff05060f6c5a840118006006c00883470bfe00043c08777008619843f595c68037007400680010f5e1c7c36386d30e3633c4016803500924c842ed8b73038e36aa008c0010f5e43ac000801b07ca0fdc3d781d3050e004c021800d000e000c01882a5002202ec0728285034218cc034818115fe17c4024844116a2007c5fb886502b1007e024824900021d6400f807b236a39ac24880228063006c02180210406068413680b280370074021800d000e000c00087af00620174b8b801100ca019c00d863100c500963d7804a8037006c0128237046207b41af4067803a00043d789ca80cb096c000405d806200043bb878100860a4487340318086001c0018001006200443bb878106fa191429b86a70dca030c014401180021ebc875801d0f5e003400097170086007406f806701661ebc1ac8001002206043d285130c621b2c86c403180861ebc051801d00ba00c400087af00ca49ac1e7406580ba001c00e80010396004c002954517c22bfa031c7af03010176018804300061ebc257818b017601a40c0801d00021ebc2f880aa8063191400087810eee010c3f586a70dca00c4014404b83ee5c540594031808606cc2fa818a8053007400087770f5e459c2d595e32b15001e00087af0e8a4e74b8c91ef003a1c7400087af22c645041aa834d0326008403587452e324e740038029050a12bc05540298f0219943f586e4800f1ebc000914106a6458c0c9871d06aa0d341a280210315000e00087af000e458c8a0819306a60d140838002800f00cc02f86a7000d006600e96df290e05a403a8a22800f0074009800d0476001c1588017003239c401382e310a61ff4478802920d2521c75c4029888a0002013c01d002639c400680010eb242e47fd8ebb00ba41aa00cc013006600640138013001a5b9474f8e750b7e0c82013c0331d8a400422093f9051625e200cc0130032110417388530ffa4fe4758401980021d6422096e505ce214c478809f26cd005e00e801300e100560b380992de5003e00e808d008d001e0038015070e0e141bc823b0066017c312801d0f5e00340008013006606cc0248325000a003c00b8021016606bc0144017802e000413e83f7030e2bfa00bc01d00020f9c1cc8aff021a349200ac23b0066001c0838229045a08ac00e835b06a60d3c0de800d00021ebc0aa8015050e0a941f28a4b2e2e48a414287070dfa18cc0d9804915fe11040248013001a00043ac82e910a623c432c905f003e03ec4328bf6802b0074000835b06a60d3c0de815500261ebc0e087e50c9e0f3c0d9804915fe110404a804a800f1ebc1bf8109002900063d780010212001c1bf8015820e00ca000c0bf006600040248441002e001c11d93f910061ffc42b87f3004e57c400a8fe705d100560188033000e1ebc00c801501ad00c60138001002e001c11d869700664fe43ff87f32be20124018907a804f))) (q (ReplayFast.packedGroup 4 0x3fc488c80fe80230a4c3548ff0801300740198249002600141458439000e00340049059206e1aa482f8011197600fc3f081e3014e07ec0ef894104850046004800d000e1aa482f86ad10ed00260198013000a0a2c00394870ffe22346db80fe800f000400e8007001a06ec0e884151d6a418c84e8ff5288e200c3ff88f7111a00cc9738db720fe00e40c690b12b621a9c8574007800e1ab4004400b8026003474a400980260014019803900220034003802f0012002c9fb87ff0fe603a482a400b803a00bc82b80d501da41a434a906a80130074019802f007201840088047086610e421f800d0026394c00380151ed235846b181350d52486483487ff0fe6206c03f800b001252c449d85510136016a00ac011001a001c00a86a920bd005600e800d006600440098e53005e4fdc3ff881b002e030400a4017a5c6339200ac01d0022011c149803900660414158819b035e018401793f70ffe1fcc0b98475001a004c7298015142e10cc21f805702a500560008293020a018401793f70ffe1fcc0b988011066200c3f38857100a1fec0488433087e023c31a803f096206543b3875d0b5e064443388db11a6204c48a84570a4605849df88690cf201da008c039002600cc00380110d52007424a857301f23ae496f8e5a802300740198495009a) (q (ReplayFast.packedGroup 3 0x215c00c801b004601f4158819b035e008435680092342200c47b8005003e003c0014011802202fa007d46f0a965172002c013000a0094007804d0039009600780118012001c01c400f8d5a003a004c0090022055a003c007009d003600681468047001c0f44001800206ea010c00703e9007e00090b0803b007409d401b800e0b9200cc00705d1005e000907e802b00047fa4011803a0004004808300220054353805100724c4c7fa40158d520022008c0090002003435490628013002400080390d5a42ba004c0bf009a01bc24a95fa800f00cc0038097001a00247ed8013000a001c01980090022521c3ff888d0d52) (ReplayFast.packedGroup 2 0xcc00280030002001400b8005017e000402492e70029001600280010d5a01240048039000e002a002c0010d5a0034024800921c200e40798fe28003001404b8000800b002400288310ffa468405f40058012001414980be800b00440c68005001202fc8d081871006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35944 : (runProg 6 (evenMask 217) (s35944,get4 s35944 0) p35944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [52, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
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
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [4] 0 0 (by decide))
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
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h44 h72 h80 h82 h85 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u103 := (R u120 (R u104 (R u72 Z2047 72) 104) 120)
  have u102 := (R u120 (R u104 (R u72 Z2053 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2056 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2057 72) 104) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s35944 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3376,(R Z7564 u82 82),(R u1 Z3 1)⟩,⟨(R Z852 u21 21),Z4532,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1552,(R Z5732 u112 112),Z1552,Z1552⟩,⟨Z2646,Z6777,Z2646,Z2646⟩⟩,⟨⟨(R Z163 u8 8),Z3613,Z7784,(R Z163 u8 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4949,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1789,Z6014,Z1789,Z1789⟩,⟨(R Z2830 u56 56),Z6976,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z500,Z3824,Z500,Z500⟩,⟨(R u120 Z1245 120),Z5146,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R Z2167 u108 108),(R (R Z6267 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2975 121),Z7108,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4216 u100 100),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u91 Z1426 91),(R Z5400 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2424,(R (R Z6631 u44 44) u108 108),Z2424,Z2424⟩,⟨Z3202,Z7279,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3441,(R (R Z7669 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u27 Z938 27),Z4612,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1590 91),(R Z5774 u100 100),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2677,Z6833,Z2677,Z2677⟩⟩,⟨⟨(R u72 Z287 72),Z3656,(R (R Z7824 u44 44) u108 108),(R u72 Z287 72)⟩,⟨(R u85 Z1125 85),Z5011,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1881 37),(R (R Z6075 u44 44) u108 108),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u120 Z2894 120),Z7000,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3866,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1327,Z5181,Z1327,Z1327⟩,⟨(R u37 Z2278 37),(R Z6377 u82 82),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7141,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z715,Z4292,Z715,Z715⟩,⟨(R u85 Z1493 85),Z5438,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u121 Z2519 121),(R (R Z6650 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3241,Z7357,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,Z7699,(R u1 Z45 1)⟩,⟨Z995,Z4684,Z995,Z995⟩,⟨(R u16 Z1626 16),Z5861,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u101 Z2732 101),Z6876,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z3742,Z7844,(R u104 (R u72 Z395 72) 104)⟩,⟨(R Z1174 u21 21),Z5071,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u57 Z2070 57),Z6134,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2925 57),Z7028,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3950,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u27 Z1377 27),(R Z5276 u100 100),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2325,Z6482,Z2325,Z2325⟩,⟨(R u57 Z3118 57),Z7171,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z734 16),Z4372,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1515,Z5501,Z1515,Z1515⟩,⟨Z2561,Z6704,Z2561,Z2561⟩,⟨Z3280,Z7390,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3568,(R (R Z7752 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R Z1036 u82 82),Z4912,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5981,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2781 120),(R (R Z6925 u44 44) u108 108),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z462,Z3780,Z462,Z462⟩,⟨(R Z1222 u8 8),(R Z5095 u112 112),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2136,Z6185,Z2136,Z2136⟩,⟨(R u121 Z2943 121),(R Z7054 u82 82),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4132,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1394,(R Z5363 u100 100),Z1394,Z1394⟩,⟨Z2374,Z6545,Z2374,Z2374⟩,⟨Z3172,Z7238,Z3172,Z3172⟩⟩,⟨⟨(R u16 Z781 16),Z4460,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1533,(R Z5591 u112 112),Z1533,Z1533⟩,⟨Z2594,Z6747,Z2594,Z2594⟩,⟨Z3320,(R Z7529 u82 82),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3384,Z7643,(R u1 Z9 1)⟩,⟨Z887,Z4552,Z887,Z887⟩,⟨(R u27 Z1559 27),(R Z5737 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2651,(R Z6796 u82 82),Z2651,Z2651⟩⟩,⟨⟨(R u72 Z173 72),Z3632,Z7789,(R u72 Z173 72)⟩,⟨Z1106,Z4963,Z1106,Z1106⟩,⟨(R (R Z1813 u100 100) u103 103),Z6022,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u120 Z2837 120),Z6980,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z506,Z3835,Z506,Z506⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5154 u100 100),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2193 u44 44),Z6286,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2979 121),Z7116,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4232,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1430 91),Z5405,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2432 u103 103) u112 112),(R (R Z6637 u44 44) u108 108),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3206,(R Z7308 u82 82),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3447,Z7674,(R u65 Z33 65)⟩,⟨(R u91 Z964 91),Z4628,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1597 91),(R Z5782 u100 100),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u120 Z2684 120),Z6854,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R Z322 u8 8),Z3665,(R (R Z7828 u44 44) u108 108),(R Z322 u8 8)⟩,⟨Z1135,(R Z5040 u112 112),Z1135,Z1135⟩,⟨(R (R u37 Z1888 37) u38 38),Z6094,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7006,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3875,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1345,Z5192,Z1345,Z1345⟩,⟨(R u37 Z2287 37),(R Z6394 u82 82),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3076 u44 44),(R (R Z7152 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z719 u80 80),Z4312,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1502,(R Z5457 u112 112),Z1502,Z1502⟩,⟨(R u121 Z2532 121),Z6658,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3260,Z7364,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3510,(R (R Z7715 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z1001,Z4704,Z1001,Z1001⟩,⟨(R Z1655 u80 80),(R (R Z5926 u44 44) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u101 Z2740 101),Z6882,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u1 Z408 1),Z3747,Z7852,(R u1 Z408 1)⟩,⟨(R u85 Z1178 85),Z5077,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2093 121),(R (R Z6143 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2931 121),Z7036,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z618,Z4068,Z618,Z618⟩,⟨(R u91 Z1381 91),Z5316,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2335,(R (R Z6505 u44 44) u108 108),Z2335,Z2335⟩,⟨(R u121 Z3137 121),(R (R Z7181 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z764,(R Z4396 u112 112),Z764,Z764⟩,⟨Z1519,Z5508,Z1519,Z1519⟩,⟨Z2570,Z6714,Z2570,Z2570⟩,⟨(R u120 Z3292 120),(R Z7506 u82 82),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,Z7756,(R u65 Z126 65)⟩,⟨Z1040,Z4925,Z1040,Z1040⟩,⟨(R Z1735 u38 38),Z5986,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 Z2792 120),(R Z6948 u82 82),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z475,Z3789,Z475,Z475⟩,⟨(R (R Z1227 u8 8) u56 56),Z5102,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2140 u44 44),(R (R Z6206 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2947 57),Z7064,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z671,Z4148,Z671,Z671⟩,⟨(R u27 Z1398 27),Z5371,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2380 u102 102),Z6562,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3178,Z7251,Z3178,Z3178⟩⟩,⟨⟨(R u16 Z789 16),(R Z4476 u100 100),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1537,(R Z5616 u100 100),Z1537,Z1537⟩,⟨Z2616,Z6758,Z2616,Z2616⟩,⟨Z3327,(R Z7538 u82 82),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3390,Z7649,(R u1 Z16 1)⟩,⟨Z898,(R Z4568 u100 100),Z898,Z898⟩,⟨(R u27 Z1566 27),Z5751,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2661,(R Z6805 u82 82),Z2661,Z2661⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3639,Z7794,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1110,Z4978,Z1110,Z1110⟩,⟨Z1822,Z6028,Z1822,Z1822⟩,⟨Z2850,Z6988,Z2850,Z2850⟩⟩,⟨⟨Z510,Z3841,Z510,Z510⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5171,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2211,(R Z6358 u82 82),Z2211,Z2211⟩,⟨Z2998,Z7128,Z2998,Z2998⟩⟩,⟨⟨Z691,Z4256,Z691,Z691⟩,⟨Z1470,Z5416,Z1470,Z1470⟩,⟨(R u16 Z2445 16),(R (R Z6642 u44 44) u108 108),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3210,(R Z7317 u82 82),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3470,Z7680,(R u1 Z37 1)⟩,⟨(R u91 Z977 91),Z4648,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u16 Z1609 16),Z5829,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R Z2697 u100 100),(R (R Z6865 u44 44) u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u72 Z334 72),Z3706,(R (R Z7832 u44 44) u108 108),(R u72 Z334 72)⟩,⟨Z1148,Z5055,Z1148,Z1148⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R Z6114 u82 82),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u120 (R u104 Z2904 104) 120),(R (R Z7019 u44 44) u108 108),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨Z565,Z3881,Z565,Z565⟩,⟨Z1356,Z5216,Z1356,Z1356⟩,⟨(R u101 Z2307 101),(R (R Z6465 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3101 u108 108),(R (R Z7156 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u16 Z725 16),(R Z4332 u100 100),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1506,Z5463,Z1506,Z1506⟩,⟨Z2547,Z6678,Z2547,Z2547⟩,⟨Z3265,(R (R Z7378 u44 44) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z88,Z3545,Z7720,Z88⟩,⟨Z1007,Z4732,Z1007,Z1007⟩,⟨Z1659,Z5958,Z1659,Z1659⟩,⟨Z2753,Z6906,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z424 1),Z3754,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1190 85),Z5082,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2106 121),Z6155,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2935 121),Z7042,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z642,(R Z4084 u100 100),Z642,Z642⟩,⟨(R u91 Z1385 91),Z5334,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2348,Z6518,Z2348,Z2348⟩,⟨(R u121 Z3144 121),(R Z7203 u82 82),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z770,Z4416,Z770,Z770⟩,⟨Z1525,(R Z5545 u100 100),Z1525,Z1525⟩,⟨Z2581,(R (R Z6724 u44 44) u108 108),Z2581,Z2581⟩,⟨(R u120 Z3301 120),(R Z7513 u82 82),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨Z139,Z3579,Z7767,Z139⟩,⟨(R u85 Z1072 85),Z4937,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6002 u44 44) u108 108),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2806,(R Z6953 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z482,Z3811,Z482,Z482⟩,⟨(R u72 Z1235 72),(R Z5120 u112 112),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2152,Z6218,Z2152,Z2152⟩,⟨(R u57 Z2951 57),(R Z7084 u82 82),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z675 16),(R Z4164 u112 112),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u27 Z1402 27),(R Z5376 u100 100),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,(R (R Z6575 u44 44) u108 108),Z2389,Z2389⟩,⟨Z3182,Z7259,Z3182,Z3182⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4492,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1543,(R Z5688 u112 112),Z1543,Z1543⟩,⟨Z2630,Z6762,Z2630,Z2630⟩,⟨Z3352,(R (R (R Z7549 u44 44) u82 82) u108 108),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,Z7655,(R u65 Z21 65)⟩,⟨Z906,(R Z4588 u100 100),Z906,Z906⟩,⟨(R u91 Z1580 91),(R Z5767 u100 100),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2670 u56 56),Z6826,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3645,(R (R Z7820 u44 44) u108 108),(R (R Z269 u8 8) u38 38)⟩,⟨Z1114,Z4999,Z1114,Z1114⟩,⟨(R (R Z1843 u40 40) u44 44),Z6062,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u120 Z2890 120),Z6996,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3860,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1307,(R Z5176 u112 112),Z1307,Z1307⟩,⟨(R Z2220 u108 108),(R (R (R Z6373 u44 44) u82 82) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7135,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z705,(R Z4273 u100 100),Z705,Z705⟩,⟨(R u85 Z1481 85),Z5426,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u57 Z2493 57),(R (R Z6646 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3232,Z7340,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3486,Z7691,(R u1 Z41 1)⟩,⟨Z985,(R Z4668 u112 112),Z985,Z985⟩,⟨(R u16 Z1620 16),(R Z5851 u112 112),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u37 Z2708 37),Z6871,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u72 Z385 72),Z3718,Z7840,(R u72 Z385 72)⟩,⟨Z1157,Z5062,Z1157,Z1157⟩,⟨(R u37 Z1972 37),Z6124,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2917 57),Z7024,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u16 Z582 16),Z3891,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1364 27),(R Z5261 u112 112),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2316 101),Z6469,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3106 57),Z7163,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z729 16),Z4348,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1511,Z5494,Z1511,Z1511⟩,⟨Z2554,Z6694,Z2554,Z2554⟩,⟨Z3271,(R (R Z7382 u44 44) u108 108),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3551,(R (R Z7748 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z1013,Z4907,Z1013,Z1013⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5966,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6913,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3765,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1202,Z5089,Z1202,Z1202⟩,⟨Z2124,Z6167,Z2124,Z2124⟩,⟨(R u121 Z2939 121),Z7049,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z648,Z4112,Z648,Z648⟩,⟨(R u91 Z1390 91),Z5346,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2354 u38 38),(R (R Z6541 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3158,(R Z7209 u82 82),Z3158,Z3158⟩⟩,⟨⟨(R Z774 u80 80),Z4436,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1529,Z5572,Z1529,Z1529⟩,⟨(R Z2590 u82 82),Z6729,(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨(R Z3313 u112 112),(R Z7522 u82 82),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨Z151,Z3596,(R (R Z7778 u44 44) u108 108),Z151⟩,⟨(R u85 Z1083 85),Z4944,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1773,Z6006,Z1773,Z1773⟩,⟨Z2825,Z6971,Z2825,Z2825⟩⟩,⟨⟨Z489,Z3817,Z489,Z489⟩,⟨(R u72 Z1241 72),Z5139,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2163,Z6249,Z2163,Z2163⟩,⟨(R u57 Z2955 57),(R Z7089 u82 82),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z679,Z4184,Z679,Z679⟩,⟨(R u91 Z1422 91),(R Z5381 u100 100),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2406,Z6590,Z2406,Z2406⟩,⟨Z3194,(R (R Z7274 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4512,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1548,(R Z5714 u100 100),Z1548,Z1548⟩,⟨Z2641,(R (R Z6772 u44 44) u108 108),Z2641,Z2641⟩,⟨Z3359,(R Z7554 u82 82),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,Z7633,(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4536,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1553,(R Z5733 u112 112),Z1553,Z1553⟩,⟨Z2647,Z6778,Z2647,Z2647⟩⟩,⟨⟨(R Z164 u8 8),Z3616,Z7785,(R Z164 u8 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4951,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1791,Z6016,Z1791,Z1791⟩,⟨(R Z2831 u56 56),Z6977,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z501,Z3825,Z501,Z501⟩,⟨(R u120 (R u72 Z1246 72) 120),Z5147,(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨Z2168,Z6277,Z2168,Z2168⟩,⟨(R u121 Z2976 121),(R (R Z7111 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z684 16),Z4220,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u91 Z1427 91),(R Z5401 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2427,(R (R Z6632 u44 44) u108 108),Z2427,Z2427⟩,⟨Z3203,Z7280,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3443,(R (R Z7670 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u27 Z941 27),Z4616,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1591 91),(R Z5776 u100 100),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u120 Z2678 120),(R (R Z6841 u44 44) u108 108),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3660,(R (R Z7825 u44 44) u108 108),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1129 85),(R (R Z5014 u100 100) u112 112),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1883 37),(R (R Z6076 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 (R u104 Z2895 104) 120),(R (R Z7002 u44 44) u108 108),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3868,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1329,Z5184,Z1329,Z1329⟩,⟨(R u37 Z2281 37),(R Z6378 u82 82),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3073 u44 44),Z7142,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z716,Z4296,Z716,Z716⟩,⟨Z1496,Z5441,Z1496,Z1496⟩,⟨(R u121 Z2523 121),(R (R Z6651 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3251,Z7359,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,(R (R Z7712 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z996,Z4688,Z996,Z996⟩,⟨Z1628,Z5862,Z1628,Z1628⟩,⟨(R u101 Z2734 101),Z6877,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3743,Z7845,(R u104 (R u72 Z398 72) 104)⟩,⟨(R u85 Z1175 85),Z5072,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u57 Z2074 57),Z6136,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2926 57),Z7033,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4052,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1378 91),(R Z5292 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2329,Z6485,Z2329,Z2329⟩,⟨(R u57 Z3123 57),Z7172,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z739,Z4380,Z739,Z739⟩,⟨Z1516,Z5502,Z1516,Z1516⟩,⟨Z2563,Z6706,Z2563,Z2563⟩,⟨Z3283,(R Z7501 u82 82),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3569,(R (R Z7753 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R Z1037 u82 82),(R Z4914 u112 112),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1712,Z5982,Z1712,Z1712⟩,⟨Z2784,Z6927,Z2784,Z2784⟩⟩,⟨⟨Z469,Z3783,Z469,Z469⟩,⟨(R (R Z1224 u8 8) u56 56),Z5099,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2137,Z6189,Z2137,Z2137⟩,⟨(R u121 Z2944 121),Z7059,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4136,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1395 27),(R Z5366 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2376 u102 102) u112 112),Z6547,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3173,(R (R Z7241 u44 44) u108 108),Z3173,Z3173⟩⟩,⟨⟨(R u16 Z783 16),Z4464,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1534,Z5596,Z1534,Z1534⟩,⟨Z2595,(R Z6750 u82 82),Z2595,Z2595⟩,⟨Z3321,(R (R (R Z7532 u44 44) u82 82) u108 108),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3385,(R (R Z7645 u44 44) u108 108),(R u1 Z10 1)⟩,⟨Z892,(R Z4556 u100 100),Z892,Z892⟩,⟨(R u27 Z1560 27),Z5741,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2655,(R (R (R Z6799 u44 44) u82 82) u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u72 Z179 72),Z3633,Z7791,(R u72 Z179 72)⟩,⟨Z1107,Z4968,Z1107,Z1107⟩,⟨(R (R Z1814 u100 100) u103 103),Z6024,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2839 120),Z6982,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z507,Z3837,Z507,Z507⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5156 u100 100),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2194 u44 44),(R Z6353 u82 82),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2980 121),Z7119,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z688,Z4244,Z688,Z688⟩,⟨Z1446,Z5407,Z1446,Z1446⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R Z6638 u44 44) u108 108),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3207,(R Z7310 u82 82),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3449,Z7675,(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z967 91),Z4632,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1598 91),(R Z5786 u100 100),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u120 Z2686 120),Z6855,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R Z323 u8 8),Z3666,(R (R Z7829 u44 44) u108 108),(R Z323 u8 8)⟩,⟨Z1136,(R Z5041 u112 112),Z1136,Z1136⟩,⟨(R u101 Z1898 101),Z6098,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 (R u104 Z2901 104) 120),(R (R Z7016 u44 44) u108 108),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R u91 Z555 91),Z3876,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1352,Z5193,Z1352,Z1352⟩,⟨(R u37 Z2290 37),(R Z6398 u82 82),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3077 u44 44),(R (R Z7153 u44 44) u108 108),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R Z721 u80 80),Z4320,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1503,Z5458,Z1503,Z1503⟩,⟨Z2537,Z6660,Z2537,Z2537⟩,⟨Z3262,Z7368,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,(R (R Z7716 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1002,Z4708,Z1002,Z1002⟩,⟨(R Z1656 u80 80),Z5938,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6883,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3749,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1186 85),(R Z5078 u100 100),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2096 121),(R (R Z6144 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2932 121),Z7037,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z631,Z4072,Z631,Z631⟩,⟨(R u91 Z1382 91),Z5321,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2341,Z6509,Z2341,Z2341⟩,⟨(R u121 Z3138 121),Z7182,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z765,Z4400,Z765,Z765⟩,⟨Z1520,(R Z5532 u100 100),Z1520,Z1520⟩,⟨Z2573,Z6715,Z2573,Z2573⟩,⟨Z3294,(R Z7509 u82 82),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,Z7757,(R u65 Z127 65)⟩,⟨(R Z1041 u82 82),Z4926,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1737 u38 38),Z5990,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u120 Z2794 120),(R Z6949 u82 82),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z478,Z3792,Z478,Z478⟩,⟨(R u120 Z1231 120),(R Z5108 u112 112),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2143 u44 44),(R (R Z6207 u44 44) u108 108),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2948 57),Z7066,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z672 16),(R Z4152 u100 100),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u27 Z1399 27),Z5372,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2381 u102 102) u112 112),Z6566,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3179,Z7254,Z3179,Z3179⟩⟩,⟨⟨(R u16 Z790 16),Z4480,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1540,Z5641,Z1540,Z1540⟩,⟨Z2618,Z6759,Z2618,Z2618⟩,⟨Z3339,(R (R (R Z7546 u44 44) u82 82) u108 108),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3403,Z7650,(R u1 Z17 1)⟩,⟨Z901,(R Z4572 u100 100),Z901,Z901⟩,⟨(R u27 Z1570 27),Z5752,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2662,(R (R Z6822 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3641,Z7795,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1111,(R Z4984 u112 112),Z1111,Z1111⟩,⟨Z1828,Z6030,Z1828,Z1828⟩,⟨(R Z2858 u103 103),Z6992,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z511,Z3854,Z511,Z511⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5172 u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2214,(R Z6362 u82 82),Z2214,Z2214⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7130 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z702,Z4264,Z702,Z702⟩,⟨(R Z1473 u21 21),Z5417,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u16 Z2451 16),(R (R Z6643 u44 44) u108 108),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3211,Z7334,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3472,Z7682,(R u1 Z38 1)⟩,⟨(R u91 Z979 91),(R Z4652 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u16 Z1614 16),(R Z5840 u112 112),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2700,(R (R Z6866 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3708,Z7833,(R (R Z352 u69 69) u103 103)⟩,⟨Z1154,Z5056,Z1154,Z1154⟩,⟨(R u37 Z1969 37),(R Z6115 u82 82),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 (R u104 Z2905 104) 120),(R (R Z7020 u44 44) u108 108),(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨(R u16 Z570 16),Z3882,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R Z1357 u82 82),(R Z5251 u112 112),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u101 Z2310 101),(R (R Z6466 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3102 u108 108),(R (R Z7157 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u16 Z726 16),Z4336,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1507,(R Z5472 u100 100),Z1507,Z1507⟩,⟨Z2548,Z6682,Z2548,Z2548⟩,⟨Z3267,(R (R Z7379 u44 44) u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3546,Z7721,(R u1 Z89 1)⟩,⟨Z1008,Z4904,Z1008,Z1008⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5962,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2771,Z6907,Z2771,Z2771⟩⟩,⟨⟨Z429,Z3756,Z429,Z429⟩,⟨Z1194,Z5083,Z1194,Z1194⟩,⟨Z2112,Z6158,Z2112,Z2112⟩,⟨(R u121 Z2936 121),Z7043,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z643,Z4088,Z643,Z643⟩,⟨(R u91 Z1387 91),Z5335,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2350 u38 38),Z6525,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3149 121),(R Z7204 u82 82),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4424,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1526,(R Z5546 u100 100),Z1526,Z1526⟩,⟨Z2584,Z6726,Z2584,Z2584⟩,⟨Z3303,(R (R (R Z7515 u44 44) u82 82) u108 108),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z141,Z3589,Z7768,Z141⟩,⟨(R u85 Z1073 85),Z4940,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1762 u100 100),(R (R Z6003 u44 44) u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2819,(R Z6956 u82 82),Z2819,Z2819⟩⟩,⟨⟨Z484,Z3813,Z484,Z484⟩,⟨(R u120 Z1236 120),(R Z5131 u112 112),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2160,(R Z6237 u82 82),Z2160,Z2160⟩,⟨(R u57 Z2952 57),(R Z7085 u82 82),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z676,Z4168,Z676,Z676⟩,⟨(R u27 Z1403 27),(R Z5377 u100 100),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,(R (R Z6576 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3184,Z7264,Z3184,Z3184⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4496,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1544,(R Z5690 u112 112),Z1544,Z1544⟩,⟨Z2632,Z6763,Z2632,Z2632⟩,⟨Z3353,(R (R (R Z7550 u44 44) u82 82) u108 108),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3415,Z7656,(R u65 Z22 65)⟩,⟨Z908,(R Z4596 u112 112),Z908,Z908⟩,⟨(R u91 Z1584 91),(R (R Z5771 u100 100) u112 112),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2672 u56 56),Z6827,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3649,(R (R Z7821 u44 44) u108 108),(R (R Z270 u8 8) u38 38)⟩,⟨Z1115,(R Z5002 u100 100),Z1115,Z1115⟩,⟨(R (R Z1844 u40 40) u44 44),Z6066,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6997,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u27 Z524 27),Z3861,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1318,(R Z5177 u112 112),Z1318,Z1318⟩,⟨(R Z2221 u108 108),(R (R (R Z6374 u44 44) u82 82) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7136,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z706,(R Z4276 u100 100),Z706,Z706⟩,⟨(R u85 Z1482 85),Z5428,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u57 Z2497 57),(R (R Z6647 u44 44) u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3233,(R (R Z7346 u44 44) u108 108),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,Z7693,(R u1 Z42 1)⟩,⟨Z989,(R Z4669 u112 112),Z989,Z989⟩,⟨Z1621,(R Z5852 u112 112),Z1621,Z1621⟩,⟨(R u37 Z2712 37),Z6873,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3719,Z7841,(R u104 (R u72 Z386 72) 104)⟩,⟨Z1158,Z5065,Z1158,Z1158⟩,⟨(R u37 Z1973 37),Z6126,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2918 57),Z7025,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z593,Z3914,Z593,Z593⟩,⟨(R u27 Z1365 27),Z5262,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2317 101),Z6473,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3110 57),Z7167,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 Z731 16),Z4352,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1512,Z5496,Z1512,Z1512⟩,⟨Z2557,Z6697,Z2557,Z2557⟩,⟨Z3274,Z7386,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3563,(R (R Z7749 u44 44) u108 108),(R u1 Z99 1)⟩,⟨Z1014,Z4908,Z1014,Z1014⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5968,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2778 u38 38),Z6914,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z443 65),Z3774,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1203,Z5090,Z1203,Z1203⟩,⟨Z2126,(R Z6177 u82 82),Z2126,Z2126⟩,⟨(R u121 Z2940 121),Z7050,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z654,Z4116,Z654,Z654⟩,⟨(R u91 Z1391 91),Z5352,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2355 u38 38),(R (R Z6542 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3161,(R (R Z7231 u44 44) u108 108),Z3161,Z3161⟩⟩,⟨⟨(R Z775 u80 80),(R Z4444 u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1530,Z5574,Z1530,Z1530⟩,⟨(R Z2591 u82 82),Z6730,(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨Z3317,(R (R (R Z7524 u44 44) u82 82) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z157,Z3602,(R (R Z7779 u44 44) u108 108),Z157⟩,⟨(R u85 Z1086 85),(R Z4945 u112 112),(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨Z1775,Z6010,Z1775,Z1775⟩,⟨(R Z2827 u56 56),Z6972,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z496,Z3818,Z496,Z496⟩,⟨(R u120 Z1242 120),(R Z5141 u112 112),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2164 u108 108),Z6257,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2956 57),(R Z7091 u82 82),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z680,Z4188,Z680,Z680⟩,⟨(R u91 Z1423 91),(R Z5383 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2407,Z6594,Z2407,Z2407⟩,⟨Z3198,(R (R Z7275 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z830,(R Z4516 u100 100),Z830,Z830⟩,⟨Z1549,(R Z5715 u100 100),Z1549,Z1549⟩,⟨Z2642,Z6773,Z2642,Z2642⟩,⟨Z3372,(R Z7555 u82 82),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,(R (R Z7636 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4544,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1554 27),(R Z5735 u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2649,(R Z6794 u82 82),Z2649,Z2649⟩⟩,⟨⟨(R Z166 u8 8),Z3619,Z7786,(R Z166 u8 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4957,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1811,Z6018,Z1811,Z1811⟩,⟨(R u120 Z2833 120),Z6978,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z503,Z3830,Z503,Z503⟩,⟨(R u120 (R u72 Z1247 72) 120),(R Z5151 u100 100),(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨(R Z2169 u108 108),Z6278,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2977 121),Z7114,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z685 16),Z4224,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1428 91),(R Z5402 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2429 u103 103) u112 112),(R (R Z6633 u44 44) u108 108),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3204,Z7282,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3445,(R (R Z7671 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),Z4620,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1592 91),(R Z5778 u100 100),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u120 Z2680 120),Z6847,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z300,Z3661,(R (R Z7826 u44 44) u108 108),Z300⟩,⟨(R u85 Z1130 85),(R Z5020 u100 100),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1885 37),Z6086,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2896 120),Z7003,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3873,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1330,Z5190,Z1330,Z1330⟩,⟨(R u37 Z2284 37),(R Z6381 u82 82),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3074,Z7143,Z3074,Z3074⟩⟩,⟨⟨Z717,Z4304,Z717,Z717⟩,⟨Z1500,Z5443,Z1500,Z1500⟩,⟨(R u121 Z2525 121),(R (R Z6652 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3258,Z7361,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3508,(R (R Z7713 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z999,Z4692,Z999,Z999⟩,⟨(R Z1653 u80 80),Z5872,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6880,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3745,Z7846,(R (R u72 Z400 72) u80 80)⟩,⟨(R u85 Z1176 85),Z5073,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u57 Z2076 57),(R (R Z6141 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2929 57),Z7034,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4060,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1379 91),(R Z5297 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2330,Z6488,Z2330,Z2330⟩,⟨(R u121 Z3132 121),(R Z7174 u82 82),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z750,(R Z4384 u100 100),Z750,Z750⟩,⟨Z1517,Z5506,Z1517,Z1517⟩,⟨Z2565,Z6710,Z2565,Z2565⟩,⟨(R Z3289 u56 56),(R Z7502 u82 82),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3570,Z7754,(R u65 Z118 65)⟩,⟨(R Z1038 u82 82),Z4920,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1726,Z5984,Z1726,Z1726⟩,⟨Z2788,Z6929,Z2788,Z2788⟩⟩,⟨⟨Z471,Z3784,Z471,Z471⟩,⟨(R (R Z1225 u8 8) u56 56),Z5100,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2138 u44 44),Z6193,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2945 121),(R (R Z7061 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4140,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1396 27),Z5367,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2377 u102 102) u112 112),Z6554,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3174,Z7242,Z3174,Z3174⟩⟩,⟨⟨(R u16 Z784 16),Z4468,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1535,Z5602,Z1535,Z1535⟩,⟨Z2600,Z6752,Z2600,Z2600⟩,⟨Z3322,(R Z7534 u82 82),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3386,Z7646,(R u1 Z11 1)⟩,⟨Z894,(R Z4560 u100 100),Z894,Z894⟩,⟨(R u27 Z1564 27),Z5742,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2656,(R Z6800 u82 82),Z2656,Z2656⟩⟩,⟨⟨(R u72 Z184 72),Z3635,Z7792,(R u72 Z184 72)⟩,⟨Z1108,(R Z4972 u112 112),Z1108,Z1108⟩,⟨(R Z1815 u100 100),Z6025,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2841 120),(R (R Z6985 u44 44) u108 108),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z508,Z3839,Z508,Z508⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5158 u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2195 u44 44),(R Z6354 u82 82),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2981 121),(R (R Z7121 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z689,Z4248,Z689,Z689⟩,⟨Z1447,Z5409,Z1447,Z1447⟩,⟨Z2438,(R (R Z6639 u44 44) u108 108),Z2438,Z2438⟩,⟨Z3208,(R Z7311 u82 82),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z35,Z3463,Z7676,Z35⟩,⟨(R u91 Z971 91),Z4640,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1603,(R Z5787 u100 100),Z1603,Z1603⟩,⟨Z2688,(R (R Z6863 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨(R Z324 u8 8),Z3668,(R (R Z7830 u44 44) u108 108),(R Z324 u8 8)⟩,⟨Z1141,Z5044,Z1141,Z1141⟩,⟨(R u101 Z1899 101),Z6104,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 (R u104 Z2902 104) 120),(R (R Z7017 u44 44) u108 108),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3879,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1354 u82 82),Z5195,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u37 Z2291 37),Z6449,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3099 u108 108),(R (R Z7154 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z723 u80 80),Z4324,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1504,Z5461,Z1504,Z1504⟩,⟨Z2541,Z6666,Z2541,Z2541⟩,⟨Z3263,Z7369,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3515,(R (R Z7717 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z1005,Z4724,Z1005,Z1005⟩,⟨(R Z1657 u80 80),Z5954,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6894 u44 44) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u1 Z415 1),Z3750,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1188 85),Z5079,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2100 121),Z6152,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2933 121),(R Z7039 u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z639,Z4076,Z639,Z639⟩,⟨(R u91 Z1383 91),Z5329,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2342,Z6513,Z2342,Z2342⟩,⟨(R u121 Z3142 121),Z7183,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z766,Z4404,Z766,Z766⟩,⟨Z1521,Z5540,Z1521,Z1521⟩,⟨Z2578,(R Z6717 u82 82),Z2578,Z2578⟩,⟨(R u120 Z3295 120),(R Z7510 u82 82),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3577,Z7758,(R u65 Z129 65)⟩,⟨(R u85 Z1069 85),(R Z4927 u100 100),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5993,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2797,(R Z6950 u82 82),Z2797,Z2797⟩⟩,⟨⟨Z480,Z3799,Z480,Z480⟩,⟨(R u72 Z1233 72),Z5115,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2148,(R (R Z6208 u44 44) u108 108),Z2148,Z2148⟩,⟨(R u57 Z2949 57),Z7067,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4156,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u27 Z1400 27),(R Z5374 u100 100),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2382,(R (R Z6573 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3180,Z7256,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z793 16),Z4484,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1541,Z5661,Z1541,Z1541⟩,⟨Z2623,Z6760,Z2623,Z2623⟩,⟨Z3341,(R (R (R Z7547 u44 44) u82 82) u108 108),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3410,(R (R Z7653 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z904,(R Z4580 u100 100),Z904,Z904⟩,⟨(R u27 Z1571 27),(R Z5760 u100 100),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2663,Z6823,Z2663,Z2663⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3642,(R (R Z7818 u44 44) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1112,Z4988,Z1112,Z1112⟩,⟨Z1834,(R Z6046 u82 82),Z1834,Z1834⟩,⟨(R u120 Z2887 120),(R (R Z6994 u44 44) u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z512,Z3858,Z512,Z512⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5173 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2217 u108 108),(R Z6364 u82 82),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7133,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z703,Z4268,Z703,Z703⟩,⟨(R u85 Z1475 85),(R Z5421 u100 100),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2488,(R (R Z6644 u44 44) u108 108),Z2488,Z2488⟩,⟨Z3219,(R (R Z7336 u44 44) u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3479,Z7685,(R u1 Z39 1)⟩,⟨(R u91 Z980 91),(R Z4656 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u16 Z1616 16),(R Z5841 u112 112),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u37 Z2703 37),(R (R Z6867 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u72 Z380 72),Z3713,Z7835,(R u72 Z380 72)⟩,⟨Z1155,Z5057,Z1155,Z1155⟩,⟨(R u37 Z1970 37),(R Z6116 u82 82),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2907 120),(R (R Z7021 u44 44) u108 108),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u16 Z576 16),Z3883,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1358 u82 82),(R Z5258 u100 100),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u101 Z2311 101),(R (R Z6467 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3103 u108 108),Z7158,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u16 Z727 16),Z4340,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1509,(R Z5488 u112 112),Z1509,Z1509⟩,⟨Z2551,Z6690,Z2551,Z2551⟩,⟨Z3268,(R (R Z7380 u44 44) u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3547,(R (R Z7734 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z1011,Z4905,Z1011,Z1011⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5964,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6910 u44 44) u108 108),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3757,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1199,Z5085,Z1199,Z1199⟩,⟨Z2117,Z6162,Z2117,Z2117⟩,⟨(R u121 Z2937 121),Z7044,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z644,(R Z4096 u112 112),Z644,Z644⟩,⟨(R u91 Z1388 91),Z5339,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2351 u38 38),Z6526,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3150 121),(R Z7205 u82 82),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4428,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1527,(R Z5548 u100 100),Z1527,Z1527⟩,⟨Z2588,Z6727,Z2588,Z2588⟩,⟨(R u120 Z3305 120),(R Z7516 u82 82),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨Z149,Z3591,(R (R Z7776 u44 44) u108 108),Z149⟩,⟨(R u85 Z1077 85),Z4941,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1765,(R (R Z6004 u44 44) u108 108),Z1765,Z1765⟩,⟨Z2821,(R Z6957 u82 82),Z2821,Z2821⟩⟩,⟨⟨Z485,Z3814,Z485,Z485⟩,⟨(R u120 (R u72 Z1237 72) 120),Z5135,(R u120 (R u72 Z1237 72) 120),(R u120 (R u72 Z1237 72) 120)⟩,⟨Z2161,(R Z6238 u82 82),Z2161,Z2161⟩,⟨(R u57 Z2953 57),(R Z7086 u82 82),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z677,Z4172,Z677,Z677⟩,⟨(R u27 Z1404 27),(R Z5379 u100 100),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2401,Z6585,Z2401,Z2401⟩,⟨Z3192,(R (R Z7272 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4504,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1545,Z5696,Z1545,Z1545⟩,⟨Z2636,(R Z6765 u82 82),Z2636,Z2636⟩,⟨Z3355,(R (R (R Z7551 u44 44) u82 82) u108 108),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R (R Z7667 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z909,Z4600,Z909,Z909⟩,⟨(R u91 Z1585 91),(R (R Z5772 u100 100) u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u120 Z2674 120),Z6829,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3652,(R (R Z7822 u44 44) u108 108),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1123 85),(R Z5005 u112 112),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1879 37),(R (R Z6073 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2892 120),Z6998,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3862,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1323,Z5178,Z1323,Z1323⟩,⟨Z2222,(R (R (R Z6375 u44 44) u82 82) u108 108),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7138 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z707,Z4280,Z707,Z707⟩,⟨Z1483,Z5431,Z1483,Z1483⟩,⟨Z2511,(R (R Z6648 u44 44) u108 108),Z2511,Z2511⟩,⟨Z3234,(R (R Z7355 u44 44) u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,Z7696,(R u1 Z43 1)⟩,⟨Z990,(R Z4672 u112 112),Z990,Z990⟩,⟨(R u16 Z1622 16),Z5854,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u37 Z2714 37),Z6874,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3722,Z7842,(R u104 (R u72 Z389 72) 104)⟩,⟨Z1167,(R Z5066 u112 112),Z1167,Z1167⟩,⟨(R u37 Z1974 37),Z6128,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2923 57),Z7026,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z605,Z3926,Z605,Z605⟩,⟨(R u27 Z1368 27),(R Z5269 u100 100),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2320 101),Z6477,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3111 57),Z7168,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u16 Z732 16),Z4360,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1513,Z5498,Z1513,Z1513⟩,⟨Z2558,Z6698,Z2558,Z2558⟩,⟨Z3276,Z7388,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3564,(R (R Z7750 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z1015,Z4909,Z1015,Z1015⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5973 u82 82),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6918 u82 82),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3775,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1206,Z5091,Z1206,Z1206⟩,⟨Z2134,(R Z6178 u82 82),Z2134,Z2134⟩,⟨(R u121 Z2941 121),Z7051,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z660,Z4120,Z660,Z660⟩,⟨(R u91 Z1392 91),(R Z5356 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2361,(R (R Z6543 u44 44) u108 108),Z2361,Z2361⟩,⟨Z3166,Z7232,Z3166,Z3166⟩⟩,⟨⟨(R u16 Z778 16),Z4448,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1531,Z5578,Z1531,Z1531⟩,⟨(R Z2592 u82 82),Z6731,(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3318,(R Z7525 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z161,Z3603,(R (R Z7780 u44 44) u108 108),Z161⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4946,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1787,Z6012,Z1787,Z1787⟩,⟨(R Z2828 u56 56),Z6973,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z497,Z3820,Z497,Z497⟩,⟨(R u120 (R u72 Z1243 72) 120),Z5142,(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨(R Z2165 u108 108),Z6258,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2973 121),(R Z7092 u82 82),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z681,Z4204,Z681,Z681⟩,⟨(R u91 Z1424 91),Z5388,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2420,Z6598,Z2420,Z2420⟩,⟨Z3200,(R (R Z7276 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z833 1),Z4520,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1550,(R Z5716 u100 100),Z1550,Z1550⟩,⟨Z2644,Z6774,Z2644,Z2644⟩,⟨Z3373,(R Z7556 u82 82),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3382,Z7640,(R u1 Z7 1)⟩,⟨Z885,Z4548,Z885,Z885⟩,⟨(R u27 Z1558 27),(R Z5736 u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2650,(R Z6795 u82 82),Z2650,Z2650⟩⟩,⟨⟨(R Z167 u8 8),Z3620,Z7787,(R Z167 u8 8)⟩,⟨Z1095,(R Z4959 u112 112),Z1095,Z1095⟩,⟨(R (R Z1812 u100 100) u103 103),Z6020,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u120 Z2834 120),Z6979,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z504,Z3833,Z504,Z504⟩,⟨Z1254,(R Z5152 u100 100),Z1254,Z1254⟩,⟨Z2170,Z6282,Z2170,Z2170⟩,⟨(R u121 Z2978 121),Z7115,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4228 u112 112),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1429 91),Z5403,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2430 u103 103) u112 112),(R (R Z6636 u44 44) u108 108),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3205,Z7291,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3446,(R (R Z7672 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u27 Z954 27),(R Z4624 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1596 91),(R Z5780 u100 100),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2682,(R (R Z6849 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨(R Z321 u8 8),Z3663,(R (R Z7827 u44 44) u108 108),(R Z321 u8 8)⟩,⟨(R u85 Z1131 85),(R Z5039 u112 112),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1887 37),Z6090,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7005,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3874,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1331,Z5191,Z1331,Z1331⟩,⟨(R u37 Z2285 37),(R Z6390 u82 82),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3075 u44 44),Z7144,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z718 u80 80),Z4308,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1501,Z5452,Z1501,Z1501⟩,⟨(R u121 Z2529 121),Z6657,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3259,(R (R Z7363 u44 44) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3509,(R (R Z7714 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z1000,Z4700,Z1000,Z1000⟩,⟨Z1654,Z5910,Z1654,Z1654⟩,⟨(R u101 Z2738 101),Z6881,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z406,Z3746,Z7850,Z406⟩,⟨(R u85 Z1177 85),Z5074,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2086,(R (R Z6142 u44 44) u108 108),Z2086,Z2086⟩,⟨(R u121 Z2930 121),Z7035,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4064,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1380 91),Z5302,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2332,Z6497,Z2332,Z2332⟩,⟨(R u121 Z3136 121),Z7178,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z761,Z4388,Z761,Z761⟩,⟨Z1518,Z5507,Z1518,Z1518⟩,⟨Z2568,Z6712,Z2568,Z2568⟩,⟨Z3291,(R (R (R Z7505 u44 44) u82 82) u108 108),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,Z7755,(R u65 Z125 65)⟩,⟨(R Z1039 u82 82),Z4921,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R Z1734 u38 38),Z5985,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 Z2790 120),(R Z6947 u82 82),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z472,Z3786,Z472,Z472⟩,⟨(R (R Z1226 u8 8) u56 56),Z5101,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2139 u44 44),(R (R Z6205 u44 44) u108 108),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2946,Z7063,Z2946,Z2946⟩⟩,⟨⟨(R Z670 u69 69),Z4144,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1397 27),Z5370,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2379 u102 102) u112 112),Z6558,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3175,(R (R Z7250 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u16 Z787 16),Z4472,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1536,Z5606,Z1536,Z1536⟩,⟨Z2606,(R (R Z6757 u44 44) u108 108),Z2606,Z2606⟩,⟨Z3326,(R Z7536 u82 82),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3388,Z7648,(R u1 Z15 1)⟩,⟨Z896,(R (R Z4564 u100 100) u112 112),Z896,Z896⟩,⟨(R u27 Z1565 27),Z5750,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2657,(R Z6803 u82 82),Z2657,Z2657⟩⟩,⟨⟨(R Z191 u100 100),Z3637,Z7793,(R Z191 u100 100)⟩,⟨Z1109,Z4976,Z1109,Z1109⟩,⟨Z1821,Z6026,Z1821,Z1821⟩,⟨Z2845,Z6986,Z2845,Z2845⟩⟩,⟨⟨Z509,Z3840,Z509,Z509⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5165 u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2207,(R Z6357 u82 82),Z2207,Z2207⟩,⟨(R u121 Z2982 121),Z7124,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z690,Z4252,Z690,Z690⟩,⟨(R Z1469 u21 21),Z5415,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u16 Z2439 16),(R (R Z6640 u44 44) u108 108),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3209,(R (R (R Z7313 u44 44) u82 82) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3469,Z7678,(R u1 Z36 1)⟩,⟨(R u91 Z973 91),Z4644,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1606,(R Z5788 u100 100),Z1606,Z1606⟩,⟨(R u120 Z2691 120),(R (R Z6864 u44 44) u108 108),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u72 Z331 72),Z3670,(R (R Z7831 u44 44) u108 108),(R u72 Z331 72)⟩,⟨(R Z1147 u82 82),Z5054,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1901 101),(R Z6113 u82 82),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2903 120),(R (R Z7018 u44 44) u108 108),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3880,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1355 u82 82),(R Z5198 u100 100),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u101 Z2304 101),Z6454,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3100,(R (R Z7155 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z724,Z4328,Z724,Z724⟩,⟨Z1505,Z5462,Z1505,Z1505⟩,⟨Z2542,Z6674,Z2542,Z2542⟩,⟨Z3264,(R (R Z7377 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3539,Z7719,(R Z87 u82 82)⟩,⟨Z1006,Z4728,Z1006,Z1006⟩,⟨(R Z1658 u80 80),Z5956,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6900,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u1 Z421 1),Z3752,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u85 Z1189 85),(R Z5081 u112 112),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2102 121),Z6154,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2934 121),Z7041,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z640,Z4080,Z640,Z640⟩,⟨(R u91 Z1384 91),(R Z5333 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2345,Z6517,Z2345,Z2345⟩,⟨(R u121 Z3143 121),Z7187,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z768,Z4412,Z768,Z768⟩,⟨Z1524,(R (R Z5544 u100 100) u112 112),Z1524,Z1524⟩,⟨Z2579,Z6719,Z2579,Z2579⟩,⟨(R u120 Z3299 120),(R Z7512 u82 82),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,Z7765,(R u65 Z130 65)⟩,⟨(R u85 Z1070 85),(R Z4930 u112 112),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z6001 u44 44) u108 108),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2804 u102 102),(R (R (R Z6952 u44 44) u82 82) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z481,Z3810,Z481,Z481⟩,⟨(R u120 Z1234 120),Z5116,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2150,Z6217,Z2150,Z2150⟩,⟨(R u57 Z2950 57),(R Z7083 u82 82),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4160,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u27 Z1401 27),(R (R Z5375 u100 100) u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,(R (R Z6574 u44 44) u108 108),Z2388,Z2388⟩,⟨Z3181,(R (R Z7258 u44 44) u108 108),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z796 16),(R Z4488 u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1542,(R Z5671 u100 100),Z1542,Z1542⟩,⟨Z2626,Z6761,Z2626,Z2626⟩,⟨Z3351,(R (R (R Z7548 u44 44) u82 82) u108 108),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,Z7654,(R u65 Z19 65)⟩,⟨Z905,(R Z4584 u100 100),Z905,Z905⟩,⟨(R u27 Z1572 27),(R (R Z5761 u100 100) u112 112),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2667,Z6824,Z2667,Z2667⟩⟩,⟨⟨Z247,Z3644,(R (R Z7819 u44 44) u108 108),Z247⟩,⟨Z1113,(R Z4995 u112 112),Z1113,Z1113⟩,⟨(R (R Z1839 u40 40) u44 44),Z6054,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6995,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3859,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5175 u112 112),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2219 u108 108),(R Z6365 u82 82),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7134,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z704,Z4272,Z704,Z704⟩,⟨Z1476,Z5425,Z1476,Z1476⟩,⟨(R u57 Z2490 57),(R (R Z6645 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3225,Z7339,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3483,(R (R Z7690 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u91 Z982 91),(R Z4664 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u16 Z1618 16),(R Z5850 u112 112),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u37 Z2706 37),(R (R Z6868 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3716,Z7839,(R u104 (R u72 Z383 72) 104)⟩,⟨Z1156,Z5061,Z1156,Z1156⟩,⟨(R u37 Z1971 37),Z6122,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2915 57),Z7023,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u16 Z577 16),Z3886,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1362 27),Z5259,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u101 Z2313 101),(R (R Z6468 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3105,Z7159,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z728 16),(R Z4344 u112 112),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1510,(R Z5493 u112 112),Z1510,Z1510⟩,⟨Z2553,Z6693,Z2553,Z2553⟩,⟨Z3270,(R (R Z7381 u44 44) u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3550,Z7735,(R u1 Z91 1)⟩,⟨Z1012,Z4906,Z1012,Z1012⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5965,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6911,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3763,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1201,Z5086,Z1201,Z1201⟩,⟨Z2122,Z6166,Z2122,Z2122⟩,⟨(R u121 Z2938 121),(R (R Z7046 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z647,Z4100,Z647,Z647⟩,⟨(R u91 Z1389 91),Z5341,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2353 u38 38),Z6534,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3155,(R (R (R Z7208 u44 44) u82 82) u108 108),Z3155,Z3155⟩⟩,⟨⟨(R Z773 u80 80),(R Z4432 u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1528,(R Z5550 u100 100),Z1528,Z1528⟩,⟨(R Z2589 u82 82),Z6728,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨(R u120 Z3308 120),(R Z7519 u82 82),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨Z150,Z3593,(R (R Z7777 u44 44) u108 108),Z150⟩,⟨(R u85 Z1079 85),(R Z4942 u100 100),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1771,Z6005,Z1771,Z1771⟩,⟨Z2824,(R Z6958 u82 82),Z2824,Z2824⟩⟩,⟨⟨Z486,Z3816,Z486,Z486⟩,⟨(R u120 Z1240 120),(R Z5138 u100 100),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2162,Z6245,Z2162,Z2162⟩,⟨(R u57 Z2954 57),(R (R (R Z7088 u44 44) u82 82) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z678,Z4180,Z678,Z678⟩,⟨(R u91 Z1421 91),(R Z5380 u100 100),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2404,Z6586,Z2404,Z2404⟩,⟨Z3193,(R (R Z7273 u44 44) u108 108),Z3193,Z3193⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4508,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1546,(R (R Z5710 u100 100) u112 112),Z1546,Z1546⟩,⟨Z2639,Z6769,Z2639,Z2639⟩,⟨Z3357,(R Z7552 u82 82),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3420,(R (R Z7668 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z936,Z4604,Z936,Z936⟩,⟨(R u91 Z1586 91),(R (R Z5773 u100 100) u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2675,(R (R Z6832 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨(R Z272 u38 38),Z3653,(R (R Z7823 u44 44) u108 108),(R Z272 u38 38)⟩,⟨(R u85 Z1124 85),Z5010,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1880 37),(R (R Z6074 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z6999,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3864,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1324,Z5180,Z1324,Z1324⟩,⟨Z2276,(R (R (R Z6376 u44 44) u82 82) u108 108),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7140,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z714,(R Z4288 u112 112),Z714,Z714⟩,⟨(R u85 Z1487 85),Z5432,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2516 121),(R (R Z6649 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3240,Z7356,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,(R (R Z7698 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z992,Z4676,Z992,Z992⟩,⟨(R u16 Z1623 16),Z5860,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u101 Z2729 101),Z6875,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3724,Z7843,(R u104 (R u72 Z392 72) 104)⟩,⟨Z1168,Z5070,Z1168,Z1168⟩,⟨(R u57 Z2067 57),Z6130,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2924 57),Z7027,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z612 u80 80),Z3930,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1374 27),(R (R Z5270 u100 100) u112 112),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2322 101),Z6478,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3112 57),Z7169,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z733 16),Z4364,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1514,Z5500,Z1514,Z1514⟩,⟨Z2560,Z6702,Z2560,Z2560⟩,⟨Z3277,Z7389,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,(R (R Z7751 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z1035,Z4910,Z1035,Z1035⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5974 u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2780 120),Z6922,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z459,Z3776,Z459,Z459⟩,⟨Z1212,(R Z5092 u100 100),Z1212,Z1212⟩,⟨Z2135,(R Z6180 u82 82),Z2135,Z2135⟩,⟨(R u121 Z2942 121),Z7052,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4128,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1393 91),Z5357,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2362,(R (R Z6544 u44 44) u108 108),Z2362,Z2362⟩,⟨Z3170,Z7235,Z3170,Z3170⟩⟩,⟨⟨(R u16 Z780 16),Z4452,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1532,Z5587,Z1532,Z1532⟩,⟨(R Z2593 u82 82),(R (R Z6741 u44 44) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3319,(R Z7528 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3604,(R (R Z7781 u44 44) u108 108),(R Z162 u8 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4947,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1788,Z6013,Z1788,Z1788⟩,⟨(R Z2829 u56 56),(R (R Z6975 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z498,Z3823,Z498,Z498⟩,⟨(R u72 Z1244 72),Z5145,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R Z2166 u108 108),(R (R Z6265 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2974 121),(R Z7094 u82 82),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z682 16),Z4212,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u91 Z1425 91),(R Z5397 u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2421,(R (R Z6629 u44 44) u108 108),Z2421,Z2421⟩,⟨Z3201,(R (R Z7277 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z840 1),(R Z4528 u112 112),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1551,Z5724,Z1551,Z1551⟩,⟨Z2645,Z6776,Z2645,Z2645⟩,⟨Z3375,(R Z7559 u82 82),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35944 ok35944)
