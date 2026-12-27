import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s17682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98416223141908) (lf 57349) (lf 57349)) (node (lf 11142112669538808283150) (lf 1153024867290349628) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 70925010313297) (lf 3424565)) (node (node (lf 1206988890263601156) (lf 630578719186059272) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 35738221977645) (lf 16040960235) (lf 878300893584719896)) (node (node (lf 88520954929301) (lf 936825693676273676) (lf 88520954929301) (lf 88520954929301)) (lf 876611) (lf 16712114357) (lf 107214866481210)) (node (node (lf 1297089473536073752) (lf 936833390257668122) (lf 1297089473536073752) (lf 1297089473536073752)) (lf 991319) (lf 70927023611969) (lf 102265050841132))) (node (node (node (lf 1204359) (lf 135800692441124) (lf 1204359) (lf 1204359)) (node (lf 101716973625493) (lf 1062963868517138500) (lf 101716973625493) (lf 101716973625493)) (lf 15369789603) (lf 3260741)) (node (node (lf 1319053) (lf 7674566185375712411656) (lf 1319053) (lf 1319053)) (lf 8523341883) (lf 1957999) (lf 123158389817440)) (node (node (lf 6862900449933387776138) (lf 720654010268516366) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1695823) (lf 8658034793) (lf 1008922877850550356)) (node (node (lf 88255274378863047984037892) (lf 999887084515262496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6376087579) (lf 3227907) (lf 1144039658134208556))) (node (node (node (lf 4630814725) (lf 999902483382517820) (lf 4630814725) (lf 4630814725)) (node (lf 1564839) (lf 8560226107782356140102) (lf 1564839) (lf 1564839)) (lf 1062977070778040484) (lf 3244381)) (node (node (lf 46732801155093) (lf 990866690986770440) (lf 46732801155093) (lf 46732801155093)) (lf 6778691653) (lf 2105581) (lf 116561319460904)) (node (node (lf 103914386137229) (lf 8191291195521168441358) (lf 103914386137229) (lf 103914386137229)) (lf 1712209) (lf 70926889607277) (lf 1117018065000661092)) (node (node (lf 126455045701766) (lf 990882084149559332) (lf 126455045701766) (lf 126455045701766)) (lf 139103322218653) (lf 3178773) (lf 999897532694511624))) (node (node (node (lf 13355835527) (lf 990900781685899334) (lf 13355835527) (lf 13355835527)) (node (lf 94905178124558541550665754) (lf 9445804936808404729936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 57731273498665) (lf 3342701)) (node (node (lf 2080579607) (lf 8781695088973470040072) (lf 2080579607) (lf 2080579607)) (lf 581641) (lf 2056419) (lf 136352529055788)) (node (node (lf 122606352326799) (lf 999880487445495828) (lf 122606352326799) (lf 122606352326799)) (lf 120960574963860) (lf 9335178535360133824700) (lf 6862900447727854010392)) (node (node (lf 90068884532267570048622602) (lf 129749620391978) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 140202833862815) (lf 3309861) (lf 999897532962947084)))) (node (node (node (node (lf 155655) (lf 990890334245060628) (lf 155655) (lf 155655)) (node (lf 483379) (lf 8560226102284798001212) (lf 483379) (lf 483379)) (lf 6510223393) (lf 3359035)) (node (node (lf 1171471) (lf 8781280757807751200776) (lf 1171471) (lf 1171471)) (lf 11658900736126696767532) (lf 16846282987) (lf 1026927927625547800)) (node (node (lf 101715094446217) (lf 1062926485121695756) (lf 101715094446217) (lf 101715094446217)) (lf 1679555) (lf 16443547861) (lf 1116999922454822970)) (node (node (lf 15100813465) (lf 7674737332057157451802) (lf 15100813465) (lf 15100813465)) (lf 6510256153) (lf 70926620958785) (lf 1144031963566293078))) (node (node (node (lf 1597587) (lf 103366105989162) (lf 1597587) (lf 1597587)) (node (lf 9002857885867424759972) (lf 1044956066809086020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 59930430971973) (lf 3195211)) (node (node (lf 1712289) (lf 738665110243147784) (lf 1712289) (lf 1712289)) (lf 139650796044446) (lf 13503584176538449985582) (lf 138551552606332)) (node (node (lf 8043618172539877081226) (lf 78069889318926) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 5436465167) (lf 1153058410315284664) (lf 1135023667417153620)) (node (node (lf 125906229436549) (lf 1153009474127560736) (lf 125906229436549) (lf 125906229436549)) (lf 14832853147) (lf 3227913) (lf 806222407751811080))) (node (node (node (lf 10000375941) (lf 114361222430788) (lf 10000375941) (lf 10000375941)) (node (lf 4362543157) (lf 8560289158177139441734) (lf 4362543157) (lf 4362543157)) (lf 1892455) (lf 3162463)) (node (node (lf 83418980840614172431630340) (lf 1071931485487398920) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 963883583311200390) (lf 1908945) (lf 126456924258344)) (node (node (lf 6936696433977169445004) (lf 9445669792535699652622) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 14430150867) (lf 68726792364093) (lf 1135033563021803622)) (node (node (lf 57727112224777) (lf 1071946878650187812) (lf 57727112224777) (lf 57727112224777)) (lf 8265136760400524181660) (lf 3326229) (lf 1071955126732570632))) (node (node (node (lf 2751668233) (lf 1112516665268830288) (lf 2751668233) (lf 2751668233)) (lf 138001528610971) (lf 8121032805) (lf 3482023)) (node (node (lf 10268893331) (lf 7674512144379207122956) (lf 10268893331) (lf 10268893331)) (lf 5436383241) (lf 1859763) (lf 116561319460910)) (node (node (lf 122606218076303) (lf 7674737328758622568468) (lf 122606218076303) (lf 122606218076303)) (lf 1761367) (lf 141304358887647) (lf 954846689523761176)) (node (node (lf 24741897609229) (lf 999913472794427434) (lf 24741897609229) (lf 24741897609229)) (lf 9371954918371161129118) (lf 3457321) (lf 806225706689396750)))) (node (node (node (node (lf 548883) (lf 98416626008090) (lf 548883) (lf 548883)) (node (lf 1466531) (lf 990900775847247940) (lf 1466531) (lf 1466531)) (lf 141302345490593) (lf 3309885)) (node (node (lf 9961593105863866925062) (lf 8559928836122088685576) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 138551150198964) (lf 68726792429613) (lf 107212988186654)) (node (node (lf 828750302635278472) (lf 8117504218126684389388) (lf 828750302635278472) (lf 828750302635278472)) (lf 1695883) (lf 991351) (lf 117660831105088)) (node (node (lf 15235063971) (lf 738678304382681120) (lf 15235063971) (lf 15235063971)) (lf 991329) (lf 141304359002337) (lf 837756396002181150))) (node (node (node (lf 872488965) (lf 114357195898922) (lf 872488965) (lf 872488965)) (node (lf 93696104730989123072213014) (lf 1071978764487606340) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 107598678058756990325784612) (lf 3178833)) (node (node (lf 1812111379) (lf 936823494652805128) (lf 1812111379) (lf 1812111379)) (lf 11806492703664705601592) (lf 16040927441) (lf 86870747103262)) (node (node (lf 86322065875085) (lf 891790796243107854) (lf 86322065875085) (lf 86322065875085)) (lf 7449731087) (lf 8389615675) (lf 1117010368419266646)) (node (node (lf 1026919682161262724) (lf 8781587015776552484896) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 14698569883) (lf 3260685) (lf 846775145363636232))) (node (node (node (lf 1105927) (lf 122057803939908) (lf 1105927) (lf 1105927)) (node (lf 4362543129) (lf 8707854109065387671632) (lf 4362543129) (lf 4362543129)) (lf 131407277777095) (lf 3391845)) (node (node (lf 99516339658901) (lf 9445624753240890982408) (lf 99516339658901) (lf 99516339658901)) (lf 5436399685) (lf 2056437) (lf 13086605356)) (node (node (lf 1302559) (lf 738671707312914452) (lf 1302559) (lf 1302559)) (lf 1744981) (lf 141304224653533) (lf 1144052856904466556)) (node (node (lf 10920940896786378440712) (lf 8781587017975575740452) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 69825498701911) (lf 3277083) (lf 98415686270988))) (node (node (node (lf 122891) (lf 1112519963803762768) (lf 122891) (lf 122891)) (lf 1126003273486450842) (lf 15638257893) (lf 3449251)) (node (node (lf 10671546515) (lf 7674566187574735667212) (lf 10671546515) (lf 10671546515)) (lf 860241) (lf 8121131109) (lf 138551552344110)) (node (node (lf 8191210140627843072142) (lf 720660607338283034) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1108007568553951382) (lf 9445881521099734106302) (lf 86871887937566)) (node (node (lf 59926403964941) (lf 1153035862406725674) (lf 59926403964941) (lf 59926403964941)) (lf 53332690051153) (lf 3244331) (lf 98415820701710)))) (node (node (node (node (lf 1204357) (lf 936847139521822752) (lf 1204357) (lf 1204357)) (node (lf 33538661720085) (lf 1153030364848504900) (lf 33538661720085) (lf 33538661720085)) (lf 1153045214430625952) (lf 3440961)) (node (node (lf 1171593) (lf 693629113969360904) (lf 1171593) (lf 1171593)) (lf 4362592315) (lf 1639378441399468076) (lf 107214867234874)) (node (node (lf 10404368998033136959498) (lf 8781587004781436207116) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 15906611405) (lf 2089207) (lf 136352529055808)) (node (node (lf 55528357437477) (lf 7674692299359418548256) (lf 55528357437477) (lf 55528357437477)) (lf 12691900407449786155032) (lf 141304224751841) (lf 125351036829740))) (node (node (node (lf 2483134469) (lf 129754385449002) (lf 2483134469) (lf 2483134469)) (node (lf 1515671) (lf 1071986461069115460) (lf 1515671) (lf 1515671)) (lf 134705812644005) (lf 3342673)) (node (node (lf 10403111059) (lf 8191201120230085984264) (lf 10403111059) (lf 10403111059)) (lf 581699) (lf 1958097) (lf 1116999920575774750)) (node (node (lf 121506572230797) (lf 1062927584633323534) (lf 121506572230797) (lf 121506572230797)) (lf 13893165199) (lf 17114816699) (lf 1117015865977405536)) (node (node (lf 3154452519) (lf 7305757420083579682852) (lf 3154452519) (lf 3154452519)) (lf 1567320846489067610) (lf 3211535) (lf 936847137911209992))) (node (node (node (lf 4764852231) (lf 130853897093188) (lf 4764852231) (lf 4764852231)) (node (lf 16711622809) (lf 8781695128555888640080) (lf 16711622809) (lf 16711622809)) (lf 9076870068535266394278) (lf 3178861)) (node (node (lf 6641530511650192507012) (lf 8707800026287440527368) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 663623) (lf 2056439) (lf 13086752812)) (node (node (lf 34636831121423) (lf 7674692292762348781588) (lf 34636831121423) (lf 34636831121423)) (lf 51132995510293) (lf 139104127525053) (lf 954848893110747160)) (node (node (lf 58827831877675) (lf 114354578554922) (lf 58827831877675) (lf 58827831877675)) (lf 105784551419033653416149022) (lf 3211553) (lf 891811141905858572))) (node (node (node (lf 1171595) (lf 1062971569863491678) (lf 1171595) (lf 1171595)) (lf 68723839311931) (lf 136355080093924) (lf 3416479)) (node (node (lf 2214797335) (lf 936825693676060684) (lf 2214797335) (lf 2214797335)) (lf 745551) (lf 7852564533) (lf 1026927929504596020)) (node (node (lf 1297071879269629976) (lf 936833390257455130) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 8120885333) (lf 70927023841377) (lf 1144001177240715294)) (node (node (lf 59927477723149) (lf 999902477678051388) (lf 59927477723149) (lf 59927477723149)) (lf 53332689952801) (lf 3440943) (lf 1112503466699915278))))) (node (node (node (node (node (lf 155653) (lf 846775146168942612) (lf 155653) (lf 155653)) (node (lf 11142328850567594852390) (lf 7674737350748855124028) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 53332555735073) (lf 3473717)) (node (node (lf 147337511018506) (lf 7674476113383164837896) (lf 147337511018506) (lf 147337511018506)) (lf 68723839311925) (lf 15906726115) (lf 107212584779800)) (node (node (lf 84122774184073) (lf 990868890010025996) (lf 84122774184073) (lf 84122774184073)) (lf 876635) (lf 16980549861) (lf 954870335869190202)) (node (node (lf 123705863954589) (lf 1044919782925172762) (lf 123705863954589) (lf 123705863954589)) (lf 8120885273) (lf 70926889590881) (lf 10469507116))) (node (node (node (lf 1335431) (lf 891811143516471332) (lf 1335431) (lf 1335431)) (node (lf 103915996881045) (lf 1071971067906097220) (lf 103915996881045) (lf 103915996881045)) (lf 15504007331) (lf 3293509)) (node (node (lf 1712269) (lf 8560009900915381501960) (lf 1712269) (lf 1712269)) (lf 12819325087) (lf 69826438324271) (lf 125357413072996)) (node (node (lf 8043492070650799079562) (lf 7674566188674247294990) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 5436465223) (lf 113643749955258445950943288) (lf 1026937276360065108)) (node (node (lf 88255274414894044026257412) (lf 1044923081460056096) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 14967087323) (lf 3318163) (lf 1116994970222805038))) (node (node (node (lf 9463472261) (lf 108863664209988) (lf 9463472261) (lf 9463472261)) (node (lf 1564823) (lf 8707800060372300988486) (lf 1564823) (lf 1564823)) (lf 1099005867797004452) (lf 3277149)) (node (node (lf 10182836929063844724740) (lf 999873890375729160) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 11953940565910645915652) (lf 1941713) (lf 117660831105064)) (node (node (lf 121506572181645) (lf 8560226076996030562318) (lf 121506572181645) (lf 121506572181645)) (lf 184724396580942) (lf 70926889492573) (lf 1135032463510175844)) (node (node (lf 22542605918217) (lf 999889283538518052) (lf 22542605918217) (lf 22542605918217)) (lf 139103053717709) (lf 3195157) (lf 1044933528968298504))) (node (node (node (lf 13355901063) (lf 1062958375723958342) (lf 13355901063) (lf 13355901063)) (lf 105016045559963) (lf 8121032807) (lf 3285391)) (node (node (lf 5838675991) (lf 639588117464072204) (lf 5838675991) (lf 5838675991)) (lf 7047012361) (lf 2056403) (lf 138551552344108)) (node (node (lf 122608365609119) (lf 1044916484390289428) (lf 122608365609119) (lf 122608365609119)) (lf 134154714497172) (lf 9445872510601273245884) (lf 83565971046424)) (node (node (lf 90068884532266470469812234) (lf 130849266237482) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 140202699579551) (lf 3375401) (lf 1044933529236733964)))) (node (node (node (node (lf 286727) (lf 999897533499818004) (lf 286727) (lf 286727)) (node (lf 417827) (lf 8707800054874742849596) (lf 417827) (lf 417827)) (lf 8657838113) (lf 3391803)) (node (node (lf 25840603750407) (lf 5903597689503081414664) (lf 25840603750407) (lf 25840603750407)) (lf 103916399665309) (lf 1126030764565946594) (lf 1116999920173121560)) (node (node (lf 6789122479188201341064) (lf 1071933684510654476) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1794253) (lf 16443547829) (lf 1135014320964337722)) (node (node (lf 1335331) (lf 8560226083593100328986) (lf 1335331) (lf 1335331)) (lf 991317) (lf 14167680482238421467232) (lf 1117015863360159840))) (node (node (node (lf 1597603) (lf 12013043754) (lf 1597603) (lf 1597603)) (node (lf 9002839869819446395028) (lf 1062970465587003460) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 59930430971941) (lf 3260747)) (node (node (lf 936836692953890952) (lf 7674584199774221926408) (lf 936836692953890952) (lf 936836692953890952)) (lf 70922862583841) (lf 17114718439) (lf 139651064234110)) (node (node (lf 88521223397525) (lf 936826793187688462) (lf 88521223397525) (lf 88521223397525)) (lf 5302181903) (lf 1121531563521933496) (lf 1144030866671910996)) (node (node (lf 98967120789636) (lf 7674737335355692335136) (lf 98967120789636) (lf 98967120789636)) (lf 14967070931) (lf 3178765) (lf 806225706286743560))) (node (node (node (lf 11074117765) (lf 114357195898948) (lf 11074117765) (lf 11074117765)) (node (lf 3825639449) (lf 8707908146763358076998) (lf 3825639449) (lf 3825639449)) (lf 61029942616135) (lf 3211615)) (node (node (lf 10182981059645284720644) (lf 1152996279988027400) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1035941177349128326) (lf 2105553) (lf 136352529055784)) (node (node (lf 8117288054694580748428) (lf 693635711039127572) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 14698586323) (lf 141304224768221) (lf 1144040762276560998)) (node (node (lf 10920940896786378440740) (lf 7674737337554715590692) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 9298167940976811344028) (lf 3277079) (lf 806222408020246540))) (node (node (node (lf 9740061028098481635332) (lf 1062963873282097232) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 855787295844221082) (lf 66527500738601) (lf 3252619)) (node (node (lf 10671562903) (lf 693631312992616460) (lf 10671562903) (lf 10671562903)) (lf 860229) (lf 1728691) (lf 123158389325870)) (node (node (lf 122608365592731) (lf 8560226080294565445652) (lf 122608365592731) (lf 122608365592731)) (lf 122609976631495) (lf 141304358756543) (lf 1116976278525018136)) (node (node (lf 59926403964965) (lf 1044949469739221034) (lf 59926403964965) (lf 59926403964965)) (lf 9371954918370892693662) (lf 3522857) (lf 806229005224329230)))) (node (node (node (node (lf 548899) (lf 990890334647713818) (lf 548899) (lf 548899)) (node (lf 1466515) (lf 1044943972181000260) (lf 1466515) (lf 1466515)) (lf 141302345474257) (lf 3350935)) (node (node (lf 9961593105864873598986) (lf 666607516205088776) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1135011022429913244) (lf 1639370194860933164) (lf 13087506472)) (node (node (lf 828750302635262088) (lf 8191291194421656813580) (lf 828750302635262088) (lf 828750302635262088)) (lf 1794243) (lf 974951) (lf 123158389325888)) (node (node (lf 1017911383462019235) (lf 87965493968928) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 794649) (lf 17249067257) (lf 1035953265466703912))) (node (node (node (lf 1409359877) (lf 135803645329450) (lf 1409359877) (lf 1409359877)) (node (lf 1515699) (lf 1062977062656868420) (lf 1515699) (lf 1515699)) (lf 128108474425509) (lf 3211601)) (node (node (lf 10134659219) (lf 1044909887320309768) (lf 10134659219) (lf 10134659219)) (lf 11806492703664705568800) (lf 1958121) (lf 837756401438113822)) (node (node (lf 103914386186389) (lf 936826793187901454) (lf 103914386186389) (lf 103914386186389)) (lf 14027448519) (lf 8523833403) (lf 1135024766928781398)) (node (node (lf 1026919682161262724) (lf 90164517224484) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 16846119067) (lf 3293453) (lf 98415418048520))) (node (node (node (lf 1006706695) (lf 127555362160708) (lf 1006706695) (lf 1006706695)) (node (lf 8120705081) (lf 8781641085360360095824) (lf 8120705081) (lf 8120705081)) (lf 128108608413863) (lf 3457381)) (node (node (lf 117108525703317) (lf 8117504215927661133832) (lf 117108525703317) (lf 117108525703317)) (lf 581701) (lf 2007267) (lf 107214463729708)) (node (node (lf 18144022454287) (lf 7674584206371291693076) (lf 18144022454287) (lf 18144022454287)) (lf 6241820741) (lf 141304224653501) (lf 711654513232298008)) (node (node (lf 10920940896786378424328) (lf 103358656905258) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 53332690001951) (lf 3293467) (lf 135799081615372))) (node (node (node (lf 221195) (lf 999920075568562268) (lf 221195) (lf 221195)) (lf 1548349) (lf 136904835916005) (lf 3539321)) (node (node (lf 14429642899) (lf 738667309266403340) (lf 14429642899) (lf 14429642899)) (lf 663561) (lf 8121131061) (lf 878304193998700596)) (node (node (lf 1318945) (lf 7674566195271317061658) (lf 1318945) (lf 1318945)) (lf 1108003719927611542) (lf 9445881521099733975230) (lf 837756402578964510)) (node (node (lf 33538124849165) (lf 891816085010546748) (lf 33538124849165) (lf 33538124849165)) (lf 53332690051105) (lf 3309867) (lf 891811142040076302)))) (node (node (node (node (lf 1335429) (lf 98417296883748) (lf 1335429) (lf 1335429)) (node (lf 93091568025198314593337380) (lf 990906273405468740) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6913040483) (lf 3522881)) (node (node (lf 1319055) (lf 7674539163777948139528) (lf 1319055) (lf 1319055)) (lf 4362592303) (lf 15906726117) (lf 13087506496)) (node (node (lf 10404369013426501148682) (lf 666610814739972110) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 14832738445) (lf 2023655) (lf 138551552344128)) (node (node (lf 55528894308389) (lf 891800691847757856) (lf 55528894308389) (lf 55528894308389)) (lf 1794139) (lf 17249050849) (lf 136347495284780))) (node (node (node (lf 4630618117) (lf 103366106054716) (lf 4630618117) (lf 4630618117)) (node (lf 1564851) (lf 1153051255569743940) (lf 1564851) (lf 1564851)) (lf 134706081079461) (lf 3227993)) (node (node (lf 14161240211) (lf 8707709954294892953608) (lf 14161240211) (lf 14161240211)) (lf 1630403) (lf 15906709713) (lf 13086588968)) (node (node (lf 121508719730843) (lf 1071934784022282254) (lf 121508719730843) (lf 121508719730843)) (lf 16040845519) (lf 16846250171) (lf 1135030264486920288)) (node (node (lf 6912548903) (lf 7674692301558441803812) (lf 6912548903) (lf 6912548903)) (lf 1567320846489067604) (lf 3260687) (lf 936823497270362120))) (node (node (node (lf 10134560903) (lf 135805658841156) (lf 10134560903) (lf 10134560903)) (node (lf 1531963) (lf 9445777915210640457808) (lf 1531963) (lf 1531963)) (lf 9076870067985174806694) (lf 3195245)) (node (node (lf 7822122132367603810436) (lf 8781587002582412951560) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7047094343) (lf 2023651) (lf 116561319460908)) (node (node (lf 52229017165839) (lf 891794094777991188) (lf 52229017165839) (lf 52229017165839)) (lf 121510330785941) (lf 9445872513900345131228) (lf 1116978479696379928)) (node (node (lf 32438747488291) (lf 120952453627946) (lf 32438747488291) (lf 32438747488291)) (lf 105785658228184424664121374) (lf 3277089) (lf 936847138179645452))) (node (node (node (lf 1269899) (lf 1062977067421630568) (lf 1269899) (lf 1269899)) (lf 33539064504365) (lf 7449976939) (lf 3383707)) (node (node (lf 18143619751945) (lf 846753700323491852) (lf 18143619751945) (lf 18143619751945)) (lf 876623) (lf 16980582645) (lf 1116999922052169780)) (node (node (lf 1297089471455674392) (lf 846761396904886298) (lf 1297089471455674392) (lf 1297089471455674392)) (lf 5839167513) (lf 70927023841345) (lf 10469343272)) (node (node (lf 25841409253391) (lf 1044938474622844988) (lf 25841409253391) (lf 25841409253391)) (lf 70925010329633) (lf 3457327) (lf 990890333842407438))))) (node (node (node (node (node (lf 286725) (lf 98416223354900) (lf 286725) (lf 286725)) (node (lf 11142328850567594819598) (lf 8117504244514963456060) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 70925010313249) (lf 3359031)) (node (node (lf 1206988890263601156) (lf 8117197971152999383048) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 68723839311917) (lf 16846266603) (lf 954870333587488792)) (node (node (lf 88520954912905) (lf 999876089398984716) (lf 88520954912905) (lf 88520954912905)) (lf 12175328519692063621130) (lf 16980549845) (lf 1008913531397734458)) (node (node (lf 123705863954585) (lf 1062934181703090202) (lf 123705863954585) (lf 123705863954585)) (lf 794709) (lf 70926889590849) (lf 125354795368492))) (node (node (node (lf 1597575) (lf 936847139790258212) (lf 1597575) (lf 1597575)) (node (lf 134702859460773) (lf 1153035862406725700) (lf 134702859460773) (lf 134702859460773)) (lf 15772442787) (lf 3342661)) (node (node (lf 1319049) (lf 8707583853505326350344) (lf 1319049) (lf 1319049)) (lf 17114325179) (lf 69826438291503) (lf 136349911965816)) (node (node (lf 8043618172539944263818) (lf 738668408778031118) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 6376005711) (lf 1153058410315284712) (lf 1035944475614822484)) (node (node (lf 88255274414894044227608580) (lf 1062937480237973536) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 14832853203) (lf 3547567) (lf 9150621013826612281444))) (node (node (node (lf 10000343173) (lf 135802974158916) (lf 10000343173) (lf 10000343173)) (node (lf 1368215) (lf 8781587036667273412678) (lf 1368215) (lf 1368215)) (lf 1099008066820260004) (lf 3293533)) (node (node (lf 10182981044251920580612) (lf 1044909887320522760) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 6912925767) (lf 17248886993) (lf 123158389325864)) (node (node (lf 121508719730837) (lf 8707800029585975410702) (lf 121508719730837) (lf 121508719730837)) (lf 15101206735) (lf 70926889492541) (lf 1144039662764933220)) (node (node (lf 57727112241189) (lf 1044925280483311652) (lf 57727112241189) (lf 57727112241189)) (lf 139103053717661) (lf 3227925) (lf 1112516660436992008))) (node (node (node (lf 13356032135) (lf 1071965574978715718) (lf 13356032135) (lf 13356032135)) (lf 138001528627387) (lf 66527500754985) (lf 3309935)) (node (node (lf 5838725143) (lf 7674485122781442850828) (lf 5838725143) (lf 5838725143)) (lf 663621) (lf 2056371) (lf 139651063988268)) (node (node (lf 87421577519247) (lf 1062930883168206868) (lf 87421577519247) (lf 87421577519247)) (lf 1098999269653364884) (lf 2089087) (lf 1035911484024356888)) (node (node (lf 90068884532267569981440010) (lf 936857579513495594) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 9371954918371161194702) (lf 3408169) (lf 1062947927746248716)))) (node (node (node (node (lf 548871) (lf 806234503587856410) (lf 548871) (lf 548871)) (node (lf 1482931) (lf 8781587031169715273788) (lf 1482931) (lf 1482931)) (lf 70925010214945) (lf 3440955)) (node (node (lf 9961448981879698046982) (lf 639585918440816648) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 139100905971869) (lf 1941613) (lf 1134990677303123992)) (node (node (lf 720660063086346376) (lf 7674737324360576057356) (lf 720660063086346376) (lf 720660063086346376)) (lf 1695939) (lf 16443416757) (lf 1144021520219095098)) (node (node (lf 2885984291) (lf 8707800036183045177370) (lf 2885984291) (lf 2885984291)) (lf 696345) (lf 141304359002361) (lf 1144037461124431968))) (node (node (node (lf 7158066364012550996100) (lf 16576446506) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9002857884217955877012) (lf 1044957166320730180) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 59930162274341) (lf 3293515)) (node (node (lf 1204243) (lf 8560027915313891016712) (lf 1204243) (lf 1204243)) (lf 70922862567457) (lf 1958125) (lf 86870747086878)) (node (node (lf 103914654638235) (lf 846754799835119630) (lf 103914654638235) (lf 103914654638235)) (lf 7449862223) (lf 1153058410315186360) (lf 1008923977362178134)) (node (node (lf 125356406513826) (lf 8560226086891635212320) (lf 125356406513826) (lf 125356406513826)) (lf 16846151899) (lf 3195149) (lf 806229004821676040))) (node (node (node (lf 11074183301) (lf 135803645329476) (lf 11074183301) (lf 11074183301)) (node (lf 8120639541) (lf 8781695123058330501190) (lf 8120639541) (lf 8120639541)) (lf 108203214755541699262988326) (lf 3318163)) (node (node (lf 117108257235091) (lf 7674737322161552801800) (lf 117108257235091) (lf 117108257235091)) (lf 1035945575395639430) (lf 1153052362330144976) (lf 138551552344104)) (node (node (lf 8117414157133615939724) (lf 7674539170375017906196) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 14430134419) (lf 139105067180221) (lf 1135043458626453624)) (node (node (lf 10920940888539839889416) (lf 8560226089090658467876) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 9298154428528259072156) (lf 3162395) (lf 806229005090111500))) (node (node (node (lf 83572078723204) (lf 1112518864292118608) (lf 83572078723204) (lf 83572078723204)) (lf 1126004373065261234) (lf 7047258153) (lf 3408249)) (node (node (lf 10268893319) (lf 7674539165976971395084) (lf 10268893319) (lf 10268893319)) (lf 565257) (lf 9224480056518695862450) (lf 125357412614190)) (node (node (lf 7010483411371519295630) (lf 8707800032884510294036) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 122609976533143) (lf 140204578824415) (lf 954846689523925016)) (node (node (lf 33538124898317) (lf 1062963868517138474) (lf 33538124898317) (lf 33538124898317)) (lf 1843297) (lf 3162411) (lf 806234502782550030)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1062947928685772826) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 1062958370958917700) (lf 1482805) (lf 1482805)) (lf 9445746397716005126304) (lf 3375425)) (node (node (lf 927828394254614662) (lf 7674512142180183867400) (lf 927828394254614662) (lf 927828394254614662)) (lf 1135011022429913244) (lf 1639378441399517228) (lf 10469531692)) (node (node (lf 1269787) (lf 8560226075896518934540) (lf 1269787) (lf 1269787)) (lf 1925315) (lf 974935) (lf 125357412614208)) (node (node (lf 1351717) (lf 936836688792338464) (lf 1351717) (lf 1351717)) (lf 8120967193) (lf 17249067233) (lf 1117018059967332392))) (node (node (node (lf 2483101701) (lf 120958292295722) (lf 2483101701) (lf 2483101701)) (node (lf 1564857) (lf 1071984262045827140) (lf 1564857) (lf 1564857)) (lf 130307497681061) (lf 3260753)) (node (node (lf 10403094675) (lf 846751501300236296) (lf 10403094675) (lf 10403094675)) (lf 1597507) (lf 17248936145) (lf 837756396606275614)) (node (node (lf 121506572230805) (lf 990869989521653774) (lf 121506572230805) (lf 121506572230805)) (lf 14966972615) (lf 17114833147) (lf 1026943873429831776)) (node (node (lf 125356406513796) (lf 936838887815594020) (lf 125356406513796) (lf 125356406513796)) (lf 1810525) (lf 3326221) (lf 891811141637423112))) (node (node (node (lf 4764803079) (lf 135805256138820) (lf 4764803079) (lf 4764803079)) (node (lf 12416622745) (lf 8560289163674697580624) (lf 12416622745) (lf 12416622745)) (lf 131407143297191) (lf 3539301)) (node (node (lf 117110136316053) (lf 8191291192222633558024) (lf 117110136316053) (lf 117110136316053)) (lf 7047012421) (lf 2007251) (lf 102263909990444)) (node (node (lf 52229017165851) (lf 81368424202260) (lf 52229017165851) (lf 52229017165851)) (lf 6241820693) (lf 139104664527037) (lf 85772107874328)) (node (node (lf 32438747504683) (lf 936852081955274794) (lf 32438747504683) (lf 32438747504683)) (lf 69825498701855) (lf 3326235) (lf 846775145632071692))) (node (node (node (lf 352267) (lf 1044956071842349148) (lf 352267) (lf 352267)) (lf 35738222026805) (lf 16712016103) (lf 3187075)) (node (node (lf 14429708439) (lf 7674584201973245181964) (lf 14429708439) (lf 14429708439)) (lf 7047094281) (lf 8389566565) (lf 107214463828020)) (node (node (lf 35736342749209) (lf 738675005847797786) (lf 35736342749209) (lf 35736342749209)) (lf 9076798001593970114710) (lf 9445881518900173848766) (lf 963857192145567774)) (node (node (lf 59927477723173) (lf 936852081955340348) (lf 59927477723173) (lf 59927477723173)) (lf 6510338129) (lf 3326251) (lf 1112497969141694478)))) (node (node (node (node (lf 1597573) (lf 846775147242684452) (lf 1597573) (lf 1597573)) (node (lf 93091568025198314593337364) (lf 999913472794427460) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6778806307) (lf 3547567)) (node (node (lf 1712271) (lf 720650709988802568) (lf 1712271) (lf 1712271)) (lf 4362592287) (lf 16980484325) (lf 116561320050772)) (node (node (lf 10404369013426299748362) (lf 7674512145478718750734) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 15906480269) (lf 2023639) (lf 139651063988288)) (node (node (lf 55528894341157) (lf 936836688792551456) (lf 55528894341157) (lf 55528894341157)) (lf 6376104027) (lf 17249018081) (lf 1026919677798285356))) (node (node (node (lf 2483200005) (lf 936852088599216188) (lf 2483200005) (lf 2483200005)) (node (lf 1466535) (lf 1153052355081388100) (lf 1466535) (lf 1466535)) (lf 1099008067021611234) (lf 3178845)) (node (node (lf 7748434236364146507923) (lf 891787497708224520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1728707) (lf 1941737) (lf 107214463729704)) (node (node (lf 103914654638229) (lf 7674737325460087685134) (lf 103914654638229) (lf 103914654638229)) (lf 14966972559) (lf 9372081034554964132026) (lf 1144037463741677664)) (node (node (lf 6912598055) (lf 891802890871013412) (lf 6912598055) (lf 6912598055)) (lf 139103322218709) (lf 3293455) (lf 1112503466297262088))) (node (node (node (lf 11208302727) (lf 936857586157355078) (lf 11208302727) (lf 11208302727)) (node (lf 33539064422427) (lf 8781713142954398154832) (lf 33539064422427) (lf 33539064422427)) (lf 1908841) (lf 3260781)) (node (node (lf 7822230218758660702340) (lf 9445669789237164769288) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 5436399625) (lf 2023635) (lf 125357412614188)) (node (node (lf 52228882915343) (lf 936830091722784788) (lf 52228882915343) (lf 52228882915343)) (lf 134705007206549) (lf 9445872513900345131196) (lf 711652306961285144)) (node (node (lf 90067113590792198824411146) (lf 122052099473450) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 140202833862871) (lf 3326241) (lf 1112503466565697548))) (node (node (node (lf 1155085) (lf 1071984266676387944) (lf 1155085) (lf 1155085)) (lf 68723570860085) (lf 7315742763) (lf 3211649)) (node (node (lf 2214797333) (lf 7674692288364302270476) (lf 2214797333) (lf 2214797333)) (lf 647179) (lf 16712114405) (lf 1135014320561684532)) (node (node (lf 1297089473536073758) (lf 7674692296060883664922) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 794711) (lf 70927023808609) (lf 138548935098408)) (node (node (lf 34637770743823) (lf 1062952873400762428) (lf 34637770743823) (lf 34637770743823)) (lf 6510321745) (lf 3375413) (lf 999897533097164814))))) (node (node (node (node (node (lf 548869) (lf 936847138716516372) (lf 548869) (lf 548869)) (node (lf 434227) (lf 8191291220809935880252) (lf 434227) (lf 434227)) (lf 8657838161) (lf 3424567)) (node (node (lf 918820095354028164) (lf 8559919828922833928200) (lf 918820095354028164) (lf 918820095354028164)) (lf 68723570810925) (lf 16040943843) (lf 1008913529116033048)) (node (node (lf 101715631349909) (lf 1044912086343778316) (lf 101715631349909) (lf 101715631349909)) (lf 1695949) (lf 16980549813) (lf 1026927929907249210)) (node (node (lf 15100813469) (lf 1071941381092048922) (lf 15100813469) (lf 15100813469)) (lf 8120967253) (lf 70926889394241) (lf 1008923974744932438))) (node (node (node (lf 1335443) (lf 1062947929356861476) (lf 1335443) (lf 1335443)) (node (lf 134702322458773) (lf 999920069864292420) (lf 134702322458773) (lf 134702322458773)) (lf 1876069) (lf 3162443)) (node (node (lf 1712265) (lf 8781370829800298774536) (lf 1712265) (lf 1712265)) (lf 17114325151) (lf 13503516619794991923246) (lf 136352529350776)) (node (node (lf 8043618171440365453450) (lf 7674584203072756809742) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 7449747535) (lf 9445854497302812360888) (lf 1117009268907638868)) (node (node (lf 125906229436579) (lf 1071944679626932256) (lf 125906229436579) (lf 125906229436579)) (lf 16846135515) (lf 3383707) (lf 806221308240166920))) (node (node (node (lf 11074084997) (lf 114354578554931) (lf 11074084997) (lf 11074084997)) (node (lf 9076653869361316282518) (lf 9445669823322025230406) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1099008067021611172) (lf 3342685)) (node (node (lf 10182981059645284720658) (lf 1062924286098440200) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 6912794631) (lf 2105577) (lf 125357412614184)) (node (node (lf 121508719730829) (lf 8781587005880947834894) (lf 121508719730829) (lf 121508719730829)) (lf 1843409) (lf 70926889361469) (lf 1117019164512288870)) (node (node (lf 57728185999397) (lf 1062939679261229092) (lf 57728185999397) (lf 57728185999397)) (lf 9298167940976811344076) (lf 3277077) (lf 1062947927477813256))) (node (node (node (lf 1122313) (lf 1044949474772582480) (lf 1122313) (lf 1122313)) (lf 138001394393243) (lf 7047274537) (lf 3342703)) (node (node (lf 84023517438318590189256710) (lf 666609715228344332) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7047094341) (lf 1859795) (lf 13086752814)) (node (node (lf 105014032031887) (lf 1071938082557165588) (lf 105014032031887) (lf 105014032031887)) (lf 134155184283796) (lf 70927023726687) (lf 1143997876691861528)) (node (node (lf 33538124898341) (lf 990906273405468714) (lf 33538124898341) (lf 33538124898341)) (lf 9371954918371161194654) (lf 3424553) (lf 1071955127001006092)))) (node (node (node (node (lf 286739) (lf 98416625795098) (lf 286739) (lf 286739)) (node (lf 1532083) (lf 936857579513495620) (lf 1532083) (lf 1532083)) (lf 141302345490653) (lf 3473723)) (node (node (lf 9961593097067773902854) (lf 7674485120582419595272) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 103916332548252) (lf 59930565189677) (lf 1135014318682636312)) (node (node (lf 828750302635278484) (lf 8560181039900245147660) (lf 828750302635278484) (lf 828750302635278484)) (lf 1794255) (lf 9298276040562678857908) (lf 116561319460928)) (node (node (lf 11208532131) (lf 8781587012478017601562) (lf 11208532131) (lf 11208532131)) (lf 8120868889) (lf 17249067261) (lf 810734797835304990))) (node (node (node (lf 1089541) (lf 114361222430762) (lf 1089541) (lf 1089541)) (node (lf 466983) (lf 1062971565098647620) (lf 466983) (lf 466983)) (lf 107598678076773038304280612) (lf 3342667)) (node (node (lf 1543675923) (lf 74771354435592) (lf 1543675923) (lf 1543675923)) (lf 11806208975238779568160) (lf 17248936169) (lf 107212987269150)) (node (node (lf 121506840682651) (lf 7674692289463813898254) (lf 121506840682651) (lf 121506840682651)) (lf 6375989263) (lf 2056315) (lf 1026938375871692886)) (node (node (lf 125355399856260) (lf 8707800039481580060704) (lf 125355399856260) (lf 125355399856260)) (lf 14967070875) (lf 3244301) (lf 806234502379896840))) (node (node (node (lf 738671712145571973) (lf 120958292295748) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 4362543145) (lf 8560280156475442823248) (lf 4362543145) (lf 4362543145)) (lf 128108608643271) (lf 3342687)) (node (node (lf 99516339626131) (lf 8560181037701221892104) (lf 99516339626131) (lf 99516339626131)) (lf 8486466157489704943750) (lf 2023669) (lf 139651063988264)) (node (node (lf 8117414157133615890572) (lf 720657308803399700) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 8043744303020015894674) (lf 139105067049149) (lf 1144050657881211000)) (node (node (lf 89464347826474012186542088) (lf 8707800041680603316260) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9298167940976408625308) (lf 3195163) (lf 806234502648332300))) (node (node (node (lf 106507) (lf 1071971072536854608) (lf 106507) (lf 106507)) (lf 9224227824150620029082) (lf 8121032745) (lf 3424633)) (node (node (lf 14429659287) (lf 720652910756888588) (lf 14429659287) (lf 14429659287)) (lf 7046995977) (lf 8389599349) (lf 136352529055790)) (node (node (lf 8191210140627843104918) (lf 8781587009179482718228) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1108007568553951430) (lf 140203773386943) (lf 8265096191712208519192)) (node (node (lf 59927477723179) (lf 1071971067906097194) (lf 59927477723179) (lf 59927477723179)) (lf 6510338141) (lf 3195179) (lf 98415820488718)))) (node (node (node (node (lf 1106053) (lf 98417028661280) (lf 1106053) (lf 1106053)) (node (lf 31339638464533) (lf 1071965570347876420) (lf 31339638464533) (lf 31339638464533)) (lf 1153045214564843680) (lf 3408193)) (node (node (lf 1171597) (lf 5903651732698609958920) (lf 1171597) (lf 1171597)) (lf 138551150149788) (lf 13429788191944845590572) (lf 107214464581684)) (node (node (lf 10404224882845061103626) (lf 8707800028486463782924) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 8634058124478226382986) (lf 2040055) (lf 126456924258368)) (node (node (lf 29140078370853) (lf 846764695439769632) (lf 29140078370853) (lf 29140078370853)) (lf 991257) (lf 17249050873) (lf 1117019159478976552))) (node (node (node (lf 1409392645) (lf 122057803939882) (lf 1409392645) (lf 1409392645)) (node (lf 1515687) (lf 1153049056546455620) (lf 1515687) (lf 1515687)) (lf 130307766132901) (lf 3293521)) (node (node (lf 14161191059) (lf 7674692286165279014920) (lf 14161191059) (lf 14161191059)) (lf 565315) (lf 2105583) (lf 1008913529518686238)) (node (node (lf 103914386186381) (lf 1044913185855406094) (lf 103914386186381) (lf 103914386186381)) (lf 16040714439) (lf 16980598971) (lf 1035951072684589152)) (node (node (lf 1368103) (lf 846766894463025188) (lf 1368103) (lf 1368103)) (lf 1567305453124927572) (lf 3162383) (lf 936823494652878856))) (node (node (node (lf 1543626759) (lf 129754385449028) (lf 1543626759) (lf 1543626759)) (node (lf 16711622837) (lf 8707908152260916215888) (lf 16711622837) (lf 16711622837)) (lf 9076870068535266394310) (lf 3539303)) (node (node (lf 117110136348821) (lf 8560226073697495678984) (lf 117110136348821) (lf 117110136348821)) (lf 4765294601) (lf 2007219) (lf 107214866432044)) (node (node (lf 18144022421519) (lf 936830091722571796) (lf 18144022421519) (lf 18144022421519)) (lf 5704818709) (lf 139104664395965) (lf 810733705034629144)) (node (node (lf 58827026571307) (lf 108856349327402) (lf 58827026571307) (lf 58827026571307)) (lf 69825364418591) (lf 3178785) (lf 98415686483980))) (node (node (node (lf 1155211) (lf 1071977669606621276) (lf 1155211) (lf 1155211)) (lf 35738222026797) (lf 16712016101) (lf 3219847)) (node (node (lf 1253401) (lf 76970377691148) (lf 1253401) (lf 1253401)) (lf 860169) (lf 8389566517) (lf 1008913530995081268)) (node (node (lf 53330676293663) (lf 84666959085594) (lf 53330676293663) (lf 53330676293663)) (lf 712789) (lf 70927023841401) (lf 1008893188419354654)) (node (node (lf 59926403915789) (lf 990895278289092668) (lf 59926403915789) (lf 59926403915789)) (lf 6510338081) (lf 3408175) (lf 936847138313863182)))) (node (node (node (node (lf 1138823) (lf 98417297096740) (lf 1138823) (lf 1138823)) (node (lf 103916265447589) (lf 1044949469739221060) (lf 103916265447589) (lf 103916265447589)) (lf 15504023779) (lf 3227973)) (node (node (lf 1155209) (lf 720650711733633032) (lf 1155209) (lf 1155209)) (lf 4228341807) (lf 1135037413930598604) (lf 117660831678550)) (node (node (lf 102815008792731) (lf 7674539167076483022862) (lf 102815008792731) (lf 102815008792731)) (lf 1062970472298815628) (lf 2039929) (lf 963886881576763476)) (node (node (lf 88255274414894044227608610) (lf 990879885126303776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 6241869851) (lf 3162371) (lf 1035953265466703916))) (node (node (node (lf 4630683653) (lf 1112503469786923068) (lf 4630683653) (lf 4630683653)) (node (lf 1466519) (lf 8117504250012521594950) (lf 1466519) (lf 1466519)) (lf 9003074085041039229092) (lf 3195229)) (node (node (lf 1220629) (lf 936823494653018120) (lf 1220629) (lf 1220629)) (lf 1859779) (lf 17248919761) (lf 13086752808)) (node (node (lf 103914654638221) (lf 8117504219226196017166) (lf 103914654638221) (lf 103914654638221)) (lf 16040714383) (lf 2072701) (lf 1035953271707844708)) (node (node (lf 15503515811) (lf 936838887815807012) (lf 15503515811) (lf 15503515811)) (lf 123709890928797) (lf 3326223) (lf 990890333439754248))) (node (node (node (lf 13355786375) (lf 1112503470458011718) (lf 13355786375) (lf 13355786375)) (node (lf 94905178124558541550665770) (lf 9445795929609149972560) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 7047274597) (lf 3309933)) (node (node (lf 7822230220957683957892) (lf 8707908112678497615880) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 860231) (lf 2023603) (lf 126456924258348)) (node (node (lf 122606352326811) (lf 990873288056537108) (lf 122606352326811) (lf 122606352326811)) (lf 134155184283858) (lf 9445872513899808129212) (lf 6641539518842936737816)) (node (node (lf 90068884478223274941366282) (lf 127550328700970) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 123710025162911) (lf 3227941) (lf 990890333708189708))) (node (node (node (lf 147335430619140) (lf 5903588682303826657288) (lf 147335430619140) (lf 147335430619140)) (lf 68723570860077) (lf 7449960491) (lf 107212853936152)) (node (node (lf 2214797321) (lf 891789696731480076) (lf 2214797321) (lf 2214797321)) (lf 745539) (lf 16712114389) (lf 1144021519816441908)) (node (node (lf 10625756967207516225560) (lf 891797393312874522) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 8120967255) (lf 70927023808577) (lf 10469359660)) (node (node (lf 61026049810447) (lf 1071960072789721148) (lf 61026049810447) (lf 61026049810447)) (lf 6510321697) (lf 3391797) (lf 806234503185203220))))))
set_option maxRecDepth 524288 in
private def p17682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13b258bc1e915e311fc0c68af0962b0e942768485062d2c4e303864a96170e8c1d48a0712fa0cbc5854b1184ae14a2587c027035d0ec61d884ec961b27544be4b0b82ba023a584c337059611441758a088c7716cc2d585a30b6e18ea583c5b90b5a020a582c59f0b560202581c33103fe19d2580c4bd08852bfe1ce83b687df0e741f746258c4a2bf62da807e95f716dc0474af98ba216ec0474af7816204621f7c3ef076d29ee19d8a7a95eb017c01640bd817a00b2579c4e3158d2bc60ff81de95df063c0164aed806e0202575c303077110461d78410955f0d641614aa786aa0eda550c5cd073e2a8408c4aa58b9a0e7c08e8aa180221682538c39f016204724eac0b5024519e6018807e820f014c04741018202041c1234677866e0b2233ac053012119c619c8061012919ae01d89f48cd30204331c0010121194e29c82a504d9148e0ae85230ca30024047464d80c2184a324c1ff13a918ee048800b03bd058e07581628c3b01cc550408580de0212208c33b0821148e0398aa483bb01d40ee41e380ea078a226c5130899079603a81e483c301d40f042c3856e0b0a288c5110a45045e0398116823b01cc08e411b80e6046a08cc0730231024e03880928437081c10d408d80e20232047c071011d01fe037807e810701bc0414613866e2aba2b4c33b0ad117ae30e85ea846319c411845f58c2617d22eac6130ba9172630985c88b7f184c2df46078cee181a316c6690ca518ae33c86508c1719e430546118c9a1842073c66301cd005633580148c5319ac31d45a18cea16822cfc6750b3d189e33a8648860b18ac18246078c520c122e5c62d0609168631383048463181c11840e78b96039a00ac5a10029167e2cf801494cb0cac0388a70869b145c55340f3869a03ca2b1c07b0ac514b628b852c8a4b145c292412580f60492090c07b0241049e03d8126825301ec09442cf85760b3a531c07914c9025603c809484e3083c13845718a3215c2091c07b02450d3e15e834e810f01dc043452b8a2e14aa293c5170a4d15d628c8574817b084c05e445b8a36116a22bc51b08ad0b3615d82cc85930aec16441938422064a26fc51d14c50dbe28e836e86eb14741ba43718a3a0dc222cc4df08b12ba6052830e874f0cdc18b43a5874e0e92187c8b705da27d2183c307061e0f22332c64d0cc90176037847d03e2021202dc05b00ba091a573c1f113a52b9616989f495c715241dc41b5808a2ab20d6c1b5003606b2548c165048d0e961d284ec9403168c2e945cf8cee173a31fca910c7d16b633b85ac93ef27dc2a18a00958701ec561426f841e09ba570c7130e3a15f438c4adf8a92125256ec40507712b6e213849295b30ffc1db4ad782aa2b561fb80ff02f52b4e07e80330189196e32d86770c65170e33b85c295a3143c2764acf81fa03121b9c51d01ea0dca2e2c66b0b8909b6107826c957323341768a0e8bbb184c2ee4a9d8a3a2a72243c489090e13b2208c41115712a8e15f84ec85fb0bf417c8aa2959b0d4406e45b58c2616d22edc6630bb52b2e33b863e958f14741b94569874615a45634ac987462b1e20783e8958b01ec05a8562957f00c455f4ac3816a0ebc0914ac18062020255fc2fb1561116611e84e908b12af610a81b095432aac0588aa08ba3198c2e84abb881223ba55cc56907d12ade02f82ca95632ac40404ab58a9207e424a8a6b01052ace109821100592ac65358494955f11441654aad821201b2555c06f006e01fa042c037010a197e535849287d7193432f43e787d60c3c1f340f381e60dc2302c519054a18122b9c5190ae518be3178304955316d430986388a53145c29446b195521ac22d4c66b0b512aa635681d50d6529e628b8a78954f096453c426184120982546ca8d05612a961d0815d02312a8e05881189543046454fc5cd0b552a761a48372953716d430986248cf7192433a86308c0319c430046098cf6182254cc51907ba15cc1218374952f140c24e855a843b081c10e45e98cd217a254ac6190cdf19c4337422d841a08b2336c5350ab917fe2ff866c952705ec2d68a918cee176230dc4e10ab516962d2861a951f145c28082570a4d2a3630b85ff8cf217fa302c5390ae5169e2d386050461179e30c86710bcd2a2e27282469513083c28c853909d908a6106822884570834115425f8412097a0e0c18f03812a1e31085c78cc6171a542c34906c5158e1d481228abf158c268855e95031474077834906e109ae107826a8c3f14142b044478a2e2a02220c51b037e108c22c41138882134c223410d822608e408645f98a1210f20b1c11102c6091a26ac66b0c3d0d9e10282310bf219c430342cb85760b2a1b0c36109aa0d9a541c4d109c60d7a2fdc6690bf514b612c852c95030964295452589fa14920efc07503bd17b633a85ec94ff10a424946438b6217ce33186428b47168c2f945e18c9a17822f7c6770bdd29f60488a6d94da17ba53dc3af062d177e01c85df010301bc0404a7989f614a2048c071012129de11885fd0cf6181253ac0fb02f529ce2f686750b5529c602c809094cf0a9c29a8a6694df16ac2dbc6750b6d173633a85cc94db19dc2dc4a6b8cbe19342d945df834216bc33585de94d30a6410481d504ee097a533c51907c216442b9426f854a14e41374a65867e0252531c0ef06e11e8e14c829b0f45) (ReplayFast.packedGroup 6 0x13fc22345bf8b7e0f62556c3f5068528ee023821f035528ce0a38b1c945f04e404345578aae13b2510c4030685261607e817a9273011c55643018602199e333809916d9199e3338938895312a4048493986022db2333c301144224e4194809f1212261431986310b5a16dc05289a500fe00043334985860228841a1830114420bc42038a33098e28ea333caab12ca023c595815102a628bc4c280b5075e020c3338122972b0a8c123405780ae055c0474667826627f40f689e08b7b278448481ed13f90c0605388c709920c02254c5bd0cca12a2011c02308820b2a2fac4a70bea199a199c333156d16fe32785bf011d2e4e1cf815302352e460f489e086cf0a6c1b3430185ee28ca17fc2ff00220c045c8825d0ba6168c0f14b9184ba04725c7c22303552e360998ac2971704f414b4b89831e06aa5c3c64301052e1621d843509d92e0e5a18aaa97030fc45bfc3250685113620d844c96fb0c9c1a14b7b80e611f40f7825d060a172c2e885a3023a003c59f4b7987e60e74571430f873a189c2db83f31656056c028830e96ef0bec0fb849296eb0ee457e8646953f2a7c03f45518746103c2a84b739692020a45dc2ed117509b6136812696e30b9400f4b6f92da0b944b24b6d96da236646c82e5118d2db617682f314411d5e10c875696d7018419c82c896d303bc563434585920d145b3c335082d229645282ed13492d9617289fc965305445314a5f94be0b9451d459f824e2ca4091405580aa167a5b1c3e1054e15d25b0c31b028e021a57fcac715fe0dc2076c2f305da0b8450740e981da03a40164b5f865202425aecb5d05ce0bd43d94b5d8f862d6e174885296af2d5c17188be8a4717342db832f0a452d66194809285c70bbc1718a0e96af0b9c16d82f5117928162798a0496ab013406c4b53885210ac40f4b5188f60c9c2d04afb80a62bec2d54b4f8c76020a567cacf0b612d361c980c496970e7c08c4b498c860eda5a3c39f07710f3e02f82c887970f2c18583ce87db0fb40bd4b418b5a16dc5a0807e968b176c0bd4af7873e2bda5a1caa906852d06000808e967f11f40f14b3d807601fa17ec0fb016203142e085b70b9a0bf259dc1ab035e11dc5474125875e04922f3c5e705652ce602f8612966f00e421584208b2314d42c8855a8a6714cc1304b35895615d219dc3a306760c5a599c03913eb07dc040462b800201fa2f2c5e90c0510be4fa89d48793072c2f2842e825f04bc1d483c88bcb18ac2f24b318092050c0434b2f82622752592c25b160b0ea409346078bde16b4037847d03e2181c040839b000a28240934abd8b5a07c4041412b8256057c4ea497d80de07a40c68b0487df0fbc1ce897c81932af40644a6f94de2c0a591c15315f618c258fc5bf0c712c2e0a9808e8aa315441e34b09955201fa210c49314d6020220fc39f0c0d03ce15d8421083e00b416682cb066a03ca57fc33505952be62db8ad095d30ebc0b84ae58b7e18ba561c16915850106020842d05852b6623e85a095a30164195808e959f17cc211430f87b20da4164401f861e027c00f4a9188fa077a504c25b03c5281e2a18405077528161268510940702c40b349f58546049a4ccc15102f525f62f9830492b319ac59585bf0c8d0bf602982fc925f054c08348b7916e024a211c35315b106fe0df84230325007e00f892f01320c3a47ec32d0b4120fe1608714907b0d6c241466b87e62bfa314c135073302d4093434f82a20252134c0b706d60d3a0dac0ad001e037c10a81a2834f069c016416782aa0e8408c414f88fe077a068c1671521007e47e866b061e23f45748999003e281441e883f00fe16bc2d884d50c5217cc1ff8ae51406017c4fa835307de0b0c1db83bb140e0bac213839b073e14fc19a8a0912fa0b24165814f06d20dac1b6844f08a6011405a81b500da091c07b816b07322754094851f01a603441348ad0829f23f400f8a0515d2266403f85b10be6176c2d785c507fe25641aa80fd076e05ec1cd8151029d19261cf815315f204620a7cae9133228140a7864912b1169e2d385e303a1283623e81f103c629cc0414649824602b4240c355159d007e324831915ca280c15d88fd13ea00ec03f85ab0b6e17345928959163e007c0048b2309010c861c2838d02f5007e18c82bb1616023c1988321141a007c5844b2580762ba44cc807f0b5e17142d585b706320aec586800901622c2c4be807b16460c8404843a785760e9a590c15b02f5282e0bd88b78bb616ea324cae5140623f450589f5116e0024028803b15d2266403f82eb0b5616bc50485b70b8a184c5068331161a256458f864901252c7e574899902a62c7c5924b0d86ae2b3a4ddc04700d922de4dd895900762ba44cc807f0b5616dc1758a0905da22dc02f8613141a0cc40478b21161926ee01d8ae913322aac2d785c509aa0d5c07e82c30196109c2168215035a26ea595c32f16550bf60a982fd011d2cb605880c49657056c0474b29854609b2593c0590656054c0478a6f00fd29ee05681288903024c17c8331065e04645068a0712fa120403d8a7a964b2ba44cc815102a62b144be432186420cc418b848114192c8e32484ad14192c3657489991616023c0a8815316192c860a98b1f826a25f258ec04b010d0e9e24083a69637171c2d84b118a022c4258cc0d90a1a036a241c4850906)) (q (ReplayFast.packedGroup 6 0x26fa62ecc5d05ba314a62ec09918b70b6445f4c5983ce3162629c2d318a5316612e8c44851315141444c538132314a62bc00f03c931562a483ba98a70b8445f4c4f8bde00145484c39890630e21ecc3d9140531260f480808c9f313c50f45d585220a3c2ac814a87b30f642ea864e8beb19a431e414f88fe17d40a74c439892310c4794c4983ee3122628c2db1379313e16c8a12989b1b4c0cd86dc989700f410c80c29843007c6108a24989307ac47b4c4785b223fa622c18d1779310e0f889b2988310245be4c3f88122e0a61ecc3d03e607b44d94c3d936e07a44e94c0b8432068a473cbe311ce00f44794be3807200dc4a84a4d8cb63062500ca01022d292e16882e71499290e5258a5705aa290a525c2d105ce292a3e9c7d30fa2091a325c04718650f6e2e7864b07b52f463e881e70fa9243e26a82c290732f4416882e7121d047e14b811f0295064e41c81e9104d02f60c980bc97bb302c2d7455785a6292a2a7c54f0aad2a2e09d8bdc89b313645454b4396860202181c2e517c504f609e8223051d046e08b811b001e0c0c0f14651855a102c0be4289855a0a22093cae9024d0bee0a986511695047617c82fb023a003c0f147f584b62ef23f9c7f30fea13b260bc47f182d30ee2a383ba886f10dc26d4c398ab20c6424f44dd89ba0d7a61bc15b15a130d61518170980f084c60349d58266275260bc03b182d30ce106821103552f3e1118bce986329e429484ff079907060308455038130be026822309b62e3c01381910bf2037a616c13b161e158a611c09b1845233e17382d105d2233a615c53f052115b62a2856c9853109c26d4bd585ca2f525efc2e517bd308e0548c2291a30bb416988d0984f0bac17682d3119d30962a1856c98470b9461184b31849308e1728c23014a2f52612c0a51785291e1698a4698470b94176847b184a00ec6138c171845309e052888e984b02a40f882ed18470b9405288b097cb017c16647c585ca2f923e1c7c50f86091a5aac22316a9255e0f889568037009c00d80de96ab2d545c74c2188f6307260fcb11036130762a28ab098370b9417582d31481306623d8492982f0cc460ac1ff0c7718ec040493d85ca0b4c49e4c1380ce2f92608c35313cd303e21c85070359303603082c895bb150c56e4bd384462f4a4e5c9cd1672272a605c4d517650326007818b019100861d78020958704d45614a7f88f629fa602cc0514b12a7e068867082cf2a7c0b34c09857e06440164c07841a0372602c2d51489300e1d481289803140c2224bfd864e2ff25ffc00b15212f161968bc497fb11ec2534acf86d205445674bfb873e0d641db4ad980ea2b625aac02716a92fe61ab8b2c97ef03f40c04bc184ba2f0247ec07511f92fd60398bf48adb11ec24a453d8ada14f21ccc13107312c4e0398b12844304241104b1387422c4c1ec4bf5873e2d42126c28304992fce2f78a9097e3000c5a54bef841a084426b84e9087a06c2059c045020602cc06d4acd815a2b325f6c25b03c92fae1ae84ec97d304cc093422184422d525bdc39f16f52f5e0238bd697cf009c0d542cf86720b3a5f2c2ed11612f8e1698a4297c30e7c1db485d85760b4c42e4bdf81da0b4c466463f830218fc1dd4bdd81d602e42b14a2f863628ba5edca210cd218c25ecc13907520f325ebc22103550f660aa83a107b12f5617688da97a702d40998b54978b01cc5e242d785ae0b5417788cc85af290416b88d697a3245416a890c979f096c14a4bcd85ca2f0a5e5c2e505d624525e4c357112918a61d4862883530ab40be41a78352069a587c019161d00860b48a63004204a25c5c22317150b3e28d851d00c20b3a5e3c51b059d053e0c6814e962b0c6458a4bc5874216825e1c2ed05d6235a47ec39d08fe23f25e0c3a102aa046a5dfc20d041e0a525c4c213041e049a078c0f101d62d525bfc0b50266013411180de87630ecc1d84b3787f22dfa598c3190ab20f32586cb4300fd2ad600e802b03552abe10f81ac954b018419c82ca823f0a4408f829689b7088c0d644a385f6128a079c4db01e525f601c897c954301cc552466980e62a822ffc3290cd114ce0fb8b3685ff00fc58642fd80de2ad2126c24d0bfd004e00982fe806700cc17e42e385ea0b8a245c03f155d1096212848a8823011c5c442a1854214ca0afc15f082128ce18d8b308b330c6c519434d8b320d3254ec0ef15392ef623f81e2976b15645da4acf873a0f6229dc1510251122e29d848a8cf72b3c59e44a3873a0fc42518b810cf60f6a5ddc50b08792ee602381ae971f01345c74bb788020d0a105c20b040e00e40d14ac5826a2b125dac3a902760f325d9c35700812ec612c8528955328845548082975f10244c24bad866a0c5a551c2bd15452e8e07d8b2c834301ac00581a08b7f0f842b9412b875e04aa1f9c15b065e0fcc1ce85be810f01240434a05873a23f22ffcba30bfe28125d5c31d010d2bbe15d806515dd2ea6077810e94e729cc54841d180d207425d3c1b903952e9627b821c974713cc10d4ba1878210625cfc1f703e226d257dc32915f619e254dc5b7001a023a254c331095127d601d89f515360102295c5010a55179e5cf811883f707ec12785e7039514ae12b852a8453095c2808228973f0be40474a6f94de19e25cec1f101012e6e15d82bd16d12e662c68a78972f) (ReplayFast.packedGroup 6 0xb9e0f7879083b318c45be41d78fc60b9c3eb4149902e2f0c11e823b046608fc107820d16120dc408a816d0baa1f2c3e981530f9a075c0a485590521052608a820f0faa097435987730292185442141d78c961f3c0a98329022a1f7c20181d70d5a1dc40a5861505b21f620ebc39f02a608ec119823f047a1f4c039820f17a207645c986b50ba216ec18281d7012507661cf8153041e08340ec86690c7a30ac1dc45d58baa1abe17287f08bab1ea411d823f022a05b43e685d505ca20aa2eac64b02a60ca408a820f041a1f842d585b70b9a024c047805100121ac408b81d50d5e1dc455980450baa05223f0caab00fe020c01c81ed0ffe20740a28bbe8f9b0d0405547a98f520ca40a98afb0fc201fc3e685ab0f7e1fa62db85cd05f51f8600080030076192442747cd82a60ca4593807f0b5616dc2e682fb012620d443081ff10ee2ce417888748f531fbc3fd8403073e1ea41a987f08f530edc5b9864703d216d43f686790c961ea21b8cb09102e2f0c3f4837110761f343f58aab0b5a18cc0a8820f042604a41d787e10ff62e043fe47e18652056c5c188728f9b054410782130f961f340ad8129075e1f8241dcab917ea1fa21d3c23b047e083c109812115d22e221b8cbc3102e2c243f487eb06e204ec1d382e510752fd655585b10bb62eba41dc7f10fae20ac42c883b065200dc0ff847f03da18ea5f4c1ed182d0e9e1d4807b074e210e17282d910851fae17288108fd31fa43f582e510091fae17287eb0f661f5c4288afa8fd70b943eb881110a201ec30a87eb10862be657c85aa8fe70b6443047eb80fe00e432582d910451fa63f882e909d2139426b84eb0f521fa43f5804500f60b4450287f297bb2cac0a8881296130b9404f8b0890a3083c109815102a6056c408860110a1204e1078213102618044394bc982a605ea3cec48d09d2135c1068195043207d421684450f3910860a18420902f0b9440b4bbf8ab22efa1d3c319074d2f0e04c8b1385ca2c2617987b295eb100c2eb863d02f60e341db47ad8f5a0ba44084ab985ca1f5a53fc2f30f5529ae17987be940b084410982bb15e9233609c83708c2b0aec1088213008a2bd2300c3af025115b609d8370843b13dc29886190c2a1804304821d04c202fc08a814a89170124210c11101b10dc61d48b8881a3036c12a80de800f0f6c00380d082cb29ac60c40d1813203160768bdf1179001e00380c50132013e179848a800f013c062800701a20264172888081a30bcc0624007813205941798371188218cc31885ad01a22e3403f82e5000e2fd21b8c2f30132310431985ad1666034417287b3119a22a20b2c2f302ca310431985ad166618c403780990842001c01d8b51118622a41d08371113110865848c4082cb0bcc62086330b5a0264068cb3d010607e445a40c587b6031404c8ab8818b013c04c80d1110615b40b288bf01322e3444d803b018a234c1cf84230c8e16d463240c5818a00ec04c87b908f6233445581f7085a10820b2c09911aa11ec45f8a0511a605945e14a05856e01bc50288dd8b562cf20b2c339013222fc606836900760adc46a832d0ada11ec1fb8b1302ca226a2b6c01f013207e445f803b010216cc1f5856d14fe237426388d6973f175c0bd4a03816a099c5f440d181a231ca466c145059e136c1118c6708660d6c2a7829686e32f4c5bf8a8116d503461b880c501a10f2e12e89d886e300c403f85b10bb60bb407f84c7144a102c1a7817a82cb2b140b2813500c20ce460682cb06e2131c238835b082e136c1e58b9f0a7e2ac22b6c1f90ad91dae0fc8c1c89ab142c276448b85ca114e17888c486d70bd44b1404f809e0c9c04c836b05ca220461f889286d70bcc027c04f01320dac44a8883117e235c2148c60889f085414b436b809e031402780d185ee287a062c0991785013e1ed809915720264062804f112a220c45f88ab017b2f74555404f98e60264062804f017a0bb44ae89bf143603ec0fb810d06c20d543b440bd81320344176895d137e03ec55581f70b561734086848b1302280c50e806106720aec03c8c0d05960db41b58453089e02f2245c13b0ea911ce0a88ad481a300c415d807900c20ce400f807f0b5e1714176895d137e03ec62580ad005a06fc16540c587b6026461080c5112a220c46687bd0f7222fc01b833900c20b2c2298aab0b5e171426a847311a6122c2138aaf01a203f45fc889a88e7026444a83db119a2aac2d785c500c20ce445f82cb08a6303401b87b90f7a04345e480fd17f2226c09d8c530eb210e454240c598e603140f88c1313b1031663980ed006202042d983eb184203141768a1b184a131c51240c5806202042d785c505da257407d8061067202641658c710276260405880c5018608540d6810d08e60e2c3b54c71813231c21a7c33900c20d3a639c2ed120131c608687549843007c04c8c21112a220c45f803703f202042d785c509aa2f2416180fd084e032c637c2150359308600f8c2103f207bc47c4c2185da240401884c718410346068809498db054413a81788c87190c1dd4c6b83d222ba634c2f5120d319e026822301be009c5c74bf591822fd444c4c65973a22c2631c1690129318602e88b0921f243c2d74c5d8b462a42629caaf01a230b25c1c40317050f6e62982d118b905560aa8a0307420f6a62fc8a905ba))) (q (q (ReplayFast.packedGroup 6 0x21f422c84e9024e15cc21f47a583ae1f240eb84c910fa0bbc42c479d88b22a923cacb530f291e5e0eb82ed10b114ce231879a83af075c2994795885a214a0ebc09f03ad1e4e5368b5e83af075c299c4b909662d7443384e30f71075e25c84ad0cea12cc0eb82e710ce20bc23e85330c9620920ebc1d70fb515ce0238bee89c70bbc42443e388c61d021bac3e3054e03d42b984e306e91e46200840513390a7e580844484bf075414f825e8f1f23ac17288ec8b83142c22242d78b6e17020b6c16d05ae2d5a3bcc0370ef1022e0a9808a8f1b21a417288548c9f306c32747899072241a3c3c34708311de65558b1b01951dde17289fa8eeb260c172898a8ee70b944b943b7866211ec1db4771809e2f3450f462b97ca0b2419b84408a8f0aec60d43d587aa27dc31543d58a8e151451543d383da07e44f0416d85ae0f5450982dd143d02e61f383d301710486090816c8ec323ec0f788f687af07e45734127824e117c23684690f2d049e093846308ce1e52093c79308de1e92090c12702410f5616b88c487a71d841e9878707ae1e321e9c3d507a61e223b0c7770eea0f443bc45f78c1617da291c1530a462e7a254c1ff09511d7e15b88fc834b0c9c510419f834a00140cf475d885a10ac5144753936e25d412e89b289c3134427084448d6b139c269835e82df03ac1f0816e8d6711b4197c19b0915021e0a08086861f0cbc1874063958a18a409a8063186907665a881d8863b29345be424d83d62bc2122c15b0bad021e18e8086846f11ac0cd824c822308dc12281108d632cac58f8b368d5f017c036442f885a122a16bc8cf05ad064e09f8192875702d42174269875609a2356c03b17c51a3601788188ceb07d443541b5800606d2335c3ff16e5192605a842f01a918ae4fe88bb16ca029c00f43f387fa2a9a187c30f07e616ac315400d865e01c42db85a1001a2caa31ac33102a619a42d5807f0002000c324462582a62eba17dc63305f618c205cc9f901722dc230dc2ff16362cf21dbc1f1182902e605383b680c7018c05c82c901ea158a2abc2eb0aad1856281861b0889180601d890f010117fe01d86250585175e1fb8984899f171417f448b938a122c26780a71399175633589590c8e000457e43b38766280a2ddca93155515860488001001212022a8c09d07b513ae1d7807b05762eb226eca6d03c90bee2e785b705f5133e17289c489170bb445643b9863215421a5c15315a109b604185b30b620fac2f98aeb092d09362c2824c839f086c2f281ce81ab0d8405a822100f610841dc8a83008e016c13680d50206091c0c781b1005a1424551426d86c202d45418b1917a60d7c1a5826c8843133c26e43b989d6135c1af43b791720bb44fc43a797e616e21b8c1f1182d0d6627f852885cf2c4c052802e83eb00bc0fa80a5097a2d72108c3290ce9064e107820d051d052631986310b5a16dc2ff4107863205142ac83a3079900be5e18817029200bc357407780ee0eda017c107005e2c4c325808f104e050e0f8881a811f07dc0c9408b8c662d04318402f820e00bc0418b130652054c2d585b7011e014404185b10bb61024172817b01ee0b9c022806c805f0b6401787ad005e041c194820f074e022c2d585b10b5a16dc2ed8633028608440a883590f7e18a45d787aa86b30ca4510421186e228843df41438652014c57d8b2b02a20dc4510881281172aac33c80830f561f1c09981f90f6100be083808b0b56050c03d807f005e00e4502864b1045050e40a8b330c962032045c3290b6e17b40a1808b011e05441dc408b820e002c1ac815102b6022c1b88211101e07c45484359820e0d641dcc7eb06e3083c1098c0286b3000411d823f041e05b4314807f0b62176c17282e7975e2012108c20f0426205430088788287050c42141f585ca215a0a1c10706520b94408884f00f618545c18804820f2ae404f81f50b6e0b9c0a1832904221efc0298bdd020d08460a18ab905ce0d640fa80770652139426b8233042208fc1098371026204dc08585610772014402c80530f6a1eac3e387b1057600b402587b30f3a1eba1dcc5b700e2083c109808f16560544094839b075e20dc3e0884110f2202c23e854901f61a342d0437182861eb20fac2e71572050c2eb863d06e207d41acc3a70f5907d653587ad026204dc0fa8a7f08060d644288a750f650d6620182e906b231543d84371813e2ae201ec03d18150b9e55c8143119a027c3d641438652054c0a182e70fbe0e7c3f48af485cf054c19482e701620dc45a585d10c6a28821dbc04314090dc603b83710f7e010c50287f286e30ba442742e7813e0dc440482e70f550dc60a9832900920bcc3df8403073e1fa42eb863d02f60edc07b8351180d0b9e1948153020e16dc3188a2083eb0bcc3e34143847608fc08a816d1572050c0fa809f0f8d07d61748856828708cc11f820d0426050c17381f5013e2004024842083eb02fc0a98233047e027c08581f5060b012c61941f5813e083c106882903ea1ebc07d87610eba09ec3af41f5843207d43c742e7841e08341734143841e08340a182e7828e0a3a0a1c09f02a60ca4173825d0f62041c2dd85db060a050c5d78802860b1ec40a98233047e0c14401810b01f61d4a182c233047e0834109848a85cf054c10782e70f62041c2dc85cf0ee6050c08b80b11005) (ReplayFast.packedGroup 6 0x1d442c0873a8ecb161c2bd873c8ec72c4437e475d8b0e16243a646df8dbe1d342c4873a8e970de439641438a0a050a3a3c74f0af61d32378c62f0dbe16142bd8b630e9d1b9e1bc870e8dbf16142c387388d930de4388449f8956115a232c6cd0af61b3a225c3dd06dd110e28c8535154508fe124823e87c7117c1f142c788be1c8a143c54d0dcd05b6221816d093a0aec25e82bf095a115c163862f081a154422589fb04ee119414386d90b0a1b8a143c2bf057a0a1c385871b050215fc37e849f0ea10a1e15f82bd050e0a142bb86f50e021c7424fc50b1511119624f86e088971b7c2258465093d15463b186cc893f1d34142871888970aec4f9844b13fd110e0b6849d057612f415f84ad08ae18bc18a840d857e00ac00e8b3b09fa110a0b6c4bd058e0aec15f84ad08ae10340b6849e895311a43a3449f8e7e11b4364440d8056007415d89fb1426154416d81af13be1b440f3848a82db12f424f84c3058e103401582bb177205b224fc4c30576027c0b6440d88be1b7461e86f111f50b6e51a89df03fe24da163c4bd0c5e0b1c42a82db095a216a16dc2bb108a146428b851b08961d1c3a5857f0e2d0b1e25e862f058e0b6a18ac4a90e910b6e18a8309005e0ccc24f82bf088613f415d84ad08ae130c0b6809f0132029416d8789143e122c49b89a313be00e4206864b83d210fa16dc2bb0dbe1d7432588ff05b624023aec2bb18a226fa36fc6e10dbe119435d464b857607a44ec82db13ad0b1e25e802f066612b4261802b003a2cec15d82bf08ae18bc00e82bd004a192c04c806d16d21d742548763058e15dc2bd87188ec71afc2c286ca89531d1c2c28716858f0aec2338a351426277c49b847f058e12a23aec2bb0e921b343998467058a284a378c8f303ce23da377c791143610344cf42dd91820aec50d82dd14211a8e62d88bc8d271bdc2c086fe8ceb097408d437d87220df4398462f8cea029c34982bb11a218ba349c675014e0aec4688a1884ff20fc38740d3877e034c1b0427784fe09dc13c86e284ff1b6413f871a8d1b1a3436c827b0de91a3613b82750da50bee20182fa8ceb0aec33a8a47144919d615d82e505b22862325c2bb02d918be17088ca872b1c84393837f857a0aec1ca837f0d0a2da438f45e7801e002c2e685b70bcd167e17688868427084c2cf44d789ae241a2f3c1530bcd084e10980bb170917965e682f7117d163629a84fb0b1a15722d3c4fd087915ce4ab896c8aa726540f889ae8a9b1bc42c286ee804f2f5c013822089ef13dc0cb821b0bca2e9a299c29b0561149e1928aac8a0301a40e744e984962e92272c94d05ca252a271c6930d2e066c35141cf89f2066c0e744d785ca245217dc32905f60d0a266c29b0372093c2d34405880a30ea22cca2b0eba2702217c429085d11562a98b8a887f0ca45a1441588fa07ac24943338a9a15545514049809204c45d5432f875e048a182c47b065207c40ff863b000a00043c98a9085df109c5dc40b7816e01340a2822306b6037a174c99505ca264a032c06508aa0b2a074c0e9021d0b464b882d10ee50b8e23e81ef15bd0b46053889705da25c2103c207053a29dc11fc4f70506086a11ec4ff176108ee1df84148457140412b822a83af13fc542419386922bfa0a7c327176d05360f38c4481bb036c06e82230299050e1de835e824f11ec198862e821707a460b408f83fe00e40f4863a80ef0e741f88b74805f01dc01784c30216049c04787e503d61f42047c077005e130c0938195011d049e01784c30992049c0a1848a824f049c017414389d2135c106843d0359042e051802f80ee139411d8233047e00bc0a1848d097a12b426081f508b221bc2b8882f10ce20940f481e70fb6007c04f8193010e1ee434688070216072407d87650ece12943b14143805e01dc33a81431612053a0a1c02f0cea01dc0eb81430f9d075e03b867503d607dc3e8414f904a07ac417402f80ee192c11e84bd060a19d40a787b90f4e1ecc611802e829f053c17481d6847b08f41688b5b10cd08f611e82d18c961ee43258b5c847b0bd427141d78fae07c4415414f8fb607c44174077829e026403b81f50ae608f433a84bd10ce0b8c03b823d0cea053c0eb84bd0f3901de03b814f05a2132417742d1891a053c04c81d7047a13345ae814f01320b4442442ef812e026c003868c85cf1184197423d813a053e03b81d709d2139426b823b047a053c26484c3099611642b883330c9610fc17782e70f3e1e84252879885df21ec43182d506010b9e5a987950915053e11e82e7029e027c3ed414f85ce1fdc03b882f047a07fc3258825162e168c2d98331029e00e426b8233173a19d425e84c110ce149c299429f800a020211ec07705ce08f43fb829f0fb620bc60b8848847b132411e823b046608fc093879710a5049e26b84c9098613a421e82330996149c0eb8459024d0a7e1738077053e12f426483050fee212433a882508f610b424986590bda2bc4417429f853e028c424429f89d2135c1778195053e08cc26b82d10a4e075c22c8127047a08ec119823f0f2f0bb43e142ef85a2075c17784c3060a20922b9c7b909861f1a177c0a309990b4626587b905de219a03bc1d70f2e1f240eb857310de1e943f3807710ca0b4442c47a5805e07d461188588ae7075c26184cb09921e9411984d70a4e)) (q (ReplayFast.packedGroup 6 0x109c09f80550dfa092427c86cd0d66066c23684750e9206ec20d84310caa17ac0e54055843618bc0b683010a8a06cc248813f0182062423686d309ea0ad415d819b137a26dc11f81450276051c301895112ea239c479862d0bd201cc0588081086207342d5841d00a9086e09f862f0b0e03040c486c508ca0efc0ba86c106ee1b0a0d9c13f018206240b6862f044a086c2a881b30d8d089615f83c1044a3004117c7350b121d02112c2bf057a145c0d987350b021dcc3a2421b827e03040c4862f04361d0c2c3857b0e6a1d141df81750e460ddc397421b827e093c0b6862f022606cc22e830104361d3437d85450a9a13dc370421b8c5e05b409f82bf088a14242c2838b0e5104fe0b682bf027e086c22281b30a12089210dc6bf0e2a0a8438d816d060200bc09f80c103120afc15e822f0436153c3b38820845f062406082a10e360f1438783c10e2608bc09f82a10e36062406083c10e260d3437a819b136e05b427d855d0a6e1a34380434d82da18bc28382290aba1c6429a857d0e390a860b6844b0601086e146844b0e3504fe06081890c5e0a8438d821b027e00ac00e8c1e854303040c483c1078a1c4c1c2870e845f0e1c38c413f818206240b6862f057e04fc11783c10a061574389843d0a6a1c742be84770e3108be38d816d0c5e0af415d83010a8a27cc117847708e21c6438b85770b060b1438e83cb0e2508be38d83010a8a0afc4fd843d09fa148438c42258e1e0e2c38c413f831203040b6862f057e06ac38d8ab5044a10f409f821b8e32160c38983bf07161c3a0d5c28d156903060c4816d00560074060821b0e36157c14681ab04361c6c0b6855f0db20a3437a86150b7a1c540ce822e843705b4317834d0436044c38a84590a860c0210dc62f02da0d34150821b03661c5435f81990db1086e317816d069a086c31787190b061c4c2bb871d02da0c04225871508e20f5438b444b89221b621eac16d057a0aec22482c508f21c442708a98869b18bc0b6821b0056007415e83230e3215dc2c1871d0e260d340d784710e2e0b141e5c71107ba137c1cb8682869b18bc0b683010a861c642bb871d1452127c2318716864705b415f813f0b4e0b76015801d035d04fe015801d08ee06ba060c189027e0302150c9c70a86270210dc2bb142a150c5084175857a0aec225413f827e086c0b681b30c5e0c042a189c1054205d424887670d8d0a864e0816d03661aec5888766843718bc2c2816d0dc20c042a189db03d6270209fc62f02da0f542c2802b003a06bc1e5813f0dc20c042a184c913b60b740f8809f12050306150818902da157c015828d04e60304317801d0356185410d85bd064600ac00e81ab0d7a1b1c0ce851f138d0c8e3b3822f813e028c117421b8dc21b4c35d86dd04a613cc3b3846b0436180c36885e9174d0a8606082a1031109de37181950c5e1d342bf87510a32094c017816d057e00ac00e82bd0d9a06bc0d5850b087a2a8c544845d08e214bc385831504ee06ec0e585e30c12097c14342a18c5e1d7439d81870f0d0a4e15f819703321bf42e08742851f13fc1af41b3857e06ca060c0c1027f00ac00e8b3a81830304371818902da0afc0ba813f036713f42224175845208ac0a085bc827f03043a186e3031205b431786fd050206744e3851f136d03060c4816d0c5e00ac00e82bd0abe13ec2ad8537051a0a3c27181b3052604fc37c87350dba0d342de86c70d1205040cb836512a20304391413f851a00ac00e84fb09c606cc15d82a10dee1b4c1a683010b7a123c34086bd026e04fc3b38975068e26444de89c1137e05d41918bda85430a34015801d09f6138c0d98273049213e4180851f0dae1aec3b389c11366086c23e85fd092a182432e82a10be62d1a28fc2bb0b7a067409b813f137a25d44e08991073e2b7431e80970b6e0d2c49244e3857e2ad4222429389f605b42ad85350312157c14686ff0dca00ac28f862f003a162c33e830115962cec3678c43032e04dc4ba8b4713810a3e27d816d0ab600ac2af85350c5e00742c086e506022cec621813f01461bba0c4c16d0c5e1a6c34881890d4e0a3c2c385810d521aac27d85350ab50a3e0c486a7051e2c4434b428f8d420624353869102da0074014821509c619fc06c82930d52157c27d855b0a6e0a3a149c21503121a9c348869b02da18bc15f82bd0a7e15ec1ea86ab05260c04544854309fe257c060869c89c70624353869102da18bc015801d069a2ec435484fd0602150c0d884e313810626348869b02da18bc2c285890afe1aa435086ab0b22141434e838f0cfe1e1c0c486a08d231a6c3178313057e0af4012830d00520f3434f86a70b1215fc35086ab077a14645338535005e1a7404a81230d22153c551826f0a0e1a6434b827512f624b41c781530cfe06244cb469f8d360f340b6862f057e0af428b869f0d4216043558773805e153c2c6469f8d360f341a6867f077a1a741898309057a0aec6188239158e0dec34f43cd8c5e0c4c184801d057a00a435483cd0b0a1a9c11e8b1109fe0d8a2decc430b791d861f086048b7b24245c889c6893f0afc15d849e87a716f43b081f107a6274a359c6cd0e861acc37e43cb857e00ac00e8113087a08940d5436381b20d8a117c2bb18be26f20e9c01f079626020e6c1d3045e07323b3cc4d032e066437c47658eca) (ReplayFast.packedGroup 6 0x140c11782c10e42162439341b3805e07ac39c81b302ae1cdc23182010311080e281844284031ce412982bf057a06f428486df0e762a2427787050a222a540cb41b38e7200bc39a82c108d21c840de86df03660a6c37541eb87220e4c1be8b9b0d1506de24f81b6833b06741be41cb805e164c0e5806883ab1c9c160874083a3110c1198b98839f0a0436b41cd857e1274222418983120e545cd83870e95072e27d844282870af40a141bd8a0a110a0ddc2bf057a083426a4189872a06241c783890e71062634381890d1503d618982bd061a0aec1b78ac701ea0fa20dcc2bb0c9d06de1f184a90d8d06ce12982b30c3219bc28884ef09e21d0a0cec2bd05760dca034c06901a61c6a070c0d301c21d420cdc2df141d06660768bdf0d45065e14c8279056105b60fc816c83130e1c1bf418580be18aa072c0fd01c9019619b806481a714fc069417584fa08720b6c0371839001e0b98006827f292c60240e5807e2fe2071c7670d8e1af40ce86ba81af066c39040d381c201a402a82bf057a1c7406b86f501a605bc071813f0e2a1c5c341824b0582117c38784ff15121c0435f827d03761402069c069057a0aec06980e506de1c42072c06907021c62069c0690c5e1c642c1871301c21c741ee871101a60e0c34140d380d2038438e862f0e32160c38983dd0e22039406986e681af01a43178b110e32160c389869b00d2038438e80d70e1e1c640ba86c881af0af406b83bf031104fe0b7871500aa08f4160870e81cb01a434d40e181ca01a431780e10aee1c62070c13f0e520394070874c827f03941c5874c81cb159403480550c5e05b4072870f02de20fa034c0550c5e01a42b2857b02da04fc072816f022b1ca4160874281c30aec1cb81150d1d01a603480e10e9a0e5c1c0868f17361cca0abc471093d045654e83810e6501a60b7806881cb007415e8029047a13fc1ac815704ae0d8a034c0e10ea2038c3a4874300aa0afc15e86cd05821ca427f8a8900d21c2a071c475093d01a611e868f04a201a43b18461037609d40e740e181ca01540708115032e038c0b7818281c701540ba876116c6072c2688bb102de12ac0c282c10dda1b1c39f86890e5e1c1c289846701c5061637486c10e4a1a14163871f0e06144c071c06901c606120c1c74505821caa08ac62f0b0e0aec3b286eb06ea1cb431787650d8a060c12781b908ba11d423b87370e6a06cc162823d089a1a1c32b85eb03a10386072862f0b0e04543b286eb0d6e1b140708183830605bc39a40e18c5e1d9415f82bd08ba11d439b8513036608f427f8687151203840348705030b08242664183884e1b14015801d151e127c0d886f705ce1cda08ac0e5032e04540b7828500aa060c22e8475030a1bb4363824f09ee2c4437c418589ea12441608184832f0af427f8157079a0d7a0c2c6e90d821c9412781b90332106c1e4418381ca015400e8025057614b40368c2682df11dc2064115822a03920abc2bd077e0a3a08ac055003a00941a3811505762f7a08ac06d047a2ec436d84fd05821b72075c6ed05821ba2072c62f0b0a1a9c36f813f01d61ae408a81570e1214e430282a507ba15c414387310956039418a81bd0dc204fc2c2865305161bec1248207032e15420abc0eb0c5e1614298827902ae093c2a841578c5e1b7c09f811502de082435c829d057e0aec14386e103aa097c306860f0c1617ec30b82af02ae06dc0de845b0629055e1188157040105be35c829d027e12842558315050e06f437081d504be17dc10141158c5e0afc15d85130a2a0c5439884ab08b60f74120857481d718bc09f86df0b0a0aec0c186f10ec20f841ba84a10e121cc414387a30a6209e4075868b06f61c9c1a3823a81d718bc36f813f07c20a9c59a8315037a05bc075811502e20984044860f0bf608120b7c2a7030a05ba0e5c2a70b7d06ce02a872108ee066e1608734831314341b2416d8eca1c7438d85790e25051e10d8ae0827f1d1c2c2857f0ea1030628282bd06bd015602a8ab500aa05b4015801d018206bc097c2bf1775030602a802b003a030428581ae818311740b6862f025e0624060813f028e0c0402a8195057e0af42a8824f05ba11c413b83150b0a15040dd87470dc22a2438481cb0bc618245348286825f0c8c02ac0c1031201540978229028a08aa097c055027e03040c4816d0c5e007409785850afe051c3a886e30b7a2d8409c86530e161b341498752828f18bc1e0828d033504be02a813f018206240b6862f028e04bc1e0819b8a0e19b410d4147828e16f4370412f8c5e05b4180874d0a8a26dc37081eb13a501560b681b300aa04bc180819b0e9a1244370419b80aa06cc213812f03120304317813f0dbe0efc28782bf057a16142bf86fd0ea22a243858275052226dc0cd86cc825f18bc09f8055031203041e0821b0a320f140d982bf057a00bc2a782250b121bec097819b039904be10d8309136e0ab413a89910e1204bc13742258e421ce41c783790d0e2e6c396421b84361cf42bf8738843716242c0874e839b1b142c486ca80ab04fc060818902da18bc02a83c1039a086c2c686c50b021b3a10dc51701820afc15e854f046629e20e6c055031203041e081b3084e04fc0b6862f039a1d9c40f41cd89f6145c15f82bd0a9e2a8c2c685370d26066c4db82750e0a160438640558366)))) (q (q (q (ReplayFast.packedGroup 6 0x26c06989a705a201841cf8b290c3909be119828704de259c44982f50966258a137c26f006e12cc51c893b03e2066c145c4c7147909be179845281d308cc07481af0423026c14841af850e0bcc096c88d060a231a074c291013608cc143812d04de03a4259896681d311740ca84b312760ca455585ab0b6e00dc51c88c9127607c407482110f0606bc3bd426f85162aac2d885f304de0a5417c83f2852b2aac2d68633006e0bcc0748b8102bd08ce14a82bf013612f4119428b86d6224a119c28b057a2aac2d68633029e16ac2db8233058b13044654233960608ca15fc89f05ea12f44d142bd923629bc4494295895a09d206ac22316fe04cc11a80d50d6a0ec4131855505290aee5878122846b088c11a42b58446009c4ea83ab082203c412341bf866a2adc02f81be85670e7c5a48b3c8327017c55b8be503260c1a157c4270bfd0a9e5a68bfa854b0bc44ef42a185ca0a761788a34820b0114082429b95f2020a14cc51b05990a4e1ce83f105050a46179889e840f0b6410388fe851f02d4604816084070b64101425785a6095a146c2d904010a2e45782f513bd0a1e17988ae850b2dac567867085072e1c571427f873a19aa01ec03d189509f60f6867484f302c430d42778ebe2372090cb1b024109d617988c884df232417a8a3484cb0b94518426183fe23da12fc90705ea220212cc8f705ca23e20dbc2cf153d05862b681b68173058405c42518a4a094211dc4890475037602680dc824f01c4093425781a626aa129c0a50481094654781ac819f033c127c01917cd08de11b8a5a8497017c4dd4241809e17943b8423d803e0bc43bb423b875a14f211cc51d178d08de1728a36820b04143574235816a013432480de84670bd449b42318072192a117c39f0cd508ae175899c845301140e741bf808a06fc0e7422585e2268a10ec15b0b75086e49e8930841f306c509420d922a0bac480420985e224da103cb39040b0bc448341a784d6069a101c2e511fd08061008a4105d6283a100c2f105ca284a0fec3f5087d07ee0c5805b039d07e6178848a83530fec0d441eb807200dc4a941d787f606020eac2d905a624ca0e8c2d905a624020e7c07b016a00b20e6c59f120d072e2a784ed048e099414a41bd82a216e4568401b8bf2006a0ddc319176906e61ae883c836f02dc5bf83b317d506ce5c781450446006a0d8c559028a088c14b41af83fa07ea0d5c2e5121505de2428176834f097436a419d831a11f44be819d03c501de29f8076833b096c53d419b880210fa0cbcb17115d062612d8b3e830f0bcc440415f9186057c465418382a619d2095c8c3025622620bbc3ad01b105be19e8c6282af109c6374147831600b2064c0050191050e2e785ef0235035e06b8a20807b003c01e413f873a2b9461b412f82d2230a090c219000504561b483d880e701cc20f40f5880e10fa074c4011619007600e80e881d700740d340e3803a2c52070c01d0675036600e8316805b007401640d78cb60b8a069c2d905ca266a065c01316f5031e32085c5000503062a18401157e0d0a05cc15102d22bdc168406983fe2d6202ac39f0c3900a655086308007032c00180c6804b2c1c1a5401d803a01542658025005100ae0fc80828053007402a84c7003a015426581b8804b007415d82f10335007600e802900d21314069401d805201a4075859d039602e418982bf00560074012830d0576034c25f84b508ae03d42958c2707ca06c40368b970306035c060842f0aad030615d86c70e5e1cfc16283d108ce292205cc0b908ee03aa05cc01d004a0aec0758c2709fa111c036402981d613ec0e885970c5e00a427d851701a60afc15e85290466153c060834702de04ba014c0290b2e29e2014c0d3013a02a4070858d027e00740148239046a095c12c85970abe038c0c383c501b204840eb81150171038e070858d01c605bc0a140e3868e034a070c0d3097e0384069802b003a0aec28b813f097600bc24e8a8f06662cec071811513720b54245413f841e14dc28b84fb154504563468701039e1bca069c0d3003a00940bb40d3827e034c0758259047a14a407584fb09fa04520a1c62f025f060c06b858104fd03ae07580e1098e1304089812f15690386075815701c2140c317849d039a050c2af81ab028d050e0ab80e102860f0431781478d561a9c2bf869a8287055c0a340eb81d6029c0a14187877a104c070414381d6055c1a38143028f051c317414381d60aec2628c2681d7151c075851b08f103ae0c380eb031214140ab82bf057a13b40a181470c5e152c060414381d6050c0c44177857605da0c4c15701c204fe15d84c7183503ae0ab8183032e062407082bf0056007415d84cb098e13040d78457148604fc075842f094a1cfa0c4c1d5033a18bc2cd8188833b055c0c181d50afe09fa0cbc1570306075413f82bb0afe18bc25784b51835061e15d884310b9055e01781570b2a01a40de820303aa0e2c34e8347030e2e820bbc06d17bd055e0ab871307221c620abc02f057e0af40f5862f0b1e05dc39c873b04a613bc0ab81b70e6a144416086730e4216940cb87051512143437b82370d89055e39c862f0b1e1cec27782530a32055c39b84630a2219cc2d281970e0a14e40dd86f7050614cc3754177836605dc1c8819d0d7106de22e846f036d07ae36f8443037a) (ReplayFast.packedGroup 6 0x25d20b1c15f0812010c0a581f9007210fa0afc12f002a010c0a78b39023a05764c98305134d053e08e82248297010c03e85bc825f04bc172804305b2275c18284b3142d047e00a89bd16722722021c11f0085050e09982b480870b940a18043120a047447783f9002a02644718c4702b62ce44858b7d0c6216dc03488f682870b940a0c11f040904f649a8a271642267a097c341051900f607e803c8087047c021412d86aa3152021c2e505b2005404c80431206238c47f8329066a0ff41028b3912162adc23d8b7d089218dc3328261094d048609982348087010c08fc09f0029010e02182e5040e0052021c015023e04840218b60825711c45574125828a30ba090c1ab023a080c19a82e5002a2adc22480991576238c5be86370cca09845fe411f802a027c0d5811d05ca005404c8abb11c62df431883d311ee07fc2db85ed17fe2d7a08ec0a5002901de03b8480822f124c33085b5010504461aa821901fa01ca00ec11106220cd4540818514760072088c05f0592008c51d8ba880372e3c0a082230322006c0d6401585ca0052080c34916d503a63268bcc81b70d4403a40d784ba054c0a185b91616002c0048a0103c5034e26785f0819716e42e785ef18ae045a028cc2316d9013e12e81ef023900560288097009e12cc179888d002a230402888c90196028444f840916fa18e42ee80d31152012c5178a331132189444940d38142227c2048b7d0c6617bc12688ae80a30bcc028845281a31ac4000843e80a30bcc259804f00a2032e25e88c680a32324065834100a1032e44084bd025a22ba063c15d07420fd419480710a4e076454d8630818b0e9c04840c382a6282c49740c1958203ec09040bb8a3a0a62006c5b7001902e62d685cf17e201fa03bc009012100360ad80770019023e23f808e80ef128c5ac407581b60344088816280e7031c62a4015802a01dc17980a1012e22bc44f888d064e11fc03a839f02a601a42dc85cf00e6004408c4075913e223403a88c71132012444981ff064e288431986310b8616dc2b0407583fe11fc201832716fa02e417d86330c6222d444c85ef0b6e003409b809100d2230c005815117da0492009c39f08fe01d462c81e70b46004c2e540b9864e035a03bc2f3119212cc027400d873a003202ac32f024a02ec1278b0f04ce1352014c1ef019500560c3801505e622a4014888d00aa2324037c03900de31ac040406f8b66168c0cb4055915200e425688c703ee2ccc0cd85b311960fac26388c7115223142158415115d00a601c802911920c9c04d889f08062c32028c007018500a616c88bd095a026c463889f005219344624029966616b431985b307d610ac5bb8a20802b005401481870682014405582f300a2223419488b500aa232403788c700ee053c16240778c6616b404181ed115d01be23d82fc80ab22d425688c707a622bc14980cb0255014617988b50136227c02888c9064e22bc0f68aa880a30b6445e809b113e100c03088b5095a298c46383d305260a0c461839f02d22262014c187002a0d04014805500a20bcc4498aab0b5a18cc0a788cb098e114a028c2f3113e224c45a88c9111a00dc2568329118e22bc1e980cb03360a4c0af8898805300540148327042201445c1889280a3100c1938031161900a616c802908060bcc44988b5117a23245558061095a16c453188c70be605445bc812f00a100a606183410cf216ac2e6862700520c941f8828501d900a6014809b01a500a604d8671129e02e44d04015802a0d04017802902e602ac1a0802f002a00a416c804d00de23dc47f806100ee242c193800708fe242421b81a50c62031406088ea818b0d3c33440778966097a037c341005e0054014806f000e0d04027843716d901be014840305b2088c02682f3115e22f44648061095a298c463815103e2020c2d585b10b9a176c2f9817b01ee2f4c44c8be1159a2d2a014c3b5005222044778b8b027a14dc0808c68805301dc014889f1326248406289a7060a269421b806e818b227c17a84b3134500a65c5853f027a096c06282f3115e223444c832901d2231c25684551192232c23f8029029d03a623e81f1141a001455840c585b20ed41a080e90189040621b8c0f098e156a074c04d00f62dfc05a8bd304c62bbc210810080ef01dc061c09b113d01de111803100ee026c4c9806f086e06b44d2842703e205945ce40c1839e110455240778062026c4c989a7095a26940f88b9d0b5a18cc06084b7135101be17a89a2802b061c0748341005e0054037889312aa0af417a800712c612f44b2406f864e2e0a00ac015068201560b980aa802b0b6400a805512b6259c44980610cf2298c2d681690c662e044b04055802a0ed40b982d9006e09d42568055117a070433881b702d2087c4618077023d015655585ad0c6616c42ed840305b229d40a88671142a275c0f882f50182284c2638a18802b0ed40b9840305b2052c00a82f31125005655585ab0b5e16c42e685c50be6030c256833f00a20544338801513ad014655585b10bb6015453a8898802b00dc0378671012a28544bf805103e202c453886950efe076c00a40c3806e23244c380fb01622d1c061853f089d03a60c3823301d209bc1938287013606ba143c3b5134a264c4a782d1029607c4576839f0d2a2b642d5426f84de0a1c04d894e850f)) (q (ReplayFast.packedGroup 6 0x64c0e881a50d5e017c49c810304b2063c0ff80cb0446136c2088439086601920c9c02b097a0b2423d814f008e03d4198817304720b4c0d286af00be09640ff80c9003e034c3c7813b1516043c09582cb0326131c5b340d382a6039416b809281930d5c01f80fd04f607bc1618427019216e4048800b0012034c54840c98b8617bc06481de861300ac07a84bd02be053c164842d04b209342f6865908290bfe31185a3049a0962065c01f0f1e054c12e80cb0125063e1148ac50c52063c5ca427b86ae188c31085a30b8e0bfc001800f03be09ec0f2430185da09d217dc2fb0602028c04f8307830a0c16176826286030afc053887f05da23ba17dc0a105f302a405282f5858a07ae176814e801b00340f542f3801a154a178c00d0ae5074e00681d285cf00344e542e5801a304216ec00d0f6d0b6e0068a5c85b3003452c42d5801a1ef2168c00d10d9007e006801e859f00343ed42cd801a2462164c00d122d0b1e00689b0858b003444142bf801a23c215ec00d12d50ad60068870854b00343fc42a1801a295a14ec00d139d0a6600689ec852b00344884293801a2942148c00d149d0a3e0068912851b003446a428b801a22fa143c00d108d0a16006884a850700345074275801a286a137c00d1439099e0068a2484cb003450f4263801a2672130c00d1265097e006895c84ab00344264247801a25ba11ec00d112908e600688e8846b00345114233801a236a118c00d14a508ae0068a60844b0034419421f801a260210ec00d12f10866006891e842700344c64211801a263a106c00d113508260068988840f003446b4205801a2952101c00d135907f600688b083f300344f341f5801a27920f3c00d13b1076e00689e883b300344f541cd801a27c20e5c00d1255070600689ee836f003441841af801a29120d5c00d12d10696006890c8337003451f4197801a217a0c3c00d11a5061600688a082d700343dd4165801a26fa0b1c00d1155058600689b482bf003447a415d801a27420a7c00d1201052e00687dc8293003448e4141801a251a09ec00d124504ce0068940825f00344a1411f801a249a08ec00d127d045e00687f6820b003444740f5801a2392078c00d128903ae006894881af228c17689a281a30bdc175889e816f0734045c2f705d62202034c00d045500ae006820c802b0cd41d180d8801b00ac172801501320824006802b897a00aa006c02b095a0a8401584bd05ca034401580b706520224256800d05e228a416d8a210c6618c42d685b70cc601fa006c0d1016e0ca4178840913be11fc0458343005612b404480d105b6277c00680690292136c0f689fa811700ac256808905b6277c204801505b2284c02f8173001a011c1948963006e03f431d85bb03da26ec0a989fb130600740dd406981a200ac00680b7065218cc31885ef0b6e035c04580eb08fe07fc0348149012205440f6800b158a25ec0f28559028a2f3a075c01500be00ac21a843b008e12340fa882d074a25dc03d8ac5016a04d40b08aef01d6009c10983ab01e2136206bc0b705b2275c034815102a62b144bf40d185ca035a05bc2e5005612f40a7400d85ca00ac05b84ad001a272401584ad002a027c485840901a1003606b800d016e102401c83291619003605b82d9065200544de8409068618cc31885ad1556254407a89c105f600344ba81bf138503d631885b7016e26cc034815102a62b144ba40d7805612f40a040b785ca047405b8329005612b44d38991011e264a068c23113c502de08e82e5002a027c4774065844602dc0a281ca808704cc617402b85ca0c04172801501320054032802b00860474490840905e224dc59c893b12522df455e8632818f01ec147406580560b6400a8099126100ae172804301a204bc00a8065014a2ce40ae805f0176035c07a802b13c628c40ad8abd0bb2057a015c409002a011c1828b7d13ba18cc318800d018e16b44ed8977005601ec14789d281eb0054068812f00ca010c06b80a516720574204805f066a0b2c07a89e308fa07c41948343022e18cc21385ad09b600ac4ff40f5860a2df431985ad0056274c23884da81af00540528b3902ba102402386af01ee035c07a830512ce087451840f592aa08744ee40d7802a029459c815d0812017c02386af066a0f3c165836d021e04ac12a83d7035a109c18e8967006e03d41454065820a053c0b980d1002a04bc02f80430112102414e8337054a019406b82f1137619dc51680f706d2148c4c18abd00c61764187813c81af102400a82f11376258c51680f70439019602180d1029e041414e82a503e204bc00a805f066e08e401783290682047c17889bb00ca24e408182470ade035c11e8125155228a206bc1f108fa0ca400a802b01ae16cc4c185a3045205ac0c58a090551047e021814f054a07c420482f112c600dc21f4105829e31040218305029e034431985ad155600ac4aa89d3024a30bc4ed813305f625da068c2e5025e010c08f814b02c604140688b330b5a18cc2d885db002a2ce42048b7d04ca056c0afc409002a2ce42eb817b12ce03dc02286ae81a3270c1fc80d0820b041459985ad0c66005459c815f16fa02944d3415f802a0fd405289a0820b00544e18991020a1ab40fe411f825e010c0a5815f02c6102421f801505b20ca400080390d5a047c0df8b7d1646) (ReplayFast.packedGroup 6 0x2dba002c013003200741ff83b5008e01f4250848d08f600fc18f8635000a08740f381f505ca2cf435785d50bfe16c407b81db084e2ee42ed83af09d62c3c0bd84250a750006009801d094200040ec82650c9e09dc1a982050bfe0cd401182ee8003007400083b5005e004c00c833105d609ec0f38255045a11fc5a7863503da087c00f80d504be00dc55585ab0b5e16dc2e280768003004c01f800103b100ae1a985fe803b004c00e802b04ea07e41b884bd052500ae0098019003a011c0288331097a00ac333805305320b4402f86af03fe2fa407b801f098e297c20580690426031c5458b6f021e0d5c1578aae8057004c00c801d005e011c198847b000a00fc0fa81e70d5e00ec07b84c7039a102c3b5801f056e017c112804700e22cf42d585b10b42176c1cd8bc902f608740a8815b00f604ec15d81db01e60152002c01305a6079c0ff8004803b011c009801900a20cc4250802b05221e340ec82650c9e07fc5f4837100be007c15084c1137608dc07b840b00d21dd40dd80c7003900ae0ef82eb0056000413d801900a20cc4250822d00ae007c26082670a42099c2058251063201bc26d814509361a943c58015082d01be023825f01fa01a410f81bb027600743ad406982a622dc5e4405783ce004c000827b045a07b4260825104ce14843cd400180260cc4175800103cd001653283b703e2313c2dc400183fe0edc0f8800500020312029c3030ccd00fe0ff83b703e200145398082806700cc264803e8097002430d403f806600fc009848b014e22cc08588c4806700fc00980530026015c019810b009612f414c40578026015c25e829c80af05841b8803280a7122c04781d88097004c23d8b3303ee10b432f404185420af421781f7008101261508775166610bc0fb85b10c02176c1c68385179101061ab8600807f004c02080a705d600fa020c01305d600ca01fc06f115100ce0b2808f03cd00ae22e8200803715243218b9c80330064028801b098612f4101401b80a2006c05380d08037014403440198026014400c806700620bb445283b7132500660098051003204e405388a506e2227200cc01300a2098c1798c1705d1004e00d80190146004c033807e8033006c051801300ce2db400d801300a60cc423d802b01fe006401983ff05da030c10f813103ce07fc0c9809102ca16e458e85ef06160e6412d81e103ca07bc0c58b8f003d00ce00c8013003628cc1804019802600ac07f801b00ce0144198810d00320ed41ff82ed06c2030c12f821f06aa1d6409b8769003e152403982810c7d0066009802b00360cc404483010032012c1768a2f04be00cc10f402b80260144182401b802607ac264801300ce022a009c013014602dc05380138026094c0158041013e006c25e8bcc803700fc167809f07fe0d4c1da804b00a20cc446c847b052a08340988b1d06162cbc024801f0766088c0d6801b052e131c54b404982a20ffc1a98295041a02d446c82d502d60b741da802f056e01c41398c550a920fbc31e8647051a16dc2ee80750126015c175817d1506187c266877c807f0b3c04f83ff06a60ed40288361047a0434161876f0ed2106426083530eb20ffc01f88d9024e083409b801f00e60a043b640418056004c12982fb013e012c1988187146628bc11e820d01a607fc0fe402b8056094c25e8bca8057004c1628047011200ac02882bf07fe094c1a983b5029600bc19882c908f60a543c7807b0082012405a8087034a017c1148c0904b2062c0ff80c9003e048426d84390761032662a81ef18ba1912043c2d304a5012602082c908f6004c162804704a60224015835300a20afc15b833100e208e41f7828f05a6069402f824b066a0f3c12c82cb01de07fc064810f0256007a020cbcb04a5004e06584c904a60cc40af82d7054e0d4c04f8163008223640248087041a004c00f40418082188c2d1824d03f90b5e0af80cb04a6014415383b506a60d8416783ff013e0434161876f098e1062167c051013e0612153c15f013e0b3a0afc0cb04a6057c044802b054e12f416442a786a60bfc02040cb854e028c06582a784a60a9c12042cf811200640c342a7813e2f2a09fc2b900e204fa14ac1530bea2f82129c253014e028c4404253829e027c145407f897a0902028c0a100a1004e00981fc80a302a402884bd04a5014617c807f014a014203fc2f9014a0a2c018829500fd023e198808e852b16ac2db8b0303cd08b60ff81e6824f11ec1a982b7066201c41cf80b1024e16842e4863d054d064e198819283bf0bac13a4139814e227a072c8d918460a2a00cc2fb0056077c04f80a3003100ce07f8032803303945198139045a2d8400c8563160a054412d81d105ae0cc423f81ff031a1374049422d82e6043409c801f03a208b414a82ce845b0c6c11685070a1a2f62072ca33066203940e842d78f8a079a072c2c3059e039425e8b6c859f097c176823c81cb0394176821f006700cc1c280c281cb0a2c072820c858703fc07e823c852b03f43ab40e597662a1c072420185be080213dc2eb0ccd077e04f80a3048107460b282ed02c500ae015829512060bb40538884832707fc53e824c8197029c04580a7032500ae01580cb016f132405b408b85da022c48341938116221a065c0a700570bd417d802b01ea0cc4167814b061212f402382c908f6))) (q (q (ReplayFast.packedGroup 6 0x59c0088bc4802f0ffc0114013895a199a002c04f0051000600b8001000a08d400c8013000b12b4002400d885e09942158164800b00340508004804b2c9459f400d801a005e0548004801b005c033800c802f005c00280e5003302940024017829e006416240058002001400b89a70002001400b802505da229a012c001000a005c05382c6802f00942588017000a0c1a012c005002e035c00b800501a1005e053800504c60bac1018b3904ad00160008025004e001400b803711920bdc25d8a34806f000417682eb09762382013c025014e0014000823505d612f416c4025895a0012011c3530565007612e801e802f000411a801380022f52005c1450366088c5aa835d004e10440818064800b00140058013013e00140058013002e000405382cc802f00140058013002e006616982eb034a2ce426b4017800a002c053801380020bb40098017014608ca00bc0a30019004e1768001111212e4162400b8016027c002800b014e053a005c00b0146002c00280010972242a005c00b001b12cc120400b800208d2002c00d000a12e4005800500020bac17684c911c1002e005800d814e0012005c0050972001400084c9146a0bdc46440058002001416d827b00a60a8459c8b6c800b00340008013000a005c000800b05d60b4c00c8b39004a09e410440198eea09e415e400b848e09e410840058026002c006800505a6007410481f502a62cf40f885b30b5616c42d185cd0bb6006200ec2eb00460b4c02f8b3913761dd40ec80f7167a07c42d985ab0b62168c2e685db03062f2400f83ff024a0072011c0010422054c59e85b30b5616c40e085a30b9a176c0f8801983060c8400f8c290bfd004e000800d0016004c00b82eb05a6006401184b3041d008e00c82d3032a017c59c89bb0cee0af40ec80f701de0d5c555861b0046043c2ff85af0b6202b4007801d084e17142ed8a0d07522abc001825b003e00ce636812880330654000824705b203f4555861b004616c4056800f046207042ed8a0d0752131c12d822b0252102c4cc401797aa0bac17684b3040d004e005800d005e000400280b5009a00ec17582d3002e00640fa819703e211f45ce85b30b46004c00e81350c522b14110825b054607ec0f1401380762e7400985b08033013401d805f01762ce449c806d00860764081801f031e0a441ff83530035005e01d82b5035e092c02f81c1020604245ce818f0b6208c4009c5f307fe0d4c00d8423003e0e6c0a1400b801a004c005801905d60b4c00b82e7166627d402485b1070a0e3459c85db1792082200bc00102ba005c108401985da058c1068017966627d40a985b1070a0e345a240138002004c00b82eb05a60b9c4fa804106ae2ce40d54017848e02f40ae401383a227d417683570479002e00680130002022400b8019008a019c05a801300760bac16982e703ee2ccc4fa842d0b6616ac2d88351070a0e341bb85e10b6e176c105801d026a2b1406f81b502a208540bf819f0346002c0c680e7011a06dc266401d85222ce40cd4019802e057411882d313ea04d456283a9035e0d441d580b3037e05c200bc02f17aa02d417582ed040e2f7c0b182d5030e0cdc30989f5026a2b14031801701b5004e00082ed05d60d4c16989f502ba0b9c0b1400d8cce004c000800d032a08d412f80fd1556008c2d882750bb6007455585b10bb609141378001046a2aac2d885db01fa00cc0a8801902f500ce0f3847d0ad2099c02e816d084e30b400f402589ca06ac178802480470ffc07e8aab06aa1de42d885db0be606040bd812d140e0eec124823f02b22a32006c013000208d412f80fd155616c42ed800d003b087c5e4801988160062006c01304be2aac2d885db048a09bc2d785c50b66168c2f0816503ee003400283af003a09d4011811304ca10ac01e801f02761e12011c1f7000208d459c82830572016414d8151033a079a00ecaab0b62176c122826f075e17cc2d785c50b66168c0fb80fd00fa0ed41ff8355022212040c0817b140e0eec00180ad001e079c124815102b20ac40918175167d004e333801300fa00740f381f10066087c04185b30b56168c2e68183003e049411184db171e09d4127819107fe17e401180f701b900ce0028013003a079c0f88255008a00bc05a8043003e020c2d985a3006609d409a8629075208841d5825b00b62cfc0c581ce8067079c23e82fc8047054c05c85d9179100760098005017e000411a816504ca00e40fb8b33085616cc2d585b107d617842d185b70bb6007413a8023043e054c2f385df0346071c0e28019050a0a1c205865102f605f424c80f909d20aac53b4023808a18a4562825b02a22b44141805f039e062c59f81e6803b099421581f7000208d41ff826d0a86006625b82668027199c0028001046a2ce414181e705720cac0f88025043e02d40098275026a2b1430381bc8027079c0f88025043e11f41958083027e0a6c2d9826f02a20fac1d789d505c6007a000c01d0032008c000801305d622bc01f8032803b0064011800100260074459803f0986237a019c4c3118d008e0098a6f0045001603e800480470bdc17689df0992079a00ec4c90033004c000807d00a2001604480aa8003019c01980a7003a000400284bd00260064198866705320d4c59e81ff17d217fc2d5801f084e16dc26d80910096) (ReplayFast.packedGroup 6 0xce403081e703da2b042d985ab0b62168c2e685db012a054413e821f002a05bc13a827f04dd003604c80408013010404c8013000a05940088351008201e41318255005e0a2c0f38009001a16640a781f1006202042d985af0b62168c2e285db002e087c5d1825f028a0d6c1ae804d090e03fc56b82e104de0a0c07080610786008406687548043302401684ed0316062411d401786a204ec00a825f15a602b40078024802b01045628ac302a22b54137400d8082025c13a800d043e0e7c00981e700220d44131814f03e219aa006c275051600441a882630082025c0a7802904fe005c13740098082025c0f38013003e07bc145801106a2098c020814f158216cc2d886110bb617cc25b8267080a0ab4144827504b6074c022802104be09bc07d81d6800b079c0208099051600d4004821f000a168c2d980971892053a004c04101320a2c01a801106a2098c004825f01f62cb42e385b10036053c0f48ac08013010404c828b006a0654008835104c6025c0a781e9001208bc13a4009829e010404c828b158216c42ed85af0b5216cc2f0807904aa00bc07f82e115ae0a0c13783390746002411a80070cce06e418c80d88013010404c828b002612cc006400580820634002801106a2098c004825f012e2e340a7826f03d209fc13a862904b62cfc62280148013010404c828b006a0634002801106a2098c142828701f6006c0a781e9010216bc2d885a90b8a176c5698003015a0024057821700d6070c01582750276158c582815104b605e4622804303b900ae05f83b506c100160208005012e053a002c263003e00ac13a804101320a2c008835103e62b0413f85b30b5609bc2d185cd03ce011c0098017000a087a023c0010057010404c828b003e00441a882630036053c0f98ac10b66168c015825f003e079c0c68045167e053400a404584b618a40e9402b83e6030200dc0970081004602080970022053a00ac0130469004600e828b006201f4020801b008e087c0228263000e199c00a8165005609bc0f3847f03d2020400885aa8057079c0228263008e087c03e801b0082001c333801502ca0f6c14184a1003a0a2c01881e9010219c42d985ab0b6205442d185cd0bb6046c0e9802b0162097c0838000805701040a8807d0036011413180070cce011c10f801d1696046413a839b063200ac2ac8145078e0b0c1f640478082011c04d8262808f079c00e828b0036011c333801502ca01041ed828300c20ce4024826f006207a404085b10bb611cc04a4049808205a41ed86710505011e03e8041000e098c022c09b008100360b28265001a07240d04029802607c40f3401b846a00740cc8041154a11441204017808205bc03080ec802b00542608266802b0074145804103ce005c00f81ed158216c42ed83db05060054137834f0351005600e828b0082079c00b801f03da2b042d885db095a0f6c1418255005e006c12f826900020ce403c8319002a05dc2418b85044e06b200dc2ad0051005e0208173095a08d41ed828300c2008c18c85590376087c0d8825f002e099c00d826f07460f1c33883df0689005e02084ad046a0f6c14183b904de0fdc5b5832d022900060008016808700041b340418002098201fc001111500f6000888c807700044484039800224da01bc001020900ae1d18b308053102c5fb401d8132002a00dc567065a0fec0aa400b8002098401b8001001612f4078400b8036000400585b3013e020c07a400b800200ac01f811f0016006c0148427013e03d40a48aed0b5e171400e8c6f000500ae000801b00520b04130401b8002027c00d80f48053000400581490076027c04280f4803b03f401c400b80020fac01f811f0076027c07a801d0016007c56d84da801700041f5809f01ea0074005811d0076152424b802b0282000401e812f167200a201ec00108520982015c00100790076000801a801700042d180410432184401f811f0076027c07a8039003a090c0e5800b00862e3c099801f04ba00ac144811b01d60544207856b15920aa41f3833515e609c2021c0010082086401f811f0076027c07a803900162e3c021801e803b00ec00e404397820974015401d8002168c0208219007e047c00e800b03950076000801d028a168c020803f023e000400f8219008e0a9408b80cf17ae016c01681a70395007600085a30082086401f811f039611f40058b8f003e09ac12e8780801700041528117031606440f1800b00390106000803f023e011c04f80f5054a045c03d83a9026a18a405a83ab0396096c110805b08fa07c40a381e2807f00fc000809f01ea16cc599403f800209840e583eb085a105201ec4a1002d00ee000847d039500e600080a5027900ae2e985d10b4616c414f8b3e8047000425680168033139c26984351871005e00b801904c20bb404f8104803707c40e54017803203d408e826106a6005c0a48023027a03f401c80f113ea047c01581570ef1005e00b801901ea098401d811d06a600e407882ed1846041409e83ff13ea047c33d839b0396048400d801e8073006413082eb097a04ba00bc019002e03d201bc2eb025d005e00c821904c2047400b813d0047006413080a5004500a60ea821a80470bb40824019812e008c00c802705da08d40038666804f026446c80070465008e04c807e8033026c04c83068023)) (q (ReplayFast.packedGroup 3 0x53a000c00502ca0044020807904aa00bc00081e703da07c400f866707b60a0c19c802300320404071850d087606b2000c263000200341458031001208d4008835100822b042d985af0b4617145698ba3015a003c10f800304ea09fc13783af02d204a412d801480070034145803104c6000456085af01f600441a885c515a6000c5d1821f001e02b42d885db0b66168c00482350752001c00f8013002b2ef40f3401384b600ca003c13b03ce1fd4582400184be004c00f826300fa002411a800502ca0044020807904aa00bc1ed80070506199c19c800106b60d7400c80e28027098c006828b00220d4402083db0506) (q (ReplayFast.packedGroup 2 0xbdc002400785da00160058009000a02740058009000a00342648006801702a404d800b006d0046054809b014a00dc007c2ed00810036145809d007900260c2809d007d001e175803a800b00740b98037000e025c01380050001001e25e820702e60bac000400581d22f7a001c00b05da00da000c0010036) (ReplayFast.packedGroup 1 0x1809d002200040018099000d000e0048005014e000a004c0670011000e001804080130024002800f000a132417680388013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17682 : (runProg 6 (evenMask 217) (s17682,get4 s17682 0) p17682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h36 h38 h44 h72 h85 h88 h98 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6182 u85 85),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1169 u24 24),(R Z7696 u98 98),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2449,Z3566⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z6721 u98 98),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1511,(R u101 Z2729 101),Z4072⟩,⟨⟨Z592,(R Z6993 u98 98),Z592,Z592⟩,(R u37 Z1883 37),(R u121 Z2976 121),(R Z4472 u96 96)⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z7354 u98 98),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,(R u44 (R u36 Z2231 36) 44),Z3274,(R (R Z5090 u14 14) u86 86)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z6364 u98 98),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1347,(R Z7745 u98 98),Z1347,Z1347⟩,(R u121 Z2523 121),Z3637⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z6785,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,(R u27 Z1566 27),Z2806,(R Z4164 u14 14)⟩,⟨⟨Z665,(R Z7072 u98 98),Z665,Z665⟩,Z1958,(R u44 Z3069 44),Z4596⟩,⟨⟨Z906,(R Z7448 u98 98),Z906,Z906⟩,(R u37 Z2291 37),Z3321,(R Z5498 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6514,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1387 91),Z7772,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2590 u98 98),Z3745⟩,⟨⟨Z475,(R Z6842 u98 98),Z475,Z475⟩,(R u36 Z1726 36),(R u120 (R u88 Z2900 88) 120),(R Z4280 u84 84)⟩,⟨⟨Z714,Z7147,Z714,Z714⟩,Z2011,Z3160,Z4684⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z7525 u98 98),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,Z2371,Z3412,Z6010⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6578,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1470,Z7817,Z1470,Z1470⟩,Z2651,Z3817⟩,⟨⟨(R u27 Z518 27),Z6879,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u44 (R u36 Z1827 36) 44),(R u121 Z2939 121),(R Z4360 u86 86)⟩,⟨⟨Z759,(R Z7252 u98 98),Z759,Z759⟩,(R (R Z2165 u98 98) u108 108),Z3209,Z4925⟩,⟨⟨Z1066,(R (R Z7594 u85 85) u98 98),Z1066,Z1066⟩,Z2418,Z3495,Z6082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6210,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7708,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u44 Z2453 44),Z3589⟩,⟨⟨Z300,Z6729,Z300,Z300⟩,(R Z1524 u14 14),(R u101 Z2740 101),Z4100⟩,⟨⟨Z605,(R Z6998 u98 98),Z605,Z605⟩,(R u101 Z1890 101),(R u121 Z2980 121),Z4504⟩,⟨⟨(R u72 Z821 72),Z7362,(R u72 Z821 72),(R u72 Z821 72)⟩,(R u44 Z2236 44),Z3283,(R Z5171 u14 14)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6406 u85 85),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1355,(R Z7755 u98 98),Z1355,Z1355⟩,Z2553,Z3663⟩,⟨⟨(R u88 (R u72 Z399 72) 88),(R Z6796 u98 98),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,(R (R Z1603 u87 87) u96 96),(R Z2830 u56 56),(R Z4184 u14 14)⟩,⟨⟨Z670,(R (R Z7097 u85 85) u98 98),Z670,Z670⟩,(R u37 Z1962 37),(R Z3101 u108 108),Z4616⟩,⟨⟨Z929,(R Z7452 u98 98),Z929,Z929⟩,(R u101 Z2311 101),Z3353,Z5958⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6538 u98 98),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z1395 27),Z7787,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2594,Z3750⟩,⟨⟨Z483,(R Z6846 u98 98),Z483,Z483⟩,(R Z1813 u100 100),(R u120 (R u88 Z2904 88) 120),(R Z4296 u84 84)⟩,⟨⟨Z718,Z7151,Z718,Z718⟩,(R u121 Z2093 121),Z3178,Z4704⟩,⟨⟨Z1005,(R Z7529 u98 98),Z1005,Z1005⟩,Z2377,Z3420,Z6022⟩⟩,⟨⟨⟨(R u36 Z161 36),Z6616,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1489,(R u36 Z2661 36),Z3830⟩,⟨⟨(R u91 Z541 91),Z6909,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u36 Z1831 36),(R u121 Z2943 121),(R Z4388 u87 87)⟩,⟨⟨Z765,Z7257,Z765,Z765⟩,Z2170,Z3245,(R Z4957 u86 86)⟩,⟨⟨Z1101,(R Z7607 u85 85),Z1101,Z1101⟩,Z2432,Z3512,Z6102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6254 u98 98),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7735 u98 98),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2471,Z3603⟩,⟨⟨(R Z323 u8 8),Z6744,(R Z323 u8 8),(R Z323 u8 8)⟩,(R (R Z1548 u86 86) u96 96),Z2771,(R Z4124 u14 14)⟩,⟨⟨(R Z616 u108 108),Z7010,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u101 Z1897 101),(R u57 (R u27 Z3003 27) 57),(R Z4524 u96 96)⟩,⟨⟨(R u65 Z866 65),(R Z7401 u98 98),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u44 (R u36 Z2240 36) 44),Z3293,(R Z5210 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6419 u85 85),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z1377 27),(R Z7761 u98 98),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2565,Z3689⟩,⟨⟨(R u1 Z411 1),(R Z6810 u85 85),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1628 u24 24),(R u120 Z2891 120),(R Z4198 u87 87)⟩,⟨⟨Z702,(R Z7128 u98 98),Z702,Z702⟩,(R u37 Z1974 37),(R u57 Z3112 57),Z4640⟩,⟨⟨(R Z933 u84 84),Z7466,(R Z933 u84 84),(R Z933 u84 84)⟩,(R u101 Z2320 101),Z3376,Z5986⟩⟩,⟨⟨⟨Z88,(R Z6550 u98 98),Z88,Z88⟩,⟨(R u27 Z1400 27),Z7805,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2626,Z3776⟩,⟨⟨Z497,Z6855,Z497,Z497⟩,(R u36 Z1819 36),(R u121 Z2931 121),(R (R Z4316 u86 86) u87 87)⟩,⟨⟨Z724,(R Z7205 u98 98),Z724,Z724⟩,Z2117,Z3198,Z4732⟩,⟨⟨(R Z1014 u24 24),Z7544,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z2388,Z3446,(R Z6050 u85 85)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6624,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R Z1498 u85 85),(R u120 Z2674 120),Z3861⟩,⟨⟨(R u91 Z550 91),Z6938,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u44 (R u36 Z1835 36) 44),(R u57 Z2948 57),(R Z4416 u87 87)⟩,⟨⟨Z775,(R Z7297 u98 98),Z775,Z775⟩,(R Z2219 u108 108),Z3259,(R (R Z5058 u14 14) u86 86)⟩,⟨⟨Z1105,(R Z7611 u85 85),Z1105,Z1105⟩,Z2437,Z3521,(R Z6130 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6318,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1324,(R Z7740 u98 98),Z1324,Z1324⟩,(R Z2487 u108 108),Z3616⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z6769 u98 98),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,(R u27 Z1554 27),(R (R Z2779 u38 38) u56 56),(R Z4144 u14 14)⟩,⟨⟨(R Z640 u14 14),Z7014,(R Z640 u14 14),(R Z640 u14 14)⟩,(R u101 Z1939 101),(R u121 (R u91 Z3038 91) 121),(R Z4544 u96 96)⟩,⟨⟨Z896,Z7436,Z896,Z896⟩,(R u44 Z2246 44),Z3302,(R (R Z5425 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6438 u85 85),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1381 91),(R Z7766 u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2582,Z3696⟩,⟨⟨(R u65 Z443 65),Z6834,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u37 (R u1 Z1672 1) 37),(R u120 (R u88 Z2895 88) 120),Z4244⟩,⟨⟨Z706,(R Z7134 u98 98),Z706,Z706⟩,(R u101 Z1997 101),(R u121 Z3144 121),Z4664⟩,⟨⟨(R u27 Z941 27),Z7513,(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R Z2353 u14 14) u38 38),Z3384,Z5998⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6562 u98 98),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1430 91),Z7813,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2642,Z3810⟩,⟨⟨Z506,Z6860,Z506,Z506⟩,(R u44 (R u36 Z1823 36) 44),(R u121 Z2935 121),(R (R Z4328 u86 86) u96 96)⟩,⟨⟨Z732,Z7240,Z732,Z732⟩,Z2135,Z3204,(R Z4912 u14 14)⟩,⟨⟨Z1051,(R (R Z7589 u85 85) u98 98),Z1051,Z1051⟩,Z2404,Z3470,Z6066⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z6678,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,Z1504,(R (R Z2697 u84 84) u100 100),Z3875⟩,⟨⟨(R u44 Z572 44),(R Z6963 u85 85),(R u44 Z572 44),(R u44 Z572 44)⟩,(R u37 Z1879 37),(R u57 Z2955 57),Z4448⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z7324 u85 85),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,(R u44 Z2226 44),Z3267,(R Z5072 u14 14)⟩,⟨⟨Z1115,(R Z7692 u98 98),Z1115,Z1115⟩,Z2444,Z3539,Z6140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6190,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1170 u24 24),Z7697,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2450,Z3568⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z6723,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,Z1513,(R u101 Z2732 101),(R Z4080 u96 96)⟩,⟨⟨Z593,(R Z6995 u98 98),Z593,Z593⟩,(R u37 Z1885 37),(R u121 Z2977 121),Z4480⟩,⟨⟨Z807,(R Z7358 u98 98),Z807,Z807⟩,(R u44 Z2233 44),Z3276,(R (R (R Z5091 u14 14) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z6366,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1350,(R Z7746 u98 98),Z1350,Z1350⟩,(R u121 Z2529 121),Z3639⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z6789,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,(R u91 Z1591 91),Z2821,(R Z4168 u14 14)⟩,⟨⟨Z666,Z7074,Z666,Z666⟩,(R u37 Z1959 37),Z3074,Z4600⟩,⟨⟨Z908,(R Z7449 u98 98),Z908,Z908⟩,(R u101 Z2304 101),Z3326,(R Z5529 u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6534 u98 98),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1388 91),Z7773,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2591 u98 98),Z3746⟩,⟨⟨(R Z480 u14 14),(R Z6843 u98 98),(R Z480 u14 14),(R Z480 u14 14)⟩,(R Z1737 u38 38),(R u120 (R u88 Z2901 88) 120),(R Z4284 u84 84)⟩,⟨⟨Z715,Z7148,Z715,Z715⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3172,Z4688⟩,⟨⟨Z992,(R Z7526 u98 98),Z992,Z992⟩,Z2372,Z3413,Z6014⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6590,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1476,(R u36 Z2655 36),Z3823⟩,⟨⟨(R u27 Z522 27),(R Z6891 u98 98),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u36 Z1828 36),(R u121 Z2940 121),(R Z4364 u86 86)⟩,⟨⟨Z760,(R Z7253 u98 98),Z760,Z760⟩,(R (R Z2167 u98 98) u108 108),Z3210,(R (R Z4938 u84 84) u87 87)⟩,⟨⟨Z1067,(R (R Z7595 u85 85) u98 98),Z1067,Z1067⟩,Z2427,Z3508,Z6086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6214,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7709,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u44 Z2454 44),Z3591⟩,⟨⟨Z317,Z6733,Z317,Z317⟩,Z1532,(R Z2748 u85 85),Z4112⟩,⟨⟨Z612,(R Z6999 u98 98),Z612,Z612⟩,(R u101 Z1891 101),(R u121 Z2981 121),Z4508⟩,⟨⟨Z830,Z7373,Z830,Z830⟩,(R u44 (R u36 Z2237 36) 44),(R Z3285 u56 56),(R Z5175 u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z6410 u85 85) u98 98),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1357,(R Z7756 u98 98),Z1357,Z1357⟩,Z2554,Z3666⟩,⟨⟨(R u72 Z401 72),Z6798,(R u72 Z401 72),(R u72 Z401 72)⟩,Z1616,(R u120 Z2837 120),(R Z4188 u14 14)⟩,⟨⟨Z698,(R Z7099 u85 85),Z698,Z698⟩,(R u37 Z1971 37),(R Z3102 u108 108),Z4620⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z7453,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,(R u101 Z2313 101),Z3372,Z5962⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6539 u98 98),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z1397 27),Z7791,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2600,Z3752⟩,⟨⟨(R Z485 u14 14),(R Z6847 u98 98),(R Z485 u14 14),(R Z485 u14 14)⟩,(R Z1814 u100 100),(R u120 (R u88 Z2905 88) 120),(R Z4304 u84 84)⟩,⟨⟨Z719,(R Z7178 u98 98),Z719,Z719⟩,(R u121 Z2096 121),Z3187,Z4708⟩,⟨⟨(R Z1011 u24 24),Z7531,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z2378,Z3427,Z6030⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6618,(R Z162 u8 8),(R Z162 u8 8)⟩,(R Z1494 u85 85),Z2662,Z3854⟩,⟨⟨(R u91 Z544 91),(R Z6922 u98 98),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u44 (R u36 Z1832 36) 44),(R u121 Z2944 121),(R Z4396 u87 87)⟩,⟨⟨Z766,Z7268,Z766,Z766⟩,Z2207,Z3247,(R Z4963 u86 86)⟩,⟨⟨Z1102,(R Z7608 u85 85),Z1102,Z1102⟩,Z2433,Z3515,Z6106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6270,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7737 u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2475,Z3613⟩,⟨⟨(R Z324 u8 8),(R Z6754 u98 98),(R Z324 u8 8),(R Z324 u8 8)⟩,(R Z1549 u96 96),(R (R Z2776 u38 38) u56 56),(R (R Z4128 u14 14) u84 84)⟩,⟨⟨(R Z617 u108 108),Z7011,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u101 Z1898 101),(R u57 (R u27 Z3014 27) 57),(R Z4528 u96 96)⟩,⟨⟨(R Z878 u85 85),(R (R Z7413 u85 85) u98 98),(R Z878 u85 85),(R Z878 u85 85)⟩,(R u44 (R u36 Z2241 36) 44),(R u120 Z3295 120),(R Z5403 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6420 u85 85),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z1378 91),(R Z7763 u98 98),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2571,Z3690⟩,⟨⟨(R u65 Z434 65),(R Z6814 u85 85),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1631 u24 24),(R u120 (R u88 Z2892 88) 120),Z4206⟩,⟨⟨Z703,(R Z7129 u98 98),Z703,Z703⟩,(R u101 Z1985 101),(R u57 Z3118 57),Z4644⟩,⟨⟨(R Z934 u86 86),(R (R Z7491 u85 85) u98 98),(R Z934 u86 86),(R Z934 u86 86)⟩,(R u101 Z2322 101),Z3378,(R Z5990 u98 98)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6554 u98 98),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1401 27),Z7806,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2630,Z3780⟩,⟨⟨Z498,Z6857,Z498,Z498⟩,(R u44 (R u36 Z1820 36) 44),(R u121 Z2932 121),(R Z4320 u86 86)⟩,⟨⟨Z726,Z7207,Z726,Z726⟩,(R u44 Z2128 44),Z3199,(R Z4904 u14 14)⟩,⟨⟨(R Z1015 u24 24),(R (R Z7578 u85 85) u98 98),(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z2389,Z3447,(R Z6052 u85 85)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6654,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1500,Z2675,Z3864⟩,⟨⟨(R u91 Z554 91),(R Z6949 u98 98),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u44 (R u36 Z1836 36) 44),(R u57 Z2950 57),Z4424⟩,⟨⟨Z777,Z7299,Z777,Z777⟩,(R Z2220 u108 108),Z3260,(R Z5061 u14 14)⟩,⟨⟨Z1112,(R Z7688 u98 98),Z1112,Z1112⟩,Z2439,Z3524,Z6134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6350 u85 85),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1329,(R Z7742 u98 98),Z1329,Z1329⟩,(R u57 Z2490 57),Z3619⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z6771,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,(R u27 Z1558 27),(R u120 Z2780 120),(R (R Z4148 u14 14) u96 96)⟩,⟨⟨(R Z642 u14 14),(R Z7043 u98 98),(R Z642 u14 14),(R Z642 u14 14)⟩,(R u101 Z1940 101),(R u121 (R u91 Z3040 91) 121),(R Z4548 u96 96)⟩,⟨⟨Z898,(R Z7444 u98 98),Z898,Z898⟩,Z2276,(R u120 Z3304 120),(R (R Z5428 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6494 u98 98),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1383 91),(R Z7767 u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2585,Z3727⟩,⟨⟨(R u65 Z450 65),Z6836,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u101 (R u65 Z1698 65) 101),(R u120 Z2897 120),(R (R Z4256 u84 84) u86 86)⟩,⟨⟨Z707,(R Z7135 u98 98),Z707,Z707⟩,(R u101 Z1998 101),(R u121 Z3149 121),Z4668⟩,⟨⟨(R u27 Z945 27),Z7514,(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R Z2355 u14 14) u38 38),Z3386,Z5999⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6564 u98 98),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1447,Z7814,Z1447,Z1447⟩,Z2646,Z3811⟩,⟨⟨Z507,Z6861,Z507,Z507⟩,(R u36 Z1824 36),(R u121 Z2936 121),(R Z4336 u86 86)⟩,⟨⟨Z733,(R Z7248 u98 98),Z733,Z733⟩,Z2150,Z3205,(R Z4918 u14 14)⟩,⟨⟨Z1053,(R (R Z7591 u85 85) u98 98),Z1053,Z1053⟩,Z2406,Z3472,Z6070⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z6690,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,Z1505,(R u37 Z2703 37),Z3881⟩,⟨⟨Z576,(R Z6982 u98 98),Z576,Z576⟩,(R u37 Z1880 37),(R u121 Z2973 121),Z4460⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z7343 u98 98),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,(R u44 Z2227 44),Z3268,(R (R (R Z5073 u14 14) u84 84) u86 86)⟩,⟨⟨Z1160,(R Z7693 u98 98),Z1160,Z1160⟩,Z2445,Z3540,Z6146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6194 u98 98),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1173 u24 24),Z7706,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2451,Z3572⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z6725,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,Z1515,(R u101 Z2734 101),Z4088⟩,⟨⟨Z602,(R Z6996 u98 98),Z602,Z602⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z2978 121),Z4488⟩,⟨⟨Z810,(R Z7359 u98 98),Z810,Z810⟩,(R u44 (R u36 Z2234 36) 44),Z3277,(R (R Z5096 u14 14) u86 86)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6370,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1351,(R Z7747 u98 98),Z1351,Z1351⟩,(R u121 Z2532 121),Z3641⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z6790,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,(R u91 Z1592 91),Z2824,(R Z4178 u14 14)⟩,⟨⟨Z668,(R Z7085 u98 98),Z668,Z668⟩,(R u37 Z1960 37),(R Z3099 u108 108),Z4604⟩,⟨⟨Z909,(R Z7450 u98 98),Z909,Z909⟩,(R u101 Z2307 101),Z3339,Z5854⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6536 u98 98),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1390 91),Z7774,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2592 u98 98),Z3747⟩,⟨⟨(R Z481 u14 14),(R Z6844 u98 98),(R Z481 u14 14),(R Z481 u14 14)⟩,(R u36 Z1773 36),(R u120 Z2902 120),(R Z4288 u84 84)⟩,⟨⟨Z716,Z7149,Z716,Z716⟩,(R u72 Z2046 72),Z3173,Z4692⟩,⟨⟨Z993,(R Z7527 u98 98),Z993,Z993⟩,Z2374,Z3415,Z6016⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6594,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1477,Z2656,Z3824⟩,⟨⟨(R u27 Z531 27),Z6893,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u44 (R u36 Z1829 36) 44),(R u121 Z2941 121),(R Z4368 u86 86)⟩,⟨⟨Z761,(R Z7254 u98 98),Z761,Z761⟩,(R Z2168 u98 98),Z3211,(R Z4947 u84 84)⟩,⟨⟨Z1068,(R Z7597 u85 85),Z1068,Z1068⟩,Z2429,Z3509,Z6090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6238,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7710,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2455,Z3593⟩,⟨⟨(R Z321 u8 8),(R Z6738 u98 98),(R Z321 u8 8),(R Z321 u8 8)⟩,Z1545,Z2753,Z4115⟩,⟨⟨(R Z613 u108 108),Z7001,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u101 Z1894 101),(R u121 Z2982 121),Z4512⟩,⟨⟨(R u1 Z836 1),Z7374,(R u1 Z836 1),(R u1 Z836 1)⟩,(R u44 (R u36 Z2238 36) 44),Z3291,(R Z5177 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6412 u85 85) u98 98),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1358,(R Z7759 u98 98),Z1358,Z1358⟩,Z2560,Z3668⟩,⟨⟨Z406,Z6802,Z406,Z406⟩,Z1622,(R u120 (R u88 Z2889 88) 120),(R Z4194 u86 86)⟩,⟨⟨Z700,(R Z7118 u98 98),Z700,Z700⟩,(R u37 Z1972 37),(R Z3103 u108 108),Z4624⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z7464,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,(R u101 Z2316 101),Z3373,Z5966⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6540 u98 98),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1398 27),Z7792,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2618,Z3756⟩,⟨⟨Z489,Z6848,Z489,Z489⟩,(R Z1815 u100 100),(R u120 Z2906 120),(R Z4308 u84 84)⟩,⟨⟨Z721,Z7180,Z721,Z721⟩,(R u121 Z2106 121),Z3193,Z4724⟩,⟨⟨(R Z1012 u24 24),Z7542,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z2380,Z3441,Z6038⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z6620,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R Z1495 u85 85),(R u36 Z2663 36),Z3859⟩,⟨⟨(R u91 Z546 91),Z6924,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u44 (R u36 Z1833 36) 44),(R u121 Z2945 121),(R Z4400 u87 87)⟩,⟨⟨Z771,Z7269,Z771,Z771⟩,Z2214,Z3251,(R Z5003 u96 96)⟩,⟨⟨Z1103,(R Z7609 u85 85),Z1103,Z1103⟩,Z2435,Z3517,Z6114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6282,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1307,(R Z7738 u98 98),Z1307,Z1307⟩,Z2485,Z3614⟩,⟨⟨(R Z352 u87 87),Z6756,(R Z352 u87 87),(R Z352 u87 87)⟩,(R Z1551 u86 86),(R (R Z2777 u38 38) u56 56),(R (R Z4131 u14 14) u86 86)⟩,⟨⟨Z618,Z7012,Z618,Z618⟩,(R u101 Z1899 101),(R u57 (R u27 Z3015 27) 57),(R Z4532 u96 96)⟩,⟨⟨Z883,(R Z7415 u85 85),Z883,Z883⟩,(R u44 Z2242 44),(R u120 Z3298 120),(R Z5405 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6426 u85 85),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1379 91),(R Z7764 u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2574,Z3692⟩,⟨⟨(R u65 Z437 65),(R Z6829 u98 98),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1659,(R u120 Z2893 120),Z4207⟩,⟨⟨Z704,(R Z7131 u98 98),Z704,Z704⟩,(R u101 Z1995 101),(R u121 Z3132 121),Z4652⟩,⟨⟨(R (R Z935 u84 84) u86 86),(R Z7493 u85 85),(R (R Z935 u84 84) u86 86),(R (R Z935 u84 84) u86 86)⟩,Z2329,Z3380,Z5994⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6556 u98 98),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1423 91),Z7808,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2639,Z3783⟩,⟨⟨Z501,Z6858,Z501,Z501⟩,(R u36 Z1821 36),(R u121 Z2933 121),(R Z4322 u86 86)⟩,⟨⟨Z728,(R (R Z7217 u85 85) u98 98),Z728,Z728⟩,(R u44 Z2130 44),Z3202,(R (R Z4906 u14 14) u86 86)⟩,⟨⟨Z1044,(R Z7580 u85 85),Z1044,Z1044⟩,Z2392,Z3449,Z6058⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z6658,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,Z1501,(R u120 Z2678 120),Z3866⟩,⟨⟨(R u91 Z557 91),Z6951,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u36 Z1837 36),(R u57 Z2951 57),(R Z4428 u96 96)⟩,⟨⟨Z783,(R Z7310 u98 98),Z783,Z783⟩,Z2222,Z3262,(R Z5065 u14 14)⟩,⟨⟨Z1113,(R Z7689 u98 98),Z1113,Z1113⟩,(R u44 Z2440 44),Z3525,Z6136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6358,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1330,(R Z7743 u98 98),Z1330,Z1330⟩,(R u57 Z2497 57),Z3620⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z6780 u85 85),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,(R u27 Z1559 27),(R u120 Z2790 120),(R Z4156 u14 14)⟩,⟨⟨(R Z643 u14 14),Z7045,(R Z643 u14 14),(R Z643 u14 14)⟩,(R u101 Z1941 101),(R u121 (R u91 Z3041 91) 121),(R Z4552 u96 96)⟩,⟨⟨Z901,(R Z7445 u98 98),Z901,Z901⟩,(R u37 Z2278 37),(R u120 Z3307 120),(R Z5437 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6502,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1384 91),(R Z7768 u98 98),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2588 u98 98),Z3742⟩,⟨⟨Z455,(R Z6839 u98 98),Z455,Z455⟩,(R u101 (R u65 Z1703 65) 101),(R u120 (R u88 Z2898 88) 120),(R Z4264 u84 84)⟩,⟨⟨Z709,Z7137,Z709,Z709⟩,(R u101 Z1999 101),Z3155,Z4672⟩,⟨⟨(R u27 Z954 27),(R Z7522 u98 98),(R u27 Z954 27),(R u27 Z954 27)⟩,Z2367,Z3388,Z6000⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6570,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1455,Z7815,Z1455,Z1455⟩,Z2647,Z3814⟩,⟨⟨Z509,Z6862,Z509,Z509⟩,(R u36 Z1825 36),(R u121 Z2937 121),(R Z4348 u86 86)⟩,⟨⟨Z739,(R Z7249 u98 98),Z739,Z739⟩,Z2162,Z3206,(R Z4922 u86 86)⟩,⟨⟨Z1063,(R (R Z7592 u85 85) u98 98),Z1063,Z1063⟩,Z2414,Z3475,Z6072⟩⟩,⟨⟨⟨Z247,Z6694,Z247,Z247⟩,Z1507,(R u37 Z2710 37),Z3888⟩,⟨⟨(R u44 Z578 44),Z6984,(R u44 Z578 44),(R u44 Z578 44)⟩,(R u37 Z1881 37),(R u121 Z2974 121),Z4464⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z7345,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,(R u44 (R u36 Z2228 36) 44),Z3270,(R (R Z5086 u14 14) u84 84)⟩,⟨⟨Z1162,(R Z7694 u98 98),Z1162,Z1162⟩,(R u44 Z2446 44),Z3563,Z6150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6202,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7707,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u44 Z2452 44),Z3575⟩,⟨⟨(R Z298 u86 86),Z6727,(R Z298 u86 86),(R Z298 u86 86)⟩,Z1518,(R u101 Z2738 101),Z4096⟩,⟨⟨Z603,(R Z6997 u98 98),Z603,Z603⟩,(R u101 Z1889 101),(R u121 Z2979 121),Z4492⟩,⟨⟨(R u72 Z818 72),(R Z7360 u98 98),(R u72 Z818 72),(R u72 Z818 72)⟩,(R u44 Z2235 44),Z3280,(R Z5165 u14 14)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1353,(R Z7754 u98 98),Z1353,Z1353⟩,Z2541,Z3661⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z6791,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,(R u91 Z1598 91),(R Z2829 u56 56),(R Z4180 u14 14)⟩,⟨⟨Z669,Z7087,Z669,Z669⟩,(R u37 Z1961 37),Z3100,Z4612⟩,⟨⟨Z918,(R Z7451 u98 98),Z918,Z918⟩,(R u101 Z2310 101),Z3341,Z5954⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6537 u98 98),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1393 91),Z7775,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2593 u98 98),Z3749⟩,⟨⟨(R Z482 u14 14),(R Z6845 u98 98),(R Z482 u14 14),(R Z482 u14 14)⟩,(R u36 Z1775 36),(R u120 (R u88 Z2903 88) 120),(R Z4292 u84 84)⟩,⟨⟨Z717,Z7150,Z717,Z717⟩,(R u120 (R u72 Z2057 72) 120),Z3174,Z4700⟩,⟨⟨Z1004,(R Z7528 u98 98),Z1004,Z1004⟩,Z2376,Z3417,Z6018⟩⟩,⟨⟨⟨Z141,Z6614,Z141,Z141⟩,Z1483,(R u36 Z2657 36),Z3825⟩,⟨⟨Z534,(R Z6907 u98 98),Z534,Z534⟩,(R u36 Z1830 36),(R u121 Z2942 121),(R (R Z4380 u87 87) u96 96)⟩,⟨⟨Z764,(R Z7255 u98 98),Z764,Z764⟩,(R (R Z2169 u98 98) u108 108),Z3219,(R Z4951 u84 84)⟩,⟨⟨Z1100,(R Z7606 u85 85),Z1100,Z1100⟩,Z2431,Z3510,Z6094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6242 u85 85),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7733 u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2464,Z3594⟩,⟨⟨(R Z322 u8 8),Z6740,(R Z322 u8 8),(R Z322 u8 8)⟩,(R (R Z1547 u86 86) u96 96),Z2760,Z4116⟩,⟨⟨(R Z614 u108 108),Z7005,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u101 Z1895 101),Z2998,(R Z4520 u96 96)⟩,⟨⟨(R u65 Z859 65),Z7375,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u44 Z2239 44),(R u120 Z3292 120),(R Z5209 u86 86)⟩⟩,⟨⟨⟨Z35,(R Z6418 u85 85),Z35,Z35⟩,⟨(R u27 Z1364 27),(R Z7760 u98 98),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2563,Z3670⟩,⟨⟨(R u1 Z408 1),(R (R Z6808 u85 85) u98 98),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1627 u24 24),(R u120 Z2890 120),(R Z4196 u86 86)⟩,⟨⟨Z701,Z7120,Z701,Z701⟩,(R u37 Z1973 37),Z3105,Z4628⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z7465,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,(R u101 Z2317 101),Z3375,Z5974⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z6546 u98 98),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u27 Z1399 27),Z7804,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2623,Z3757⟩,⟨⟨Z491,Z6852,Z491,Z491⟩,Z1817,(R u121 Z2930 121),(R Z4312 u84 84)⟩,⟨⟨Z723,(R Z7192 u98 98),Z723,Z723⟩,Z2112,Z3194,Z4728⟩,⟨⟨Z1013,Z7543,Z1013,Z1013⟩,Z2381,Z3443,Z6046⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6622,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1496,(R u36 Z2667 36),Z3860⟩,⟨⟨(R u91 Z548 91),(R Z6936 u98 98),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u36 Z1834 36),(R u57 Z2947 57),(R Z4412 u87 87)⟩,⟨⟨Z773,Z7270,Z773,Z773⟩,(R Z2217 u108 108),Z3257,Z5022⟩,⟨⟨Z1104,(R Z7610 u85 85),Z1104,Z1104⟩,(R u44 Z2436 44),Z3519,(R Z6118 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6310 u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1321,(R Z7739 u98 98),Z1321,Z1321⟩,(R Z2486 u108 108),Z3615⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z6764,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,(R (R Z1552 u86 86) u96 96),(R Z2778 u38 38),(R Z4140 u14 14)⟩,⟨⟨(R Z639 u14 14),Z7013,(R Z639 u14 14),(R Z639 u14 14)⟩,(R u101 Z1904 101),(R u121 (R u91 Z3029 91) 121),(R Z4536 u96 96)⟩,⟨⟨Z894,(R Z7434 u98 98),Z894,Z894⟩,(R u44 (R u36 Z2243 36) 44),(R u120 Z3301 120),(R Z5409 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6430 u85 85),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1380 91),(R Z7765 u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2580,Z3694⟩,⟨⟨(R u65 Z441 65),Z6831,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u37 (R u1 Z1666 1) 37),(R u120 (R u88 Z2894 88) 120),Z4228⟩,⟨⟨Z705,(R Z7133 u98 98),Z705,Z705⟩,(R u101 Z1996 101),(R u121 Z3138 121),Z4656⟩,⟨⟨Z936,(R Z7512 u98 98),Z936,Z936⟩,(R (R Z2351 u14 14) u38 38),Z3382,Z5997⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6558 u98 98),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1424 91),Z7812,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2641,Z3792⟩,⟨⟨Z504,Z6859,Z504,Z504⟩,(R u36 Z1822 36),(R u121 Z2934 121),(R Z4324 u86 86)⟩,⟨⟨Z729,(R Z7219 u85 85),Z729,Z729⟩,(R u44 Z2132 44),Z3203,(R Z4908 u14 14)⟩,⟨⟨Z1046,(R (R Z7588 u85 85) u98 98),Z1046,Z1046⟩,Z2401,Z3469,(R Z6062 u98 98)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z6666,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,Z1502,(R u120 Z2684 120),Z3868⟩,⟨⟨Z565,(R (R Z6961 u85 85) u98 98),Z565,Z565⟩,(R u44 (R u36 Z1838 36) 44),(R u57 Z2953 57),Z4444⟩,⟨⟨Z787,(R (R Z7322 u85 85) u98 98),Z787,Z787⟩,(R u44 (R u36 Z2225 36) 44),Z3265,(R Z5066 u14 14)⟩,⟨⟨Z1114,(R Z7691 u98 98),Z1114,Z1114⟩,(R u44 Z2442 44),Z3538,Z6138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6362 u98 98),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1344,(R Z7744 u98 98),Z1344,Z1344⟩,(R u121 Z2516 121),Z3635⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z6783 u98 98),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,(R u27 Z1564 27),(R Z2804 u86 86),(R Z4160 u14 14)⟩,⟨⟨Z647,Z7060,Z647,Z647⟩,(R Z1957 u98 98),Z3052,Z4592⟩,⟨⟨Z905,(R Z7447 u98 98),Z905,Z905⟩,(R u37 Z2285 37),Z3317,(R Z5494 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6504,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1385 91),Z7770,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2589,Z3743⟩,⟨⟨Z459,(R Z6840 u98 98),Z459,Z459⟩,(R u101 (R u65 Z1704 65) 101),(R u120 Z2899 120),(R (R Z4272 u84 84) u96 96)⟩,⟨⟨Z711,Z7146,Z711,Z711⟩,(R u101 Z2000 101),Z3158,Z4676⟩,⟨⟨(R u91 Z977 91),(R Z7523 u98 98),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2368,Z3390,Z6006⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6572,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1469,Z7816,Z1469,Z1469⟩,(R u36 Z2650 36),Z3816⟩,⟨⟨Z510,Z6878,Z510,Z510⟩,(R u44 (R u36 Z1826 36) 44),(R u121 Z2938 121),(R Z4352 u86 86)⟩,⟨⟨Z754,(R Z7251 u98 98),Z754,Z754⟩,(R (R Z2164 u98 98) u108 108),Z3208,Z4924⟩,⟨⟨Z1065,(R (R Z7593 u85 85) u98 98),Z1065,Z1065⟩,Z2415,Z3491,Z6078⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z6716,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,Z1509,(R u37 Z2716 37),(R Z4052 u14 14)⟩,⟨⟨(R u44 Z583 44),(R Z6992 u98 98),(R u44 Z583 44),(R u44 Z583 44)⟩,(R u37 Z1882 37),(R u121 Z2975 121),Z4468⟩,⟨⟨(R Z802 u8 8),(R Z7353 u98 98),(R Z802 u8 8),(R Z802 u8 8)⟩,(R u44 Z2229 44),Z3271,(R (R (R Z5088 u14 14) u86 86) u87 87)⟩,⟨⟨Z1164,(R Z7695 u98 98),Z1164,Z1164⟩,(R u44 Z2448 44),Z3564,Z6178⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17682 ok17682)
