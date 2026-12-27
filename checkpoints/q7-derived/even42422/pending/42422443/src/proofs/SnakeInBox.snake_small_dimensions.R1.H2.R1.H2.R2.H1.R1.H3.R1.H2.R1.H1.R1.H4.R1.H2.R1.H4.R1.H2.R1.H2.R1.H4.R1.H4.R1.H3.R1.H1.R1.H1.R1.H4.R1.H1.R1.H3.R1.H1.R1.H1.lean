import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s38294 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023808577) (lf 8707863109667572662340) (lf 57349)) (node (lf 122606352326799) (lf 878300893853155356) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953526441) (lf 7822131139562495524888) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 7231754255613330292744) (lf 16846119067) (lf 16846119067))) (node (node (lf 9740205152083657170948) (lf 3277083) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 55528088969251) (lf 1135014320159031342) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819226783) (lf 8264979100320919928860) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079493) (lf 87970325725196) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 14161191059) (lf 3342663) (lf 14161191059) (lf 14161191059)) (node (lf 828759099802157192) (lf 1135032463510175844) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8486466157489704943750) (lf 6862963506918730334248) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13503516619794991923246) (lf 87970862596116) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805780629) (lf 3473785) (lf 10805780629) (lf 10805780629)) (node (lf 1369129474381430828) (lf 1026916382216585262) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8043744303020015894674) (lf 9150422829054728552500) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693423836756607032) (lf 122056528871456) (lf 1693423836756607032) (lf 1693423836756607032)))) (node (node (node (lf 1597603) (lf 141304224686273) (lf 8781713137456840015942) (lf 1597603)) (node (lf 18144022470681) (lf 878304192522305566) (lf 18144022470681) (lf 18144022470681)) (node (lf 2056379) (lf 9150422813661565763608) (lf 2056379) (lf 2056379)) (node (lf 140202833862875) (lf 8707556831907562078216) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 122891) (lf 3375401) (lf 122891) (lf 122891)) (node (lf 125906229469349) (lf 1008913531397734458) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559295) (lf 1080987066340999196) (lf 17248559295) (lf 17248559295)) (node (lf 131407143297191) (lf 8781541968785162420236) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980840616371454885892) (lf 3473749) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906250925) (lf 774704907478728732) (lf 15906250925) (lf 15906250925)) (node (lf 12175328519692063621130) (lf 1080987067146305576) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 141303419363565) (lf 108861583835156) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 85232590957989897410068490) (lf 107212852920331) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106114751733905) (lf 1135012668878323776) (lf 106114751733905) (lf 106114751733905)) (node (lf 1540282755446358038) (lf 9150620990736868098106) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 16980599019) (lf 8191237164420267802660) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 130857722298476) (lf 13221568645)) (node (lf 88521357598865) (lf 954870334661230632) (lf 88521357598865) (lf 88521357598865)) (node (lf 16980123829) (lf 6420223628153316507676) (lf 16980123829) (lf 16980123829)) (node (lf 8657838175) (lf 108860778528776) (lf 8657838175) (lf 8657838175))) (node (node (lf 9961593105863866925062) (lf 3375413) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 6912532487) (lf 963880284506996808) (lf 6912532487) (lf 6912532487)) (node (lf 565315) (lf 7895981169550786134046) (lf 565315) (lf 565315)) (node (lf 16040943843) (lf 7231844330904412749838) (lf 16040943843) (lf 16040943843))) (node (node (lf 5838675991) (lf 3490145) (lf 5838675991) (lf 5838675991)) (node (lf 15906218125) (lf 774706006990356510) (lf 15906218125) (lf 15906218125)) (node (lf 647239) (lf 8412616112101741101100) (lf 647239) (lf 647239)) (node (lf 1666398940121808978) (lf 90170288537626) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 1279039888305635348) (lf 123158389719136) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 101716973625493) (lf 131955757809750) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101255881) (lf 9372062987713613070400) (lf 15101255881) (lf 15101255881)) (node (lf 17249050875) (lf 140748495257636) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 10134560903) (lf 3211535) (lf 10134560903) (lf 10134560903)) (node (lf 7084274890716363292816) (lf 963877534184423468) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4362592303) (lf 6641611578635998052380) (lf 4362592303) (lf 4362592303)) (node (lf 15369789603) (lf 78074720927756) (lf 15369789603) (lf 15369789603))) (node (node (lf 88520417976457) (lf 3506491) (lf 88520417976457) (lf 88520417976457)) (node (lf 89462576903014139050622984) (lf 1008923977362178134) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8412670170696942895236) (lf 8264979101420431556638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507057823917) (lf 8781541969884674048014) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 31337759285257) (lf 3342701) (lf 31337759285257) (lf 31337759285257)) (node (lf 131404458762415) (lf 1116985076229275688) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510207049) (lf 9298276000423524368428) (lf 6510207049) (lf 6510207049)) (node (lf 7852564565) (lf 129752707727386) (lf 7852564565) (lf 7852564565))) (node (node (lf 18144022421519) (lf 900827138058944536) (lf 18144022421519) (lf 18144022421519)) (node (lf 104465954029718) (lf 139654084034686) (lf 104465954029718) (lf 104465954029718)) (node (lf 1117015867253227720) (lf 9298276022413756923988) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 141304358887647) (lf 129754184122416) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 286727) (lf 70926889394241) (lf 140750642741316) (lf 286727)) (node (lf 105014032031887) (lf 954870333855924252) (lf 105014032031887) (lf 105014032031887)) (node (lf 16711622825) (lf 9150296712871999160344) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 78074452492296) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 110512261111941) (lf 3359007) (lf 110512261111941) (lf 110512261111941)) (node (lf 55528357437477) (lf 900827139937992756) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581121) (lf 9150422815860589019164) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260036) (lf 90169349013516) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 945840594210685075) (lf 3260747) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 128655344124076) (lf 1135033563021803622) (lf 128655344124076) (lf 128655344124076)) (node (lf 4899528713) (lf 9297933724652820332584) (lf 4899528713) (lf 4899528713)) (node (lf 140203907735783) (lf 7231862348601457147924) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715631349897) (lf 3219847) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030849709) (lf 900822189719748666) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531270608053633044) (lf 1080987067951611956) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712114361) (lf 140748226822176) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1409359877) (lf 141303419248833) (lf 140752387571806) (lf 1409359877)) (node (lf 53330676293663) (lf 963877533244899358) (lf 53330676293663) (lf 53330676293663)) (node (lf 16845856923) (lf 9371846792941266337816) (lf 16845856923) (lf 16845856923)) (node (lf 140202833862815) (lf 7305649318299359805448) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1206988890263601156) (lf 3506473) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 6641602578041397330052) (lf 1144021520219095098) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953526449) (lf 1080989265364287516) (lf 12953526449) (lf 12953526449)) (node (lf 130857387475110) (lf 130851279847436) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 117108525703317) (lf 3408215) (lf 117108525703317) (lf 117108525703317)) (node (lf 1417357) (lf 864776900026302492) (lf 1417357) (lf 1417357)) (node (lf 1925325) (lf 9298275998224501112872) (lf 1925325) (lf 1925325)) (node (lf 140753663541484) (lf 129752305074196) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 102815008776339) (lf 107212585435160) (lf 102815008776339) (lf 102815008776339)) (node (lf 7084346957107568115856) (lf 131954818285640) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430134471) (lf 9298276008120105762874) (lf 14430134471) (lf 14430134471)) (node (lf 17114816731) (lf 108862657576996) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 11074183301) (lf 3178761) (lf 11074183301) (lf 11074183301)) (node (lf 123705863954577) (lf 1035935127954047016) (lf 123705863954577) (lf 123705863954577)) (node (lf 12148121757) (lf 1080956280014962716) (lf 12148121757) (lf 12148121757)) (node (lf 1585337444088922144) (lf 1114120) (lf 1585337444088922144) (lf 1585337444088922144))) (node (node (lf 113811198713999) (lf 3506485) (lf 113811198713999) (lf 113811198713999)) (node (lf 15503532199) (lf 131954818703432) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 9297933719155262193694) (lf 1728707) (lf 1728707)) (node (lf 2056427) (lf 7231862345302922264590) (lf 2056427) (lf 2056427))) (node (node (lf 10671562903) (lf 3424613) (lf 10671562903) (lf 10671562903)) (node (lf 61026184060943) (lf 1026907586123563038) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731143) (lf 9150539918246993887276) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 96767358402586) (lf 2056419) (lf 2056419))) (node (node (lf 10805813403) (lf 16107724944) (lf 10805813403) (lf 10805813403)) (node (lf 1098979476296204436) (lf 1026943870007279712) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14430052505) (lf 1080987069293789256) (lf 14430052505) (lf 14430052505)) (node (lf 17249050861) (lf 107763951239216) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 11208351879) (lf 3326223) (lf 11208351879) (lf 11208351879)) (node (lf 8265006124671624741008) (lf 1135014320024813612) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4228341791) (lf 7895990175650529263644) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069))) (node (node (lf 6493974569610265067656) (lf 3408193) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 97318121824421) (lf 1117010368419266646) (lf 97318121824421) (lf 97318121824421)) (node (lf 56630687948871) (lf 1080973872335487006) (lf 56630687948871) (lf 56630687948871)) (node (lf 139104127590605) (lf 130851414065166) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10330428900450345598996) (lf 3309935) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819226767) (lf 864785696119324716) (lf 12819226767) (lf 12819226767)) (node (lf 22549364814) (lf 7822257252446690033710) (lf 22549364814) (lf 22549364814)) (node (lf 16712114405) (lf 6493992592248802672672) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915343) (lf 1026927927625547800) (lf 52228882915343) (lf 52228882915343)) (node (lf 3825639449) (lf 5829873772398985314328) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867253129368) (lf 1080989269927690336) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 140204578824383) (lf 108864805060676) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1204357) (lf 141304358969585) (lf 130855172161606) (lf 1204357)) (node (lf 122608365592719) (lf 1035935127148740636) (lf 122608365592719) (lf 122608365592719)) (node (lf 172627486793754) (lf 6862999526919656341528) (lf 172627486793754) (lf 172627486793754)) (node (lf 52232909938719) (lf 81372987424776) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 110512261243017) (lf 3178785) (lf 110512261243017) (lf 110512261243017)) (node (lf 88255274378863047984037892) (lf 1026927929504596020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238511067168) (lf 1080973872201269276) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 9003074083391570215076) (lf 96766418878476) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 29139004497941) (lf 3211601) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941055082509) (lf 139654084452478) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 1080966176425066536) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411994799) (lf 8707601874500905631764) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6789122479188201341064) (lf 3441021) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783057) (lf 1026922979286351930) (lf 106114751783057) (lf 106114751783057)) (node (lf 14295916741) (lf 8412670162993851039802) (lf 14295916741) (lf 14295916741)) (node (lf 8523849851) (lf 8781713116566119088160) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2483134469) (lf 9482770506746634698944) (lf 130857722298476) (lf 2483134469)) (node (lf 53330676293657) (lf 1116999920575774750) (lf 53330676293657) (lf 53330676293657)) (node (lf 16980123835) (lf 6641539521041959993372) (lf 16980123835) (lf 16980123835)) (node (lf 140202699514015) (lf 96766150443016) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 112711552868493) (lf 3408175) (lf 112711552868493) (lf 112711552868493)) (node (lf 8412526040113556504708) (lf 1008913531800387648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559281) (lf 1144046257217454108) (lf 17248559281) (lf 17248559281)) (node (lf 7315742819) (lf 130851279847436) (lf 7315742819) (lf 7315742819))) (node (node (lf 6641530511650192507012) (lf 3539287) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318390243469) (lf 1008892088102420508) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794243) (lf 1080966176693501996) (lf 1794243) (lf 1794243)) (node (lf 140753663541424) (lf 8707863083279293595668) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 981886983952629915) (lf 107213927612460) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8855301943827497287824) (lf 1008922874427998292) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430036119) (lf 1080987068756918336) (lf 14430036119) (lf 14430036119)) (node (lf 2072701) (lf 1343524) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006706695) (lf 3326217) (lf 1006706695) (lf 1006706695)) (node (lf 123705863938201) (lf 1135014319756378152) (lf 123705863938201) (lf 123705863938201)) (node (lf 864793395117523100) (lf 6862963500321660567580) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 17248821409) (lf 122054918258696) (lf 17248821409) (lf 17248821409))) (node (node (lf 927837191354318991) (lf 3424567) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 15503581351) (lf 963886881576763476) (lf 15503581351) (lf 15503581351)) (node (lf 55531042021381) (lf 6862999530218191224862) (lf 55531042021381) (lf 55531042021381)) (node (lf 1639378441399517284) (lf 96766553096206) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14429642899) (lf 3408231) (lf 14429642899) (lf 14429642899)) (node (lf 91277957943850287122137102) (lf 1144001176435408926) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731087) (lf 9150548925446248644652) (lf 7449731087) (lf 7449731087)) (node (lf 2007157) (lf 108861986488346) (lf 2007157) (lf 2007157))) (node (node (lf 88521223348365) (lf 878287699444989976) (lf 88521223348365) (lf 88521223348365)) (node (lf 319511) (lf 1144037460319125600) (lf 319511) (lf 319511)) (node (lf 15101239449) (lf 9371972920119112007752) (lf 15101239449) (lf 15101239449)) (node (lf 70927023824991) (lf 8781541988576371720240) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 1122313) (lf 3375385) (lf 1122313) (lf 1122313)) (node (lf 11208532131) (lf 900827139535339566) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 9150368772665060474908) (lf 8523341855) (lf 8523341855)) (node (lf 64328745918501) (lf 81373255860236) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 792721505079378056) (lf 3547567) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 97318121808009) (lf 1035951072684589152) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217821735768159698950) (lf 1080987066475216926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8855504637150434525356) (lf 129751902421006) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88520954929301) (lf 3473779) (lf 88520954929301) (lf 88520954929301)) (node (lf 131404458745999) (lf 1008900884195442732) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107603027) (lf 8412616113201252728878) (lf 6107603027) (lf 6107603027)) (node (lf 16980549845) (lf 8707601881097975398432) (lf 16980549845) (lf 16980549845))) (node (node (lf 86441664369572614550765582) (lf 1135014318682636312) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8120705081) (lf 6862891440528599253016) (lf 8120705081) (lf 8120705081)) (node (lf 6376087579) (lf 9298276029010826690656) (lf 6376087579) (lf 6376087579)) (node (lf 1153061709118423230) (lf 8781541999571487998020) (lf 1153061709118423230) (lf 1153061709118423230))))) (node (node (node (node (lf 1335431) (lf 141304358772929) (lf 8781650087062056714310) (lf 1335431)) (node (lf 8191210140627843104910) (lf 1144021518205829148) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564859) (lf 7822257240352062128152) (lf 1564859) (lf 1564859)) (node (lf 105785658228184424664186958) (lf 7231817306008113594376) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 7379454317793297612932) (lf 3522851) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 125905424130211) (lf 1144021519816441908) (lf 125905424130211) (lf 125905424130211)) (node (lf 96718788228421268019740704) (lf 8265105201110486532124) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1612349146651181094) (lf 8707745985290935238668) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 46732801187861) (lf 3342673) (lf 46732801187861) (lf 46732801187861)) (node (lf 1351139265060642852) (lf 900803498022076440) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 745551) (lf 9371810772940340330536) (lf 745551) (lf 745551)) (node (lf 8855513644349823500462) (lf 8781442893991406600212) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 32437673615379) (lf 3408255) (lf 32437673615379) (lf 32437673615379)) (node (lf 132503030833321) (lf 900825488254632000) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443416725) (lf 9150548933142830039098) (lf 16443416725) (lf 16443416725)) (node (lf 8523833451) (lf 8191147092427720228900) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 4630814725) (lf 3195139) (lf 130856782774366) (lf 4630814725)) (node (lf 10625756967207516209176) (lf 878297596123529256) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16980074669) (lf 8486213928416270598172) (lf 16980074669) (lf 16980074669)) (node (lf 9371954918371161129118) (lf 8191237149027105013768) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 918828892453732493) (lf 3211569) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3154452519) (lf 1116999922857476160) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695649) (lf 6346436652957855711262) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040960235) (lf 81373390077966) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957683957892) (lf 3318163) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 130304007577741) (lf 1116978479159509020) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480325) (lf 1080969475228434476) (lf 15906480325) (lf 15906480325)) (node (lf 958547) (lf 87971265249306) (lf 958547) (lf 958547))) (node (node (lf 18143888236565) (lf 107215269789760) (lf 18143888236565) (lf 18143888236565)) (node (lf 1387172460663054356) (lf 1135023663994601556) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 15101255893) (lf 1117024661869101120) (lf 15101255893) (lf 15101255893)) (node (lf 1711438235534573676) (lf 122056797306916) (lf 1711438235534573676) (lf 1711438235534573676)))) (node (node (node (lf 1543626759) (lf 3260685) (lf 1543626759) (lf 1543626759)) (node (lf 106113677861009) (lf 878307491996762156) (lf 106113677861009) (lf 106113677861009)) (node (lf 1135009372759752860) (lf 1080958479038251036) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 6778806307) (lf 140746616209416) (lf 6778806307) (lf 6778806307))) (node (node (lf 97316511015053) (lf 3359035) (lf 97316511015053) (lf 97316511015053)) (node (lf 26940786663433) (lf 131955624009812) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377247941) (lf 8264952079822667284510) (lf 125908377247941) (lf 125908377247941)) (node (lf 1639378441399468076) (lf 8191237152325639897102) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 7895918115861830975622) (lf 3178861) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040468655) (lf 954855489643642920) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 1080989266438029356) (lf 16040845519) (lf 16040845519)) (node (lf 8121131061) (lf 129752707727386) (lf 8121131061) (lf 8121131061))) (node (node (lf 720662262378037388) (lf 878297595049787416) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1515671) (lf 1144039659342381156) (lf 1515671) (lf 1515671)) (node (lf 16711950537) (lf 1080987070099095636) (lf 16711950537) (lf 16711950537)) (node (lf 14093889002893577273406) (lf 130853695766576) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 9740061028098481635332) (lf 3490073) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15235080355) (lf 1026927929101942830) (lf 15235080355) (lf 15235080355)) (node (lf 17114341567) (lf 8264952078723155656732) (lf 17114341567) (lf 17114341567)) (node (lf 13134604253569890156580) (lf 7305604284502109274124) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 5570207763) (lf 3342661) (lf 5570207763) (lf 5570207763)) (node (lf 828759099802173604) (lf 1144037463741677664) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8486466157489772093634) (lf 1080989265498505246) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 84672327663636) (lf 1957999) (lf 1957999))) (node (node (lf 10805780631) (lf 3375481) (lf 10805780631) (lf 10805780631)) (node (lf 35737416622125) (lf 1135001673762045996) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 7822257255745224917044) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 107762877497376) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606352326811) (lf 878296495806578716) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526453) (lf 9297861658262689251352) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 1135043461646352504) (lf 14967070931) (lf 14967070931)) (node (lf 70927023841401) (lf 129755526299716) (lf 70927023841401) (lf 70927023841401)))))) (node (node (node (node (node (lf 155653) (lf 70927023611969) (lf 8781650085962545086532) (lf 155653)) (node (lf 122608365609119) (lf 878304192388087836) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953526425) (lf 7895918115857467949080) (lf 12953526425) (lf 12953526425)) (node (lf 1126021967331868826) (lf 76974940848136) (lf 1126021967331868826) (lf 1126021967331868826))) (node (node (lf 84122371432583) (lf 3326235) (lf 84122371432583) (lf 84122371432583)) (node (lf 55528357404707) (lf 1144021519413788718) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114325167) (lf 8412553052910864777244) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079461) (lf 87970325725196) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10403111059) (lf 3490121) (lf 10403111059) (lf 10403111059)) (node (lf 12550791341) (lf 1144039662764933220) (lf 12550791341) (lf 12550791341)) (node (lf 1646665) (lf 7822194198753371848744) (lf 1646665) (lf 1646665)) (node (lf 13503584176538449985582) (lf 87970862596116) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 101715094446217) (lf 3506553) (lf 101715094446217) (lf 101715094446217)) (node (lf 1369129474381430824) (lf 131953073455150) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1744981) (lf 9297996781644673400884) (lf 1744981) (lf 1744981)) (node (lf 206716307144760) (lf 1310752) (lf 206716307144760) (lf 206716307144760)))) (node (node (node (lf 873787397950718084) (lf 141303956250849) (lf 1818718) (lf 873787397950718084)) (node (lf 53328528793629) (lf 878307491057238046) (lf 53328528793629) (lf 53328528793629)) (node (lf 16845856923) (lf 9297996766251510611992) (lf 16845856923) (lf 16845856923)) (node (lf 140202833862871) (lf 87970057289736) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 221195) (lf 3408169) (lf 221195) (lf 221195)) (node (lf 125905424130181) (lf 131954483085370) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115691323553) (lf 9150593952646429409308) (lf 106115691323553) (lf 106115691323553)) (node (lf 130857387704518) (lf 122055186694156) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 86321931657363) (lf 3490133) (lf 86321931657363) (lf 86321931657363)) (node (lf 1417381) (lf 783712106733486108) (lf 1417381) (lf 1417381)) (node (lf 1695949) (lf 9298167911833444024360) (lf 1695949) (lf 1695949)) (node (lf 132507192107185) (lf 8707754996888236507156) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87421711769747) (lf 107212987154443) (lf 87421711769747) (lf 87421711769747)) (node (lf 132504104607913) (lf 1144019868133081152) (lf 132504104607913) (lf 132504104607913)) (node (lf 1540278906820018198) (lf 1117024661466447930) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16980599003) (lf 107763145932836) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 140753461313646) (lf 10000375941)) (node (lf 106113677910169) (lf 963877533915988008) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953428125) (lf 6641584557038233780252) (lf 12953428125) (lf 12953428125)) (node (lf 6510338081) (lf 8707754990291166740488) (lf 6510338081) (lf 6510338081))) (node (node (lf 9961593105864873598986) (lf 3391797) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11342766243) (lf 1008916280780783688) (lf 11342766243) (lf 11342766243)) (node (lf 581699) (lf 8264916051025648255006) (lf 581699) (lf 581699)) (node (lf 16846282987) (lf 87970459942926) (lf 16846282987) (lf 16846282987))) (node (node (lf 5838659603) (lf 3514795) (lf 5838659603) (lf 5838659603)) (node (lf 1433647) (lf 837756401773658142) (lf 1433647) (lf 1433647)) (node (lf 778319) (lf 9371846803936382615596) (lf 778319) (lf 778319)) (node (lf 2056437) (lf 8707601877799440515098) (lf 2056437) (lf 2056437))) (node (node (lf 1279039888305635340) (lf 125357412974692) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12148056213) (lf 1117010364996714582) (lf 12148056213) (lf 12148056213)) (node (lf 16711950551) (lf 9372081002112122585152) (lf 16711950551) (lf 16711950551)) (node (lf 16980599021) (lf 7305793455477668479024) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11208302727) (lf 3244303) (lf 11208302727) (lf 11208302727)) (node (lf 8264866511433774596240) (lf 1026927928967725100) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4362592287) (lf 6862972507520915324956) (lf 4362592287) (lf 4362592287)) (node (lf 15772475619) (lf 78074720927756) (lf 15772475619) (lf 15772475619))) (node (node (lf 97316510998665) (lf 3522875) (lf 97316510998665) (lf 97316510998665)) (node (lf 10920724719606218145828) (lf 1026938375871692886) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8412670172895966150788) (lf 8486340030305348829214) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104396091597) (lf 122055320911886) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 31338296188937) (lf 3162479) (lf 31338296188937) (lf 31338296188937)) (node (lf 131403519221903) (lf 1134999474738790440) (lf 131403519221903) (lf 131403519221903)) (node (lf 184724396556360) (lf 9372062976718496792620) (lf 184724396556360) (lf 184724396556360)) (node (lf 7852564533) (lf 130852219371546) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636831121423) (lf 954870333587488792) (lf 34636831121423) (lf 34636831121423)) (node (lf 1515577) (lf 1135043455203901560) (lf 1515577) (lf 1515577)) (node (lf 1008923978503880856) (lf 9372081013107238862932) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304358887615) (lf 130853695766576) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 548871) (lf 70926620958785) (lf 122059079008326) (lf 548871)) (node (lf 122606218076303) (lf 963877533110681628) (lf 122606218076303) (lf 122606218076303)) (node (lf 16711622809) (lf 9297870665461944008728) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 5682263782215928414216) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 92919001391241) (lf 3408159) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528894308389) (lf 954870335466537012) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356162593) (lf 9297996768450533867548) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820260004) (lf 90169349013516) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1220629) (lf 3293515) (lf 1220629) (lf 1220629)) (node (lf 128655344107682) (lf 1144040762276560998) (lf 128655344107682) (lf 128655344107682)) (node (lf 4899512329) (lf 9371720700947792756776) (lf 4899512329) (lf 4899512329)) (node (lf 132507192058031) (lf 7305649324896429572116) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805780617) (lf 3375485) (lf 10805780617) (lf 10805780617)) (node (lf 106114751783081) (lf 954865385248292922) (lf 106114751783081) (lf 106114751783081)) (node (lf 1531287650685304852) (lf 9298167918430513791028) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 17249018041) (lf 122056528871456) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 2483101701) (lf 9482770506747171700960) (lf 1933420) (lf 2483101701)) (node (lf 35736342732825) (lf 1008913529518686238) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953542837) (lf 1080987066072563736) (lf 12953542837) (lf 12953542837)) (node (lf 140202699612375) (lf 90169080578056) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1206988891270258698) (lf 3522857) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8412526040113757855906) (lf 900827140743299136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953526433) (lf 9298194926834138529820) (lf 12953526433) (lf 12953526433)) (node (lf 1071983720075411622) (lf 140746884644876) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 99516071190661) (lf 3424599) (lf 99516071190661) (lf 99516071190661)) (node (lf 1941677) (lf 900805697045331996) (lf 1941677) (lf 1941677)) (node (lf 1695939) (lf 9372062974519473537064) (lf 1695939) (lf 1695939)) (node (lf 1153054011731837104) (lf 130851816718356) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 120409073901723) (lf 107212853870620) (lf 120409073901723) (lf 120409073901723)) (node (lf 8855301943827497320616) (lf 1117002668415320136) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430134423) (lf 8412616123096857378880) (lf 14430134423) (lf 14430134423)) (node (lf 17114816699) (lf 8707755005684329529380) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221666949) (lf 3211529) (lf 13221666949) (lf 13221666949)) (node (lf 123708011454623) (lf 131952670171176) (lf 123708011454623) (lf 123708011454623)) (node (lf 16980025517) (lf 9150341751067296202780) (lf 16980025517) (lf 16980025517)) (node (lf 17248821471) (lf 129751499767816) (lf 17248821471) (lf 17248821471))) (node (node (lf 783713206245908614) (lf 3522869) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11745419427) (lf 1117002671837872200) (lf 11745419427) (lf 11745419427)) (node (lf 1859779) (lf 9371720695450234617886) (lf 1859779) (lf 1859779)) (node (lf 1941613) (lf 90169483231246) (lf 1941613) (lf 1941613))) (node (node (lf 10268893319) (lf 3457381) (lf 10268893319) (lf 10268893319)) (node (lf 61026049777679) (lf 131951999713310) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302181903) (lf 9298113870836938735660) (lf 5302181903) (lf 5302181903)) (node (lf 2056403) (lf 107762474844186) (lf 2056403) (lf 2056403))) (node (node (lf 86322065875085) (lf 136352529252472) (lf 86322065875085) (lf 86322065875085)) (node (lf 516153) (lf 131956428898400) (lf 516153) (lf 516153)) (node (lf 16711868569) (lf 9371954905720602493000) (lf 16711868569) (lf 16711868569)) (node (lf 16980549869) (lf 108863462883376) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13355835527) (lf 3358995) (lf 13355835527) (lf 13355835527)) (node (lf 8265006124671490523280) (lf 1144021519279570988) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8523341883) (lf 8264925057125391384604) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520133) (lf 7231790286609372577804) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 720655664502898824) (lf 3440961) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 92919941079177) (lf 1135024766928781398) (lf 92919941079177) (lf 92919941079177)) (node (lf 56630687883271) (lf 9371846796239801221150) (lf 56630687883271) (lf 56630687883271)) (node (lf 139104127590573) (lf 140747018862606) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330428896601853558792) (lf 3482023) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16040583343) (lf 900814493138354220) (lf 16040583343) (lf 16040583343)) (node (lf 22549364808) (lf 8264979110216524578862) (lf 22549364808) (lf 22549364808)) (node (lf 16712114389) (lf 7305649331493499338784) (lf 16712114389) (lf 16712114389))) (node (node (lf 52228882882575) (lf 1035935126880305176) (lf 52228882882575) (lf 52228882882575)) (node (lf 8120639541) (lf 6198808653873847435288) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867118911640) (lf 1117024664016584800) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 140203773386943) (lf 8191246189211708604484) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1335429) (lf 141304358969537) (lf 140750776959046) (lf 1335429)) (node (lf 7010483411371519295630) (lf 131954482839580) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 172631513350203) (lf 7896017195049270280216) (lf 172631513350203) (lf 172631513350203)) (node (lf 69825364451359) (lf 8191020976244990836744) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 6198790635083801870468) (lf 3211553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88255274414894044026257412) (lf 131954483036212) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806492703664705568816) (lf 9371846795140289593372) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1099008066820014244) (lf 107761535320076) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 46731190542357) (lf 3244369) (lf 46731190542357) (lf 46731190542357)) (node (lf 59926672416805) (lf 1135043458626453624) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512009) (lf 8265006128515753967656) (lf 13490512009) (lf 13490512009)) (node (lf 140203773452463) (lf 8781388850795878055956) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (node (lf 132504104607919) (lf 131953878761530) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916693) (lf 8486457139288823463994) (lf 14295916693) (lf 14295916693)) (node (lf 8389615723) (lf 7231916400593078714404) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4630618117) (lf 9482770504547611443392) (lf 140753327095916) (lf 4630618117)) (node (lf 10625756950164884652056) (lf 1135014319085289502) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12550840477) (lf 6862900449926877265948) (lf 12550840477) (lf 12550840477)) (node (lf 9371954918371161194702) (lf 96766150443016) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 774704907479523460) (lf 3440943) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8412526040113757855876) (lf 1026927930309902400) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17248559265) (lf 9298275991627431346204) (lf 17248559265) (lf 17248559265)) (node (lf 8255283307) (lf 140746884644876) (lf 8255283307) (lf 8255283307))) (node (node (lf 7822122132367603810436) (lf 3490139) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 130304007577765) (lf 1026906486611935260) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925315) (lf 9150422824656682041388) (lf 1925315) (lf 1925315)) (node (lf 140753663525040) (lf 129752305074196) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 981886983818403986) (lf 107214061830190) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8855301943827363070096) (lf 1026937272937513044) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 122609976631495) (lf 9150593972437638709312) (lf 122609976631495) (lf 122609976631495)) (node (lf 14020102025499227619436) (lf 129753378816036) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1543577607) (lf 3178765) (lf 1543577607) (lf 1543577607)) (node (lf 106113677893777) (lf 1144021519011135528) (lf 106113677893777) (lf 106113677893777)) (node (lf 1135012671697354924) (lf 7379472334386467536924) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 140752589668512) (lf 8781650052977196253192) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 927837191354310790) (lf 3473719) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 15503515783) (lf 1008922877850550356) (lf 15503515783) (lf 15503515783)) (node (lf 11953868501719538221060) (lf 7379508364282998194206) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1639370194860933164) (lf 96766553096206) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10671546503) (lf 3457383) (lf 10671546503) (lf 10671546503)) (node (lf 11879702695) (lf 774711504548495400) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 9371909854331165917228) (lf 14966972615) (lf 14966972615)) (node (lf 8389599349) (lf 8707755000186771390490) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805813397) (lf 878288798956634136) (lf 10805813397) (lf 10805813397)) (node (lf 1396149973103722518) (lf 131956697333860) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 16711852233) (lf 1117024662405972040) (lf 16711852233) (lf 16711852233)) (node (lf 70927023726687) (lf 122057602613296) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 40134925950983) (lf 3408153) (lf 40134925950983) (lf 40134925950983)) (node (lf 1351843) (lf 954870335063883822) (lf 1351843) (lf 1351843)) (node (lf 12953575611) (lf 9297942725255005323292) (lf 12953575611) (lf 12953575611)) (node (lf 59930162274341) (lf 6051225687487578062860) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 792721505079361672) (lf 3178821) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 101716168319113) (lf 131956429316192) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023060679) (lf 9150593953745941037086) (lf 127008023060679) (lf 127008023060679)) (node (lf 9298240007368015970476) (lf 130851414065166) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 84122774184073) (lf 3506547) (lf 84122774184073) (lf 84122774184073)) (node (lf 8781505959783715618958) (lf 1026915282704957484) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107619411) (lf 9371846805035894243374) (lf 6107619411) (lf 6107619411)) (node (lf 16980549813) (lf 96767761055776) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357615255) (lf 1144021517937393688) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825541145) (lf 7895909108658213191704) (lf 3825541145) (lf 3825541145)) (node (lf 6107586587) (lf 9372063005305799114848) (lf 6107586587) (lf 6107586587)) (node (lf 1153061708313116862) (lf 9445624786226239815748) (lf 1153061708313116862) (lf 1153061708313116862))))) (node (node (node (node (lf 1597575) (lf 141304224751857) (lf 129755660517446) (lf 1597575)) (node (lf 8191210140627843072142) (lf 878294296917508126) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325083) (lf 8264979098121896673304) (lf 12819325083) (lf 12819325083)) (node (lf 105784551419033653416149022) (lf 7305604282303086018568) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 7379454317793767399558) (lf 3195173) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 125906229436579) (lf 878307492936286266) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806492703664302850080) (lf 1080981568782778396) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 1612345298024710182) (lf 108861046964236) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 83417800140907063963435012) (lf 3375445) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686309) (lf 131951597060120) (lf 11879686309) (lf 11879686309)) (node (lf 876623) (lf 8412616109902717845544) (lf 876623) (lf 876623)) (node (lf 9372026984762365821102) (lf 107762072190996) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 85231410240267290920763402) (lf 3441023) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106114751766673) (lf 1008911879311720512) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098995421161226388) (lf 8486511182484352008250) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523833435) (lf 96768029491236) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 9463472261) (lf 3227907) (lf 140752387571806) (lf 9463472261)) (node (lf 88521357631641) (lf 878300894658461736) (lf 88521357631641) (lf 88521357631641)) (node (lf 16980074653) (lf 1080950782456741916) (lf 16980074653) (lf 16980074653)) (node (lf 9371954918370892693662) (lf 107761266884616) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 918828892453707908) (lf 3244337) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 6912548903) (lf 1135014321366990912) (lf 6912548903) (lf 6912548903)) (node (lf 141300197630113) (lf 9150341752166807830558) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906726115) (lf 81373390077966) (lf 15906726115) (lf 15906726115))) (node (node (lf 7822230220957885309060) (lf 3342687) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11611185293) (lf 1134992877669023772) (lf 11611185293) (lf 11611185293)) (node (lf 13758931085) (lf 9150449846254446313516) (lf 13758931085) (lf 13758931085)) (node (lf 1007715) (lf 87971265249306) (lf 1007715) (lf 1007715))) (node (node (lf 18143888236557) (lf 109964250185800) (lf 18143888236557) (lf 18143888236557)) (node (lf 11363716797751741415444) (lf 1144030863249358932) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14430150857) (lf 1135039060378615872) (lf 14430150857) (lf 14430150857)) (node (lf 1711436586065756268) (lf 8781650068370359042084) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 2617368583) (lf 3293453) (lf 2617368583) (lf 2617368583)) (node (lf 123705863905425) (lf 900814488306286603) (lf 123705863905425) (lf 123705863905425)) (node (lf 1135012671294636188) (lf 9150359765465805717532) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 7181492323) (lf 8781713103371979554824) (lf 7181492323) (lf 7181492323))) (node (node (lf 88520417992841) (lf 3391803) (lf 88520417992841) (lf 88520417992841)) (node (lf 26940786647049) (lf 1117009268907638868) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172896167502018) (lf 8486313008707584557086) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104127639781) (lf 107761669537806) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1253401) (lf 3195245) (lf 1253401) (lf 1253401)) (node (lf 97318524477583) (lf 963862688898400296) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972559) (lf 1117024660526923820) (lf 14966972559) (lf 14966972559)) (node (lf 8389566565) (lf 130852219371546) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302559) (lf 878300893584719896) (lf 1302559) (lf 1302559)) (node (lf 1564839) (lf 131956831551590) (lf 1564839) (lf 1564839)) (node (lf 15101141145) (lf 1117024663211278420) (lf 15101141145) (lf 15101141145)) (node (lf 141304358985967) (lf 140749300564016) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 9740205143286557491204) (lf 3522841) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1859747) (lf 1035935128356700206) (lf 1859747) (lf 1859747)) (node (lf 12819325103) (lf 8486313007608072929308) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681093) (lf 84671790792716) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 10109185061857406386195) (lf 3162439) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 792726454291169416) (lf 1035953271707844708) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7896134315035445444742) (lf 1117024659587399710) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826438324327) (lf 8781343814799604269076) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10268893321) (lf 3408249) (lf 10268893321) (lf 10268893321)) (node (lf 35737416622121) (lf 1144008873016803372) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698602707) (lf 7896044232040197341236) (lf 14698602707) (lf 14698602707)) (node (lf 9298276040562678857908) (lf 108862389141536) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88521357582479) (lf 783712100156669963) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416622761) (lf 6641539518842936737816) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 1144050660901109880) (lf 16846151899) (lf 16846151899)) (node (lf 70927023841377) (lf 130855037943876) (lf 70927023841377) (lf 70927023841377)))))) (node (node (node (node (node (lf 90119) (lf 70926889590881) (lf 129755526299716) (lf 90119)) (node (lf 87421577519247) (lf 878307490923020316) (lf 87421577519247) (lf 87421577519247)) (node (lf 16711688377) (lf 8264852997332330070040) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 76974940848136) (lf 1826911) (lf 1826911))) (node (node (lf 84122371432581) (lf 3391773) (lf 84122371432581) (lf 84122371432581)) (node (lf 55528894275619) (lf 878304193998700596) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325151) (lf 8486340029205837201436) (lf 17114325151) (lf 17114325151)) (node (lf 130307497435301) (lf 7231862344203410636812) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14161207443) (lf 3162443) (lf 14161207443) (lf 14161207443)) (node (lf 102266259734690) (lf 131956831969382) (lf 102266259734690) (lf 102266259734690)) (node (lf 4899528773) (lf 8412490009113151242280) (lf 4899528773) (lf 4899528773)) (node (lf 13503584176538181550126) (lf 8707583860102396117012) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10268876937) (lf 3539321) (lf 10268876937) (lf 10268876937)) (node (lf 1369129474381414440) (lf 1008905282241953844) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 46734814781461) (lf 8412616116499787612212) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716776947768) (lf 129753110380576) (lf 206716776947768) (lf 206716776947768)))) (node (node (node (lf 1089541) (lf 141303956250817) (lf 129757271130206) (lf 1089541)) (node (lf 35736342749209) (lf 900827138461597726) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325083) (lf 8412616101106624823320) (lf 12819325083) (lf 12819325083)) (node (lf 123710025162911) (lf 87970057289736) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1155085) (lf 3424553) (lf 1155085) (lf 1155085)) (node (lf 125906229502117) (lf 1116999922454822970) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744817) (lf 9298167905236374257692) (lf 141300197744817) (lf 141300197744817)) (node (lf 130857387704486) (lf 1146892) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 99516071190675) (lf 3539285) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611185293) (lf 810733704497758236) (lf 11611185293) (lf 11611185293)) (node (lf 1679555) (lf 1117024660258488360) (lf 1679555) (lf 1679555)) (node (lf 141303419363505) (lf 122055723565076) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 102815008792731) (lf 109964249595915) (lf 102815008792731) (lf 102815008792731)) (node (lf 132503030800529) (lf 1008916277358231624) (lf 132503030800529) (lf 132503030800529)) (node (lf 1540282755446259734) (lf 1135039059975962682) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 16980598971) (lf 8707745998485074772004) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 123705863954585) (lf 1008913530189774888) (lf 123705863954585) (lf 123705863954585)) (node (lf 16980123821) (lf 6862945485923151052828) (lf 16980123821) (lf 16980123821)) (node (lf 70925010329633) (lf 8781541966586139164680) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 96216999387271) (lf 3424565) (lf 96216999387271) (lf 96216999387271)) (node (lf 11745435815) (lf 1026930679290298440) (lf 11745435815) (lf 11745435815)) (node (lf 1614019) (lf 1080958479172468766) (lf 1614019) (lf 1614019)) (node (lf 1958123) (lf 8191075022739054264334) (lf 1958123) (lf 1958123))) (node (node (lf 5838725143) (lf 3375461) (lf 5838725143) (lf 5838725143)) (node (lf 26941189316623) (lf 963857191340261406) (lf 26941189316623) (lf 26941189316623)) (node (lf 909391) (lf 7896161321232462676012) (lf 909391) (lf 909391)) (node (lf 2007267) (lf 7231916395095520575514) (lf 2007267) (lf 2007267))) (node (node (lf 88521223397525) (lf 126456924602470) (lf 88521223397525) (lf 88521223397525)) (node (lf 16443154597) (lf 1135024763506229334) (lf 16443154597) (lf 16443154597)) (node (lf 15101255833) (lf 9371900862525073948744) (lf 15101255833) (lf 15101255833)) (node (lf 141304224719085) (lf 107763951239216) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355786375) (lf 3260687) (lf 13355786375) (lf 13355786375)) (node (lf 8265006124671624773784) (lf 131954482970668) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523358271) (lf 7379481341585722294300) (lf 8523358271) (lf 8523358271)) (node (lf 15504007331) (lf 8781289767206029213708) (lf 15504007331) (lf 15504007331))) (node (node (lf 97317584773261) (lf 3350935) (lf 97317584773261) (lf 97317584773261)) (node (lf 10920724715757726105608) (lf 1035945575126450262) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1630279) (lf 9150422816960100646942) (lf 1630279) (lf 1630279)) (node (lf 139104396091565) (lf 1163278) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 84626873552489231146975240) (lf 3211631) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11745419407) (lf 1144006673993547816) (lf 11745419407) (lf 11745419407)) (node (lf 184724396556360) (lf 9372080991117006307372) (lf 184724396556360) (lf 184724396556360)) (node (lf 7852433461) (lf 8781713113267584204826) (lf 7852433461) (lf 7852433461))) (node (node (lf 52229017165839) (lf 963877532842246168) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362543157) (lf 1144050654458658936) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867253227672) (lf 1080987070233313366) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304358756543) (lf 140749300564016) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304359002353) (lf 1622086) (lf 77978150488493595035746308)) (node (lf 122608365592731) (lf 1008913529384468508) (lf 122608365592731) (lf 122608365592731)) (node (lf 9150449853405299277976) (lf 6862945483724127797272) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701855) (lf 5903624711100845686792) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 110511187435657) (lf 3440927) (lf 110511187435657) (lf 110511187435657)) (node (lf 55528894341157) (lf 963877534721294388) (lf 55528894341157) (lf 55528894341157)) (node (lf 35737953509409) (lf 9371783744745506291740) (lf 35737953509409) (lf 35737953509409)) (node (lf 1062975421309026468) (lf 8707601870102859120652) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 15944596496403) (lf 3342667) (lf 15944596496403) (lf 15944596496403)) (node (lf 128655344124066) (lf 136355549569144) (lf 128655344124066) (lf 128655344124066)) (node (lf 1477220814650114056) (lf 6862999535715749363752) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 140203907735759) (lf 90169885884436) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12416458905) (lf 3391869) (lf 12416458905) (lf 12416458905)) (node (lf 97318524493969) (lf 963872584503050298) (lf 97318524493969) (lf 97318524493969)) (node (lf 12544308434414017740820) (lf 1144046258828066868) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140754200461496) (lf 129753110380576) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 4630585349) (lf 9482770506747171700928) (lf 1949806) (lf 4630585349)) (node (lf 53328528777241) (lf 1026927928028200990) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953542829) (lf 1144046256949018648) (lf 12953542829) (lf 12953542829)) (node (lf 140202699612319) (lf 8191093033839028895752) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 9887652997285959254020) (lf 3440941) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8412490009117514285188) (lf 954870336271843392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559289) (lf 1117024659453181980) (lf 17248559289) (lf 17248559289)) (node (lf 1925227) (lf 122055186694156) (lf 1925227) (lf 1925227))) (node (node (lf 117110136316053) (lf 3473751) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218125) (lf 954848892573876252) (lf 15906218125) (lf 15906218125)) (node (lf 1794255) (lf 9372080988917983051816) (lf 1794255) (lf 1794255)) (node (lf 132507124990128) (lf 140747421515796) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 837756402579759250) (lf 107212988088350) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8855234388183685070992) (lf 1135017066924834888) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14967038151) (lf 1080973874617188416) (lf 14967038151) (lf 14967038151)) (node (lf 16846119099) (lf 8781541981979301953572) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221798021) (lf 3227913) (lf 13221798021) (lf 13221798021)) (node (lf 88521223381137) (lf 131954482937896) (lf 88521223381137) (lf 88521223381137)) (node (lf 16980025501) (lf 9297915703657241051164) (lf 16980025501) (lf 16980025501)) (node (lf 15101321377) (lf 130851011411976) (lf 15101321377) (lf 15101321377))) (node (node (lf 927828394321764486) (lf 3359031) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 15503515811) (lf 1135017070347386952) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 6641611579735509680158) (lf 1613893) (lf 1613893)) (node (lf 59930565189677) (lf 90169483231246) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 14429659287) (lf 3539301) (lf 14429659287) (lf 14429659287)) (node (lf 11142112670088899641358) (lf 1116979578671136798) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7449862223) (lf 9371900847131911159852) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 107762474844186) (lf 1859795) (lf 1859795))) (node (node (lf 10537361557) (lf 138551552508028) (lf 10537361557) (lf 10537361557)) (node (lf 466967) (lf 1117015862554853472) (lf 466967) (lf 466967)) (node (lf 15101239497) (lf 1080989268317077576) (lf 15101239497) (lf 15101239497)) (node (lf 1153060609606975724) (lf 8191246178216592326704) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 13355901063) (lf 3178773) (lf 13355901063) (lf 13355901063)) (node (lf 1335331) (lf 878300895061114926) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 8486285986010308657180) (lf 4228243487) (lf 4228243487)) (node (lf 59930162520101) (lf 81373255860236) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 792713258540826760) (lf 3473729) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318121824393) (lf 1144031966183538774) (lf 97318121824393) (lf 97318121824393)) (node (lf 98530627489893313900199942) (lf 9298113863140357341214) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9298240007368016167116) (lf 122055320911886) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10330428900450345598984) (lf 3359091) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16040452239) (lf 954857688666898476) (lf 16040452239) (lf 16040452239)) (node (lf 1728595) (lf 8412553062806469427246) (lf 1728595) (lf 1728595)) (node (lf 16712114357) (lf 90170691190816) (lf 16712114357) (lf 16712114357))) (node (node (lf 52231030431759) (lf 131954482806808) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362543145) (lf 6420169582758764707864) (lf 4362543145) (lf 4362543145)) (node (lf 1794139) (lf 1135039062526099552) (lf 1794139) (lf 1794139)) (node (lf 1153061709118554334) (lf 108864805060676) (lf 1153061709118554334) (lf 1153061709118554334))))) (node (node (node (node (lf 1597573) (lf 141304358904033) (lf 122059079008326) (lf 1597573)) (node (lf 8191075032088930599054) (lf 1116999920441557020) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1414197357364863002) (lf 9150395792063801491480) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 69825364418639) (lf 81372987424776) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7379382255801213173892) (lf 3277089) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88255274414894044227608580) (lf 1116999922052169780) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11806492703664705568800) (lf 1080980469271134236) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 8191237151226128269324) (lf 1892455) (lf 1892455))) (node (node (lf 29138736029701) (lf 3260753) (lf 29138736029701) (lf 29138736029701)) (node (lf 59926672416781) (lf 1144050657881211000) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490495625) (lf 1080969474959999016) (lf 13490495625) (lf 13490495625)) (node (lf 9372026984762366017742) (lf 96766955749396) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 32437673631771) (lf 3359103) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030849681) (lf 1116994971833925690) (lf 132503030849681) (lf 132503030849681)) (node (lf 16443416773) (lf 1080980471284400186) (lf 16443416773) (lf 16443416773)) (node (lf 8389615707) (lf 7305703376888051138596) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 2483200005) (lf 9482761497348356702400) (lf 140753461313646) (lf 2483200005)) (node (lf 10625756967207516225564) (lf 1144021518340046878) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16980074677) (lf 7895918118056491204636) (lf 16980074677) (lf 16980074677)) (node (lf 8265145767599913156766) (lf 7305793433487435923464) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 918820095555379332) (lf 3457327) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1368103) (lf 1035935129564659776) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 9372062967922403770396) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449960547) (lf 6051198666989325418510) (lf 7449960547) (lf 7449960547))) (node (node (lf 7822230220957885309074) (lf 3162463) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879686285) (lf 1035913685866692636) (lf 11879686285) (lf 11879686285)) (node (lf 1925339) (lf 9297996777246626889772) (lf 1925339) (lf 1925339)) (node (lf 1007733) (lf 130851816718356) (lf 1007733) (lf 1007733))) (node (node (lf 981886983952621714) (lf 107214464483380) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1482805) (lf 131955623592020) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 9298167925027583557696) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227619436) (lf 130852890460196) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 2617319431) (lf 3195149) (lf 2617319431) (lf 2617319431)) (node (lf 123705863938193) (lf 878297596391964716) (lf 123705863938193) (lf 123705863938193)) (node (lf 1135012671697354908) (lf 7822194192156302082076) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1859683) (lf 129751499767816) (lf 1859683) (lf 1859683))) (node (node (lf 79724190736521) (lf 3506487) (lf 79724190736521) (lf 79724190736521)) (node (lf 8486285992611741450374) (lf 1026937276360065108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940559313576148996) (lf 7822230222052832739358) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1639378441399517228) (lf 7305793436785970806798) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14429708439) (lf 3506535) (lf 14429708439) (lf 14429708439)) (node (lf 12819243183) (lf 837761899331797032) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 1080987067414741036) (lf 16040714439) (lf 16040714439)) (node (lf 8121131109) (lf 122056126218266) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805813389) (lf 878294296514854936) (lf 10805813389) (lf 10805813389)) (node (lf 1564857) (lf 1117018061578109028) (lf 1564857) (lf 1564857)) (node (lf 14295834777) (lf 1144046260170244168) (lf 14295834777) (lf 14295834777)) (node (lf 70927023726655) (lf 1441840) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 40134925950981) (lf 3424537) (lf 40134925950981) (lf 40134925950981)) (node (lf 15235063971) (lf 963877534318641198) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 9371729701549977747484) (lf 12953575599) (lf 12953575599)) (node (lf 64328208785445) (lf 6493947545257412608012) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1204243) (lf 3195205) (lf 1204243) (lf 1204243)) (node (lf 101716705222793) (lf 1117015865977405536) (lf 101716705222793) (lf 101716705222793)) (node (lf 127007083520135) (lf 9298167906335885885470) (lf 127007083520135) (lf 127007083520135)) (node (lf 9298226494919463764140) (lf 6051225691885624573972) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268893333) (lf 3539315) (lf 10268893333) (lf 10268893333)) (node (lf 1450033) (lf 131952939237420) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 1144046258425413678) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 96767761055776) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357615247) (lf 878288799225069596) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639529) (lf 8486204919017992585240) (lf 8120639529) (lf 8120639529)) (node (lf 8255135771) (lf 9372081019704308629600) (lf 8255135771) (lf 8255135771)) (node (lf 1148555359906676926) (lf 122058944790596) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1335443) (lf 141304224751809) (lf 130855172161606) (lf 1335443)) (node (lf 8191210140077751713934) (lf 878296495940796446) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16845889723) (lf 8412553050711841521688) (lf 16845889723) (lf 16845889723)) (node (lf 105785658228184424664121374) (lf 84671522357256) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 7379454317793767399556) (lf 3227941) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 99517413531813) (lf 900827140340645946) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575601) (lf 9371909845535072895004) (lf 12953575601) (lf 12953575601)) (node (lf 1612349146650951718) (lf 8191246158425383026700) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 83418980732527781374738436) (lf 3391829) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450157) (lf 711654512695427100) (lf 1450157) (lf 1450157)) (node (lf 647179) (lf 9371846801737359360040) (lf 647179) (lf 647179)) (node (lf 9372026984762097385646) (lf 107762072190996) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 85232590831888008332066826) (lf 3506559) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 132504104607917) (lf 131954281414720) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 1080987068354265146) (lf 1761367) (lf 1761367)) (node (lf 8523833403) (lf 7305793448880598712356) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 8781713150650979549278) (lf 10000343173)) (node (lf 88521357631633) (lf 878307491728326696) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953493677) (lf 9371657643955939688476) (lf 12953493677) (lf 12953493677)) (node (lf 9371950412022486253726) (lf 108860778528776) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1171471) (lf 3309873) (lf 1171471) (lf 1171471)) (node (lf 6912532515) (lf 1144021520621748288) (lf 6912532515) (lf 6912532515)) (node (lf 9445602264933327044768) (lf 9297915704756752678942) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16846266603) (lf 8781316789903305113614) (lf 16846266603) (lf 16846266603))) (node (node (lf 1237015) (lf 3375457) (lf 1237015) (lf 1237015)) (node (lf 15906218149) (lf 1144000076923781148) (lf 15906218149) (lf 15906218149)) (node (lf 15906480269) (lf 9298023798844391161900) (lf 15906480269) (lf 15906480269)) (node (lf 1007699) (lf 7231862351899992031258) (lf 1007699) (lf 1007699))) (node (node (lf 15944730714125) (lf 116561319952468) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622757) (lf 1008923973939626070) (lf 12416622757) (lf 12416622757)) (node (lf 16711868629) (lf 1144046259633373248) (lf 16711868629) (lf 16711868629)) (node (lf 1711438235534524524) (lf 129753378816036) (lf 1711438235534524524) (lf 1711438235534524524)))) (node (node (node (lf 4764852231) (lf 3326221) (lf 4764852231) (lf 4764852231)) (node (lf 123708011454617) (lf 900827139401121836) (lf 123708011454617) (lf 123708011454617)) (node (lf 1564735) (lf 9297933718055750565916) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 6051171644292049518604) (lf 15504023779) (lf 15504023779))) (node (node (lf 97316511015049) (lf 3440955) (lf 97316511015049) (lf 97316511015049)) (node (lf 31338833158153) (lf 1135023667417153620) (lf 31338833158153) (lf 31338833158153)) (node (lf 7822338331541218279556) (lf 9150395795362336374814) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104396091621) (lf 108861181181966) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 18143619768329) (lf 3244397) (lf 18143619768329) (lf 18143619768329)) (node (lf 131403519221927) (lf 1008898685172187176) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714383) (lf 1135039059036438572) (lf 16040714383) (lf 16040714383)) (node (lf 8389566549) (lf 140747824168986) (lf 8389566549) (lf 8389566549))) (node (node (lf 18144022454287) (lf 878304192119652376) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564823) (lf 136355549151352) (lf 1564823) (lf 1564823)) (node (lf 16711950489) (lf 1135039061720793172) (lf 16711950489) (lf 16711950489)) (node (lf 141304358985951) (lf 122057602613296) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 9740205152082650513412) (lf 3162395) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1351717) (lf 131954482987054) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 1080962877084827676) (lf 12819325087) (lf 12819325087)) (node (lf 130307497681061) (lf 84671790792716) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10134659219) (lf 3211591) (lf 10134659219) (lf 10134659219)) (node (lf 828755251310133384) (lf 131956697751652) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8486430125394151096454) (lf 1135039058096914462) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438291503) (lf 6051252713483388846100) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88520954912905) (lf 3424633) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737416605737) (lf 864786795630952494) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 8264979113515059462196) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 108862389141536) (lf 2039929) (lf 2039929))) (node (node (lf 122606352326807) (lf 783712101566103580) (lf 122606352326807) (lf 122606352326807)) (node (lf 12416622745) (lf 6862900447727854010392) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 1144052859924365436) (lf 14967070875) (lf 14967070875)) (node (lf 70927023841345) (lf 140750642741316) (lf 70927023841345) (lf 70927023841345)))))) (node (node (node (node (node (lf 155655) (lf 70926889590849) (lf 130855037943876) (lf 155655)) (node (lf 122606218076311) (lf 900827138327379996) (lf 122606218076311) (lf 122606218076311)) (node (lf 12416524441) (lf 8486213926217247342616) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701915) (lf 78074452492296) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 110511187370117) (lf 3490077) (lf 110511187370117) (lf 110511187370117)) (node (lf 29140078370853) (lf 878307492533633076) (lf 29140078370853) (lf 29140078370853)) (node (lf 9371810785588751483038) (lf 1080966175619760156) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 134705543946405) (lf 7305649320498383061004) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 14161240211) (lf 3195211) (lf 14161240211) (lf 14161240211)) (node (lf 128654538801314) (lf 1117019164512288870) (lf 128654538801314) (lf 128654538801314)) (node (lf 40136939708425) (lf 1080958479843557416) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735787) (lf 6493992585651732906004) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12416393365) (lf 3187075) (lf 12416393365) (lf 12416393365)) (node (lf 97318524526761) (lf 131953476108340) (lf 97318524526761) (lf 97318524526761)) (node (lf 1531287650685304900) (lf 9371846808334429126708) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17249018101) (lf 130852622024736) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 872488965) (lf 141303956119745) (lf 130856782774366) (lf 872488965)) (node (lf 53328528793625) (lf 954870333990141982) (lf 53328528793625) (lf 53328528793625)) (node (lf 16845889723) (lf 1080973871932833816) (lf 16845889723) (lf 16845889723)) (node (lf 140202833862863) (lf 6493992579054663139336) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1206980094170578948) (lf 3457321) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 125906229436549) (lf 1135014320964337722) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744801) (lf 9371954881531346681884) (lf 141300197744801) (lf 141300197744801)) (node (lf 127008761233574) (lf 129751768203276) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 117108525670547) (lf 3359063) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218149) (lf 837755302262030364) (lf 15906218149) (lf 15906218149)) (node (lf 1794253) (lf 1144046258022760488) (lf 1794253) (lf 1794253)) (node (lf 141303419347121) (lf 1212436) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 120409073885339) (lf 138551552344075) (lf 120409073885339) (lf 120409073885339)) (node (lf 132504104607889) (lf 1026930675867746376) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967038163) (lf 1144046259230720058) (lf 14967038163) (lf 14967038163)) (node (lf 17114816747) (lf 108862657576996) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 106113677910161) (lf 1026927928699289640) (lf 106113677910161) (lf 106113677910161)) (node (lf 16980123805) (lf 8264898035527627112476) (lf 16980123805) (lf 16980123805)) (node (lf 8657838113) (lf 122054918258696) (lf 8657838113) (lf 8657838113))) (node (node (lf 96217938927759) (lf 3473717) (lf 96217938927759) (lf 96217938927759)) (node (lf 11342766215) (lf 1035937878545055816) (lf 11342766215) (lf 11342766215)) (node (lf 1630403) (lf 9150359766565317345310) (lf 1630403) (lf 1630403)) (node (lf 1925347) (lf 87970459942926) (lf 1925347) (lf 1925347))) (node (node (lf 10268893331) (lf 3391845) (lf 10268893331) (lf 10268893331)) (node (lf 34637904994319) (lf 1008893187614048286) (lf 34637904994319) (lf 34637904994319)) (node (lf 647183) (lf 1080980470344876076) (lf 647183) (lf 647183)) (node (lf 2007251) (lf 96767358402586) (lf 2007251) (lf 2007251))) (node (node (lf 88521223397517) (lf 16107307019) (lf 88521223397517) (lf 88521223397517)) (node (lf 16443154581) (lf 1144031962760986710) (lf 16443154581) (lf 16443154581)) (node (lf 16711868617) (lf 9371909869724328706120) (lf 16711868617) (lf 16711868617)) (node (lf 17249050869) (lf 8191237171017337569328) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 10134610055) (lf 3293455) (lf 10134610055) (lf 10134610055)) (node (lf 8265006124671624773776) (lf 1116999921515298860) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4228341807) (lf 7822203199355556839452) (lf 4228341807) (lf 4228341807)) (node (lf 8634112179769926238370) (lf 5682263784414951669772) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 97317584773257) (lf 3375425) (lf 97317584773257) (lf 97317584773257)) (node (lf 10920724719606218145800) (lf 131955758227542) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 56630687899719) (lf 9297996769550045495326) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507057627309) (lf 129751902421006) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10330320810210796666888) (lf 3285391) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16040452263) (lf 837764098355052588) (lf 16040452263) (lf 16040452263)) (node (lf 22549217352) (lf 6862999539014284247086) (lf 22549217352) (lf 22549217352)) (node (lf 16980582645) (lf 9445804907121590779930) (lf 16980582645) (lf 16980582645))) (node (node (lf 52231030448159) (lf 1008913529116033048) (lf 52231030448159) (lf 52231030448159)) (node (lf 3825639465) (lf 1144052853481914492) (lf 3825639465) (lf 3825639465)) (node (lf 1117010369560772760) (lf 1144046261109768278) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 140204578824415) (lf 9445795912016963928112) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1106053) (lf 141304359002305) (lf 129755660517446) (lf 1106053)) (node (lf 122606218043535) (lf 1026927927893983260) (lf 122606218043535) (lf 122606218043535)) (node (lf 1531963) (lf 6862972505321892069400) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 7231790284410349322248) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 110512261177481) (lf 3490079) (lf 110512261177481) (lf 110512261177481)) (node (lf 88253503491431971867082756) (lf 1008913530995081268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862469153) (lf 1080969474154692636) (lf 70922862469153) (lf 70922862469153)) (node (lf 1099004218327990436) (lf 96766418878476) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 46730922074131) (lf 3178833) (lf 46730922074131) (lf 46730922074131)) (node (lf 1417261) (lf 138554572824700) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 7084360464600666636328) (lf 13490512069) (lf 13490512069)) (node (lf 140203907735727) (lf 90169885884436) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12416393353) (lf 3416479) (lf 12416393353) (lf 12416393353)) (node (lf 132503030849705) (lf 1008908580776837178) (lf 132503030849705) (lf 132503030849705)) (node (lf 1531287650685190164) (lf 9371846811632964010042) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2056315) (lf 130852622024736) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409392645) (lf 9482770506747171569856) (lf 2097280) (lf 1409392645)) (node (lf 53330676293661) (lf 131954482855966) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953542813) (lf 6420178592157042720796) (lf 12953542813) (lf 12953542813)) (node (lf 140202699579551) (lf 90169080578056) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 95118293082253) (lf 3457325) (lf 95118293082253) (lf 95118293082253)) (node (lf 8412526037914533249156) (lf 963877535526600768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953460897) (lf 1135039057962696732) (lf 12953460897) (lf 12953460897)) (node (lf 7449976939) (lf 129751768203276) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136348821) (lf 3490135) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686309) (lf 963856091828633628) (lf 11879686309) (lf 11879686309)) (node (lf 1925327) (lf 7822257251347178405932) (lf 1925327) (lf 1925327)) (node (lf 1153054011731837104) (lf 122055723565076) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 981871590655615122) (lf 107213659177000) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8855301943827497320592) (lf 1144024266179592264) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967038103) (lf 9371846814931498893376) (lf 14967038103) (lf 14967038103)) (node (lf 9372081034554964132026) (lf 122056797306916) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1105927) (lf 3260681) (lf 1105927) (lf 1105927)) (node (lf 106113677893785) (lf 1116999921246863400) (lf 106113677893785) (lf 106113677893785)) (node (lf 16979959965) (lf 9371702679952213475356) (lf 16979959965) (lf 16979959965)) (node (lf 141302345490593) (lf 140746616209416) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 927837190414786694) (lf 3408183) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11745419399) (lf 1144024269602144328) (lf 11745419399) (lf 11745419399)) (node (lf 55531042054213) (lf 7895990176750040891422) (lf 55531042054213) (lf 55531042054213)) (node (lf 68726792429613) (lf 7231916388498450808846) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671546515) (lf 3359079) (lf 10671546515) (lf 10671546515)) (node (lf 11142328850567662002214) (lf 1134993977180651550) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6375989263) (lf 8265105209906579554348) (lf 6375989263) (lf 6375989263)) (node (lf 137455329886418) (lf 108861986488346) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 10537361549) (lf 139651064135806) (lf 10537361549) (lf 10537361549)) (node (lf 516119) (lf 1135030261064368224) (lf 516119) (lf 516119)) (node (lf 16711950549) (lf 9150611991234194735176) (lf 16711950549) (lf 16711950549)) (node (lf 2089087) (lf 108863462883376) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13356032135) (lf 3227925) (lf 13356032135) (lf 13356032135)) (node (lf 1306097770557636643) (lf 878307492130979886) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 8523341871) (lf 1080959578549895196) (lf 8523341871) (lf 8523341871)) (node (lf 64328745918533) (lf 8191020978444014092300) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 792721505079378060) (lf 3522881) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 101716705222821) (lf 1026943873429831776) (lf 101716705222821) (lf 101716705222821)) (node (lf 98531217785703672605851654) (lf 9298122870339612098590) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9298240007368016167084) (lf 8781650056275731136526) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10330428900450345582600) (lf 3391859) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 131403384938639) (lf 963864887921655852) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 9150422825756193669166) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 90170691190816) (lf 16980549861) (lf 16980549861))) (node (node (lf 86441664369572614550798358) (lf 1116999920173121560) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362543129) (lf 6641530511643681980440) (lf 4362543129) (lf 4362543129)) (node (lf 8255168603) (lf 1144046261780856928) (lf 8255168603) (lf 8255168603)) (node (lf 1153061709118554302) (lf 8707755023276515573828) (lf 1153061709118554302) (lf 1153061709118554302))))) (node (node (node (node (lf 1204359) (lf 141304358904001) (lf 8707863110767084290118) (lf 1204359)) (node (lf 8191210140627843104918) (lf 1135014318951071772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 172631513325594) (lf 9297969744653746339864) (lf 172631513325594) (lf 172631513325594)) (node (lf 69825364418591) (lf 8707529810309797806088) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 7379454313395251101828) (lf 3326241) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 99517145063587) (lf 1135014320561684532) (lf 99517145063587) (lf 99517145063587)) (node (lf 11806492703664705503264) (lf 9298113862040845713436) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 61029808136231) (lf 107761535320076) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46732801155093) (lf 3293521) (lf 46732801155093) (lf 46732801155093)) (node (lf 59926403915789) (lf 1144052856904466556) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514207752328) (lf 9150449844055423057960) (lf 110514207752328) (lf 110514207752328)) (node (lf 9372026984762366017710) (lf 96766955749396) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 50031738724379) (lf 3383707) (lf 50031738724379) (lf 50031738724379)) (node (lf 97318390276241) (lf 1135009370343440442) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295802005) (lf 9298113878533520130106) (lf 14295802005) (lf 14295802005)) (node (lf 8389615675) (lf 96768029491236) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630683653) (lf 3162371) (lf 129757271130206) (lf 4630683653)) (node (lf 10625756967207516225560) (lf 878296496611885096) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12550774941) (lf 8264852999531353325596) (lf 12550774941) (lf 12550774941)) (node (lf 9371954918371161194654) (lf 107761266884616) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 918828891648401540) (lf 3178801) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 2751782947) (lf 131954483134528) (lf 2751782947) (lf 2751782947)) (node (lf 141300197695665) (lf 9372080982320913285148) (lf 141300197695665) (lf 141300197695665)) (node (lf 8255299691) (lf 7231790287708884205582) (lf 8255299691) (lf 8255299691))) (node (node (lf 7822230218758660702340) (lf 3211615) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15906250925) (lf 131951865495580) (lf 15906250925) (lf 15906250925)) (node (lf 1053962173398220994) (lf 9371783753541599313964) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 958563) (lf 9445804903823055896596) (lf 958563) (lf 958563))) (node (node (lf 1286173) (lf 107214867136570) (lf 1286173) (lf 1286173)) (node (lf 1387172460663054372) (lf 1117009265485086804) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 999917328870719638) (lf 9371954901322555981888) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1711438235534573684) (lf 140748495257636) (lf 1711438235534573684) (lf 1711438235534573684)))) (node (node (node (lf 4764803079) (lf 3244301) (lf 4764803079) (lf 4764803079)) (node (lf 123708011454621) (lf 878300894926897196) (lf 123708011454621) (lf 123708011454621)) (node (lf 1135012671697289372) (lf 8412490002516081475612) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 6913040483) (lf 130851011411976) (lf 6913040483) (lf 6913040483))) (node (node (lf 88520417992845) (lf 3522871) (lf 88520417992845) (lf 88520417992845)) (node (lf 1384489) (lf 1035944475614822484) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 7896017198347805163550) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788191944845590572) (lf 107761669537806) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429642887) (lf 3539303) (lf 14429642887) (lf 14429642887)) (node (lf 11879702671) (lf 864783497096069160) (lf 11879702671) (lf 11879702671)) (node (lf 13893165199) (lf 9371954890327439704108) (lf 13893165199) (lf 13893165199)) (node (lf 8121131093) (lf 1261594) (lf 8121131093) (lf 8121131093))) (node (node (lf 10537312397) (lf 878296495538143256) (lf 10537312397) (lf 10537312397)) (node (lf 1515687) (lf 1135032460087623780) (lf 1515687) (lf 1515687)) (node (lf 16711852185) (lf 9372081006510169096264) (lf 16711852185) (lf 16711852185)) (node (lf 14093889002893577404478) (lf 129754184122416) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 40134926082057) (lf 3473689) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368227) (lf 1008913530592428078) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 6862999529118679597084) (lf 12953575583) (lf 12953575583)) (node (lf 13134604257418382426148) (lf 7231817308207136849932) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1812111379) (lf 3227973) (lf 1812111379) (lf 1812111379)) (node (lf 6789194545579406164104) (lf 1135030264486920288) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023044231) (lf 9371954882630858309662) (lf 127008023044231) (lf 127008023044231)) (node (lf 9298240007367613317292) (lf 84672327663636) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88520954929289) (lf 3252619) (lf 88520954929289) (lf 88520954929289)) (node (lf 26941189365801) (lf 1116987275252531244) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698586323) (lf 7379535397975390371892) (lf 14698586323) (lf 14698586323)) (node (lf 16443547829) (lf 107762877497376) (lf 16443547829) (lf 16443547829))) (node (node (lf 105014166282395) (lf 878294296783290396) (lf 105014166282395) (lf 105014166282395)) (node (lf 8120639513) (lf 1080949682676662296) (lf 8120639513) (lf 8120639513)) (node (lf 12765696389844703002650) (lf 1144046262049292388) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105473) (lf 1605700) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597587) (lf 141304224686305) (lf 140750776959046) (lf 1597587)) (node (lf 1318945) (lf 878300893987373086) (lf 1318945) (lf 1318945)) (node (lf 1532059) (lf 8486340027006813945880) (lf 1532059) (lf 1532059)) (node (lf 105785658228184424395685918) (lf 84671522357256) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 106507) (lf 3309861) (lf 106507) (lf 106507)) (node (lf 125905692598437) (lf 963877535123947578) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575585) (lf 8486511165991677591580) (lf 12953575585) (lf 12953575585)) (node (lf 131407143526599) (lf 108861046964236) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83418980840614172431630340) (lf 3424597) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11879686285) (lf 756690508969213980) (lf 11879686285) (lf 11879686285)) (node (lf 876635) (lf 1080980470076440616) (lf 876635) (lf 876635)) (node (lf 9372022478413690945710) (lf 108861583835156) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 85232590957989897477251082) (lf 3539327) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 132503030833297) (lf 1116998270368809024) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641372183) (lf 9150593969139103825978) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114833147) (lf 107763145932836) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11074084997) (lf 3326211) (lf 9445804944504986124382) (lf 11074084997)) (node (lf 123705863954589) (lf 900827139132686376) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953493661) (lf 6346436651858344083484) (lf 12953493661) (lf 12953493661)) (node (lf 1843297) (lf 8191246156226359771144) (lf 1843297) (lf 1843297))) (node (node (lf 9961593097067773902854) (lf 3326257) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 6912598055) (lf 954873085252239432) (lf 6912598055) (lf 6912598055)) (node (lf 1597507) (lf 7822194193255813709854) (lf 1597507) (lf 1597507)) (node (lf 1941739) (lf 84671925010446) (lf 1941739) (lf 1941739))) (node (node (lf 2080579607) (lf 3440993) (lf 2080579607) (lf 2080579607)) (node (lf 130303739076749) (lf 756691608480841758) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 9371810775139363586092) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 90170288537626) (lf 811091) (lf 811091))) (node (node (lf 18143888187405) (lf 117660831580246) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622741) (lf 1026938372449140822) (lf 12416622741) (lf 12416622741)) (node (lf 14430150809) (lf 9298276011418640646208) (lf 14430150809) (lf 14430150809)) (node (lf 141304224768237) (lf 130852890460196) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 9597689991) (lf 3162383) (lf 9597689991) (lf 9597689991)) (node (lf 123708011454609) (lf 954870334929666092) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592315) (lf 9371720694350722990108) (lf 4362592315) (lf 4362592315)) (node (lf 15772459235) (lf 7231763265011608305676) (lf 15772459235) (lf 15772459235))) (node (node (lf 97317584773263) (lf 3473723) (lf 97317584773263) (lf 97317584773263)) (node (lf 31339370061833) (lf 1144030866671910996) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412634141899923931268) (lf 9297969747952281223198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507057823949) (lf 108861181181966) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 18143619751945) (lf 3309933) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015240155279) (lf 131952670801960) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978770998018190) (lf 1144046258291195948) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389566517) (lf 122056126218266) (lf 8389566517) (lf 8389566517))) (node (node (lf 52229017165851) (lf 878307490654584856) (lf 52229017165851) (lf 52229017165851)) (node (lf 1368215) (lf 138554572406908) (lf 1368215) (lf 1368215)) (node (lf 16711753881) (lf 1144046260975550548) (lf 16711753881) (lf 16711753881)) (node (lf 141304358985919) (lf 8781650074967428808752) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 9740205152083657170950) (lf 3195163) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 24741763391523) (lf 1116999921649516590) (lf 24741763391523) (lf 24741763391523)) (node (lf 17114325179) (lf 7822257242551085383708) (lf 17114325179) (lf 17114325179)) (node (lf 125909316706469) (lf 6051252709085342334988) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10403094675) (lf 3227975) (lf 10403094675) (lf 10403094675)) (node (lf 828759099802173576) (lf 1117018065000661092) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8486466154191170060422) (lf 1144046257351671838) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13503584176538450182222) (lf 7305631310497920057364) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 101715631349909) (lf 3449251) (lf 101715631349909) (lf 101715631349909)) (node (lf 1369121227842879528) (lf 1008901983707070510) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14698569875) (lf 8486340042399976734772) (lf 14698569875) (lf 14698569875)) (node (lf 206716776947828) (lf 8707755003485306273824) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 105014166282383) (lf 878297595318222876) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711622837) (lf 7379409281792660979736) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 5460866824533992112136) (lf 14698569883) (lf 14698569883)) (node (lf 70927023808609) (lf 122058944790596) (lf 70927023808609) (lf 70927023808609)))))))
set_option maxRecDepth 524288 in
private def p38294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80431c86350fd616bc8d580ab10b6215449c898912be22f442586d50da6202433491ad001e0064027805f00d238f41f0818d095609a406f8fcb235e46c6013807ca35f0b5c16d8fa7077a0aba8d6c523019a034c06f834307023f2a8d5d00f0a763a6c809863f0a4e14940db91ab0152216c49c895f0daa1b4c4028669235a3c7c0de8f4f083e06c28d6c1810b2e012c132813b09c212bc21e85c70e66356a8d5c0250062009c0178fa71c7a3c7c1e1818b0b2e04ea8d4c5410a8e3b728c9d1932349469e099843f026d46962a0900ca3070c3c18a83171f96460c7d351a3837645b407b91389103259c44051a1a3423b0c1058f38a34308040fc8ebea33f1c9438d519d84e60c328cdc5ad0c65464e8be85450a8e18fc8c95199808202628cbc7c10f8e1d3a8cac0650a2213f28c9c5270a4a148c2d686330fc23ba403590ab0a1e401a8c8c78b0bd1463e191918d84e60ab28c5d181015146260c091878b2e04ca8c2c59701fe012c099518386c642e2253c4a709720f828c0c89d0da945fe1b5871a884f109c3d7517d8a86408a8bdc0cf0e162ea28bbc15b0462026416b8384a2eb20d4387882ea2e70db406751718a8614e47fa917122ee14e42a085610a8e18fc29485270a4645cc8ba87210fc22ea431c871b018e16b476a51718a7215042a185470c7e149c2918ff51ffa3b5c7f4864722e23dda8bbc5390a8645dc7fa5179927222f28bbc5390a8214a4291917322ea1c843f0871509e63fa28bac5410a8a16b47f851738a72151431f85270a4618cc3f08ffaa2e316b41008634a26b00cc89a516f8a7a02ea8b6c09f005e06fc053516b83f607fc1f05169857641128b3c93912bd459629d80ba8c77013427046378c7614b431b51638e1a1c1c29b50df88fe437a8b0c0410a2a13828afc40905fd217e42f8987109145761ec83d50439456e1ef83db043924364868520a2b323d4488515780664556054856522a721744728918909b25dc426515190c2453e4c4895aa1c7438c1dc514d8bd2178c408914b8ed645128a4c479102e12f28a3c195082926564cb8994a28b10243c651438be207a40ce514187ba12f289fc0f7033944f689980a8a277218447ac98911e944e60ce9137a0ca214a89ac0a709a644ce42e88e511f144c61ef8212a25f24d44c3890e91df23bc4788992a25b061404a48c592fe2312895c117077123664cb88d8a2530e9407751279f9e14147e4512587f60bfa77dc2c90d4d230e0dd8efa9083210446183b8a24705142b785a2a2433bf41dc511f8c461fc41ee85b6a1d743ac1dc511d8316025288dc5ad0c6944660c58264a1f30fac87c51178812434a88ac4830e3144363ab905b0f06249e8868926a0e30b8c1e990711141232e3b983c8908b211446551138f3e1fb2888c98f1239443e881816a919b0f4c3c188cd221b265c4bc510187ea4402453c96b114d442e08c9109832a3bda883c8eb12fb25fc4be510582da440e4218982a2030b9c87fc78321fb229c4b58980a1f70fd43ac828721f31e0c1db8efda1c225ea10cc2871df9085610a83dd043143de1cf8732912708cc42a8989112543d642288eea1e706f475150f19eae3a940dd8f82a1ab124486a816c90eb25fc43a492d925a254e4b58952a1df1da487283d70f1943b63b683ff0f1943ae873816892db263c4394847908e25b43a050e9a17e21c2873d0e110e5439632e86a6a1c723a4870c98f1185437e3d587f0a1bb211c46683d2914b23ac4bf88a4929f265c4a750db80ee385286cc16921af0f4c8388870a1ab21d44bf88eaa1a71d9c3c650d18f3e1d3a867c7770791239e4738490a19b062c04c487983763c02421c84310f1432e3d5874ea193061404c50c788ce43163cb8412a1870a2417150c1929e265c45050bf932e249a85ec79f0fdd42ee35f90b984e60c1a68cc27105a9343e1f883eb1a1d345e3a4868a8d270b3433286a48d1b1a343a286929a27346468987ff1a2d42de6dc8df90ffa37ea85ac0ff035d42ce02380b4a1631dd434450af880e0bfa856c1d1096f010c05a44a5896e12941f050ab8b5a13ea854c33f0a7a011405b495d92ba23de4bb88f6a0a7011c82948b386a20f4c459897f11a113f626384fca14f011c29d80b6a14b10042038268916b0cc405b46a992d622d2180c2c90d510bee17d83d70601428e16890a18cba1a9284fc031062202a484ec37f10aa262445c509b819a033c04b809502aa12042039058907b02a442b883d11ee135284cc4c10ce6135284bc4c10ce600e426a50958aee1d3a849c6b90a6d424613d874ea11f0cb4378489f9272227a846c5f90e9d422e20d81f7035942261a4907ca10f0cb437950858bfa14da841c2c305f10a4601882910153027c054508180720b6c283907f80ae01f283ec0a1018141ee1ab80cea0f3101c17c5077880612f283ac98f12dd23ee4c388faa0e70f4c4609071932e2332837c2f1012d41b602e80c0a0d7214c834c98710bd419e0bb83e0a0cb261c43e506390fe2624430489d92be24e442d42918522215c4bb889ca0c30f341e78494a0bf1d743db49419286250282ec45f0825416e2b785a0a0b30b241f050578aba034a82ac2990546008a829c53b09bd4146389904f85a21aaa826c2c90d49412e2db814d0bd541261f29047851a0eda822c6570d3130561f283ef1829) (ReplayFast.packedGroup 6 0x1da432e868a82ef05dc4cb523b809248ea92ac9390e01494e02080650a22025a927c03f249d494634a87cf0dfd493e1788092a453128c914524d804e029a919c5f112e5489e02880be82ff0c548b8417182e205fc1f0521d8aaa13ea900c0df06c615740684285850a20da8eec05120f9468e2978306a2f7155c0359172a28723bc3db51398aae01ac06951358152000483e50f9869241b2855c1e91292001c05f509b803a04c2838c6af06921c0a4cbc2ed05ea0f824c7c55700d603324c6c065098e48ca4c4c02720e1261e2ae917a92ff017c84d4977813e44d24bac0a3234520f6019883c92e700bc89c49718a8248724b7c541243125b63ac90f892d7130491349638aba48024a5c55923b92526051914290f306f443c49438aa642aa269c4c109a5135e26084d689ab130426a44f1898613c20d0c0a30341066e051819a833f028c0cf44ef898613ba0cec0a30339030e05080c2817f028405f44ed898613b2053c09f014d02ae04f80aa815b027c05648f18a8225b2137c8f104dd238e47888e2915723c4455487b91e221ea435c97f10d5247e4bf894891cb25fc48f483f91ca20fa441c8e5110521a6472886891a72624469400d9312003244dc989113517de4a185f6925f250c49749239286248a481c9431205221e4a18886928f25ac4a548af92d622ba49ac98f12dd24ce4c7898c9217263c4a348db931e236a442c98f110903ee4cb80fa9113265c444483b92ee20ea47fc97711fd233e4c388ce906f261c41b4909930e258a483c98712691d064ba8740920b25cc3a048d592e21d022fbc9330bed1486484852091a7241c29048d192161482467c9050a410f4e46a83d29133234c1e9486b91a20f4a41cc8cf07a509be44c826e81f721ac07d400d9072003241fc83f001920ee41d800c906f20dc006506d8a960284836524b8082137a8b0c4c522c118ee262863a9a1f0fd46874501898e140227cc4c709f130561f88c148b0313242c044dd898a1372824c763209113fe26384fe89f7131c27d46678996199a26dc4c509b5138e26284e289c3131427044df898a137a90ac55d2429492640d9116a1770c9c85d5053898a414a923c0df248b01ac2ab907aa273027c0de80f7227202b2921c6a105a9490618d90b8a47f01940be803d247b144c04a523b87c205fc1e08130a47323d4425523786360ab291ac5550a6d48ce01f895ea4630bd417681f703e60f8288dc553223548ae06f817d24060bd4176916b24560982917c35b1a3125a61ad83e0927324e44b4522d8fa61c0a8c1c55d230548ae8b580df09460e2c1f08067019548a625a92248183017405084c31096218447e807b00fa02fc06084ed028211b415c9070a44f00cc18b8673107948960309224a43b027c90e522580c60f82911c6af0e0541c68d8807b07e641c2860d0c105c548864ae86d2a43f00ec05a521b8a0a00cc90d8566a43b009c90e485191ca214290ed2192437244442a80a6a43314242b3409d8c8215a204dc09b001e027290bc6c506b20c1a83ac05723610ace1e9874120ea233a155c2b300260aaa90ac06906de033a46bc20507c122561e988f111ad21fe4c4887e909f213c44a5213864a46b2908c01d026d477e36391dea41f0f84034836501a54836425885593122152905c4c5009a137a904cab1157a1ffc55c51bd8e1e46f2903c7a90fe1348e6948d230ffe34b2902c36907c1480e02f803d012548063f183710e3547fe1b690568d871d2436186a70e3d47f65d18b9b0ffe2e7a8fdc6c90e9d098e0e8818104c547e619290a6a3ef0c948fac273061547ce3628308917f239445f4967801e259a8f8c5750e9d25be4b78740a3df005c0da51ed80320ab24b3c0190551223e4a1888e92b7076c8da484f92ce213a040c95b1312244203fc081000201fa437c97710dd24fe4be893e925725fc495487d90fa261c44851eb80be035406751b78fc246da8f4c05f0076035404b489791ca225a8f3c5370d831b0c360874ea3cb16f44175019898a010428a84de92db15142a19018923b25b448e517d83f245f28f1c01f0a6d47862fe81b0a3bf09ec18651dd8fd618e28edc9f5048e28128ecc0452389475e265874ea3ab1b148e9c325217147461398304a39f09cc1544295876a0a528e6c3c1026d44fe25382688a3b147428c913ea39705f404a51c9802206ca8e3c535061946e6022827323712176472885ca38b0c9405d51c392ce22528e0c05f01aa45ca8dfc6c50e3546f6362830d004214da8ddc6c50a6d46e619282a8a36f192c31c51b581a246ce06991af80be03ca8d6c36d23571b1485c51a180be0354066519380be036c066518b8d8a0c328bec5fd035d45c601380a89f9745e448b4c918a36462a4afc273004522f617980988ac3151c8c988bd1f9645f42b0864722e23baa2b0d17d1f9614ec45e85610a8a151c31f85270a4a148c8d58ee91d8639842d6850f12be18d431984f900de01b410191a10e120f845d4818d047a178c6488597037a3ae28d5d17d1f9622f48b8c06b12bf1494291895e9f9722f42a185471f96191c8b88ff4a353037c8c1c363019d45c631f85270a4616b431a8ed704023dda7e5d1931ff9257e28790aa917b15047f491a9232645c42a085430ac2151428e851b0c7e14a429385230a76402c80790111d36460c80986471ef6)) (q (ReplayFast.packedGroup 6 0x4f6e136800ca7b3156c10080cca7af459c36953d5a526243a434c86912314f4e467890ea15b0394856528f81ee4a3a9e8c1dd017d4f3e4288918a79b1f8431b53cb80ae4b7601392dca7934c0c37848ff91fe244a97fc6b90e460d8c2ae921525fe1bc29e3d153014d4f16369889d01514f0e8a980a8a55f080495753c181be48041b1916b096a0bbc1d453bf805e02a298ed31d0e9d22f683488b68307060c45e51e7898e479a9dec01701314eee2fe821aa7731ae438d513b805a152c28392272276135292ac0fd07c1234692a88d0a76f002403e53af86264eba969c53d25a54ebe35793af26f14ed606c93b49167119c45953b5863e4ed24b4c969041f083c06653b586ae02dc067852900320c1a9d9c8f509a94e262fd9388a76317ec2fc938aa75f459c46853ad912a26129d5c0390ce6135a9d4c05d0a9602fa9d3c5b109f54e9646c8412a707165c9c153a3a34212048f542118ab608448d051e78aaa479a9d0c34901854e7e289897f8aae019427e897f09f54e7603284c70a26250a9bdc03b26f542262a89088a7370fac3c0539983b606729cbc0f726c511fe3d5847f0fdd4e5623e81b2a72724cc3da539181c60ce405b538f8d4a13e29c6c6010bfe4e2e33d86810e9d4e2636485368a3b014428e53878052014499a884b109221fc834851ca70b077491353838a1e13729c0c53b23b14dfe18f80baa6fb011c29d937b81c60c7c05b528f8146130c02e81dd001a4a3a9bcc67326794dde1028209132e0f840c19202a0f7017c83d536b8082131429c924b09ba19ec981936b25554dd60c7817b07c14dce42a916c92d303344b480ce86df0dbc1b883e0a5eb09cc97a537183b6103c0cd520586ca48129b7c20f04220f824b4c48112d14db601f805f01ba41ba9b5c6010a6d41ee06e907aa6d3212c42a924ca6cf215c92653658536008a9b1c1df0be2067296ec1bf25ba4cd28e6c18723994d862d883e0a6bf019c03483e091af013429386010bfe496c27145f58412235a2f9c5f30bea162c9aec92312094d6e9858536924315bc32b858b0cee251c4905359857643048b453578ade16842c5911112514d5629c92a0a6a7012c942c539250921f643e8232a6a3437445082e6a69f061c0ba83e0a5b3131c96c534d83b602fa9a5d343046621968e18864a19300f48645349807e025404c82f101dd4d1e03783e0a687153c9a1451d83ba147405f534581ee04729a1c1e5017d4d060c281328b4f169c2c0533f80ba152c0ee81bb017e41ac053533d8d5e1b4a91bc273246d421635c9084a6770074183533980a201ea99bd133014d4cd60af807aa6671b148425331860e0c2c997c2c508f60dca994c53d26514cb601d80e101694cae29e833f008a02ea994c32d01754c9e19680b8a64b0c44054428584f6199a090c285024125ce0f48972a6470d4c18353218a9e07a4061531f81fe04c414b8022a63b04c43bc8132a637437498cc87102d94c5e100855b23254c5606d855d242a45ac8c9531381b6017c8b9c55d22e54c4613b8022a35315748d4530f8316493a899d13309a94c36430885501514c2e35e86bb0e9d4c2607b81bd12914c1e13d868ea60b13bc1a186950e310a562c184cf052a04d2981c6bd0d764aaa49bc8d3126d4c0626285390a6d4bfe8728718a5fb180421481b2a5f70b5c03e51878096461a905c53924154b5e2a792d6a5f316a40808580a5ef007415652d98d7248d2905c685241504ee18882db25b241d209ac13b002204d297ac32705594bce18882db22e248348d852f18d7e0c8418352ef80120a42976c18d04d54bae0fa80d2a5d317fc3a752e786da42ea972c65705761a643b092e392a2242c33b52e180920ab400e8132a5bf06f494852dda41a029a959c6b906664aca96dc31121024b669069170a54f4a9c8b8494d90f625328c4c04b23114b5e0f480bea5ab14f401d80e125a70cb405b52d18aba4682962c4df09ba4b1429b52cf8bf61d3a966d06b20d94a6e020929aa597036c02f823b03fe07ec4cb80928f8b1f143a752c98a721444342924aa58f039c020818b25354b162fd867b25554b0e32888349067013434284e28feb20d4419879f0fe94b06067823d01a54afe23f87ab0fe9235633b894711a94af6291852f0de14aee4a98898a573033403383e0a56f165c27152b58d724ace39186f0a4d31544934452191021482958c18b01254abe2ad8638a55b0d5c85d52ab8b2216543a750678312419a954c5b102b14a9e019850720ea0a2426a52a580821444032929b09be137404b867b209a16fc27f5091834e17fc300909106154a8e29c86810dea1dc427152a18082165c93f529f808a0cc4059529d8af2042294dc51100ca025294cc7e10c654a5e1f09295829e054c0115293a0d202fa948c0f703394a3e43080bea51b0f6c17c528b8eea166a944c01701294a1e18f9216a10b156484252858b2e1372941c4dd25031dd4345527f8a2a137293ec5bf09f549ee2d684f8a4f348e426a52778a4602d293ac18b013549be022926ea4e7210c0b6526b81ca49aa938d225012549be19280b2a4db0c7c05950b38a7642ca935c31f214d49a60289088a4cf12ec0738268a4cb24d44a844f18e3e18dc34a859d09e1498e1388022a4c3238c4cf525f8096138a92ec013060d496e33f86870e9d49660f58894a4af) (q (ReplayFast.packedGroup 6 0x1640f080bea5274a4c03d555d88f2156c3f953c1a42a4f02aadc40b21a547b600791ecaab3219c49c8702aaaf006434984fcaaab00fc91b555380ca13f2aa8c65d0d45553e00e81b2aa9b076c0ad863f04d1552e2a380510ace55269e7807ca363159c9e791b0aa8f14244b793cf20e955160da801d0609550e02f82f505da45ac065526d83aa49b2aa0c10303e606baa9fc3292a7b0754059553b87860aa2a9cc323217146de2ac91b6aa6f074c259845aaa6b0bc407383b2aa670cf435f950aaa631a0c33e874eaa5f155c48b890f1272241c30e861903b61674069850106861a54382552d81a60924067552b8a8615a22b0c5670ac215aaa94c4b3095e1cc2801c5450a86400a96ec54125b9242e293890aaa4f0104270552587d60eeaa91c4691129548615d869b8cae1a6a0f1c1e3244d547e2ae806b0d3e13f2a8ec5450ad1546e85482552655546620f8308a3c7180421191e2a8a3152ca285517864e47d246ac6af0d6e2352a8ac99b0fb14c1602e906911f64c1483e53b581b20d5c9da80b7001e004c8d180cea76b0d5c291852924ba4ed2993c53d264d49fe01d853b24fd544e04086d2aa2300b428584d2aa1f47aca86d3a328ad51a601984d2a4cb195c35992652089514647d906900ba514405f859d28d1542e139841f0615542602b84eeaa0f0c540544c91862a3242a82d0732811540e2fe85b3020e1602a80c0d70402263a892c4c70a1e250a164c2ad05620b2489254ff89520eaa2c7c7c90ddd16262c787390b114fde1f493f6879b051482d416f8eba163a0b3c16f079a059a9a3c06d268d53f629d84dca9f7454ca4154f987be0bfaa7bc08b080e0642a7ac9850f0553ce282901aa9e3011c27153dda7ba01eaa77c1850bd5412e82585e0a9db152427654eb803a004c09b52118092484415854e9a1fe0b8aa73c273056153962b7858aa9c7231c1dd5235898e48d2159c657056553860dd9438a9bf4f3c03f54dd80d6155c27d54db8a163952a6cc4cf2009478e8f181b2a9af142c2b254d58a8a159aa69c049026e007415754d18a965142a67c5470ac953360f49226a9972cac59684cf16652ec65d28bb1099e2f220a3c147021153263ab8780a98f18a4a62c4850fe5530e7668edb0ce63bc2a60c3f7027e21aaa5fc33327d952f63059356a9771aa44765279805a49e4a5c54a5825a52920a5c14b028e008aa5cc50b005a01eaa5bc033015152d62a3907ca9670d9c1b583e0a963243c2b450aba0ca41a42a790aa9103220448a54af90aa24442b354ad8e424fb2a01d40302d94cde0199336a957054401154a98d3e1402a53c78b07c152963bc83c8a947053c01154a19d1619cc757549f890211f48c5549d88de4372a4dc79128161edca4cc9331331525e304905aa92b151c0615493807a010c07654918a8e159aa47d1590acd52363ac939aa91721144c9548991b2262aa43c51309f95216019913d09a5520e2a08566a903014403e547f8a6a149c05d947d80260c2aa3dc05127dd51e60248130907b130441e5477a0d241b24a4d063129149560249255026551d69128098a8e700440078158a8e316dc27985eaa8df1abc2a288cea33f1f848cf546d8392510aa35c1db0b3a187aa34c1db0c69519e0358942a8cb51248b6545d8976062ca2e54638b7a13eaa30c547244d517e02e84eea8bb039c135538783724e1aa22c85520d25114053545b82a6052404a5459812a025c1629078a8af025404b82c526e94e4601d9390a8ab1f4c30e5181a30202b2a29c357095e0ebaa28c05d09d9513e020851112fd513635f830aa8971944259826aa893454c2b45447804e01448ee80bf236201ec236813f06ee0ae44c443bf877e04c2a22c001017d510e2948527083e51060d9943f803a0c2aa1ec05709d950ee8ac84d2a87300cc053451d82be06e407b811d10da41a4832851ca86f025404b8149132d49de01d927723d522961f688a4a86b03fc20f81b2a72314f49c854338aba47aaa18c513013250be2e584faa85b0aec172542ba1da0aa237bc7550efd1bbe37785290ded50a6385942785a21a92a12c0772201508e16282f8a84305041f4816910e221cc85f90e10b421ce41dc42cb80460b2c1f048a585ce229424c47a3827e089c0b647a18f421e8c29b541f8d1e1a2c942c04b0a1e4a12a0ec46f0fad506e0078019056150661b881ff01a1505e2828564a82b1304285883ca8271b1492054118eb21e0aa07c79d082950360358557019d502e3c887d6a8131d741f7912aa80f019427d85c5012942f640684830e1e42f2a02c75702d2500e8818780a8031ff49ffc46509294ff638487f2a7f7118c24a53f9827e4fde08b8168a7eb222443853f388c6441e40383f10f02441c24a53f18a36244c2b353ef8a8e159c434907ca7db1ae437953eb8f3e1fc29f0c00f09f9426642b885511ee42649f084d4a7d300c418b80a8a7cf1c8c2ae8718a7cb23fc4b753e38b024c2a45ac04511694f6e9ed82aca7c3015c42588fd00f601f427783f326b1231e45388c6a72b4e5485a48a385c6228c33b52dd80ae4b7401684c1109623f4488807b09da15940ae8643045a029c4bb885726ae23dc3b084d4a7bf037c1008268929b253433b490b8a6a1bc2451c90b11454cd60149334a7bb4f3c2b24179831a05e41f052998ab24a62949d2931091) (ReplayFast.packedGroup 6 0x62cb46568f81be0d7c0ff80caad1b022404d568b8a8a150c81356898a8a150472256878a0a4032901c17d24055a161c79542ad0715042a18e3e82a7037c3918152ad0300ccb1bd3c30acd0d6e314862f0bc9022606e940d06be263c2ab805f05ea0d6c04484fd09f6055482c435b85ea0374a06835f06b6263c2ab84c72736017c4bf963f0a021a4cb1b4f7d8a0a3df2b3fc9431ca1519e72394671c7958a62919628acfb1524a1e561fac3e5762b3dc5432cf317c4467567787864844155815b05ae01fab3ac15f266a001c08d567385de591a4b4c55b00be03744b4419f8be2077c0cf56718d7e0d5c184566f8d7e0d5ca8c566d8a8a3cd2b35c14f029251e291cc50b00920aac15882d7003a51e409c815b0b0601fc91c9510acd3190c3239028accf14142b356658a0a520ab31c2f30125598607f81cd00920f0c09c565f8c024ba2b2ec05f01b6472ab2dc2b1086a1bd2a95c6432a5545668ac856a90c71afc4315659803a06b2b2bc5272cab14d437a56538a06250aa73c0490786539ab28d449014d593e2d4874eac9b156c10080d0ac97005401082a8ac93156c0695647877a0aaab22c5230a5e1bd2b21c3e12572019c07e852b004559063a187490d1d4f9eb1f8500a57345ac95c415386c6157435c93e723061c6c1d683af01a2054c242840120b158fe0aa83e0ac7b114c0d2845aac771f249f556398d7e0c2ca8b9306a45b1534916563780be265c04494a2ac6b1f4c5f0563380661414b18d61f290558be1e182aa82ef039c0bb554381b6550a947c54b251d424629a9090a4c31d6493055cfa226573aae2c7652b89570e3ad95c2a26b151c89a48ef900e23ba93cc50b24f150c6032943092e717c44b9540587ee50129fcc3e927f14fce3a993f2a80f144ca034efd87d63bf2823c75b208d58b63aa87828a3b00a428e562b8812508a9f3c36327cd58061959600ab530facad455a388ca568a936c0e524d9517e2a5945eab2b11acaca55258eb25492a85c3232a1552a62aa94a8a8230faca08540f88d6503aa0cc55d2831169e2fc85a6a707012c9c15221a4421352a8bc6bf2a2d53f602394fca9e314eca7842858d8e0a12a52c3fd294958a629786f2ac4f1354b12d15929212f9e3a783c505612e8e5f28ba3100e2f9ab11d61f0acd588607384af0765587e8ac84d4ac3b11d41b9561b8d7e1bca431c41f287e06b241dd12f0c39071603285132192131c01e80ff00460b0c0e243bf9076218a0c3c187077d4c7e3bb86889287131c4a141c5807a03fc8e5817d038a039c04c813107f64c7c17c561986b2546288ad1150e29585e01e84c701fe555c01156158cba4132b09c513219154ee024953aac2305c4a3c560f898225dab06c343217145960239164ac17144492554b980ae52e2b04c5410a125422b03c31326f1422e0e4908a82ef581c04a8177012d581e031806120ce265c04d560383f2580ab02c31d08320d5418256038bfa07240d756018d7e106418451cb807a472a837c03f20dd57fe35f90bb08f6545aafec349213d57ee9ba8098a23b017c06d911caa1b55041f0527780be00ec05a92770a465432440d5d911024e5aafcc97d11b957de2a98536abeb00ec18f80e3016557ce0d7852d019957c62a688d0abdf483403f498980f611b415c813f131157b60928022abb3150caec55eb80a24d0aaf4c84713161eda8ebc4c923ad579ea4f8212a72f06e49cb55e5867e1bd29a2c1b9268949ee01582db2a9149462a985ad24f6494431b55e380d64492af0c6290fe14ade02592b6abbf1afc18348338a7220caaeec0410a221372aedc30f060d57663218564abaf16b42f1533b8d7e4cea9cdc05f01ba460a9a5c1e5269549860a0939b124e169238ec46b0f3a104c93087d68e2f1c7429787169dfb56a477e948cabab03fc0d65263898e01bc93155d38d1e14e434555d189b2166aae7c7f321be11e422b541386b2504aae6c7970f6d572e3b183b8ab9306f475355c78c160f32ae2c11929c9570e36787b4ab831d54adfc3f50f0156f61fb94c8ab770fd43c255b9a17e262aadbc14102d156d646c90c4ab67236446055b18ea61e02ad7c2b905c556b63af83b6ab571d7c1dc48ef87e21d4c3cb849511de1ed2ad4c759076d569e3cb8414ab4b120c3f955a38ffa56863c887d8ab3f1e043db959d926625eaaacc5512ab1441e3a99106ab37465c417559985ae140c04c5373a6e62442acbc3c303b156563ce87d8a6d3009c028936900f952fe39194beab270fec3bb82a107914d9e41d9366ab23016402d886aa60b152c982558f8e4e1f24379558d909a01e24e0c9c10045515e2409456a25b00f4896558b85a20dcaac4c769228950ce1b69432ab0f07740dd80c310c2215443f80a70006066aac2c03f077a0bcc154548780ca521aac1c63f0c71560601d80e12a7955fe1bf83ed07014c960189324aafb0c3c8d6557b87c2481420c8304aaf30b6c1888384a86b0734a1a557792f61e0aabac5b10d420f8225bc1cb096d53361a191d48a9f153ca6648bd917a0dfaab9c329017555c69e7856aaadf1c2c396554980ae1424aa4896eaadb1d8c4204183807e060aa97c06b122e54bc49c851f0dfd55ae2a9927aaab3556483e556981ce49d2ab3c529061555962998022aac70d5c0655561a7a6158a9dac31f2769519e2639466aabf)))) (q (q (ReplayFast.packedGroup 6 0x5aceb5982aeaa1f011419d950ead67007409c550f83ae0f0ca51c13925c70074158410f821e20da73cc65725c61a62107ce91041e184475793f11d15399e4a98980841f3a0cb5b8eaf0c22528c75886af041e155c733420f8c22528ca87806701e63abcb5b83431d625354489884d122e244447a802d09aa19a410785450d5e24e438086952d6603342808155005a135433494e7064639c40af807f05ae0aac1de9204841f00b41074e67805a535448888f509aa19a4489884d121e1514297855b0982539ca858e6702be52e473c56b38c225adca518eb129aa00b448888f509aa19a4489884d29ce39c40af94b91d3d543ea5196b700ce03cc308940d2a1e244448988f5109a00b426a86692d66083e191820ead67033c2979538aa1f25bca6a8ea0a947019c70254a1814659eaa19c93512a245a29d1d6611cf94b464a789790f05256ea5084d492ab248c4aa4937814617c449b861a83cf147c94840678c22256c752806703cd4706b528562a3431abc4af406780ce4684a1980d5099a1a3496851a1a34247040c7817b2409468603380d5099a4684346943325a31cb45e991eb8ce63dba8d0c05f01aa00ec04982f305d647041b483e1064a09cc05b85230a4a528c8d051c1a3d614bc8e951a58ce65aca7e6c10300453f2e87e878092bf00e43398313244112362a085431f99019e0338fd4891719cc7cd42118e5a2f4a033c0d500ce0844246848b0122543c5d4855d0e59123629f91c111e1122e10882d700be035401d80950ace245c8bc895f0a46157405b872d06020c3c58d8bdb06fe0e1411882bf091a122c2478bcb0b9a17642e08bb517ba2f04ade81412759257e2b3891111ea425c48b917905ae035402f93a3234247ac1a1837f1f6200ec18780b70a4a5b040a7895e842347a402f80d50076024c2ed8067042215743968bcb0d2f190c811421180be035401d809302f6063c90291ea80cf08448d28567122223d484b80671f61079e752895b0c22079a2cfd4d52bb240f2275c5450a82408211bd5d9206d079e0f388f71226159c2a0900e8423156c8f582110076035402f96b483cf079c7c680d50076468429180b7061e017c065834325a2156c29f823705ae3f842b38fcb06fd08de396803b01aa13aa0f3cf8d03ce406a033c0d50ab6084403396c083cf50cc7f0872d0a8200ec06a8071099a1304b338ba9121e246444b823709d60c040488bdb16365b0c3468bd31f7a40dc82080390cea190c34b84d3179617642e08bdd17820fdc3c1859f12f2260c86e884303ce05aab61c9070a82076c17982eb0bea3d8481b90412cf2190c2f886fb8df618724e3c1d7016513ae5d4805f0126176c5e584d18c8640da11bc5412cce245c8bc805f0076035448884cd0ab6084403391eb068608dc3468bd309a20b5c16282f908120fec1bf838317ba2e1c247828d1df91346266868d17a627244e384c1012608d45af818f0b92175416882cb17822ed45ed80f509a213ac7de8281001908de038827d2d82024c11a8b5f0bb6177c15a8bcb17ba191c1fa82e521fa1e1211ad375012505ce01e817301fa04ca0f3c48b03ce08d40898236ad830bcc17583e09cdf07340d94e679cde59e47334e9d82920f8273cce9d2cf239e2b5cc2732d715afe84b854111ee244cb3356bd804603f490256bb82e603f40ac569d819e14ac297855b00460c34065814f2d395ae6191953aad6f0c8c8d656b581260d949ba53f1a12e00e4339831311ee4fc491056b38d5e4882b58c62f105d510e01f82f328855abe00e82a8a9cf0c8ca7356ad86e244e20d4c557131a0db41399139029e06a24adc5130aae256a948c1b925215aae035850b0a0659fca958e24ad5318f42e28638a75f028c2f884c1275d5a9e2478645046951fe139947ead4b51bc4875583877a0aa2381c6af12222594a8e87030f9e560aa3fc41f06460c12a21c3c10551234605188d08c37077c2f8861a8a43028c2f88521272d4726194841f039e510ca3f91c901755a8e46d883891a317c446856a181fe0734a3c5679814659e2b4dc41f08ad5a6633983130da549deb4c96068c235a6c2ab855b0aba1cb428184c10a1614147be8e411d3e406c80a901d00be035401d92770c86547404a8bcb138e06dc487891902b61714a378897046618445e042c9864a011413991ad05921974b0a949f8d121ddc15441a986da462c8da81a9293e085ab4dc5032d3601ac27e869509f61674285895b1c0a389472a8e332cfe250c2d885430c8654ac4888917121e453c49c89072d4238bc18986732c0e1b4c72b851f06da186c0ed9138ad4301ac2638325008a09cc8d680231cae1abc38083432d3f5a7c89c495b80d613ec2ce950f1d5e3a0c748939d1d5a54ac2a186431222245c487914f1272241cb5094a11d160c4cb0386d31d62147c1b6895b0c355a869ce8ead0a8601ac27d85b109fa1a544c6832304e646b475886af0e020d0c8da969f860a5a7623e81a9042d5a6e281850b0a0a390474f950f80be035401d950e9a8f35542dc8d46aa27544ca9556998e0224244ac4f3990f25a640df8f38ad3321e477b5365854e4d9297bc01125ed4bee17783c10555083e02792fb23d9019e033820ea3df082c8f79056ad2b0f0c0e99694ad2f131c28b89baad2b12bc22d56938a4e14d43795691a7364074b46c51301be) (ReplayFast.packedGroup 6 0x48e4782459f85ae4b84799448d81520da642a89112da108de03380a501e613343968517175108460ce8067014a03cc8bd86f920364b94725419d80be08dc06d818b0b3e25340ce85570a2613f470d809b22e65854396848b1b9906764a6859f046e036c0ce8369099a1a34245821086d34c4c11b419d929a167c11b80670316017c06d895d262600fc04982eb262e123404f84c122d6464c065852b06863f3c7f18fdd0d5e09cc1b492050046590c07a81031e2e3d242f8967b037a1844486890f12ca220c2b192230c1a06724a6cfe10b3f08dc0c580db00be019c019859f062a25aca83885b10aa45e448894830ace14fc067834306fe0b5c04d80930a2600fc7d4459f846e036c2cf8513281a0db43968ba88b3f167c0338237262613ac9cc459f80ce08dc98984eb0316036c10f805f00e200cc13e803f01261cb41808b1b0ace2f6c488885511ea029ca3484d502261d8432b894d02cd08de033859f1fae25ac7cb8067046e167c9ce8fd7130e155c289805f09f616c401f897f0e5a555c7ba8c271222159caec85451fbd261e9ce80a5035225ac019848b1f32587c7b4483da78e57622cfc237273a019c019859f062a25aca83883d10b621543379179122253542b3856b1922150c81c87b10c7e155c289805f09f616c49ce84fd130e3ee47c5803f0c8e40ec78882d72d82022c1c2845d0fc608c4a4d8c289e23144c27e86a1286202649ba84a10fc620ba2cfd27700ce08dc9ce85130aae017c0198ce91222215499280a70b3e3dc48b681bb1e22585c7a1459f846e4e7493b85570a26017c27d85b10b3d33a6a6a85670a8640f22cfc03f12fe019c2ab872d2aae3e3461389110b3d309e01f803310aa23d405480a709aa0c3c33482ad2d82022c613822b044236b423b8ce8a4ef08dc033939d24ee40dc2a19399a732159a93bc067046e4e7405281a8846f08dc7ea5021861e394e8d68f9a9c8b19a441e423780ce00cc11b950710aa2444a41900c846f019c01982371c8a3dfc81094d51222215447a932522da13547d58f230cd2539a722c23709d6019c72292771ca54ebea419399922221549928fb29ca7019c019872d2c66520c334891110aa4c94054830f1f7a2b2402f803f04e60ab401182eb05e6394a93bc067046e13ac72280330e5a58cca4186691222215499280a9061e3ef402f803f04e60ab404782eb05e627240118e539ec2040cabd4e45813e58cc90d8e530cd2539c72251b58c8e15aa11bc55d00ce029493b836d236a1b140198f6104164e640548855122208dc7c65399861e546293bc06720365adc729c541013e520c90d8911037621549928f709c8b06ec0de8f049c7f190c8ab4e2d814617c4af84e29808a54f270dc03f223924162a6967891a3156c10080d2838f542c20f81c90a6a06c2033c0671d4a2414281850b038e234401d8e3291a3447471941c7adc21414285850301ae1304b71800f007601140e393d92a02536c70d8557281a13f41a1869511a2394c71686af24ed386e71f8e451c364ebc71451a18d5e1c02468ce4d1c3a1abc468490580ce3a948d080d72dc24e64af996e3001e01140e393d9120a1abc7ec49059fa6150c26089051f2e23cc84b55f3a7325b8406b84c127e25b8c0078045038e4f64af985430ace243c7da86af2cf23cfaaf9d3f11f5d4e667f080d72dc6003c022804327b240dc0e3854301ae159c488891310fe23d442695111f663ca47ac82db210217c407b807f201e044c9cc898e838f003c00880d703ea071caf956dfa5ca408289fc651227d5b761e08134a5cb00b4aa4896f05b64b928d0c0671d4a468471880672dba3a92b44c68d17a554062a285432d125404729553d867654f28d0d6df2dba5b84b71804523415b8e06b953ea34339348d08e2aadc3035c8b9800f2a7d5b7e72a96dd81ae00eca9f56db81b645cab6cc20106da44e2b6ac1d3078604d2a87c057005a543c03e4955a9ca25548b4550fa87a13bca5c81412a1d598e28087130c6d257601f81892cc51b5e26a895d0dad213e4278238aa130074a3c54d38d5e152446746118d5e152446945a788f21fca164c07b00fa056c16b94d2841f164c2d3406780ce1844164820ea18315147f149059fa659e47a345f78bee24120b1c91111ea425c7ca802d122223d426a8913109a243c47d80572a1252e403e91690576058c86042c985923f52b69c6a10a014b9602b8541005a2444487891311ea23ec426951109aa5424972807c85930b247c156cf81fe085a2d3c1010b4d5b0e33496c285930b2481593f11f611d0644a85710e81543e82d892d22d14ede9db828ea3a70b6c7de45f3a97201fc16d8faa8593392426696d5242617cc4b794d52bb2159c80890270a7e0b222f9c911121e244c47a884d2da65b3c2f9518d8a52474a2f9c02d11ea135433586692a221d842c184c12a1e46348e482d700fa0014a3785f31ded5b4e016891111ea135433495110b065b4ca878f34adaf09d433356d59c92484cb6a96d0ad3f4814b4f56d5805a244447a84d50cd254442c18913109a0cecb3b8f292da7244447a8913109a5b3e01684d50cd25b3ab68d4d520815b3e0af96c300fd5b362a080572a1201f416c8e78ad9701acb6356c98ade4d74a7242c980d60b24b63c5ad0a015b1635786d4ad870b5c8c6c045064a4632b5ac7e70f5d)) (q (ReplayFast.packedGroup 6 0x3d0a8e6c5032363039c1789274a35b46c48d68ee4a3633e6c07384bb05e23b9481e830f075246c41aa835320cd46c607382f109760ea492780192b0a19449338481244946b681e83171f61468618b8e2e83f307e40e4841f23c1464e2aa883510621e2c3f19173a68e13ecaba84fca13b427413550c1a68e250a84ec14904cd426619796949f373b947cd9099062e38bc2859020a1333e6c0198ee506ea02a442d9167213242742858e5726f238ba84ec03312d6262284cc0330152215c47b8725207a140c28585051c5e39049d586510aaa160c1ac86c50e321c6c35087e302f2178c2f585b1294d40f6019903181523eae42a891129213e6e772827d1f563e6c72490218a8e52447dec90f122641a442694469f573b94a09827d00660dd44c48f9b8a1639224c4c0a910ae213442990690a8e388472b805123ba02fc4c4807c9f3325ac7664f918a1638227bfd4d51dd13dc6b2f81b49ed350ec2b34f65a0ce49c27a9c32f07653d0e18e83ae842300cc1084f2386360eaa788c06b09f5394e1e196a09c870c348ef91fa9c6706f40534e2d8d5e4f12713c545291d38862a296369c2f0b6caf7932499d303f409c495d80be036c4ae9314992317f48f74c2785ae0ed41554bdb8ca220c24c3c4b3039209924bfd13926e20c124bac0fd2d9d2596888858a821f043c03d493780924732467c5f522711b36265827500451ade32593cc8bdf24cc82f41a98d6e17bc467419d83764d8a0b1c5af28e5019e0b1850b033a019c71941a18d5e027c054885b10a6215449c946f122206a2033c19d02c6140c260805f0d9a06842ab939d09fa1a5403380db232650340fa83431fc23f747f18f490d5e38b2033c06702c60674366850303423f844a6893710aa2444a958f74926f155c02f854309f616742608fe31eea1abc321916d126e3c5cb0b8f48929b4e747ee46cd80be06740338fe103425b6c366939d1fba00cc7ba80a9121b215446ac9112a551b3618783171ca5122e3b78690833b019c0b185050a16140c0ce848b1c9106a60d4951c891700cc70d80db0316026c16b848b281a0d0c84f8fbd062a17de84e950689170b5c06d805f0066406c18a950710b6459c8bc837f0686033c2ae8fa92c0e40720cec06702c600cc0ce950710aa244424596ab0bed181e2a291a08bef122c0b1848d8a0a142c720448b80ce06740d08f83273a00cca83836990aa2444a9590228353181c37f40f981f203dc2fb41a1ad0e058a0cec1630a1639540d0806702c61414281805f033a0c3c188901b0aae4e7427d85b10aae555c7de95852d3e26320cec067006602a442a8911033a53cc0b141a182c6141428580670066029472a81a1061e0c441b4939d03523ef21b4d1ad1f55068605488551222406c0ced39d206e54ac7c6416380ce06840b18fe106d2430403381a102c63f840ce80330ace244442a88f5249a13542458669091a17cc0de8f4886d325ac81083688a3325ac04f84c10a8225c4b1994830cde14643668911121e244ca3488d311f621342b8838286d3157401996810b3e02a42a18855122215ac31f8fcf06d23f720cec19d034238ca454c5452d01167e9e194828a3323cc47c88fb10a2582483a94b907e60a249ac44eba2d644e20b1c067033a068405280f302c6430403381a11fc225ac01985671222215447a80a709aa19a427581bf1ee913ae7cd848da9ce3c5a1c1d5472c1252e41f982bb02260b8c2c58923115108462a0909882c745ec7f086f912d608447138f691f2a25bc2a08162842355f401980a910aa2444a418fce8343019c0d080332a0e2154488856b0ace520ca6a8211205a18fc2a1853f201a408c1b4c06b09d5084603381a10066541c42a891129aa067405280f3205a00cca8388551222520c8bd900c8343019c0ce821106d206842cf848c83430e0c0358e5523a62434187836d0d8a44e446895190612076c81b8f61081e150c2f8856723622444003887f03410e0e28c8e5486d308440ce80670706253446a8033091a0da405396d1061e244448988f5109a00cc26a866928d2160cb3b85f31e6606f47b04369929a0da2246c033091923560198e5b29aa244442a88f5014e135433488d4929b55f4486c55700d600cc054968110aa150c488856b0c7e40dc275c2010b5a598c46843838422019c0ce838309d6087c01985671222244c42a88f5109a02a4053946909aa0c3c2c1866911aa5b7c48696771e4606f42f98f52921b159c48888f528d200cc26a876110aa029c489884d121e23ecaa3967d29720b7c0a0811302d22474a7248d5a9ce385c0de8e210be707d40e3438380ce067472a957d0df209f401980a9290a214c42b88fb109a23dc26a87612d9a406a108c067033a00cc05280f304220e0c8bd848d0b3f0c447d9438387064c949d78faa8a333ef496d901a8707216c42b885522f2213448894830ad6390c7bf8fab0be608c4abc423787f20f82108c067006606741088237014a03cca06848d061e263c0ed855700d61cb472a838310ae215442688f7122251a426a94d519d2159c2c186691f22082c28c96771eca25d4b36438397520d0c13e8033014e40c42a294d51222245c47a9179127251a426a86690ec20e0c2e4850117821a5416886a50ade1c0432a88d48707160c0db83431636044c2cf8b5f07060b1417f83fb0456) (q (ReplayFast.packedGroup 6 0x50d470f44b580d60ba4350922e8423192c94c405580aa0844a0a866911520bf4a09831b1f1e12d4a738f34842300cc054885512220dd44548211282a25ac17e8fbf23d63ea48da95d90aaa3f047dc87250a331f841c1c359237d01561c18054896b00cc0df815f22da4cdc42b8669109a21bc03f8c272ce90e0e4c48c25061e09cc92086c72826346c1ba86cb096a51fc674830f1e6a14641c18f63037e03dc80e885320ca25fa674c273099a0124a7383c32d7219a485882e905de4cdcabd81b719d13096a0989891a3625ac8108033184a34e268dc2fd282600cc7c794d528fe244479d885511ea493426a81bd0cd2539c781498985fa0d0ca3d8989068651eca0983571a3634e675d93731efd346e1ab9413068651ec0198c25a9ce19a426a88f712263dfa4c4c3571d8d01566128d1b017a262418783751a72546420f85350d8a0c1402a801d266e06dc0d94d39931225ac7cd933703763cfa02ac0551a71346e4c480331f320ec4a484c2592d60d0ca3d83571d9926264b5896585fa3dba4a8d4350a6a5462461c35722711a6e4ca87d8896b02f41ba8054893351fc79c4383a49a45b4461405592d600cc260927529aa2444487891310aa23d447d884d249a1354269866f0ae20e0c019809f098249d4a6a8911122e243c489885511ea24e4426924d22da135426981bb0cde15c425a805512ca126225ac07d00f605742c5891b222203ec24c82b7106d12662a286af12a222c434d86070dfe11bc1a643b18a8e2444487891310aa41a4426924d244e088499c43ad8bfa192c88d43518f9e47f4400880317990bf64c480df05fa140c911835100be5a3c06581fb132e55a21a8c98901be488ca06848d05fb262406f82fd00be4c3c1a8898901be0bf402f9223019607ecb4789970976037c8f7435186a2262406f82fd00be488c06581f503b64e6c98b8dcd006641bc91084d5207e3d9c47995430be2419490192df1e6d0d464c480df05fa017c91180cb03f65a3c9cd86cb061e265c1d683a909761ca217ec989262a037c1b182fd09761c947a142fda62a504c4c48dcd262a4dc406f8363281a133428b921524021be405e821f06ea1b2c019868d20de13546a08d7111f221740568351096a0ec46d582fd080e0fec204846107c630946c28dcf09321d6408890e286a30dd41cc839d1a360d446d553159312037c911964d281a23c498a968086a3118415c83ed06a252ec24c44b5896a45aa910c6af20de488298ad3151312037c911830f04e6490497796050a5e0ba417792b8a62b262406f9223281a37341878317006638bc7d48fc109664f14aa4522386ae26226fbc31d060d37363fb89890d9613346e685030a0a4c5402f931727365a349b696912d1e1ca480a868d244637da98ac50b0a0a491c7204dcd931200cc98a8dcd262e4e6cb4688f12c6d373698a8dcd282622a44c4937906be40e26e6d3151312037c0198dcd06c65034b2693cd282a4de43398fb89b9b1b2c266868d262a22a43fb87291a7237349cc8516a62b1fdc4c486cb061e4c549cd872927b3037ca295315861e1fdc4c480df0d9613349238517262a2ea29e6d6832c6d4c5698a8728a78b0b5c1d453af865e59ca1afc0df2c9a0d7c32693d900d2156c9d753c387ea53a29d7c179257212d49ef43ad861e037c1ab83aca733491c4c453798a865a02977c0df25dd4dc61879315a352006490b52ef895e0d5c1d4506f8ce63f027cdc6731f6134e63398fbe9197115c4658450931334e4a0989889c5b1a7c1424d5986b20c741d54bd3863a485a4c4d2ef1312140c36584cd0a0a142c3468d5924462f4c7204d59a5de00cc77280a910aa24442a386cb099a1a344c4850b0a063e6c6ac86731c922f4e073818b16e6026c1cc8bd29ab338bc7e0939d013a3ee269ccd591312140c282850b1a72395c837901c9a734bbc0198e2d0cd215144c4850b1ab24bbc7cd86cb00660c6c93b87291cb202a442d885522ce2444b628569101212bc69c4d59863a4bbc7cd86cb262a1ca436584cd0d1a35643398e2f01ce2dd29acc01926b137de3e987f31bed4bbe18b830f13124bbc28585030a0a504c9b8506f80ca41ba9b8ce2f1f52485c0c580e700ca4d660098094a5df12bc18b830f13123e6c365872925de54d472493158a162622977c6cb0e523f047df85050a163ea471780e7273a0ebc7dc83550fa61fcc5f052e580ca13fa837c0e720dd4b861a1947ea5b710d4185527785e255524c4d27725b63e6c01994131dca0cbc257827d06ea1b2c394953513114b6e77292771f36504c257830f04fa1b2c81087292a6a3922368c6af0da14a4e0289292a4ef25ac7d85275813e493eb5294d4a47f007400981389097212c4309446a463151ca488869018547be18e83a8a3a70c6c18551cd88f658428d6c32f2c5d3d4e2578f529f373e6c8d691cd062e140c073818b01360bc47d851cda35a3e6c8e6850301ce12ec0198651031609ac933809b036e076c16b82f1015a214c8349231273a48fc8e9867323dd48c60ed92230a0a47bc7d452238ce647ee2828fa8a3df151c97780bea3a73c3c7dc897324623d028e6d1ad1f36039c25d86cb099a4734a6191d30e4a00cc779933d12c219440c5885d04d606dc05651d38d9613347cd91ad239a530c34691d30a06039c0c5809b070e2dca8e9c0e70976) (ReplayFast.packedGroup 6 0x2260448fb092d31454a1b4521a6ea02521c3c5030cd2492a044d39b1efa408404482f512d223c417686af00be037486c8e711d3e130c29085f5070e032a86cc6af00be037401890d9019e148cb1b85030152492c42d866927ad436606e8387870e0e3c5ba50218082017c06e8515012d3df60568f7d0a8a3a1674b8f1d1ef240847ff4ca9995231241458c7c94af295c1458a629cd73c2473580351d093c26018802f1e110206040933c938f0cd44e340ada76a02b2290cead1d06148473e50b58a0a407281fceaf1c4f389c84b4fa9807246927bec55b20f53d861ab92f09e63147c30e40ad815a3a92797d59308a534e622d963d03b102b60568f7d1a7138fe1ab91ee815b02b4257833701ba0d5c1d79685075113460c5865124cd067e0aa8500815b02b47be8147099a017c06e907b06ae148c297855b0196490481f830f1e620c2400e801304ee09ec20784d105ea024471f90171f523cbc81b85f52bb2067c7b04fa986ae0c3c1848147061e3e34797cfa90de938fe06e805f1efa0d5c83d852f0ab6032c81f830f1e62004c13b84d105ea0c242078f830ab638fc79785f52bb23be40cfc911037621fc0cf44d1861e0c2423e80930292134281fd07b0a7e3df4b4050178d1e1ddc3ba94ea9f5310d421d81309e6341ec1ab91a2815b3ea40564f05802637da056c357015938fe29f94af22d902b67dc805f01ba44b4067855b0a5e14fc065940d1efa051c056830f060e0c24009847d28b61346a8c8216815b38fc7c68033037e02b442a8911202e1344a0b4e3f9e0a38fc7985017abb2405a7dcc05f01ba032c19096712bbe11f400994369efb140c02f80dd225a3ee41ab80cf281a14fc2ad85051efa3c8480a90218c8651927e0c28b12d93efea2480a89f73140c7d4d56905da0bd402f80dd22d6558a7ccc1d3078611420b9c3c302e5387671181bb1c3905ce02481729eff0194b094ce9a77606ca4bbc449026d20fe1aa82e985de0ba41f0417389aa134c334858329450586772903d1dca34e40b9816084ff51b467486f082c33c9c1ba81470a8e05844bb8e4882c30c3c0198161036e06f413f8f5709a6044c41f929292ef00cca488911121e215483480a712ee3d9e7c18b19837e3c9a4bbc03310aa029c0db88f509a6039c7938113095e062c1308b1903b6144c9d4900c90971504a0b4161806613040b0483f83b6218a15bc35326e9058699b8977014e215c42688530ec2027c02893692672043c144816084ff014401984c1013e23e447a885110964ce4a40827f021a20fa0b0c161056d33a635f8ce89ec7191c80f4f4380ca144c04c91450bd505ce0b9903d1dc93cd61f9805123ba02fc15c8f349e83391c3208e4e9e6f12bc1354eef8c9a575a451c3370b1d19662a28eee87330e641c78306856f0adc32c88a29e6b04fc23690d89d9b09dc186491d923a05a275ec5930b0133a620f86f30f9658e2469c1bb1eb105ce4698ee502e600cc67481b7039a029c7ab8853267e42ac8068e25a73a408a674c03319d200cc0dd8f571c4a23cc47b906912265764a67902304464ea4722d39d2019389607f803d09a6160c9a04d39828e40aa0b9cee511a605cc69c8f829c3f0d54b004d398a8e00f4187803303a6039c0be84af04c209ac0ed863f299e244448788f520d2134c061858306864cec0994173807a0c3c0a380331f1a074c073817d095e34e4135863f299e244447a84d30b0605cc0998997003a581269cc0e702fa12bc13083a903b634e268dd15909a9234e4698ee51a3639242a380330762535c6e7c223045a4a4a469c30f0066373c13e83c311a63b1c71285471096215447a80a709aa06dc334923891a739141e1830f028e074cb4a84af08a2387c46987a51c1248e436e953107660ebc08082e92399391618780a501d63b94469c1d3078600cc722866909aa23e44288e490066234c16b94809c8b0124158801d030251e270fc27d061e00cc72a8ef12472151c33493b31095373e0198ee52c4e3ec41448e490066552a6e6d06923b935c62a885f103d251526a0c1e5275124b6a2f94d1275241b415f9045125a571a4b2c4790e350d761ae8d70828f1334365805512ca0cbc0a38d4092cb01546a0939b12ca00cc4b58e211f7d35066a0805512ca391493b4dab839a42d26a0c965006625ac8188ecc92cb015436584cd061e25940a38d409b0b156c10580cc828f03740a34d4180aa259406e8317061e0bf483d924506ae14fc2979519013e3dbc7d48f410376486a0a3c2f12d720bc401f927704e65814ac282a9078a1a243a684cb0cbe49c491280232a16051a4b2c9651a8236146d5805524ee19a401996269b570154019941324ee19a426a933711ee06fc48994d51d7936164b2805505fa00cc76392770cd2589a6b8c36107c1350602a8965184f0bc4b5c4965862e309c4b28ecd1e1e06fc68d4965862e259269cc3432461309e18b82fd1d9a3dbc6138d1b806633a67d580a6984f0c5c18781b703763b2c79f8951083e0d0caea81db2461309620f9519060a14d4aa7498982824d5a4bfc1bf1e19234e01991ad078654ec334801d09aa51e447c815b10a24ce2454d47f1df1015602a88d3115200cc71094131cad234e02a896b1c5d22a617e80330982468404f8e252826395c35785450ace244442a88d3014e45b42f681bb1c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x42ca91cc13f2a4653d2919c8250f1948c64038efca45f08949fd522b876e231c172522387d2045c1dd52218cae50ca90fd6290e35483602483c305612e863fc8ba08d770d445e846678d76199a901c5d328c5068e0a781a3024e4a72900d38b2c1547de067848101992c667c18b191d49189e3ce84128c43189c3108536a3df1a1402682ac9f9b00fc15683fb2d8248947e651eb83a24cb20a8c57d02a204228eec031206147369f29608a38f01ac2ab84fca37f075499551af8a8e47728d6d56d10e546960ea9326a347142ca6a886924d1468616d909ea30b0fa498d516b8112019a8acc0e10a76075490f51359222243c42a9069226903462ae9057235e034284dc50527e141d628593f0a0cf02dc29491f69edf14247b7503f8a124cd280bc0f123f13eae2cb94fc9e232444a22890e9e0714140b04dcf8a8e009c28483b11f5615946e7924c9d17471c0da4e7d866a4592737c50b02c1394642a88f510a24a9a486c1bb121a493271ac99b1256168a70ac3630aba1ae439187189c03073409c49758ebe57324adc3cb082501562a48055201922b618b93e9113b227499e43578b2e598202acea500aa01ac8928e0100d602244a18503028e38da02ac0550df20d5c45680891c0a25d44878ead12b63854749495b922223d40c98e972a22256c2c193a29c2b1abc26089051cf9256e365850b005a256a1abc6f9115a02247008e15122221541ab4e15aa563942700c91f1fed296e3218ffe800b0014005946e92eb54aca6a850b1d290d5e52d808906ae25d252dc0331c6d25d605480a7061e254470e491f8a16051a456c04b00d6155c26388ac91ab03fc2118e6e915b165c28784e109fa555c85090a300460f6c4ba913880ab01542a4900c80ab22b402a8549011238440448e030a1e02248b68855122254aca3348ad80d6015489288ad00aa39b42ab850f0df2555c46a951d1222215492690671e7123563218f24915b0154752806b22da2154488952b224a408a331c6630d4901562a4808900aa22b47008e0f1c6a45b40358855122254aca6a96531c7122b60448e1501123904044806b1c0a051c8b6850310aa2354b3f405580aa3c7402a85491fda01542a28e970aae45b442a89110ace54ac2818fff0b5a3c4202ac0890a16015475248a9909a0b222a4cf8301f703ec78243018602554434982ac81f74ed402b88a90a92142407d8ea5004e159c488891310aa2134926807b036e06ec0ad91851ead1bee18b8e2081f703ec7fb45f183763d2a164c0270786012402b907500f60b5c0ad909b2a7503ee9da802d0a0e22a408583750be21b2c07d8f0321b24b7418c88f5115a544426a891f11ca1d8433b873f0b1503ee2f882c901f517c61648507011217c478180551f6517c61648507207d03ee283854901123a2ca4780fa82bb09ec80b40fb805a141c26680570216152426184e52a2213543b08567121e244c47d8907109a5824b3e94b900fa15bca72815d05020a2448d93570c8603ec48285f103be1bea07dc10b01f620dc28b832114b5271e02189c6a07f40fc74442c9865e3a94283805725ba23d41e1802d09aa134c0b986690b0606dc164920d2871436601685070152215496e4f6f80ae25bc9e793349e1f160ca7e48a9a76a22a2717c9111226215447a884d249a544408994b8915302244548e2f22d63812717ce83115338bc0448f831c9214249e5897103760d5c4544f03813e141401c84c300ae4f2c96e885511ea02a4953951109aa21244268675050623ec48988372cfa57640a1c14326ad38be78180891c5e3a2c2848f6f27963c3a781cf0522b24364741830f0056015c261809f062e3e347818f612cde09b479d81bd01ee4d9a86cd1591d06142401590d8a2b300ac8ac916b061e142418b93cb1e6659bc77c81bb12e145668ac916b8a12015ca6a8913109a4cd473851598a1243662a49636a0f7136c270852924b9419e1ab831d083e0c127dcc6bf26013df69ae85869e0b022472448838a124f2a06ec0ff1cdd022604482f101ba0c6c97740dd811200fc02f80dd06ae09ccb4e483d8082145488e40ad883e4082044c0dd00be022478280ac83f7220c9cb40ad811207ec04480dd00be01041ab969d04f614547dc4089811202b49cd900681134ed40448f7d1079408619096709f7341ec291835709be13747dc92809f4706ec48680a69efb00f402f80dd2d1e05f48e592032456265caa192cb07165aec2e08268907b022402f80dd107a3c1628a912c907b02b474b808900be03741ab80cb007a5a7413b8f0520f6156c056912d0a063ffc7bc8fa31e9a00c40dd883c9e0b03749bb40898112017c06e907b06ae14bcaa18f0525613a160ed92329277010428a817683f70374a278041098a017cb47939b06ae032caa181fb03ea024c833827700460b54084874d0d4502269da80889107186c441893a92d3191c2b44089811202b406e896906ae49147f690d9203525a64b4830f015a017c06e854906ae033c065852f0ab64084742496981123df44b483571d5e436628a8fb892d302247be835700be037406580cf0a5e14b429180410a2a137ca1b84dd041211f4242859120563ce40ec938b16421bac3d745218082145429040899efa02241878968a0431454020943708fa0c224b4c0dd0082017c83d83570a5e032c184847d12d1) (ReplayFast.packedGroup 6 0x5aae4be95baad4b2cb43ab8b388197017c06556a1aa9e3a9ab4fcb3b167a1fe459c569d86ee2c7ab4ac7570eba32cab48c9952b2943f687e968f87ea0ae4172564d86ee593265ac3f52991240e40287fb19691436481850cad1b2cc458e860d16795a169e780f0ac33598c05d53f1a7e24092833cea31d563a4c5a286410b922ec25e3c04520cd2d4629185270c712d16b0c8bc716a218245a24bc78c1618345e356838a02145ab3fc24308ee085ab3dc475059e08dab3ad675046d58461219610acf31ffc65b5677994632943fc8ca6aceb0d4c13b9565061959ce03785552da559c665787f9196159beb37967124ba3de47ff93091fd959c67418ead26123a7ab37c0891cc6497476d56638a520c22b29c2710559593615c93c2a1ff1d5c87f5649904a43b2b21c6170799589e62c8289189158665e88bbd0c2e2d1ab0bd2e509f615543494c9d891a32742848fecac27131434453e38de65a4c9f1561188ee3c0ab03c5810f5e1d3aafbc4c52be71b743444fcb88f208da170c3f51f960b82af8c47505a208da781cce90425373e8b0819099d333a40d642cd859a373a71dc53300420c326e7c2d329dd32762468e3a99333a947248f831dca373c8064c3d9d4a40347818ff6986f30dc61e8c990c2e329a61ec60d0c16327261bcc37186a182461e55ef80d2032aaf6c5c909fa16daa77c12b2bd90b1e16394eeabaf236c8625377858a031c9bb48b191b622c2787c5031e1d574e06a944ea47b01940c5923cab1b574c26e43b1804e0ec29a1c50526114c36019930d268544ce016913322e14a1e0099286aafb00ec06a80b6aaf707949d055758a8e23cc47b906911f6244c9d494d10c161592ab1d0df0e2d47ce1ac91f2aaab0244203838f05fd53be1618022a0cf0c9483353b78f4e1fb2962c553224a143c962806f0cc655aa9c9c59729dd424e1628372913b157484944a3913a02aa0b1d56902c6080c0fe899682c755a40c580e704d248a4251809502c6265a0a7d0df090a085410d9207029e06ca45dc759291a22e69c9897a913700ac45c88bb113621349db554f8d7e0c2203cc02b00f1550e7d8953d9faa0b6c724552f8ce63fda68bc7431a2d54063a687490c0553a63a187490d21536e3148216a9a707940ee8f5ea9770a2c7d8535d83ae4d7217bc3db07aa0bda9adc4c527624d6aa56d3b11215529e0eb8e32a947150490dc09f243551ee9d48869109551ce35c8559260151b629c95dca8cb06eca32546780663e8aa32d0ab10a65382984c05d28b5189e46c8626a0c74c24831854e81030204a8e53dd80ae4f729ffc58326894d3633988aca4a34d349285373803a06d282bc09b012e018c9ba437186e2415a9b8c5790aee06ca871c7970f6a522420a50c3851648c285bc2b906ee430a3dec2c526e11ee63dc87350f79390e1fd83e0893711dc125821a892f11a486243cb89360f2c24b4d5790224e8a6a9c3e521c64ffa6a7c4291c853496296852f0f5d330e4008d24998333046a78cc30c2e355a660cd53198218246654d538c1618346a94dbb9b7642dc9b98dbca8c7019428880412536025c2df961525c9516eaec8869268551569a188692a55514e035940d11a203ca83fc02b05b641faa23c0410a22019404c487d85b63ec20efc1df10f912e632884b89b771f3c6dd4db5900236d2917c3ef245d03ee10f80fa90c70cac43148ef88be23ba838c55120e109d633e8274a4671014919539581fe4e52911c7652445189e2358626a61f14f49874f0980663c22451c7271145474e13991d280c30184b5d53cb8d8a4f2a060c54b0181048601a812089e3156427852658cde499214ac039052951162a6952ea8771e9c29b543785b6009c992829110ae0024ac654338b8a18f2a0cc5fd041646da496d06911f624b2976c1dd25d944b6289912ca5db151c02893d529ad4ae690a9419257121f69cb86430372057c43e44b989724bb2a11c4c329a5467e2ac919ea82f12ec5ed503d8a0a40f2a0ac0330a0a167a9f2c515241549f6b0595270a4649f2333c02b05b601f213ac2750d3e199a9e7c0d900cd4ce62b393cf26714f7e080925aa53f074494f52ffa30601ac97f53dd8a8214249ee53d78e9a1a2a8a8d33d22a243e288ac715222a481a9e6c59109b94e862a893a0a7970c74b0c53c58082145404a528980224a228fac32323e94eee2678b6c9e8b110c217830a9d9f3d147e381e91d9d4ece18a8972a7471c3c24187eea7370f9c91553998022005c04b537986220c547d94dbba16e4dcc6dd537789020dca9b9c80126e536ee3fc8dbaa6e7201c6fe5371890258fa9b6c7fb1b6536d63fc87ff1b69240e481898291970f5424f847b11954b7e8ae90a4917b22f483e5137871e508a388c71105a2198a719c32922c9235630088d4912700bc96f91371c65043e0df889322d900a6014810ea637010492584dd0eea4c6a9b4c5590e3e1c643f08732a403197495546bd8d7a14bc03295dd240215d427d52c5898a003c96253678bfa131cafb529da53a1bd29aec04326514d0602181d126514cee03284fd2c2a025a996c6bf26371b1c34545198ab2146298ad29d24954c3e1a092ef8f9252b2965d60b2502577294ed3b126014a660e791d8a4eb017cb244665859a1994353527183ba4ea2922c1d12489499e13996bca4bb02240b0524581c2)) (q (ReplayFast.packedGroup 6 0x2dbc1d1856f16a6161c1fa91112aed06b6043843d085611040d68b7716e62de461ecb71100a5ba4ace86f6979347d48e88bc9231d0c1621e842b06220c5c7eb8305093a0d4c11b4bc98d8a11d4162920506e52ec69bc8f96835b01a4138843d08562ec4adc8317035a138461e8f9f24ee3d7a0d6c42b087a09c40348bb12b720c5c18a8bc9010e10fc22083fd002204ac0d695c9187a3d2c258944d2d423ff2ae4c63b1b9e12bc7cb55b99ff2138426d95678026559a5e4cbb1010e01a4138842b08820ff4121847717923fe4270812b1b9d2f2618b8bc90d9e2f8c5dc8bdf0eaa19e43bf962d0fee0fd425e83a316c519e64c0897b128e444433c873f0b0d2f265e48bd517662e44adc8bd69763021c0348271087e10ac2208bb129965b7c7f3824308ee09e43678bd517662e44adcc80512b71d4c3cb95cd1322262c4be88d912b6532213cc271087a10ac7c28237037e3ca409582789fcf10f421f842b2b721b3c7f381b1035a14d4a1f4fe7814a10fc2158f5921c606eca2683c31f0a20149bc84af09663f9aadccbd517222d24402875302df1e5c8a394892b99021e1fe808702de06449f8c4b321d9438e79495c91eb130f67fc83151f89246e5b58b7316ce2c845b68b41099e06547a5416f888201a42ee8c3d0b9609c421e842b021604ac1e184e121c62dac5b78b7316f22d9c5b6856f0eb61e5c267816f1f3e3fe448d866d108d438e1e1812502560294138843d08564de41678fcb046e11dc24e8637168a3f4a61ec087087a10ac1fe8259032204ac0928b59010e096405280f2810f1db403483fd030a0f2401f80870116463a043c3fd0eda06141e4843d21c643b425096c080d3177c03484af010e10f421f93f101663d7c8b08513011230f2660c125087a33029f8c069095e021c0468f5f887a12bc1fe8191024a33062158b59893a0b3244dc2891f610b36167823684f30494167406996b209641fe808d03220f1c1e180871faa17242ed850304e210f421f842b0882226c1ed84bd04f2205c034937905f6550c6834069811a459405d85230a4a0b3407880692d0509e612c8125011a5aec05d80f10a4a149c29480692c0e09e4a77489b887a10fc2158489076a3f2c11b847708ea226cb0c9378913718dc6608e471f5e0b6c44d838496b34fc45ac8441085610f42ed85c9087e4fc47e595b91faa09c41fe808701664de41e1819101224bdc11b8477094218dc5a281ad1ebd56e65b78b7916ce2dc4b7696e916f6262c3049690a7e3110421f8fd504e210f421583fd07b64fc404384bd01661fdcadc937916e6594e5bc8b772dd21d6c4c8897d0efd56e6043843d07fa0f0cb29809103214fc61ed8441087e176c7ea85c90a0609c421e842b07fa090c259818127e256e481583151d4956e65b78b7916ce2ddc5b68b7116821e5c402905f2b72571a9f8ce29216602e41e485230a4e1d0c31a87f1168a3fd49f88fae810f0ff4095808703214ce62a39338859f5bac13b82cf06095bb640287fb1ac54de69bc8ea706263a22974c0dd11aa4ba2b75c2772aca0c2ab74cb7916ce2ddc3a995ccadcf14c401156df97722f5c2678bacadb70c2423a82ca893711dc24d8089097959267bc81bf1e3959162658237244a09e401142f785ee12f2a94c52923e9526629a91f4a8670bacb2947d9a9321f62988c0ef0106034a8f7c151021215e42f050e3807e47b404b4b59893e08da2f8d6a1289909c613885f1046d2cf6a1986528be311d4b004271888210f413886ef08560e4caa742c38be23dda138c2c3087a0ff41388259167a0214b2994a5088210f437783fd07b609c412c84bd087e2cf4042916f01de023491288252db6595c2158b590bc2438c0a881b1018e553a871d6e126212d6613883fd04b2061459ec0f326ba0642138c2c3088210f4b7096450dde10fc21583fd2c922cf413891ef025604941e18b592c2201a4b6f4b598dde0f6cb6d86cb2a862c7c5b18b5916c22d745aa8b3f0eae2014234819521c547be37783db2db6595c0c88243096606c47ab944d2d4240ba138cb3d088210f43779649087e0ff41ed96db0586591421594a50ef204b413891ef25ee06442df8243096654a40d685270c6a166c3a587f1168a3d7e7af944d2d4240ea59ec2c3087a2cf4a528271007e0ab2b72ceab037a3cb2b50cb472caa0654b46cb31100a2ceab2acb97100a2e3a5a3cb47100a2d3aa26cb39172a06545a64ce99662201459c4b3d887a10fc1ed83fd244a1104377932705865b84b2286cb0856062c25e91490fee0614674944d2ca65b7c1e487470ea204240c98b1916762c9c59e846b21c5513601f8fb116322c7c5998289164133a68b0818507fa110421e86ef087e0f6cb6d96490316452491293272c8a1b2c215944d002200fc043961119d20f242f096550e8e57b4af896a12d1a532c7ff56a19e725a82a26c441087a1bbc1fe83db087e0b0cb6d818b2292489421580970b925b9400e944cadcb5844b2a8b4520455b7e1ed96deadc73e0475181bb1ea95b8629285330de95b7e16580ce89c714e42715655ac8a2d44b2a8638858710f416282c308560c12a94c6ef0dea1ae4a9456818a165a02b6dc25d105212f2b69c525058d451e2349146ada326444be8780ad9f183423895a0927f24fc32456cd941e008ab5eca0700455aee046825901e5) (q (ReplayFast.packedGroup 6 0x10f421595930256049416648d781d210ac22088d692b7503caca88e383261814b3f48d7903220a43fb864b1a22235c0c981952cfe32ec4ad8cbc91af235c695895b1a59235ea07879d11ba238c4be899320be34a43ab877e860b1d5c18295be91174d748b2868c8597563434742c3a6ba4594348412d85863a4a074c2cb087a01a4074812d024a0f0c2e5812b0bbe10acb3184410eee48cc21e842b27c613748ef8690902711e43f842cb888210f40348777246603a409681250786172c07a812b07fa06b623a967b059503d626284cb0a4a4f8c34840e980d210f421f842b07fa433c15380e92a5202ea074c3fd27e201a486785df0bae17742e5819101d2020c46b811b0eee48cc21f8441085603d487687f7102632546508cb1195e321c64d879120be18240d6481390da222c446411b88f2204c25e40f580d20ff486795930bbe175c2ee85cb27e20644074808311ae10fc22082a705361ddc919843d0856056c1da80ef11ca537433e96292d2643b42508813046e18cc59580c7036221b461b8ea3287200cc42b886f023603d4b03411baaca03d607a811b1e492cae68c86a30d72487a46bc4b121d92236b248e9291170a9c26284dd11ae4d948768529020e204c3d7925a90db3ce473d8e6d03723a02074c2a72b2610f421580972cf64742034c0690bae01a409694a5087a0ff407484af093a064408f823684e3051430581ef111a222c49588db0b421cf48a3411f807e50ca074c43d00d2529421583fd179221b408f843f087a01a4a5280e916b204b43bc8271085611041fe803f009a06442cd85d1048612cc9b88b3d16560c547ed96a11e8d2cf621f844116722f8c7f38bcc9657438cb46903290db03a4595411f967a10fc21e8069294a03a45ac8e8f00d21de4a528583087a10fc21583fd02b60ed48e891f508ea57c4b3d9205296614bc36386c9046e3984754874f058a4dc42ba918f1cf6140401280f71d36047c87c906910d92d6602280b2967b03a4034812d294a09c421f8f151e522cac18a926f1cd92cae21e8b7716e611045bc80690856174461e47d9900a2dc2074c069025a52941fe825929ee0644042918e817311dc23c84a11679021e293852308ee11e431e406980d202e409584e1010e10f421f87d901d202cc74981851c06142c5d340e9817206145b582590fb202e41e1808704e210f407493cf16563a247408e0300722d64747937905b634125acc4b11d56191c2858d1a81d3096405c8125025610f42158b8916b203a25c4c259017204ac21e843f085602ec29480f107220c225b5c069017204ac2708ff68fb301a405c812b09c20f0c092808704e210f421f842b07fa1f6405d852701ba2dac7fc952f1f3d2dae05d85290a4a02cc12c815b279e2e247d98f851eb23b9c01c81dd16de2dac7254b6f8a8e2dba5c4c25902b619cc7b68f3f1d96151c0ee8b6b1c5600b45b7c50b25252dae04196da8fb33a9c74986731d1102e6043843d087e0ff43ec80b903222db4752491b893a3f9205cc4b3093e090c257825d0fb2021c0348271087a10fc21583fd01722dbc74793790c7647448fa94b30a5e14d436487ef0c72419a05cc2430fb2021c034843d087e10ac05c891b1d26138426d80110a4e2d9c5908b410366065473d491b96d64eec5b940b9a16602cc05c80110a4e06cc48d4b6f8166559c05c4b6d807602ca469c8290e651f661fe825903220214a7b8087087a10fc215918f07921d1c3ec8475046e0b3c75291c902111f66184852901763a92182d59d2b9909e63138978835b11ac3ec408780d210f421f83fd035a096418280871b9e029458c8c5318ae31542678ff6810f0c140d6806904e210f421f842b025604941e18b2b010e138412c8b6d04f2234a5b6cc5318ae536462a48d391a63e12595c08b10f30e8417d408787860c140d68259014a10f421f8087074e0e447d8895121e2589c62b408780d204ac2708305035a0964043843d087e10ac1fe8879078e0f0c092812b014a10fc21583fd02b63ec47ea90f12a5e50dcaea92e91c9211dcb2248e581e645ac077487998b6315c6288c3f0eaa0fd462c8783229225e43138c5e8cf30c447d84305835a096413883fd060a53dc0c8808520560c5c8c78fb0860b0294138842b025604941e193790cf23ecc7eb8305093a0064b3a4679814a10f4215831716b22ec213cd5d501ba584429a80c7061106b60d6825d010e0294034843d087e10ac22083fd16da19e45998bd517662e445eb87530f2e09e418a8317165617140c88879177e105c46e88e529ca06fc7b992771ed92cae138812b078633045d8427984e210fc2158f8504f206ec0df84771eb25754794467987fa1104215843d00d2021c0d68b6d04e219e45d58bb717c6133c36795b88cf30ff4220842b087a01a404381ad16da09c433c875516de1bda33cc75507fa1104215843d00d2021c0d68b6d014a09c45958315062e1b3cb6f8bb917be2e2433c83a30f060fd45b14b89976218ec7e24b2b80d206b412e83fd088210ac21e808716da2cac138843f2b72532cb6f84cf04f21fe423c8bba965710fc2208bad16561b3c3fc827908f22eba5b7c97b12662e2c5b78bad1ebe2e225c5cb8b17723d7e3cb86cf0f752dbe26795b9062e19e25b6c25d16ee2dac5b98b7916da1d5426796530ff22dec5ba85c52292) (ReplayFast.packedGroup 6 0xa9c161802305c206b421580e901060a842ea808d0fee2c6446bcb2d163e2cecb528b39164e1286ae6959d19690b860d6842b087e10f403480e9010a020c05c83c305860a9c14d82a10eee0b8432f830a85c347bc0838097096203bc3a786010362031c8e842c387fa06b4250922481eb1314265868e810701a43bb843d087e0ff45b6803b0176020c29282e1219e03d416142e1887a10fc01d80bb0a5210ac8fa41ad835a0b8226bc033227a135a170c43f087a02e45ac82e107862c62445c0371a350b861fe80b900d20a9c46b843d08560b842ea81ad1116127482b488b897a11d48e8458d96465a7459041ad87fa06b405c4305899213142cd41ad885610f40d642e187fa02e421e842b035a0b8217bc2a705361ddc9b295652dce09e2170c3fd087e0b844ad8b3685c302e413e88d700e20214074843d087e11045918b1f16765a9459c8b3116420ddc15c880505c10b36996830884f31ebc8eb40b987fa01a40c290ce810b01a40429593030a02e20b7c3db05da12f205cc0b900d20214ac981250256176c15085d102de5b4c26e868c82df0ff404280690542097416682f7093a08da05cc441087a09741fe8069059a021415080dd2d2658a421580b9097a0e2caa740dd87464a3425e408587fa10f412e82cd01ba256c042842b2a9d021606e8085059a0974034843d087e10ac1fe8305219e17140c882a702de176c13c4305825610f41fe825d0ba20b3406e895b078601a43bb842b0bb6477c18240dd87fa10ac03480dd219e52641fe843f087a097416680dd0b8a01a486782a7032205bc042886d0856176c0d99399035b2cf48e840f58cc253ba06ec12507fa110421e80690eee17441e185c5025603d40d680dc89371fe45b2427990da194c2fe91e1036611dc13c939888bb131429286f30d210c1618486910a52137213cc3a70979037604282cd04ba01a421e843f085611041fe80dd219e17140c882a7163205be5b680e3017612f4043865281bb1ddc1e1888b01ba477c34540ddad2603748784085810a05bc21f80e907fa09741668b3d167105be21f83fd04ba0b34042895b1892110421f825d07fa0b34042895b195e110421f80e904ba17441fe82cd08ea12f44ad842b02de0d4c7e5416f84f259c4adf8c8712f632c423595d6810b10fc0428c4102de176c632416f888210fc639842b18c61e5c0748c710ea6097416683fd16f625e446c816f06ea12f422e841282df09742e8843f18ce03a4638844118e61d4c5bd897b126644444c088a712f242fc1fa842b18c61e5c16680690eee0ff40b7910105c601c413e81910b8a042c634856f108e163432a84cd0a0e1a4489186cb185e1ed424d87f918e905be220843f18e60ad47e58c750ff2246c11b408582de0b342e880e9087a10fc215844107fa021213cd6950ea6325a042c085163e2cecb528b3916ce2c9a042c25d060a12f422e8479168202141bb8c4b188a313c13c871d0df21cc2042cb411fca09e46598c891896431c15c88df0d520d341a780bd0df203c4077872f010a45ba13cc279189a1fe4627427996d6322c64b8cb72d2a09e45bd4b6b8ea61fe46468b6796f657e48634b41995a3124b3883771fc90c161d383048c4f25e45bd4305995a32bc624830516f625e446c90c7190d05be16680e9087a10fc215844107fa05bc5908627074e3162313c25d187e314462e8c5b097a11e462f87f90c4e2daa59ec475072212f24adc475072612f20b7c2cd0ba203a421e842b08820ff40b78d5d1a1235846a58d3516f21d5c12e83a7097a452423b8d6519921e745c8416f81d210f45b9816f1ab6256c2e28d5092b703a421e83fd059a10ac6998797167a09745a0847712b612f25a0cd63198e451c46e892b2c852cf612e914912b70e9c5bb416f96e6097421e842b07fa05bc6988d0112b634dc8a483a716cd256e3fc8791167905be5b9875d087a10ac1fe87971682341c5d58d0b0ff205bc82f898b11b226544ad4bab84ba45241d38b5296831e5c3ae8b411723451c5c5c8dd12fa2dee1fa878296830b3421e83fd16822e2c5bd4b41859a097421e83fd08f2126c25e8cc5074e2d025bdc25d1abe332c23b84bd074e2dea5c5c7970ff22cf659e905e96e71744074843d0856340c6a48d2f07ea1e5c5c58d4d0ff22dca5c5c5d1085610f469782cd07fa3f2c2e2849b056a351465f8469228e0514b514b738ba210ac21e8d2f01d22cac6a44b3dad5626420b7cd0102de32e224dc47904ba18a424d87f12cfe23540c848e38c52194a46bc069030a564a182c7570ea63772166c829087e10ac46b8c8711ae0b3441487f70ba203a421f8441195a325465783051891235e3fb88d711c62cf43ae8b730f2e57344c8898b12fa23644ca9147103220a43fb80e9171633ec4ad8dfa97171fdcadf4b8988ce104a5b9c8e3167a235c40c88290fee03a42158da70eba1e4482f899112fa56fc6d14b3d905210ac2208da5103220a43fb8441167a23644ca8dfd08821e748a3940f2b2a064c302967f19f92cf647188d710521fdc074844112f232d46fc48e391ae20643fb85d101d210ac2208b3d1b2e378c6f088e316d725e4add48e38f3a23644ca9147281e56544718cec967b20a42e8842b1b2a235c41485d101d2376c3fb8b2b87ea1d4cb6895cc91af0b3441485d111ae347a166c4a100d2)))) (q (q (ReplayFast.packedGroup 6 0x39f610f8da69b6f04ac4604ce79c6a339c6db8d829b4f1e3c3be8445088610b41d38817087a369c6fe8e6518ee322c5f88c450eb2201409f8fe50f023bf44c182db24e539967328c1118461d64402959e9ccb04fc6fa8d831c6b20145e14dfd888610b421e8d7d190237e660d8db7822204fc6db4df5822236da6f9c13f0829310615d82bf1881378e09f95229bc31c249fe86ab098e154c6eec5370dce1cba6e7c2bf1b9d376e88287829b9f04fca088db712f204440958c629b6f504488181689b4f33446728c331b2e2ff26d2c0391ed1368eada88c09b2f1d646cac111224250426b2d1631ac71b9c3994d6185a20f826a8c71505a21c6a6a6c53909b9352e33286a70996008a6a4c46105720fb49a84d45829259fa69ec29f217133f68118f5712e63c9a67dccfd19f534ee2f1914b0bd134de1ac8df69a6b1f241e1833d2a6d2e361628b8c9a670cac3794d318066541a697c3c3247e3302696c5471f7d34ae62b95309a5337ac6f688071b613496289869f2aa5348ea2493249a3f1c244174d198a861904689d4492a0d34461a18d0b864646aa0dec1bd1ead34266f98df5100e36da683c72327d9086e1ec83d50435341608c83b89a0720144ba4d01880e10242f446db8db61ba429b4cfd99fa34f43fc8d3a99fb20043fe8d6099f7359469f88071ac525de4bb813299db4ec4a394ce983ae4762665c3f908020aba664c5330a4a0d04663ccbf0de5331665f833d2dc1330619e920c997f1f0c3e591d686cb09dc1b295de992f0cb429e86bf0dea4cac21d951690bf0b6c015885e81af035c8d244b78a7a010c0e584b7192e03c265ec1cf1cf932ee1ed83d505fd32e644a8985282132de0a695ec911f42e48418306882b11a420a81ef0e7b223c470473988ee086a39ac73d12f21e0439a87391c6a1f5a39ec995217e1f5c39e85a2996b11848834caf8392218a64dc27525f21d3a64bc33922dd323600093d492c3039494f41638c9a058a42ec315267a25644b0906910ba42240009506990f18741a187cf0e3504ee284813a80f3553403c4c7586da514a638c5470a16523a633c0db289d319621283551d15317e35f853d0a6d31763cb914698b710742284c4d858a313417f4be7809a496c5f34c598bf61f74692863886130c1c184827b08424aaa62bc6c9084247d262ac41f061609ec9744c5381e62cda628c6bf0a72545c1398685009a596a627d1f7042d31361ea8372989701bc35084fc987f0cb4aef4c3d864a55f2484c53d065a55f242fc0512902217c84448bf869225644b09167000a242445f891720e20e04401951c986f0c5c8b84bd7a8ae03325eac7c30e9d211e02492668f33118c83995ac8d6b26543cc88470d6a1f5a5e4c11102d2440ca464bc582322cfa5e1c3f70ea6567a493c7572c86249c3c04bbf87e21d5c11293f921ce44aa5ddc22b0226201c88383cf28092ee6202878c976f11e49034bb3a62203ca5d5c3c300925aca5cbc22f228650025cac7570ade24d25c8c481252d2e362408e9c9717488c87393f696e717ec3194b6b8e6a1cf42c54b67828205b24cec61708e2590cad0892f13392d9603b816496b70fbc43988e920c205925acc1a5018e08525a7c76d07fe0f220abc15729552d3609f822727ed2d1e0a0816a968705042b781170b4643a40b54b418ec60a2ca7182e4967f1d741dc88c9108a248c4c9858b0e7a1eda59ad3b722261bca597c3c3026d2cb62a385451cc92cae4368b36964f1f84591c64b23352c762e985cd1069246e0da81d88a3b4e1c787851c91af143c8e348bd81b2429a3eccd131a461ff440388091be5184e10e82608be31d4cb4787f911562614adf44a18692154445e44178a16552a002c54512b224244b088bf20d20d24838908901860e04abf8465000a184cac8879b2a2910464e782e19002272a167c59b28e10b361a19069296909c62a388bc846f18bc24281550fe21d2c2db41ad8a1600b402885470ace4fbc99c954b121e0ae41f99069216e02fc450812b88da04fc86e41258d024d6a042c50b2671020e028927880d3021404183fd04b201a2074cded0ff237ba059cbcd179e1fe45e8408581060ff40428069832204ac1e1812500d21ddc21e842b059e08dc23a82cc810b01a421e843f07fa021471480b30256433a042c243010a03a403483fd0302433c0d685bf2b2612cc21f842b088209c416185f1088210f4215843f095e12ccac9827105860b8420881c71cf5104620881c71e8d104618a841717c62e5c5b18bb9169e11a420883f50eae57e43c144178942595440287530f2e105c5c58b5c89432e545db8797082e1d74a4487ba85c32de43ec8b7685875b940e38f5c84e3235c6748b3a835b01a41fe8181219e09f4ac984b30486087c04280e9087a10fc2158441035a2cec59c8b27163e2cbc58e8b210ea60fd40a284690f0659344bc8b2321ba57c415d8b34835b06b45c78b95171a2d0cb2a860b2dca3d748f09028835b06b459f8b4d169e2d1c59541ad832a11a41618271035a2f3a161cbc5035b1e5c0ca914711ba25f40d68bcd179e2d741fa87530f0506b6234827116b62f0c5e283f5017320143c24083831603a4034843f085611040d6808301720b0c15083c30fee1ddc00f8531060a06cc4368a09142a285c50189f72d2a1282161c43f088202e41e180690536) (q (ReplayFast.packedGroup 6 0x169415e82c1077e41b224bc479102e065c3d487ef0e12034412f80b105a60e9c6fc8445088610f424b8c3918f632ac64f8bf507d21e5c45b8c1a892f0b4c2338443102e065c5db862b08f2034412f821f01620e9c6fc8445087a0afc5f48c1917f22fcc0a28497074e11e440b8df9088610f45f78197176e18ac068825f07ce30845f54c19983231e460e83f31886308674e8d3a983b399c60dc8710f45306609f83e91cce4c625f4cc3517d230c40a09184982f03442558197102e1ea405893a30e1a0e9c19480ec98234d1c28048398ed62ee224bc83911b6125a606c3d3125e1692386c81708f2268c386955c97e33bdc0de8e7a969b221c0e081bd03852a161fb962c94232fec5088c1694431e5c20a4a118f2e280e0ca841493474d7c0694197861e0e9c40b843d085a110c22282d3016203440cb8d65074e205c39848b788ce4e92373c3e92b55065e0d8825f074e11e440b8df90912007c00a81310dce169c3f787430f1e0c140cb89e7145628345698739822644220cbc605002a007c09884bf0362087c39c8e3b0686280c5088a3313a6268c50f875f02260fa4ad58f2b1dee3c5442281970702264c45b946f0f752846885819513b6044c77b4a03944e278c49fc1951be51ce64e891db1402285c50483e9169a045c87395aa8dcf149429591bc8c43046408989da81a30ca406844d993ee28041458a0e81a30e9c40b80b101de311438780d08163110c216881708f20e9c12384bd07b213643108f030e72007c3169163016203ba310c4d90e1e091c23c83a7102e12f420083e307b20b4c6fc8443085a10f431087f10c5a18bc64886e71ac61c3c3849163003e0054262813111a2284450589d113fe3104500814108ce32e2468c86d06824f3c78d8f7703723d2a373c479102e0e9c21e842d088637e412384bd07b2136431087f10c5e18a43168605080a1b9c8b18a9513de285457a8ae902222342373c817074e358a318c763051648aa310c70f0f521f9c49f44d9848e11e41d38817097a10146fc8443087a169c3f794c70c4218bc3a1801f002a04c418285e485a7205c23c83a705a6091c25e83d709b21c3c063837289b318c4169824708f20e9c40b84bd08020f8c1ec8df9088a110c216843d09b21ea437385a7127f085c0d9801d23151b9e1d38479102e0b4c12384bd0c620f8c6fc8443085a10f43f3862113ba2a146cb8a0289b31fc43f7862d0c5218bc49f8c1113ba2fc46118c0d1836458c40286e712da2f1413e828b183230748ef877509b21a4249fc605144231dc6be8d7b045a050449f4a218eb236545104c1fa1c225eca084a2194063592318c479074e205c1698247097a10146fc8443085a10f46c08c211912044431887f10c0a18a43178d9f1b32234611694208c6311e41d3881705a6091c25e8405085a2a943d48d650c431e9c3d483a7102e169c3188ddc85a71114221842d074e11e440b843d0c42288460f8d8119ca32246d483e9044204fc08895ab11822324421816500e230cc3a487a90f4e318c6b78e671b421c249fe8de107ae0b4c397914911a20d040764c63902e0e9c3878c4586561cba619d3a30fde35bc3848e671b41307e51083a708f2205c6fc8443085a10f4202914904be307c62287510e861dac3b493a30fde04d437c8c3318c631dc6bc8c7f82263c9a631c3a7080a452412f8443085a318c63f88c11192253c4219045057e35ac5a68d6898ff0fa41dc912b022231fa631c3e91b2235b489582bf1b6d30ce6688c3302223c9a622c8171771307e40b847917721d443a1876b0fde1c246cd8d7f19c6364c1f4912b21ce2d32607c7431771288621683a708f2205c6fc843d0c4230842218a2117e2304409a8c1917fb04647934a218ed648ca310c3a708f2205c6fc8445088610b421e8ce70fe24e8c3f786050df21c24310821f04be28846088bf11846303c60f8c1b07d6201415f8dfd17f928861fb8a2118ee32146198dcf18c528861fb893f027e35da49fc3f71bea360c6be8753100a24fc3c0462188f2205c1d38df919ce1fbc38493a30fe21114221842d087a12f41f184011cca3204622862119062882640cc811a1a33446c18d671afa04fc3a982b908da20149d687809903365c6458c85186632046318c41100a04ac4bc948c9ccf0afc0954e658e121be460889dd17e2308c6078c1f181a0ae43108c1b17fa20146fec73b291a1c1e73386988c431c1c31080b101a203ba6fcc25920ed339e216843d19ce0fac1fb8c1099cf1e9c3d48749088a110c21683a708f2205c21e8ce704be12f41eb84011bc231146fc8c0d18221d644ee87a90f0625b44bd827d0516438460e8d050dc253a460c872f09b2458a6fccc831aef365c6684c83844204fc6fa8d0d1b061d4c641887b29e9320e0b4816d022601dc6bc85cd1aed311663b8bf1190a30cc62282bb0eb21e0c4b68979051604ac6418c630dc2369e387872e99cf1e3c2228443085a0e9c23c8817087a37e425e84011bfa2ff45f88c33044e369a5fecce717fa088c7324ce7845a339a6fec42d088632046708c1b044237f26fcc42d088611141d3843d043e39f47458d7d190237e46704e9d811e0bec19e87329d17087c7458c7719162fc46198805291a25ec4c190e1108656a43d1827d00e20bea745c78f19ce30446118759100a1edc4c8897d2919) (ReplayFast.packedGroup 6 0x173456c4ce3962a1ff45894cdfa05e335440387fd298e2c5266ed02f15762ae43fc8805157a531c5584cdb886211141854cd9949a100455b4c83ab12320a66bc25513953356403880915e9334e4f7880713bd3346067824701a533163d795311989333e5638efb147d333638486a2998f132c2638afb1df6291a65cc79f23ad32ae299852b144210044ad871e993f10aca8b4c939442094c22c4c9184be0efa645c70f2175322626284c7011e145a642cacb159a1fe456749fb93f629ba636cc6d14a1320e26584c500420054a158c818ed21a3a63dc5df012531e6ac482a898d331a45844c77872a37da639c2871f6131b651e8807149d31a658388071569318e5558acb100e2b32630cb11161a200455b4c43961e2c344038ab698832bcc61ccb0f100a2c3261acb110ffa2c3a619c401077d30c601080150036007c4e04bff8a622ffa5ebc015003614ac0638bd6985f14c429596a8984330845158231144530a63b982ae984710ec1854c21844e08945584c018a66300260ec34327dd306e2928015016e110c05a43478a4a0054ab942d9805a552c16c82df005a31c426984d500ba151c4b791cd27de243c4899169068e41a447d884d2a1e255c92c9226983343e4834890f2ccd0b8e09588a105c5152e2a5921a982f14cc2928337198d304e26284c7193a5a5a092c5390249302e0a083f7221e1e02604c3d92281301e294931a980b21f4aa44c038d7e107c195937306153006010830a97fb07245fe4bff803e06bc21b81b497fb07d44314bfb883e0caca204bf9820e54c25facf2d0c823c925f9c1bd1e352fbe024803f008a009400886850cd22fbc7248ff71d4a3c9c2859337036e2c648be81bc97df39247fb90230a16150c26a88f7122615943e48641205d2fb600780110b52160429684fa97d71604a984be99da6058476d4baf8b8e16025d5c0ed17512e36676853909bd17de1ed87e30d49128618a84a1069200042fb4b6b8a2a01046a6853926d616542c8924b0a5a4e2c21493731a9d2d962038b8c879f18244ca90bf2b420f3ca4b4b418ea61e443db4b3f822e1b9a510c401074645224a3c7f90f22417a39dc2890d9e1d6cae0898112f6251c49986770e76570a508c273064656124fec7690d1127ee540880714fd25d63a991070f020f3c88248c787ee443c45b43d182220ee446490e1108623a4830816887770fa43b1828b07762d0446483d110862d9245bc7570f05207609f846321b9161e1f9962c877f11d41c584bc83831d7c14383b7118e0702169c3e902221d7c87542bd903a2ee20c8c191246637520c8c76b1b8a1d9c0c882bd144236ba15ec76d1b0e064461483e90ed6371408b87671bae502446489231422170c6e58809167d06463c3876d1b0e1dac6e285dd0b96372c6e3819119d6571c49890f5057a36bc1f28463116e08a424a42bd8ed637143b68d87032233ac3b38dd70f0e17746e585cb1b8e1d444fe94bd0232324cae3892911b627ec1df8d7283231e1c3c487691ba21db46c3876b1b8a1d9c6eb875103220b4c6d78477048612f42c383e70579161e8238d051a86110c64942d38ed637140c881490ece375c3b68d870ed237443a883e52b5a572c682828b0216324c68e823b29ee2eba0c8c1490b96371c2b787870f121da46e8876d1b0e1d4446088c921c2211446c892311d2264cae294e50b0e324c085823b032201c44ba9375056a0b4c6b989fb171a36bc68e83e50c610b4e4ba876d1b0e1d9c6eb83bf05a60f946d749758f0e1db46c387671bae11dc23e8daf1b1e22dc4ba42d382921e1c3b48dd10ece375c1df8daf116e0b4c3dc906f06f65b0468e43bf885e0efa510c76d1b0e1da46e88dd70eba160c614811707d20ee446488451246264c5b587bb0d9e350c22181351e4d28463ae94e51b8d27f609f81451852172c6e349fba1da361c23a840517721dac3b48dc513f634741c582c5097a0f8417c8179043e04f413e8b8b185127ee6e88dc51b0e0b5c1458fb10556110c5d58bfd192522de20585dd21a6372c4048dd6911308fc06380ee910f117c862470d815e03ba24bc5452381105632890ec877f431c6c742d388c2124a160c2871df90af668e83a1175d07beac486ee83830ddcad741998ed248ca0b2c51523310456a5780aa8163569c0e0888711c1018619483a708f2205c6fc80b1032e2edc31587a90fde1c2408a80d109564e8c386844304be10f4a4980ed02624894030801d07c20b5474e914c822b11e406884ab032e14b440b8bb70c561ea43f78709182202c49d18605088a17f412f821f05a60e9c6fc843d061e305c03880e1022a05940cc82c1180a302c6038c0317e25b944028c0903de3c7c73684e7282a2ffc28a8f1a83df06f408c8e9b1802139c2e98bfe8333304c5fd8145142105960b2819903de06f408982bd058306545f842bd99b6335c66f8cd50f2e38d474d8cdd09ce174c66941ef97e206546668cdf08ce059cada8870833333646c58195027e28820b2c11102ca06642338111284233bc6d186e683335084667416587d204442348195027e07bc9fa8164822b11e440b81970f521fbc38493a3176e181431580d104be087c05882d3074e37e42228443087a125c6308c6b17da30bc63989fd13f631b463483e9027e11a43cb841528421e8c0cc811510e2222485f90dd03e2))) (q (ReplayFast.packedGroup 6 0x35940108015099e2b743b59145055e35ca0f0d02f1012337c0f0834d056633bc6e293a30e86451438642b3869a337c0f08d650b9e22c41a785d91a3a1e642e184830e1e4e8ca6387f30e861e3c3d586050bba4514159838908c6237c5208ad713c6236c56848df899e291c57d89e915c6236e1f682bb0282139c60642b3947e2afc56289e115822a7456383ed05761d740a0856f08be0aca1a7c8b11aca37cc1a748b1a05e132c26484c72b121da487785dd0e7a30d456c8a4d13da2c142e190cb0eba0fb415d8ae71546050422f90dd118244ac209d0ed15250d3666f81e1205e35941a684130b9e22c446d8c350bb21cf43cc48db9aca14cc29584c70b86531c732878f0bba176446d90ef0e7a1c6246dc6f911b62b2451f8abf158a2b04384875d0ade488456348db91be133c53c8a4713d2236c57148df94e629044f18ad111b70dec03b81411a9122c66b295890bb21e64732874322891e665678b03099e2b7a209d02f1012359426584c719de29dc11b846115c2104cac490ed228a3bec5778a8f0ed62bc41f28ad3057e133c56185df13ce0504a824413a05e1c346e2434d99be07848178809069a371453b8a2b08261c363868aef0e7b1aa4641470d8cd22914010801521da0abca5d8a8e8827118481788091aca132c263958921da451477d8aef151e1dac57883e515a60afc2678ac30bbe1cf44f3434d99be07846b284cb098e104c2ec834d061e320cb7085cf0e1a43b477d85dd11621b3ca798a71144a2b1c54489e1057e0f94146813f0f3122c656a8a79145a2bec54889e908c20afc1f2873da81204fc839470d99be104c1a681e10bb2359400a801b098e17748768099091a28fc5388a8907da0702209c1e114fa28bc2e7846115b2104c57e9589149a17741f682b906f627b4112881d11cd104e6b284cf069f1764564434d99be07846b28021002a006c00f85d9069a27e450386a92d9a133c2e78a08869b337c0f085d9003614ac0698d65069e173c1a684132b121c344de84cf13851c3689483a5015e5b84399434d94ba0d344dd46a98dc227f2209c5d9002a006c6fe84c5098e32721c4ca2d099e289a1a7ccdf03c2176400a801b04a2095404a8d65098e12344dd41f18996131c66741e1a05e201c244801b0a5628546218cd519c6371c0f08aa50f564e8c06981f114ce335c4e5834d873e1c320f8c5330042576a0f0cdc7205e122440385330042103c3cb81f119a607841f28a9508920c2a0f0d02f069e103c2448c4303c20d34533838918890d362998021061e0c2a0f0c34f19aa094451884630912310c265852b098e27ec4e5841314ce0de45c488dd11be236c35488e90922078415a82bf0d5631a20f0c86b03c20d321a7ccd504a228c42318ce30912310c29586f90e121c3c63489fb057e272c2098a6706f22e24458834e88270e7c0578bb283e31e5c244902f100e338c6e38a3108c6310c1f78225027e375c43581f10e121c3c63482bf13f507c615a902f1886132c26386ab18d20afc15d89fb18da120cad2838f0c0a0dcc05e81f10e7a104a6ebd02f100e371c518846311ba43126e3d02f19c6335411f88e299bf375c0db8015003e38d466f90ed1b8d337e71a810b205e201c24484cb0992310c66a8ce3199a31a42cc85d10b72432c4f78ae9154a0fbc115814108be05a443888d921ba317415f8a3113f61c3c66f4e65890a578271ac1b7205e122400a801f027204cc8768cd5098a131c0c285db193a318a6fec5dd013137ce57e84cf15b1375e7938dd721da06dc81788070912359466a8ce31af2378456d811319a637cc3bb8aff099e176c6314df387fa33540db852507924764436825b1395378626284c91bbb1de42cd4dd7a05e20246eb8d830c421774547811915a5375e403848919aa2a54088811919a6174456d46218c422a2c08889e29ba32b6408c8a929b9f33bc55e8abb0ff62ac26cfcd9f156d372e09c8dc78bae04c26e2cb0f10122bca6dbd1d9169d36be3b98cb89b4336849044da9806234b26bcc531003e06cc6bc81ae99c7338c4038801162d368e26584c5263d27f626584c513f931e6010801518f20ac26d0cda115f2200457a4da19016200c58a4d9f9622200c5794d9b89061c3c8494c23889e00846114d99a98e28ca6cbc7770d213656299802127461eac1854d93803614ac06680cf0e1e531a6c8c4cb098a1da43484d8f8996584a6c5cb0d16221fe45874d878ffe2c326c1c76b060936068178015003e04c409c825d0bae3102614c021002a1dbc6144cdb8a66008466d496588ea25926bfc525002a02d41cd80ba9afb10b418640b78a4a005405b4b8b827e2e2a6bdca17142a20145064d798c52437a6bbc39d0a6600841c98306999b132c2638ccc9ae7294458094bb152d35be57e86cf161d35b626584c500420054a4f868c9ad740bc2998021060e0c2c59e870f086210146a74d6997e63a4a6b3c53300423d126b2c4c51fed358e299802106560c2a6a7cd4f1ac62be43fc8af69ac71ffc4028b169a9f2c4c58a87fb15e9350e215830a927f28ac5068aa1127e279a69dc373060d02de05d8253016d347626584c70e16413a52bca57050e0a245484d0d85764402677ccef162e200c57b4cef90121ff457c4cd599aa2c4c4058af699d714cc29284cb098a1bcc376833d1901339e22592da99cb) (q (ReplayFast.packedGroup 6 0xede81787f9119a1e443128473152a1d7c2928021002a007c25e842d085e10042018a670176285452782a913de04c41db8287022221147838e6913260c543dd4625a05e1fe454a87910a6614c4010801f154a11ac4668c01088628540d98625149e10044ad830c8c4b30243af83e711b629fc15c8625097a11dc5189147032a237479d88c510d60884682814513de2b6c2df8ae88c4b0f5420189ef022256ac460812b0c4a437246dc3e708ea34744ad8b0708060aec4f781112b56230446c90dd228e18960a08a3115d2189410b43b787c610041db8287149d1f5615981e1205e0d3c3fc8ab90f9e362c6a7853300420fe43ea895b08560c32466c3a713951f5681787f90a62007c10f824b04ae28c40d78a150faa10ac55247d58f220f768a38195169a23821a7d02f05661f3c6a781e115762c4c1a783dd15ba23342ed89f107ee1f5410f824b04ae28cc50b813f022605a42158871154e23643ce91468fab078455d834f087e1f5481782b30f9e362c0f08abb069e0fe44ad8d4f119a14c400d852b003e194c2e0863d08ee12f421583a7019e3c0a3ead02f05661f3c6c581e115761f5460448cd87ba2b740f08abb069e40bc15987cf1aca132c262801b003e32142678b010eee1a3c21582f687bb0acc0f08abb205e1f3c6c583dd0fab0e9c4e643dd8f9e40bc15981e115760d3c3bc869d1a9e0fe41ee84bc8d3b14cc298847304f10f7612f89cc869f0acc589902f0f9e362c26584c70d3a3bec5848d4f069e2b742e68c8503c22aec1d18401152e1d641f58015003617441ee82b5057e0bfc5408c9101291a761a78add056640bc3e78d4f1aca005400d84c70b9a32142e8809909190f762e885b90f0627c457589790282139c4a790dd0faa1a721a7ca9703c22aec81782b30f9e362c6a7834f119a236a1a7ca9705662c4c81787cf1b161314528834f07ba09f4143868d0dc229a21eeca9707d61d643c1897b21c23ec4a9283dd2c95236e0f08abb205e0acc3e78d8b1a9e14cc29884c908020e8c17c827d11b61ccc25e84731989236e10f824b04ba28cc5c589f0919b27341ed83d7074e097c25e43dd83c22aec08c8443142d0ace3e783dd0eda0aca1a6cd65098e170c2ec85dd15d62b344f884cf07d22c04ac490ef14a222ac58442b3a05e0acc1a685cf15b235942638a930b8617642ee8ae7159227b46f983e92b1243bc5268b05115701dc2738b42869b2c3c3fd8af285671f3c29880150a56007c1a682b30bbe17642e989f10b8e2bdc8768add15d618cc54b81370c12045c79242b38e7a0d341598acc869b1cf41ee87cf205e1fec1a68aef0eda177439e8a910bb2173c00a801f026e173c56a89e9022e2b1426385c315c622ac66384e71e4122ae00a801b05ae026486d434da05e1fec00a801f069a177c2ec85d313ce43b45698a8f0d5704dc08b8f26869b40bc3fd83dd0d5622ac1a6883915a50d361ee87cf0eda17742e78a8b080a005400d834d04fa0a341458a5f14820e7417c82fb02de097c04a434d8b9e170c5688015003e04dc39e84cb0042131c1a68a411df62b5c2738fb11e420ac4310844314110d365458021002a0b5c1a648ab9586173c55f46aba05e1fec6b284cf0d562b0a3b6c5330a621db439bd1d708561eba355cd65099e1d6c2ee90ed0b8627845448ac1022e1aac49294e48d57211459f43dd8f9e07846b2902f1b9e173c55b8aad07131cf42ec8ab3099e2aaa0f0cd65205e12240f087cf0ffa373c6718c350bb2173c39e8acd15ba133c58041e183c22c5c817838909122c4c1f883dd16021d5435592d10e191aae0f08b17205e0e2466a848916260fc41ee8b010e6e318c2e08aeb0eaa531c5198463028a23348178c430996131c15a88b10d5631b463482bf0e620e3c4fd47379626359481784cf15ba58b44bc8985129e42fc38694c7146611fc55387370b722baa39bc1452a461cae81784cb098e0ad43558c69057e139c4fd85a50c0a5692386cc430df21c3c38489fb18d20afc82243dd83c20e2458983f1205e33542448c43162e3594263870d18c61cac63688b1199a31a445589fb06f60f7437c873705ce01c424643dd8992131c46d84e715d6188c2db83dd0fe5236e2998021098e3f3c4e6830725e243da455d02f09120e240f08b17188633346348cd516260fc4386872b18da22c463184830e1e1fcca6386050c4628cc575846309ce0514606473791562614450894f0d321cdc3c148b198860aec15c8c691a3a27ea395d02f1886132c2638efb18d222c415f89fb0e1e36541c786e10e5522c6589902f18c6132c2638efb18d2236c46f88b115b9237e3ab878312f2253c85f85c515d6139c34e91230df2366246dcb1313e222c456e88b7130a179c2638623046e437c5198de3154d22c626584c50eea1a3c13e82a112da2a5a386c1e107122c4c8178cd50912310c58b84c5098e333428b85db0b821734634807113e22bac56e81410e1a31b464489cc8e1b1d5c1f882bb116e44044c1848f24e50e260f083890e7a2c3a1c4c1e11aca40bc58083890e1a37121c4c1e1160235941c48af70e1b176456684cf0b9e2b721c4c1e1162e333458490ed152e0f941598acd0ba62b741a791450b8e177c3a18aeb13e2355c0a0823115024fdc23082bf21ad0d3e54b8b0100420054528834d855e52ea159d0ed1602) (ReplayFast.packedGroup 6 0x31e46c882ca87a702c405b824f080a046c6b28c170776104c2e783d313fa0b4a1e9c0b1016e1014127801b0a562cf407580d3181e3992165c3d307ba133c52e8a71147e0b2c5444413802a006c6fe43dd94f2291c53182cb15210f4e5208a7314be0b2c54543bb8b9e3594ac483a105a7270c4dd84cf1379093e05b8839049e0b4c56480b1016e10141598b110236305c01083bb1b220cbcac4953b18f21da429884cb0992007c865843f036635fc4368a12877737cc6b242d38bbe174c1278413049e1d7c56c89ed167e045c46489230b8e5394573424f816e02c4159902f0a620054295801f049e0b4c1da83bb15f206442ef85d313e6171c56f8137022e18cc78086451e490eee202914914420e9c4dd83a7098a005400d84c70bbe0e26049851685a702dc20282d3056643b454c424f816e1014281824f05a61cf405b82b31aca14cc298879915321dac39b42d3816e02c44ad8533004237dc8a4424f8a0602dc20280b112b61cf41598d65049e160c267879914f24524510839d148e298c165c3e70381093e05b80b105662ee41da85030e7a10146b28021002a131c3b58799229228841ce82af1482295c8fd4245874e26ba097c2b9057629ea05bc1e1025e40bc1658ab1156e093c05b864704890b2e09781e1156e173c55683891ac904be81781e101622ae44028ab1025e194a11bc1e91e7504be0f0902f1572201455880b7150e1d7c1598abd0c0a188c3148aaf1446051409789df046e318c169905b05950b4e0f08ab907d624a4870912b05971734556423783c22ae41f5823715360b2c497898328210b2e0f08ab9028a40bc62182b3157a16942738ab524721c243954237828a07848178c4305662af426584c90f56432c23f93a30df21c244fd8c6908da0afc44c83d312a624bc822905b15661dd4556412f83c20acc55e902f157220145588623155e18a451181450c0a02dc54383eb0ba2443455640b78566078455e902f099613248768ab90ea6201455880b7140a04bc8eb90cb0f1e2a6c11b8aaf059618143148a2305a6451c0a2822111ba277c49585d120b62ab2165c1e1016243b455c902f100a194c55842378992132c15981e1157a04bc86590ed15721d4c8178805156202dc50284c7046e171451182d30442277a097c1e1016243b455c8753205e201455880b7140a0acc55e8d650e861de43bb8e65155a2acc51184cf18c617043298aaf0c0a176c0a293570226277a05bc1e1157240bc1598abd016e2ab40978c630b822abc16587430eee39945598a23028a176c4ef83f7116e44344bc8605129e1c343f642cb98c6475c3c785c1155e310c55c84c5098e333428b8c690bb601c44ef83f705962acc32b88b7172a25ea165c3f7098a590413e82a118da22c487f82e4825f078405b8aad157240bc62182b3157a359426580150a06133c5598777059609f415282a114b231b4b2688b114de4f0c38783750e6102de26284c9025e3772058c0b121da078405880b7156e093c10f8244849f1cf45598d650bae2ab426785df155509165438ab7002a007c4ef82450d562ab2122c73d15661314264876b0ba6166c8a28aab021628f403b83ba816f02c400a801f048a02dc221843d1b96110c0588d83085a1cf425782b30a660084186832b049e0f746b28da70f310f762ef86211e4d093e6d38a18816f02c425780b70e7a5b84159853300420c2c21583b718f229ac54c8b03051a2ec2122c53300420914185842f0a6600846a185330a4a1bcc05b82b3162202c400f845918f2360486f8d912c0629945098afd0d9e438a122c0b1088610f46c08d831426374479340b1a05e090c12283dd01622014159824f18610f761d3825f18810916121902f0162201415981e10996131400d8c43157a2ac412289df07ee11a454d83dd19ba08fc24286291cca092437c870f0e121c8c8c18d79043a1d0c4fd8c690d1204f423382bf156622644a9904487bb0784058902f100a2ac41ee8469856607843128abc848b40bc058880503c22ac41598abd0486087c2998021048a09441698d3708fd090e81780b1100a0acc0f08243157a2ac423486258c9a437a234d02f016220140f08243156211a412489b888d30784121902f0162201455883dd843e0b4c12a89b885a7007c29881b503c2288c54d879707ba2812121d02f0162201410f82b30042005400d801f048606dc1278d4f1882270423c82471bf228ac4f383b715421e5c2348c5d127e237430294c10b4e4ff43878af1057e29da127d02f100a090c10f824b04be09744e489ad139e26a412783b7136d093e09f847913921e5c23491471406237430294c10b4e4ff438789c5057e26ca121c24304ae097c4d542438042005400d801f141a094c4e040b183c214cc0108ab9016210f46a140b183c22ae454a862505a602c44f786e70222285412989ca816b1dd437a40b1a05e31040f08ab905662c5410f85310a4a005400f82590486093c51881af142a02d41db8aa508d206545f8810b01610ede2998021076d0b4e81781e115720acc58a8625188214cc01088c111b20b4c4f78243049e28c450a8c5d154a0ede3d5842d069f4e8c18342d385662c5426382d3027e0504518823715d10b4e0f08ab9152a087c4e5825305a62852159c1e1205e1f3c1598d4f1b160d3c3fc8ab90faa0edc312c25f1395)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c3f743998c8a2724299802107311916322869b9396304c00a801b0d3519164e68645016226bc1ba877d0ea61a744168627182601c4880469d935e0dd426584c70e4a1a8c60989c500e2343234dcc7b012d191625880b08c4f132c26382b9057626cc82889c48c17182c576462581621fdc5738b0d162228bc3a995bf0f2211c430b869b12f1188e22f84928c23132c2628c808a0f141c96e43b7902e0eda2e8c6bf17f50f3e3fd83ce8b4b08f45ac448d866e563a23fc3e9225505be1eb816e88d30e9cb5d44678a7a5792209c0652c2d101628a939287bb0fdcadb43d3806613521dfc7fb2d9d0e8e2aa8d24873b0fdc45b4393864e314208dc40502350e26162955485970e349bb42bd8ece0af2127c555189502c63d880b0848b0e3c6cd40c1804e030211ac6af24c9088629486bc843314549b541a98a8a25a20c8c0310df5015610f8054829f15340d4412f89861842095c7752ba102de05881e1157602dc1c889cc816f40bc0588af703c22aec1598b17016e30e42998021002a14ac263871921de2c040958a5101a20e6c53482ad113504ae26584c71df5034605889cc816f11e426280210036131c1d3839307461c2416a80b7193a145c56640b7802a006c11a40b181a240bc0c8812b1882353c05b80b10a6600840978d6b08fe0c2a097d02f032204ac01080150036007c4e588051381034605b902f032204ac6a78c41016214c400a801f073a110c068843d229235ec60d8403085a04c40d9886c825704ac2ed812f016e02c41598021002a007c0a7824513e6093c1658a6b071211cc215842f097a2a6450c8131080204441108a53055208621c4c2b3016202dc0a7824513e63004165c1db088610b45ff8a1907762aa20a7c12b025e02dc05884c5002a006c26383bf071228840a78d79059610bc71d4389877e04bc05b80b1056628d4127847707a6234c15980b1002a0e2499480ef139d0f4e1058652877f04bc05b80b10566359400a801f048a28d423b824f181212f4109806707120fe49948a19026221b21c4c2b3016e02c425e840114a6008400a843f1532110c53582a918e5093e1d389ce848b04ac09780b70162131400a801b098e28840a783b7059638ea0a7c3a7071104be09580b701620acc00d8b110b820914573812f06ea093c549842b087e2a8c5098d790bb627b41fb8141077628bca6386290df2053c05e918306c60e8453e8a4d057222ca1ddc221032a3cea127c12b049e176c4f6424f848a04ac60f8b3f19c909160c88b0c838314cc01082448257064409581c1161909161cd8306838302dc159812b162202c40f08d65002a006c2638753159204bc1ba8245049e29341fa878312f223640e08a7d167a025c24641c193920e6c53281c1218e2a4c2158aa2849f02dc05882b3162207843a98ac9025e0dd4122853300420efc6fb42458996131c2018cd913da509415c82bb14fa4144582412f816e0acc58884790162078425e840307f233644f68a9321f65044532897b0886438450981110dcd04ae0c880b701620acc6b284cb098e04ac20083a314423bec1df84bd162a2c2c541847708e61a743a982bf146a2aa409787990ef22a641f5923907a504be1d1840101ba1a0c399412b832202dc058824f199a04bc5278a49048a1d4c26284c922920b2c1f1840307f228e44ea8a3b057e1e0c4bc897b0256438450d86e7225639940858a410e86166a097c12f15960fd44dd83a700c245241658a5d07f229c40e08a88825f333423c8d650042006c1dd84030b8a256c8a482d506ea0e9c1f0814913961d4c2e8812f07ba42fc31343dda202141c4df89ad224626f21ddcccd077627bc1f988cd0a6600848a482cb07f229fc54a81c11afa299a1ddc01500360264295875307ea0eec1a182b907ba45241fc8413284a1e0c1bb897b21c2119c07888e301a5119e4da89b10dce110c08889aa88270fe44ed81c113ae03444d443dd86ea0e9ca1289a887771d4c1dd83750726276453d82bb28490eee1fa875322920fe41658a6d13b21e0c87d897b14aa438422186e7022227fa165d14907ae14cc01093a30e1e1eacb0e830b01a2364a127c24f032202dc05882b3162a294c3a983f505962a641dd8a8312b6100c4f9878321f625ec53590e108861b9c0888a1887770acc127902f0322321452982cb15322c541fa8753016e02c46b282b90776100c1ee84bd073a070453543dd87ea11dc2398a35155217145768b7b028a548c4c243bb94a60ae400a801b13e60264a12837506ee273c53580f30dc25a12165c0b70a6614c4215877704f1093e0c880b701620acc6b2902f049e2c543cc8b03190a294c3a982cb12b62a0c15c83bb15321de42e8869d13e612f41ba942487770a2c1dd83d38ba227ca1ddca8500ee43f2165cb0314a6008400a83f9199652ec54c424f8596005400d80b7016206441278403013235941dd806101e65b84b4243bb849e0fe44e589af13863f044da42cb9aee02da127c015003645241d380971825064605b80b105663594202824f0b9e064439e85d90f3245241d382d28323093c2ec8190851b295c5238a3b051a28da0c8c24f0b9e02dc1598d65098e0b2c3b681910f322b7c54c958921de170c2ee8a5316162bb44f983e711550b2e12785cf016e10140588d650236305c1dd83d31afe306c057843f167a) (ReplayFast.packedGroup 6 0x2b3456783f10ea61e44232878112f226144ca90f52b461f5c1c486f914e20b2c51286171582171491789e0816b024c56680b10ea61fdc414881515562b3c1be879108ca297437087bd151256fc45d923112f2257c4ca86af0fad024e0488525103e1dbc36e8691205e32e4567880115560e9c12f844723b22392048c9c90f8e189c05a8119137a02443b88cb901261f1c208902e816b173c05a41198b06359408c8627099e177417082d2899f0464313869b0b8618c4170858301261f1c6b2902f13861e642678801159518c63e3862701221324263879f223d0b8604987c7205e0b84048876f0c611a6e08c858313921f1c31380b50bcd046604986270bb2176c08c83ef07e227ba08cc09102321a6c3b789c28d37024c4e487c7205e024426584c50d362004af98afe8d37024465c88cd160504663b0809301221a6c46d8119022e27444f7844f0f06275c4bd90e12091236e34d809111b62a544f78113089a285246dc0930f8e40bc40088db0122276c6d789f291b7024408989ab089a26d234dc09111b6272c46e869b197123763e3902f012620044e748db93961d843c1956d12f523364e48091118b132cafb48c18ee61d3a45bc0671dc922ae5338a6b14be287453087df87e2249a348c4cb098a1b7434847d58a66308a34dc7731369024e04989b88c4f008400f801500362704313869b205e1f1e048873d899613248cb469b812626e404888030c6332e44e74627812626e404887c70ece40bc40589ca879f2abc3048abc8733361c57942e58ece32e215ac77119710abe85f905a81a3132c26387d50d4502d66b2873d0bb20b4a049ccdb012302444d780911826005400d8097012617544de80911826005400d8093012e176c2ef80d1016a20bc1578669139a1fdc2818071098a131c3ae863107ea1e044c088a70c4e0b947fb900d007258c205ac091002a006c6098093012e17240bd85df0bb6273406887f71392205c03480b5056a18c4298852b0c660fd43c0897912f624cc34d8399151a0f3c54c469b928e2be21cccbc51a060e6454f842f14150e6685f95c7079e28d45548a19034a351215ac091002a006c6098093012e17544de42af8122005400d8c130126025c2ea89bd115627343ae8091002a006c609809302f603443fb82af00d218c43bf8979130225ec4a788a71266270c1fa89c90122304c00a801b0126025c2ed85df01a220bc66689cd0fee140c03884c51fee2714313873b208a50b47d487b8855f27343ae8091002a006c6098093012e06140c585df056a0e6460d82ae8c63024434d42af804200541578fb11632295c22184d887332ae45598fc1150d0ad604880150036304c04b80930bbe17543bd817b031e176c4e680d10fee01c44e483990996132424483ed105e1d3c3c787df0fb60f8439682b50d961ed44c8897d0f022bfc3188a94916729145778a8f05760a2c9cd48b18c0a18343048a330e1a2baa3dec2a50f7922ae04889ae84bb097483b4899888621ae29985250de635b23eac533002a006c295801f098e35446a587148f7b132c2628d968e6f277c5438ab9155e1cdc55647bb961a2b9c4f68a930e6e2b62048c9c9012227323b5c3d929f11cde08b8c0a8e1b132426381550b6d1b9e58a860915e9139e1fb878088c30fdc1f78ab8816b1d7c3a98a94812302c43fb8021002a006c00f80b50f9e11842738091043e194441785d30b8e27044de89bf0c121b9a37ec0b10fee2ac455686e7879e24f432446cf81621fdc56d89e307e21b9a048c4e70122118405a87cf016214c40108015003614ac00f86fd105e270436785c7137e18cc3048f808dfb02d423089b908ca139c04889a9098a131c28b807101621fdc1cc85330a4a208c2e085cd139626fc4de87532b7a2eec60589791356042c08b8995136a502c22495930df21bd439644e7816a132c2638efb09cd1af623d951689cf1f3c29984c5002a006c29584c7138a26ec609809509ce2d9438f89b30dfa42d480344e7938a1f3c264801b0a56131c4d68c2f196e26fc27386172029118605a879101621fdc26584c71df6008400a801b003e20944148461182602544e289cb13821d4c3bf8979132a0efc1c489ad16ca26ca230c0b11052209420080b50f221fdc26584c71df6131401080150036007c28b809100e227144e589c113520fdc05c89791306265442183bf071226b44d987bd137e18245b39595045a26dc21789aa87131bf4a0e4245858a587205ac0b10d7a02d40588389139e204440a82450d9e26e410f80b10fee008400a801b003e272c4e089b307e21d4c114822f08c21e044d689ab12f212140a488d90426064c0d295a7136d024626284c701211b3e01080150036007c39b40918122145a1c4c0b5139e09140588811139626e465a89b2816b02d4295801b019a033c5eb8c12816b0e64367852b0036033c16280cd016213140108015003e131c1c4851700e2273c40888150e1e1aac2f2872d0d9602d4a8b82f907c61c3439587379372270411889a88e571cac5578ae911de2a7a395cb6713be277447789ee8e1b02c43fb887110f623644c295b10df72ae44438aa4816b14cc29284cb0992432c18180b48dcf1d4c0a094028d9f02c435ec817139d1aae0f084c9098e05542db864b2d6107860f080b115750ace05882b3162d1a766b78a648c8b)) (q (ReplayFast.packedGroup 6 0x2d1a26ccc1509b22d1c4f9839d13dd13665768ae9073b2004a4642cb892a176c165839d0b9a28245008a0513a21d941f2847f022e2324421843900e22d1c2e08a0a887313142638516873b10e434d839d092a007c00a81310b9a188421c87a5059602d426c8f1501220e7c228439d892a173416580b5073a196a34dc7c1205d0e762628495003e005409885cd0c4210e43d2878f073a0b2c31f80b50122131c40f85d9205e122c34d869104921b5c2478eff08a22344a3d8ec68daf2ae454389df0eae0fac23f90e12aed1a6e34d8ab9150e2a6c4ef8757228e56cc23f469b982a1a6c4008a99177e27ca34dca95154a1d941dcc3b92b66451a348ca311446200451a465b8c422c445498ab713da2b643b2822b1aa613662ec8c6089172b7c56d8801155910e60f882e5059602d404885330042318463b80b505ca0b2c6308cbf0fee1cca1cec531003e06cc21c84cb0992465c16580b5205e14c400f81b30f4a0b9463083bf0a4a005405d8091035e092424a85030042475c3b8876f02720ac465f88e50ca60e942ed820b051a18840b08e6885cb1d9c8eb42cb8a62007c165843103650b2e2228cbf0122097c31f84950a0614942628015098e02ec47283a12c960b2c14682e50112145a172c09111ca131c0b08e871cba39cc73f81dd28f50b2e26584c509150ad626484c70bca09940aa835b0b6d02d600f879f0596125404884c5098e145c04680150a06322417282b5026e475c61480b50f623ec4146830f197e45ac26c8f9b212e0e7456a89e9152223cc34a811711f63c84a2f8eba89b30a34187801f002a04dc04884c722d6406c7998ef10c4240f426c80af1d5d0e767d880391f361b5c56a8aff148e27a457d86af0cb60e7415d87068c63074c5a74627903a21c2311c5330a4a008400a801b003e1bcc154881108660bda306c4c72d0d182e29985250a56478c43645c5812213141cf83a50e4e1a346d1964a899f073c9944305885a0c1224ac4c72d0e024a249ca6b14d2298450e899d14bd11ae5208a4f1486294c50d8d0f124d0f2e26584c50ede1f2434443bf943228544008a0487770a347d8439987322c421a7c34f15f2182c51a434f869e28ac3048a28869f183430b8ae0860b10bc05d4303860a0c0c5898abb142e2bac4f886f707e2050411591048607284c5868ab7060627b2182cb0115662bfc4f48a0f06070fc411589748597132c26488c085731b2c3dc422f903202c4048825f08f20e6c221842d1bf2302450b8d79154e27c41dd94db146505263a983f111721e02030c091102e02d40308533004205243d5834e82930ed40488061102e02c45348c9321f62942094c7750609046626584c90ef2432c3a7878f02522bfc3ad87b70232262a094c75307e2567a08cc8d90df502e605788e4816b1dbc65c409381262b0c05a8aab159204a408c8acb10160fc481782b9059620345668149079623ac4be80b882932b345558acb07e2202c04885330042005400d801f043e08bc11496bd144a12140a480b9130a43d43118a9d034a084c21b80c7060d046655582d302322b3a094cac9016a024c15c812905a7204417281e08253024c05a8ac905722aac5618acb10160fc4817880d159a0b2c16980b912f2261446c90f502520c0c9fd8a248607024c56180b515562b2415c8acb101640bc4068acd05960b4c1f884c7017225e446c8129130625044bd89330ea6269404884bf04821edc3248f7b0f261e542a193d32cc904a60488021002a006c00f821f045e08a4b5e8a2502520524a7b8a3f06fa0dec52e8a710606221c54e42d395962aac1f88ac310162afca64898312820b4c1148a250d561782169cac30992131c324860520950b2e2f58ac315962aac405902f101a2b343a989e109ce261487a823107e2024426584c927e632d424a8a2514e2117c8ba8a9d0596432c181877505a50ae65558ac3159e200c8178119105e2b0c567880303e31cf48174119900640bc40d8acd0232267c87a899912661e4482f8abf0572500411881f085730fbc0f8c5d713c10466ad183bf0c0a1824512870d158102d60498091016a04640f88479101e37e465c87710ece17aa0f8c0b501262b0c5678ac9104240bc3ff82bd1595070605d88e4823302441c881c1012102d656680b1016a205c56440b5959a02c405a8825159102d65668acf01621fdc56587530efe25ec4998b4081272b2408c8a3f03e22b2c1fa80930fee20a440f881515562b3456784650ea61e044bc898112f626144ca88a7126643d4a0582b9158a02d424942b98df21e4456587530fee28fc1fa82b908231cb436587b4812704640f88acb012202c4566809305a60b8637290f685a728fc5628021002a0ab444d8a5c857302441ca839f14e242dc52e41f1947e024426580150992006c41185dd0b8602c44f0809915822b341f981410ece32e43a78acf0f1e1e9454e846b03e22aac169839514e20ae4b51905c85a702c45668cbf0e6507c60488525002a0e9c12f80f3088e111405d411982322b2c411924901622b3208cc4cb098e3bec04883a5023202c45668093158a07c4555825f195632fc39741f18eaa02c4566902f05ae07c404883a507e220043c18acf12f225ec85e8cb9129e43845388773057e2a2482290490df22974372872e82330b5c0f880910fee20a440f88151556) (q (ReplayFast.packedGroup 6 0x131426385bb01a21d4c28b80710baa140c3fb85830a86190c0ba419781ea02c42598f8282eb3da457089e7006e302a094c0f50162018424a80bb0a62205c295801b0b7618cc8114061816a14cc2928495025210fc0ba86ed0886005401082b101220184047887882eb006c09480b5088614cc29284cb098a1bcc8584129803612542ea80b5002a007c0ba8775025204c429984cb087a0f0c22e4175816a149429986ed205603d405884b3016a1a74509801b092a175400a801f087a04c41948b1881eb006c05a80f5162605ae2e9849481eb02d405d8af70036125407a83eb0baa29444f883f502ea2c042c38983108617544f885330a4a131426385170b7601c4575814116ce05ac116810b142e378422186f500c105d61f584cb098a008426490b10dc21dd4347953b0b3503d63be84950176006c05a8c410baa27c41fb8785016a006c24a85d513e216ec57580bb15ee260c42180f5152e10fc6f08a17021608b41ee40f5816a1df424a801b0b762bac2ea89f1028202ec6208af7076a03d450b8175088602d429985250de601820bac091092a023c1d0896d04fa0bea07ac3f7045a2f2205dc01b0b9a1252034c5e506b61c32030c4c52c961a341dd401b8a66008400a801f003607c40ba80691e8a04e200dc0f5003602d42988525002a007c0308819045e02c456e8197152e10ac21f81b3017621b450b4197903202c405a834d016a13142638495162617042ed8aeb0a2e27c40a08071022e231a030cd6700c102de162871880c3006c03080f5016e205c50980f5068e2c6205bc479016a40bc0cb8c4102362ee405b8644832f02441d3873281eb02d40488015003e09641298133096602c456e89f118fe285a030c01b016a024429880f500c2090c0cb8ceb016a006c298809101ea0184121819704be3104259902e843b024426284c70439090e04882530a62007c12381af002a0964099852504be03d429986f30dea205c1db8199205e090c6bd8add13e22a9c39c8a3281eb02442998525074e0e6c3794061803602d42998525023612541f580f5065a1bcc37a8817229202c41fc8b1300c22a5a07ac01b092a140c05a80910a6614c42928279032e11a437a81f101e909e624a8503016a14cc2928015003e1bb4379843d01ea226409c40f58cd20a3200dc0b5012214cc29282b30036097c41484950a06176c0ca80f50dda19a413c81f1051b2c64145d3371d4909e62998525210d065626284c70122145c071819481eb006c04880b50566209c24a84c5098e145c8b58c8910521704325825f11ca2934587862501a7472410a401b892a024426284c70036023428b401b816a0a2c05a853104f207c404882b310560e9c1f585330036475c3d7842b016a024429985250042005421682bd0552239407a86f48037024405a82b30a4a09e441583a70a66005400d8777087e10f405d86f511c9006e05a853104f2131c159882b0ef617943348091074e0fac281852b095a0a3447280ef0dc21c8434195510036031c31c88f11ac6300c069842f10da27dc500828713f1034eb118033006e39a200dc021003614ac06982d526de1c32146c0b50ef60fac15e8d63098a1a3419d8d6c84f302d4159828b0f0e140c05a82b308722094048808f0eda0a34299853119d6239413c82bd8a4a0054182428d816a02442998525004200541cd80e301121bcc4fe82b10d3a0a340b08e8c851712cc15941f1802a007c8d341c193ea0a2411389d0816b1f5405a40b9873e02e2068c6e715d102d639e81c103e2034405a84950a4a005400f902f0732367c3b3844523ae174c2ef80bb0266182c50941c1997e02d4048852b098e07043b3881b05ca1e34394873307ae0e5436141c1997e07c406880b50122149400a873d205e368422283a703810a2650689e704562ac210ec0e10a2d07c606880b5092a024439e902f03e209642ef8da083e3125426284c70a2e034424a80b50e7a07c410e8265205e02440108015011e0af41cc88c505c20ab422083ba843b40bc0488531098a14ac00f84c7048e36843c682e50b8e145c1ec83d50f4a18cc06d81b3043907c639e809101a202d48178767073236841d387cb0e65065628184c5098e145c325966e81a3034424a85d9089603441ce8495088202d41e5819518c207c20cac01f0bb600542e681330882149405d8773012214c4010881f0bb2231481783bf09160fac14582ad086a06cc43682490d220a2440089ef154a299c0ca8afe85132aa44f98a6b160606560ca811305123bd21f5cc8901210f2e068801f073a12542ed80150b9a04cc2208525017602d455e89df155a176423085c1155e05042208ab9140a0244298801f086a06cc886861710da0924511439d889a0342165cab913be2abc0a088c68517294c5278801147903462628495098e145c24a8091011e01c416585db016a17642e685c1088e03445438a9915162a544008757205e207c3dd40d1873a25e44bd898321c2210c14580d1022e27cc4f789df100240bc40f89ec81a32b7c4f18aad14822b44245846508c2050481790dd103e0aec0688ad685170a2c230816b07d60504568428b93e627bc4ef89d510025494145902f079627a21f5c76508fd0e7626c8765073a118408b83eb108221ca1cec9f313de0e744ef44d995b6122ca4643eb89b22ae44ef8aaf07d6) (ReplayFast.packedGroup 6 0x293c57f8ae9160e2d9c438887702eb253c4539521285a13a46d24129816a006c0f087f712e903d624a8061003602d455d8add15ee294458989f1160216ec11883ed0eaa2bac0a08dda81a3006c05a81e1105e125404884c5098e145c046807100c2160c2f2806901a22aec57b8a51162627c45808a330452161c1f680f51305034624a8091098a131c28b808d003602d40f0882f0b0601a42f280710fee03442308c2101ea260cade8ab9149e2bd45188b070f460aec31340f59282210c05a801b03c21fdc26484c702da04f409f85b71456181432440d1892a024426284c70a2e023400d80b503c220bc2c1806900c21fdc4f789df13ce27a44ea89d304521cec8068f83282a087475240b9892a024426284c70a2e023405a801b03c21fdc40a85cd0ca202e44f189ef13be27c44f9875d017611943c8897912f606544ca893328161be420840b9892a13142638091016a006c0f085c10b9a205431f8517011a140c3fb84bf08c202e44d38abb15ba2c4c5758b1703821d5c2b7814108ca44344bc860f0c2a1ad4ab040b9892a13142638091016a006c0f085c10b9a145c046807107d601843fb80b9155a2b5456d8a4115a21b3c861873b04562a2c52f8449141102e600d8461012212541f584c5098e145c038808d016a078440a85cd0b8203d40ed86510c7e01843fb85330a4a008400a80b915722bfc58a8ae901a204a45a38117152a112437a82ad22d63e6c0ba900e82531e4423280910996131c4388873132a24cca0595c30df2299c351839f015e2c1c444838914fd034600a801f0266285411581131e0102e624a84c5098e02442e085cd0a2e0234038801b038225e44bd90bf1266034455782cb0ade05042d1810b022602e450240d1892a131426380910a2e02342e681c112f226541f58071016a006c0f088150b8203d432880610fee132c5dd80d115da290c5718a0b08ca1e44a05873b0df2065453086a3015e2b94444838914e9034624a84c5098e024428b808d0b9a07044bd8bbb126625e485f89950eba02d400d81e1102a18fc03885030fee12fc2b781411816416c2d1810b017203444d084650f22502c30784970f6502e6048849507d61314263851700e2023405a801b03c220542e685c101ea076c328864b0c7e140c03087f70a661494010801501721bd4156916b042a05d499b81cf025105d6262947b298502e615c80b881eb018405a801b03c21fdc07a8197144e28b45118a331462286c0ba8bbb2186124c4fa8449143d065e00d8461016a07843fb813f032e08940b6887b130a070456d8b13162a267457441c1816a006c0f087f72b7a02ec56e4197816a006c0f087f7155a2abc55d899d157905d603080b5003607843fb8a2d146628c439d8a1a81eb02d400d81e10fee278c4f789df13e627943ef89d281a32af458a8adf14322eec4f94085805a0212058c567191a3da2030c01b00c2184405a81e10996131434787770eea125405888350bb6194400f8015026e1a34281866919920a32058c0610c22125428184cb098a1a3c3bb87750ea21a3433480b5003607843fb8091002a007c26385c507d61c84370851700e2023409b80b111e2114c22d92bf105e19442e0873701a211ac455837d2c4600dc01c8f0681a3024401081a50b4a30fc0ec40b189961314030868f0eee02d400d868d0dc2116c03084950122131c05a801b03c21314346872109961a3c3ba8517011a1ddc00f8015026e140c33481b7266e02c407080db01a239c2058c0610c22125428180910cd202d400d81e1098a1a34265868f0eea131c28b808d0c9617942d7877707d6103441787e500d21c842e2852b0162483c07740b1803e005409b80910a6214ac26380d501a259b405885670072243c75a94511e15034601b80b1898e588c2a285410a8e3b82030c0b50036078426480b100c21714068864b105e1f843ee95310e5901860588495016a006c0f080610122132c26284c7106a176c2e08c890a2e01c443580f5067a1a2207ac2a5016a006c0f087f70ea21eea068c4950122131c05a801b03c20fac06880f5015e35b439088f1098a145c06a821d0b8a140c33481752c46159c0008037121e41a40cb908903ae3c5a0cbc1d71d7505d680e8ef31f1e40e402e945481eb1254281866901a206dc14540d180c2125428180b1012213142638517011a034431f801f002a04cc292866901ea4714094c88b1cd903d633480331a35034600f8015026602d400d81e10a6219a441782b500d206bc07a886d266e034207ac525002a4712068c531003e06bc43681c11d0102c624a8503016a006c0f080610a6219a400a852b003e131c3c38d8f0bbe171c2ec80b105a61c8431988f101a204cc99580f51cda00dcb1140f58066588a068c0b5003602c40f08787092a363c0488c890d52188a058c0b5003607843c38ceb1b1d018626284cb21621b2c3ba80b5003607843fb80910992131c24a85d51912145c2e685d30b7601c44178835199a432c37091d70f1e018405889dd17862a92058c0b5003607843fb87b9132225f443a80b101762bd455c823113dd02ee05a801b03c21fdc3a984e70f020fc44ef40b18e5611844f788ef13bd018605a801b03c21fdc55d8af713e229445848aa714d208c415d845f06fa229200dc129032e03d40588061102e02ec41284950036)))) (q (q (ReplayFast.packedGroup 6 0x49c481188652d4d0fb67c1930f1f623924aa1902f0a12015c015807d0c8e55c20a4c559211a0d3201ac3dd1f0605247528fb11f0614f47fb851524fe4a84925859126063c9c9c58035065a242477291c908423d5c185826d251d0526752853d1f623fdc724902d1faa14240a4885f109a3b9448986bf065a15ac8da8643205e408c3e4855b25390f767c183dd07da3a942829665121e41a429e89091dca0174a2d927120460e847ab43ed9f6200e472495432a910fae07892d287bb0f748168ea51faa0b4c4848ee487bb0f747c14143828620da1eec5052cca244c42683dd26ba0fac724805721024cd478a43eb9c563c340af94b887bb3a3c74490811c050efe28a8041077d0f3e2ac835a87971c8c1e542898512467a1e5c3370f864fb21e4c42106150efe2cb818522c2026c94482a1026d005600a86da8777005494a43b7802a2e420abc01502ad0ed600a8c5e858f0054163414b802a052a1d3c01511390e8600a9084873f00547e6439d802a211a1cdc01526c90e6600a91ba872b00549994389802a1e821adc01527110d3e00a9054869b005429b4023802a008a1a3c703068649d219dc41906d60c8c8e841b597f206d2186c8f507a50c1600a805f04e60c9c85d9443108d0c0e282925c85cb0cd45b682f1178e10cc8dc42e392924b5a170c7250a310b561a1918d26f50b4e2a38c1885971414b5f42bd8072588a064c48122620dca062c015008a42eca8b8273192e03240628c5f00461eb415cc57f2a610ad600c8bd2850323f47288900805300ac488890f122623d442684d509a601f41408028856714ec9e494f0855f203c9f5428da39a0afc284954926720fcc171428ba6de268a144c535236d053e0a796c884f3015c2a08509098625bcaa4962312220b5c33493da8487588c7b487611cf108d62a085092cca588c7b491cd121e244c3b08657057623ec42686771cf259f4a5c894502820aba08cc0150a724ad468383630aba385444e8ced0f4243949c583df07ae0f6c2ff811884631efc3e2422f8bd607842f4422d8d263d82112c77907f60f2210ed283249507c630091e683c31dd48f841d78652429a0e0c7fd10022f8a0d2c8692af5065e0df86432ca106569e381a882eb46cc077416b802a481ca1d87f08293142483f41298ed21654a934119842e268a07ac1bb1e8d034668f8834817701942aa80b98a2613ea05ac41f0392596418640af8f3a1f5c4cc899b126a24ac32a85a309ca1a9a049c30721724c1a048c791283902363f1871a80d304e42ea813080c31abc45f86d28043296c7bc4015898a00547fb401f8f6e522cad540158122005400f808f0929007e21c84948037150442588ff09dd0056292853300c202d403486ed003607843fb8091098a131c3068093002a192c2ed86510b82176428b807122d60654077801f0d3a02bc181401fa0363e347789309206d005605a801b03c201a441a87871062007c00a87db23ad007e0348a4c802b132c26386a300d22c1400a860d012601a405a801b03c220d42ef8525163a14cc03086ed01220aec00f8f2720561a7405780211b6e1882010c0691425007e00a84cb003602d403481e11062132441a87872196183404985df23ae1e3c3ee801f1e4e14942998061016a01a43768ea5004235bc8154021806e14942998061016a01a4376801b03c21fdc99b960f0ec2195c2c2902b046a57a48c0401f803602d4298801f036e2c640d9845704ca3c9c752902317e20c3c74240158996006c05a806903c220c426488350f0e432c30680930bbe2c7400f80150a6600844bb830a80d301a40b580b9003601a41698061016a07843fb878723ae1e3c05d80d1011a2b7c56a8a4115ba2ab4504875b07da2e5a046c01b011a02ec0688119003e056c00a8133016a07840348823092a1e1c8eb878f0a620b4c29585c70c661fdc094875d01ea2abc5768a0b07de2e5a094cb17142e22c40898f24823308b41188a0481eb034403480b50036078424a84c5098e1e1c8eb878f0a2e01c42e3808d10460b4c3fb80f5157a0f3c37e40f587de2d9c2f7887281a302d400d81e100d2208c05d84c5098e125428b80710b8e02340ad87f715622b4c1448af715c228343ae856f0226162c8888b5a817702ec05a85330a62006c03482d303c2125426284c70f0e475c3d788230a56171c31985170a4a0234030821f1842069410a808900ce10dc37a40bb816a006c0f08069104614c4169852b092a171c31980911f06408c11e834e81730fac24a408d816a006c0f0806910460b4c298852b092a177c2e389e713e618cc4f28609204501a603080b5003607843fb8091098a131c24a83eb0a2e01c404680b9105e333406880f500d2278c4f789df13d227544f583f10176430c4c089db114e1de4a1691d70ce61e3c0a44069812212541f584c5098e145c038808d0172006c05a81e1105e333406880f50a060184230806915722acc5568a3d156a02ec2dd8979130205d45574069812212541f584c5098e145c038808d0172006c05a81e1105e333406880f500c21fdc0948c21046201a457a8af10ea6046445941298036118406884c5098e125428b807100c202d409486ab0b76289c56a8adb027e1d546ed41298036118424a84c5098e145c0388091011a034407a81290036118426284c7092a145c038850300c2) (q (ReplayFast.packedGroup 6 0x28a13cc0a509ca050406440a3a392029427280a3019109be37882638dea1f2439840a38282028c7fb418783aa4e020a0c1d51c6503de0ea932881cb03848fc40a3814a1394064818705ba09bc1698263008a0cc40a084c30146039435794d5121e528407b8eb906be3c92072c0a301ca0cc4022814105aa03de01b80f704f20b8a16aceb927823caa169c2dd04de017407288b50a520cc416c426f85ba061c36584cd04de3d1c18082d300ba4fbca668f5a84df1b2c0338ee5099a09bc37c82d484df0f3413e8fd50a8200dc07b805d0146130c13743cd80ba1b2c033814107ee104479542e39e0a3b9216ec43d030d09beb3293ef2c463da4488890f068a19ac496800d20d223eca3d826f25ae534449883cc85b358349f742cb81c238a215ec03b24d90a3601d828c830f40ac8df818684c74ed475f41d181ca46920c3cf57030e015c13184c30146074415e8fb283a3061c0e882630596035c76541d184c6074411a82cb8146015c26182bd805259920e8c0f7005a0744aba81e92a22044c5b7426382823c9a0e8c05d05c5061e72492d52055050605284e50086050428180c903a2098c070817d2396026c9448063030e38a44e382f884c7140c2728fab193905060a080a509ca03247fb81d10a7649148568e491faa49ec8ec8fb08283098c0a082d922d6029427280c91de2074407082bd2bea3b4a15ed09b0579098e0a082d9014a139406481d101c2098c15ed26f1f61098e8f585290a4603840be81d104c60af431f8f36857b05f4a3d81db095e0982131c2cb05a6426c82082bd03a215042b2947b121e076c982826311a6098216cc1410a7a47ac27280a50191050605284e50192117c272902b0282258407282dc8283117c8158e49043e133408580671faa050477282d9205911a6b6e925485970b2c7f0445f89ca02949a080c885bf14142848e3685b31be436582df08be0b6216fd09b24f638da16cc2d91f3d0a36070953e828314242a094d5121e23eca1e8913109a244447a828d1da23b5c01684d309aa52e4aa4876129ca050416f891c851b1424a6a890f20d249a41468fc488c30cf4b174387890a4ee2064c03501920e1c75243f98d8a542a1c3cf83070e0174230853b08d2140c82994fd0cfe1a1ca2a83f9204511a622f838688c33fdc282845f80ba1046a6693ee870f484c77243019d7e019c7a542118bfa0842159c0671ff1032601a830105663a947c183871dca01748169455204610447ab927120d2243ca6a951d12de06a4281863f1c9240bc82994fd26fa19fc06492aa882314ec94c43879dca0b5602e8ff7205a1414169828d1faa392416a93ee856700d41808ea5070e40ac854833f0d0a482c28a85031f0603c420882b3236a1c9c8174387870e3e0c772902326863fda1c3c3871dca40ac8168e491fee4e441698fd487ef3c541698eb8870f181413e82351fed0c0601a8301070e3a921f6c02d0a121504aa482bb04850e1e7c1838707da14ec22f43ed8a760fb21c3c3f704fa3e0c81590230a7a42a432180d51c92142402b83870ad63fdc4898685256e213481f8f26860300d475284610a760c041fbc6cb205a0fdc7fb44619f060fb422fcc3d1c910fb67b78ce91e4d0c061f683010a7a14ec80243018ab6117c022902b067e20cc34283010b224c0c2ca96d7259e0d3222fc0c520090fb6302827d046a0fb4062c0c521510d1e2ad834688bb019c7784235805a08d4aa4428d85a61414713802d051910f61658fb0857b14142a08da52cca0af4496890e87ef152403343eda2d60fdc03342bd8a82141415e43958ffa2f8203ed5710ccd006e01580570a1215049ee801b1096057c488890f12260fb447a88fb109a587ca88943d00fa19d44aa438780ae14242a0802d1096006c9ee8911121e057c47a88fb2a221354276876112410cd618e841f2a89075e0c280ff039a461a01ac03503ae3a920f1c0e3066a073c5b641d783c63e0c0eb8fb120560b2c7fb853b070e4dec7ea438780ba0c4ca2a9023070e40b43628559072a0d347ab85ed24e20774430887f25224a847934387869201841c393ee86b715641ad814887f315641cc835b2129075e0f18ee501aa45ac0eb8ff681931b248e48329061210843e080c918b1078e7d88f83205639241fc8ee503c625ba1fcce491f6200ac60293b51fa90b762668f9b0d1a145c5d342bf997a073c07890b283c7142402e945b005602842a0890f122641a447d884d20da557c0f19609287a520415f82dd112a255c49885a10e7e15cca11869887ef152472d428d80ba535448793ef20d20a349d442d980ce14147158f9705b23b2a041c011277900d601a808307eb4e447524083806a3a947c183390a7a0fd495a866907ee020c7fb8e4907f23b92113c55907120522041c5051c923b94208913b0106089c42543f78a7a0ce406c92fe87eb14f419c8f8307ea0fdc72485090d7e10448da848d205d10e6a2d90228823392402b8ee5121e244c834884d24e24cd47ab84b71e4d0fe69ae8cbd1e4e14747ab43f78a9222f47fd43f59f0614149da8ee51f62392402e945b2cca0fb601680570a0a1504488890f122623d447d884d2a221354a1e94b9266a19d44c443dd8a7a1afc847403587ba00d47528f830a7a0fb401d8341261e4ca4abe81b7039e3fdc28a8fd5205e3b947ab8b8d29a6) (ReplayFast.packedGroup 6 0x4bc2168f27037a4efc429906925c241b2097c0c91ece0b52064cfd501920b5408e83150156214c834906d068604bc00d8d0b2059032602e811d0a820b5408a850300363c9c064801b03cf386c77240c9862a02ac42a89110ad20454281803f1f0625a4a9580c9062a02ac42a89112a5600bc31f885710de214c832885b22f2459c8178ee520463d5c02f9177268a079c2c187e122c240b433484a2819340bc77290232832082c2fe83472059017602e8fc9023a0b54064812f00ba12fc00d82dd037a0fe480342dd9e3a0176064805d097e047400d82d50a82141401982b31e2e06f460e947e819313147e284c5019212fc262964905a9032608e801b007e0b542a080c905b9131608e82d50a8214142624115862a045216ec2dd1e391316365803300ce0acc5f444bf85aa12fc2a58ff6897f12fc08e40c98a06141406444bf8d9622dc7fb44958786125a1cec05f2332060c1ce8d3c823b40ac08e8495060b309c00d411d80360e4c24a811d0df2006c25f8503030a00fc13990bb2a2e0c9c182944308f6424ca3a44bf897e13147e28495023a006ca6a890f20d243e41828eda898b0b540198495003615047b496330b0619a40db8d2e897f125408e86f905aa006c2a08115061e09cc85d9517060a4cbca9d430386063fda24ac49505aa3c9c0de95330035125600d93e5087b3fdca5182d4823b10f408e8495208110f621e811c892b006c9f2843d200e0c0e18182d4823b047424a902a896f0efc0c282b501dd125e2cb8185026912569f2801a8917074c66083c302fa542208ecff709163f5416a8033003609f408e4493837a3ae2245c10d205a006c9738ee488ff09cc62b94e727be008a0ebc33d03ad11ae07f893688bf482c2e68832887b504c00d43d3a5561f9c5b943458a2a46c215ac5972da90a163e1845a85071afc140c32b2a31089e29c90188447458414292aa83f31944a2e41d78e42163a0a1c35923e6089cab1411983ae3cfa07dc0e703164f1207cd3251f89006e00d82d481bf0ad48d4403586424f6200dcfb1006a03e428281610066027c2a084c301be03ec08c805721b20a04283801b110613b442a88f50c8651a41e992a70cea0a0c0a1884881bf3e0c08c80f90a0a00d406f8160823300d407c850524ba392207ccfb1006a028c27280311fee07e407c830f062e046405e933f043e32648158f57008214e49e586bf254640b42468c55205e2c640ca4119843e1394772902b01f6046481640f9806202a44299069006a3fdc1a293a903b641b41a181f91a824cfc02e80bd043e028c2a084c309ca32647ab80f916d640aa07cc515204600c404f80a910a62154488885710de216c8b386cb12d2301c817919f205a4cf4a8e86690446458407c85971e4d0d16018803501522154488854124320b8a0fcc1f90069090e28494fa83f33e0c018841104860c5c81585390d7e12348178e1f12763924284843d204607e41a2443d80ba150432085651222243c42a9069014e4ea496b81b703b6218c7ab42439f06104402e80310152214c83493a903b6090c7248515087a058c7ab92d7204510f6020851501ce062c0bb928926b23192208c2e31dca037e06f84af1c7e0b5caa342438a12090a1a2c541290655244b89339121e06f48348f34848700c42cf4035806a3f5209dc7cf277100d605180351d4904861889636823b14142a09665121e41a447d906d28be0d1412140358a8200d428280330cf258da01ac0351fa903e6a37933d2d8a1e543368671023a03e40904035806a3fda08ec5711ef900d616a8fb1006a0c442a080312c6e140c992885320d243e442a89110276392408e843d08223e0a21ed52b20463b94815855b0a721afc98a441180824474772411d80820c442a080312c6e140c992885512225474429906921f2215c437885b22f2459c04f84c328de4cf4b628ee50f2a19a43368671107a549c7c185830b2e54ac79383110062027c0df80f9024204740279176806b00d4816412f8d5e0c5404f854100ba43e41a4915110c2219caac913510aa453c09791790ad202acb62879b070255fc3fd875b172d0b7601782b2806b3fdc01a82dd1faa3ec4992885320ca10f420880410a2a10b47c18ee50aba40ac9a98f27171a086481193971ead10f67d8932510ae21bc429906510b645e48b38311006215043658d13056618fc28184110082301c21e8f830c86191c7729023205e017c3f094191eae45dc0f38f270b2e1014864952724ae58ac9b441e7a7fe0104a9384dd0cd22d4436981db03cd10f6208842d907a3b92208cfb1027639221fbc5410a12009c159403585ba028c01a8e631f623a4474b883d24f6381216ec2dd05aa3fdc7ea8fb1264a214c83493a903b6150402e907d06860c44020851507ee40ac9a98b6b171a33f21fbcfd51f624c9442990690d8a4ea40ed854100ba41f41a188fb006213943658d130c7e0fdc811936909e219943f08307231640bc21684370c8e44647c143f78c7e41a49d481db00ba4b5c6a086411eae3e0c817818b130d0f363208d2c86bf191c696433180620c061888d2c85bb392416a8fd502763ec216cc0270a121504aa3896f2c6e243c1bb947685ab028c75242d3a556136a159c3152c6d09e6943937e821b0acc773400d821a0032064d11d1db5028e05284e501920a3413c84e5193a))) (q (ReplayFast.packedGroup 6 0xd0c1d34117822e150c01881211fa9045e772806b0a86155435c8ff723524c047c185ed0c865764897813a80a70f1c752820b0946027c2858543006254f47ea93250622385c979913310b64554a42800900a6227c321828f07d2045c8d693f68947142c2a18605006215543918e6f00d60d8c8d4913927723e0c24286432c3e455c334830f2c761bba105cea5078e082c81184a30a16130a251c05125e6128c261c2dd1fed12fe39185470062533c8aa890f12260ec41879069109a46bca40834305ae0eac2578f82894702f47378fd484170f1c752820b20463b941e3809f18e90e9ea9e909f1fa9082e391855504163fdc29c8ee520460d8c1d391390c5a4ee2105c5550e46142c737806b06c638548d4913927721a847c1902303b6082c9b7862f0c521f84878902f249a583c32388590b06470c119815b0bca102407a44978c5e1402169c53900ba1804169413b80d61c8c1b19183027644e221ec59d0c310fee079865316b90f3619585390612577c00984dc86d30fa46fa42dda24a143c0078b8c8337151c8348907190e525207ac33729fd033e1fd82f8813f3ec404f89091d4a033c1e3939d01ea050e1b4932481eb0f1c04f805f02863a940678513243a16740188089129a150c32180f5014e214c483861b1e91033e752809f078e066c0678f828503313c06640cf80be144c2ae80db0316033c04d834305ae427a0cdc09f01124c4c7ba4143813e1ae41b68280813f027c1e683c703364e74266803b00ca14f40a1419b85ba0f320a1c34103364ca204fc3cd0286027c7fb419b8d7248d42aa823512161bd41c4843b0c0615ec280870b2a9d001e0cd800727a10f361e68ee4885b2154488952b1dd91086032912c879b0f1c9ce83cd0842151c1e3855500ca050c7528fb12046190ca328f57087a140caa9921d0d3e16a424b81b7085a2c6224bc0330a8e594221ed25d22ae0c447ea40c1807a03021e6c3cd1fed10b601e818501fe235498e442182863e0a1e6c3c70286144c032921d0a7257741e685bf01de4a6a208c5bf24390fae0f2810e813f4c3c9ae832d0a7a1ae493f8227068e0c249c5836b06ce0c343e1842126ea00643798165013e3cba1e6c539044e0d1c1e5938a82874b540a1423184aa04d20a1cee51d4a0f1c0a183eb0a260e8c032921d0b6216a4118939d00663ec47ea9023205e0c441e643f7ace60f820a1c1431fed08c612787210ca2129c118919287db1c8c19091f321be0e0a1f5c0e7095e1c8c1ac8321075d0f262a38641215652c20a1c143078e14e4aee851100ca4874b05867b049e16fca2382f907f610040f087c30d7248d43d6832b08a50f1e006900c877f003474f439d8a224a6c929824f20f1050e0738041258e050a1a3c0410a2a16446a641438e4614e435c83590642485c9518d07075e199413d8143101e1c5a1a2c18b289509a68ae8268861b0cac1e44305858e0be2181c33d2c8d0b7e4008cb085b3060416c42dd8076133a11bc1e5046d0b6619e80a3003a483216ac20312950b260e485d0827715740ed80c70276187215ac32b16a50a2607b83ea825f50d462a88d50bfa1664097426d867a0f0c9084205840a082408f85f52d82591a11ad6410469090e67d837d1b7e4db46e04235aa02180c3a3868e829f040407f8602825f1d1c1e3860301fe3802083d5010699037686f9516818303fc011409f8802037202ed38d0699015e080938a8037023c155400d825e0b5402e800d07ee142400d80570486041ca6a902d28263f5202bc057001a017416a841107ee3f5202bc05d05aa3e0c4418f26801b04bc81580c100361a1479382d500ba009c02b850900360304026809f0a82130caa389710ace58dc16b891112260c3c156884d04da0032097c2d500ba009c284801b0a8225c42b39637036e244c18788a8821b315c955407b83020ad202ec05d1c910036006807a820f0b548b88509003609f42a08fbc818304340838ff7025e0b54284801b04fa40f406081ad061904be16c82d4820f043405e805d05aa38dc16f816105aa152c0db803300ba006c2a08e310566392c85d8327068641b443088f502e6041a086cff7021a0b5428281472056043428282d502c24ab400d41159c124b9c72b410d80ba0b5408681151f8a0fdc71b4115821a1b2c16a85410a0a00cc03382b31da104367fb843d036e017416a801b0a0a00cc08a810d067a05cc47c88510592392208ac43d021a041c02b82d50066141404f801b04fa150426185671ed258cc8e6890f1c5e1d841f6865711f608d40a794ec820f006c02e82d51c2254cc0de405d825e0454083801b068a01720c9d023051240ba083cf8305ba0b540838f27005e4cfc7ab41078036017419782f1007e473c5088c5704e6581493b811505aa064ca3f810706864b348b641079df2496c912810707350b7602e80891dc904be182805c822b0c0c02ec05d1fa903267e480671da5028e1e181d328f1017602e80a302fa04540db82d5023a0c54a0a801b01923fda051c05d022a028c00d82d5023a0c54a0a812d836e061406481851ca604b208ac2d5023a0c54a0a805d0036061408a82b51fed045602e82d5023a0c54a0a8541022a140c00d80a3030a3fdc1df92a10b2e03bc294839d22c1032628a8597230e125c8b082a1010501767ea82d5023a0c54064805d0036) (q (ReplayFast.packedGroup 6 0xcf400886ef0d06149c13a84530806130c58e8651106220d45d790ca898714e4201850300a60cf422d81b708a61bbc34186690aaa1ae429e852721be354438d871509e60e846dd878d067a114c23d817900221bbc20685d30985100e029833d0aaa100c5ed90bb239e1c4c9f04403849e014c19e845b036e114c29e80690dde1a0c33485550d7214e429390df0e361314201878d099336ec2d744c5a51615d44b3921c88070cf422d80110dde100c128840d0b86130e62b8bea88070cf4229847b0dde05e42f185a91a550eee6f78ded0ffa36c2092cbe10ff62f7a080c1d9085e3dc207ed347274e0f82034c053024a014c293833d04ea01a43e587c30dd2483400e874f0b523af2034c06900a60cf407e85030dde1a0c0db85270776160c08043bb98ae326a080c5390a7a121207ec053067a1bbc2aa86b900d2074c1e1824f01fa04044b285a12a76006427d83bb29d6100c0a683e087771554029833d0d7201a40e986ef01fa04042d0953b003213ec29e80f3078609f42de81cd97ba25b45c341b981e62f344b68b84820301a40e98053067a1bbc07e824f0d060f0c13a85550d72114c0dc876b197602dc8af90af039a005c080812709f613f48659471105a194a0e6c0530d06012413a85550d720d3c59781cd106a437c38a84f71a010736329882d0b26432a0dcd6b900a503f612780530aaa14f419e81b901fa0eeca9d801909f604c4254815307c2053495441319e4613241d9406980a601a4092c6df29cd01a6029833d078604c422c852700d2012413a85550d721bbc09286831aa2498c08090ca8263014c1e1833d0aaa1ba426141258aaa1ae402983c3067a116c09285a108210496029833d0786116c22c8473026203f42548125042a1312034c3c30092394c07f81cd1b5659849ca926300d259ac2df81532476537410d45db8af615dc2f242b980ca00fc01182b925b1172603285130bd648742ba928a8b8b00fc8e745bb80ca00fc04c921d0532055cb60435b8d0609d435c835a8823004409cc049027201a4a3c824f215e0aa400c84108b6f16848e745af8a620e822d2c2b51a520e821cacb9d072a2f7a008c0112d5d168665d8401016d13b608081390aee0052066c555019a47dc276459f80ca144c04a85cb082516665ce8bdd10022f822c7cc8b0381162e8af96730b8e093a2c3cbdf17ba201c5ce452b8a562d8a2b8cb69100e2de22b7cb29163e2ccc59d8b391642201c39d45658aaa12042aec3e102a61724b394153849e054a2acc01125c5152e0a880228a93190481145418aaa1204b56437b991e31241bd8c6e8a6f01ac2aa952d0e160e9a299d2e701d914c6804850b1cb114ae5aa88ef16ad07065d181c117422e7a24dcb6309362d82292c5010b8213f228cc23d0aaa03b403592c125520dba284cc47194a328c65385f118d5141eb3b89032cf232ca282c5fb2d69125e2aa8709092d0dc659d890316610826104837089e334246da8df10ffa36ca277c2ff058a42ea1fdc65301e60fec5cd837d16e113b62aa940d242a1c2c9f344e986a22e8a273cb9b16fe0de45b844d99ffe190480444d38aaa1c4c1c385750a01132e139832705611216752960f1fed02de3b580b705fd120624284810e3502de82c80b6870f1dc486841b98e4615541b081b9070e44e2264c36301d506beb2f81ae82e34d1c281824f26c24872098c04901fa04c4034824f02e1131e6f78deb100236c2261c04925c6130a1e0c5550e2a13cc31e40fd8092005c00e80fd05d20aa41e083e106ba490a0dcc053066606e414582f101d513161f093470b624d3c0ac44c3809251e4a0d81390b7e01a427d44b58b9a250a1f6ceb31cb239bc80443bb85de4d1c1a742b5856a19041d0cffd266e3aaa15acea3266e3fd2145c72306c20a2a157c6431c450a2e9dc8479075506e63918361277211e41d74153ac7e4d1c90e4149a826014a092c36322721c8c2aa93b9090a014c25a833302a604943f3828b25f6083ca984125809212141998217077659ac14d82970dde0abc1d5409facd23e2203fcf1d1ffe3d340ef8f7880a73ec41e38053013e3922029c2b500fe014c1a0809f008e0494af18288824b14f435c8559069a17e409292b480ff00ac15a8053261e4d7429e809f029254f41d08f27205e3fdc7ab8fd50a16105c77296d909463e0c03f8647091e06e4427414980a614f435c82b50ab20d341e7834126ba1c8c0e892b51a0e19a43e581490d3e1c5431594a9009e130c2519278856b027c724800d056a40321e6d0151ea2077c79042b580a6027c1f682b5008e0a2428783cc897f3c940af8f8089473c9c0af8f82879b1ae41b683cc856b014c1f6935d013e54f425180d71fee00ac28582b489473fdc28590230a86159c7938f8302be537a1f6c555261e0fb21d3c06b238e170428041cb84061fac31b40438086072c8b742b5aa963b92147d65f25b1082e035940d25d603ca09dc31105690486079828080a73ec404f80531c91045e2a1883b0ac9014e1058ea5078e014c08b81210a06155435c8ff70a724a149808f2720c63d5c02e8e2d05a5048602892f31faa045c25f86410d723fdc81785390919045e028850b09464bcc7ea405384163a941e38555013e1ae40298ee500d6045c281951f1fee4a149808f270bda0b4c7ab890d11263e0c0ed91a92272) (ReplayFast.packedGroup 6 0x4b62066c0530d72542a024c14900a60cf403492ef0aaa1ae402486f10dea1f2c3e1813d25b2180c2bd96730bb642bc18182ab23da1134280932b0e161c2406e80cd2272090407940dd81da47f41a886bb10162f92024c14900a60cf403492ef0aaa1ae402486dd25b2445497386dd00a62fbc19e828901ba43b4ac491ce81bb03b42cc93eb0e2632ec0dc404981ba014c0a4833d00d24bbc96c826900924d741e1845b08a6074c3d690df01e6180c0a7825d038215dc2ef813684d301a4029833d25de4fb406e868302924b9c0298361237e014c1b080ed04ba163c3c685df04d109765d68ba510122e6206ec053067a01a4977825d0f8654c496c857b0aee140c06e955b0bc50976029868302920cf403492ef25b209749ae83c308b6114c0e987ad21be03cca98814f038215dc49b878c84bb01a4029833d25de4fb496c8503029209741b0806b29ba15ec0a8860307361eb4229436181e242a40ec886d16762cc44048b2884bb014c19e850306c246fc12e43618aaa01ac8e394dd0e160544960839b08b509762818683067a03b412895310af615dc2f180dd031a1e32128c7a90f5a07048768452848714c41d04131889a094415491170bcd040632386411f01037628185e080d3014c19e85550d7204043e186e90dc61f24034844110260aac6a8871b08020e2c17f406980a604043e480dd0aaa1ae408086e30dd21f0c3e5852700a60cf413a8d5100d21d3c09885a9047e1dac65d8e43283613ec2e685590b0108fe29392f723da16042e684fa826301a4029833d02021f2c37487c9027a1b8c29e813101e6166404f8bca827b43b48a282aa826304043e585550d721b8c3e1805304ea14f4034874f0e361ba4293833d02620a6c15592f723da11342d484fb0b0217541358265018e03b2098c1010f96155435c86e30f86014c13a853d00d21d3c6a887c90dd214e41819117215e04c413581b70b5234042f285030b061212098c05300d214f429940698d72040437185550e3635443e486e90f861f2c03485390a7a149c0298275001a1be49d7836106c6434c9a3817107c21d3c09e85b5020a13ec2c085830b9a1754954813101d6166404f8b9b179a2f445de83f108ca1cd2098c1f3090a0b042638103858219045f890f317e904060298103193e04040298c8b026106d62b88b7682630404390810321da014c1de86df0e4601a429e8527067a155435c829b25ee47b409886530a6e03b429281c10d421c2c0da856f0582422ca8641b58866094411f92a9090e0f82098c10100a60cf435c85550e46040c1de829b0e4243b429e82431fca0a2c029833d02021c8c390810321da1ae42aa83bd05361b7c97b85390a7a04c422b85330369093623e96ac848733ec27887d90256090c1be8db5100a370a0dac26704d6427423e855c826315540db81312572093428c413181da13a42d785310262244442a81b51e82493475541b596ba2dc45e7873b1799040e08086df0e46014c19e82ab02061004277410380a6040436f833d05561c8422d845321be040c0da865282071ae42aa81010e46014c36f833d05561c8422990df0536116c034853d0206097214dccbb0ed60bfc82c82c50e3d06d60e481010e421c8c2c580690a7a14dc12a81c11eba3cb477590291c9e418c755410382021c8c36f853d00a60cf422d82ab03924b9c08141318ace150c814410381da4b7a080c0530202327c081412b8c823f4a081c053067a1bbc08082a705360a841de86690aaa1ae403485390a7a149c081813107ee437c876812b08ae06dc0ec83fb02e212043f481b487f7194c2d243f78fb61f8ca989347004604142be83f682571ae4029833d0a4e14f429c80690dde19a408083bd05420a6c15381030262437c8768457039204ac12a83fb090606e21fdc555268e14941aec713037104ae0958541090603b40dccfd502972d7c0dc8b7482574d1c3f880230e960544095810902961792098c5551aa21c6c1db813106ba20c441685d90b8603f427d847b002e246c22b435da1da36ec7f2828b813e0fea098c131106210544164131a1da36ec12581b72dca115c23d83e12a822fc2081c053067a1bbc08082a705360a841de86690aaa01a429c853d051604c4791934702e20d74011815702063044389941721da36ec1d0c3a105835b945f8410180a60cf437786690aaa1ae403485390a7a052408085a1197602dc22d8453081206dc12590df25860972125c82d09910406029853d00d2052419e86ef0d06155435c85390a4e09d413e80110496100c4b282c1020212b43ed81712a6216a42c08583163212120dcc3771705046e7b986431fa5040608d80f30cd2194c25e90df08b206dc080821b281a06e438991c70a060ad2160c6b90aaa100c4b2853d0292092c0798053067a004403486ef0cd214e42938d5109861fdc25683e109e6209c07e85b10b9a1604a9887af084610bc4368b1f164a2c841608b3889e712b41f0934701e60cf400886ef1056480c2d885812a621ebc211842f1655130e0798653024a14c458c83a0880714f41258053067a01a435c845b04bb542c0ec424b80a60cf400881490d72100c24f84ab096603742aa93471aa21c541f084c30496097495444c387c24d1c26184f302f20564123902f024b04945e544c597ba2f843fc8bde8987155407e440380a6))))) (q (q (q (ReplayFast.packedGroup 6 0x506c05986e3016e12d42d6852504da1c2469c863c81670044029833d077a506c0a483d7060642bc29e8049008a09d42aa86ef0f961f0c3a785b309f61734a81826d0c9a21b40ec8c52802301140578049029201142aa86b90a4e14f436f80b312ca004432684bd10322c8a008c6b90aaa014c0a485a10092011419e84ab01e6031c1de80112a7624dc00c84b48167155436f80530a7a1ba429386830092011409885ad0c9a2c9c02981490aaa1ae40228139182259cc1f080f305fe0cf43c685871fca052c86080b30e26081c1e0413989021fac31e40b3ace60bfcb5c80b28263155402281310fc2149c59141318a7a052405b86e900a60cf41de845b0dbe1a1402480451a5603cc10781d92a06173c2e685870a622ea205bc0490c9a0112024c04500a60cf413a86b9009202dc090c6f50f961f0c3a785f9246902de0248045015f0d6c02940498292011402985270092075c05780b7019a12f423b894a819b100418140b7815e012402981490a7a0114293833d016e1b8c06681311976252c230820d08fa076422b40cd8aaa0f641ea83bd28365b1c385870928a62d44b1e8212816f14f40a480af01e6014c19e8049008a149c13a85550d721bbc3e587c30e9e16ccb3986350902033405b83e108c2081c05940cd808a149c2aa80530292012419e86ef0f9609d43e1874f0b6618ccb3981d7022e0c0c1de90af2836179426990ba815f0524024853d008a149c05780cd01da0b5409081318aaa4d1c2d68635092e18ca090c053067a155418183bd214a506c24b919a822f43b42c582aa819b4abc3879452815f014c02481d7029214f402285390a4e0cf413a85550dde1f2c3e1813d0e9e16ccb398635039608040fe80ed07c20c0c1de84ab215e506c13585e509f606dc2c18503015e3accb079008815f2f2c5ee880b1739012602981490a7a011429385550d721b7c02480af0c661f9ca9880f3041e031ea8580b390da076459b40af8b5a0112034c00f0032560a024c053008a149c2aa80490fd61f9ca9885b32ce618d40fe83e10956014c02281490a7a01243f587e72a6216ccb3985550a4e18d40fe83e1077a080407686e90dbe181419e800d08b608ec85d87130a0213e400b85810ba6161c5ee8b1b170e49845e040498a4e155431985b31a5501160298049008a10c4a8b4045815e0124029833d00d24bbc02286530956127ca8d807f0b8259cc17f845f02e2097c12b863f019a155435c86f527da19a40cc8117048605acb4f8d691a3600de0168037006637fa03fc55522e5011603480af019a0124029833d25de1ae4059932b008a4d7407b828925b206dc2238c0908ce4fb433486850d060664063850300fe027e080809e818f471ca6e870b0af644e42cd8d4528e101fe2b5891110fe01fc68d8003005a00dc7058e1326c6383203fcf7900fe383c70c88811c7102ce057804900a60cf403492ef0aaa1ae405986f50f8611044098145055502ce02980af00920cf42aa86b901662fbc36e84410b6d02ce02980af00d20334024833d25de15549f680b300d6031c6048120818f155424f84ab2572091c89c870b06de16c460840b380a60cf403492ef00921a0c5dc80af019a155435c80ed0262031c96c8bb7016604e443683c308220516200829a82730dc404f40b3976e2ee437c8b31016621b421587ad029e04e2059cbd1171e02cc38e4131815e03b4029833d00d24bbc024868317721a1433480cd0aaa1ae424f84ab018e05ac14d811704860dc408180b2822f0f0c20840c78092014c2179516815f0124029833d00d24bbc13a85550d721c8c1e592b3297e12bc409868317de111c220828f0e9e1c6c995839109da2caa024c053067a01a497786b90292033402486532a3602bc37886f50a6e1f0c07692d90c0615ecb3980c72a2d037608b8ed71e3638dc7a590631d25031e21d8435055632ec3b590af0c2502be0248053067a01a4977845f0ca6546c0668669015e037412181811f32028c3d6814e815f014c341814900920cf403492ef0ca6546c22f80cd04ea155435c80af0f862fbc36e92d90e9e17b488a857f0af615dc97386690c7e03b40988ba90bb213d42cc834f07361f3c86f871308a2052c0db80c6826303b43298503243a0064098814508a20a84876835d0b31051621a90df0552445c2cc40af80a619a4024833d00d24bbc22f86532a36087c31f8149019a155436593ed0a6e03b496c85ed04a2180c2bd80af054243b40da81c10f9e1c3c38490df09f2115c28181b7028a031c1be837716f905162958b60822f38e49268e94818f031c76781171f8d031e99b8e8e815f15dc22990df038256242ec8bed239d01260348149019a014c19e92ef0aaa1ae40248fe5015e1bc437a87cb0f8604f496c86030af659cc2ed90af0606118415591ed089a1404995870b0582163407684eb01e502be0a48053067a01a497780cd0092155435c86f90cd21a1406e81b90f862fbc36e8603222a15b42bf857b0aee1a8412e90a9265603dc144844d0876027c2a0963b0e36031c6788dd91b1237946d88def1b3a1d940a28463015d09767f28243078604e409b81d3215e0a2a0dcc14900a606e402292e7051106e6029833d00d20524066804901ba4bbc34285310cd24b9c07683a10786116c22981d30f5a437c10a86030af62d1481440dd80d2) (ReplayFast.packedGroup 6 0x4407682fb027a161c2d39543093504f619580110dde1da4347878d0cc2197c1eb83d51a7501160088337095e1bbcb2087ed1b7643b43b4845b008a09542a483ba80d346fc0348011027a06e401f9517064e42ec23d9093086a473a0eccdef19e2185c6f241d797ee30ec64a8b8b18f9070626381c11016200c6fd41c1898e36f43ff8db8837304f40088069222603b4a8b90bb08f6424c1b983d70862434c2cc96b92a2e54cc21d82c1166d06c60e481b0836b158c488885511ea037401b84d4835f36b46e988011ba904f6817801100d2444c25790bb0d7e09cc1998ce7027a16641c691cf17de0aaa09ec2730d7e339c3e59117027a2fbc8e740dd9ad203720d0cea9033359440de8f2a831319047fa4175995a0b7c6474125a176047635e9092822f1fcc3f683d50e861e32029c053241504162e185d909f501a6008811d00d204e485d40b984a6095c0924069823a0cf48df8069020a045c05c411dabfe0cf48df8069020a02e400886cb0fe605d46dd811d202505d619e91bf020a02e43778683029728443c640b98dde1a1464e80b8820b0cf43778011237e1a0c3428669213212bca9a8c9d0a2e387c3f98105228a0a846dd845b03920e82082c7f3095e54d40828dbb07d904162578f530f1a0ffc22d81b704aa0ad46e44069a37e004419e96290dde01a4082849f02ea42ea082c069067a1bbc341867d0d0a58a4008814b07b60f54352878d0d7a0414a438cba820b19a408292bf2b9e114c0db82a7012e03b42c385ae82970cf437786830cfa1a14334962900221fcc0ba8105209a4514150845b036e521c1254105820a00fc04b410581da052c08241758cfa509c1b98c5707ae54c42d48c10820b3f946dd812b0f1a2f2c1eb85c30bb24e3a034c4af1c3e0cf4377867d2c5200440828f23284e315ca9885a90a0201a4608410585320bbc82682e90546055c608408f820a05e404741719d3606f478f416b90fa395a091c22b0245056607182e4829f155c1d341498d920c32094c515025104e61c582448263150c0d0412785ba4b12091c3e907a104861f48b42823f144411040cda0163d3c8558edc818f00b420b40b98a2e2eaa05bc0ef179502be320900a811f16ac0ac408b8f521d3c2bd85770bcd014e2e9883280230034008900c808b2ee4ac483b2802300449ce80b900a601140eb801100e2194c04f808b011e30cc85d408f819a075c19e82ab011e11044ad86ee811f03340eb833d04fa1ae4155846125ee43b4220842b087e119cb2b86ef03661c8c8a4886d0a11022e008851300a601140eb80b9013e194c008811f015e022c178855500ca031c19e82752aa6487405b87cb0f86593a045c05305e2019419e8555011e022caa9921d024615ec09081270dc64b62093c06500a61ae437885410a7a4d22090c053067a1bbc38581208247014c19e827502721c2c098812180a60cf42aa86b908ce03bc0ba8205049a114cacb8456823f014c0228011067a047c2aa812105e6051205bc6ef016e1c2c2738fe4818f02e40298011007e0cf4022811f03ae09d42aa86b921da04f415582b10e8e1f2c3c481450b3e04e42338453049a44a205cc0530022011419e811f0aaa02bc17980b9093e051205cc05304ea004402280af018e122c05c40c7867a072406383c5052e597c1cf841b03ee06c2063c1c9007e0cf4158845b08a200743e5841b035e07ccb6040b9815e014c008803f0aaa019406382970046054405c40c780a6004401f8045099502de377870909e102be0298011007e01148c7409780ca144c8664045808a02bc05b805304ea00443418045051e0cf497785550d72194c0638bb9012e0bc415082f30532302425e847308f2259436e84590d06019401f86b90a2648742d495310f5e5b9c8f78123024e3d0a04bc6b90aaa031c09089650dba11dcb56847508f211cc24e8053067a011497780b7013e1a0c5dc84890ca609d4008803f051e019437c8513012e02640ba815b265606dc0a78cf719c2052438e414f829e3e0411c91c3122a15a42a38eec829f150c11b85691232225c11c8ec2829333dc67a87f919e504860298011007e03a60328513049e57ea063c045002204840298299018e014c19e80e88243014c022827500221a0c1478053067a00fc03285131efe093c90e80990b5205449ba95310f861fa420e82f708a5031e3e182b8816f014c2aa8011016e031c0298555093e048417581458a2603f2090c053067a045e64f85c4818f014c19e85550022019401f80c70a26501c0c5921d04aa02642d885a905425b0462d953081d30a8414c845325b21eb415c40c7808a014c19e92ef00221a0c2aa80b70f1a019401f92c9067a09d4289818b1e86172490e83c303a60a140f040b7807e0bcca1880b385e60ef425581890819021e0748dea808b014c008804500ca1ba429385550d72144c12780fd243a16a4a9887e9084d01261ea83d70a264dd42dd404580a62844008c053067a09d435c804500220484029801103ae05240228049019a02dc25e85ad010d012602981490a7a0cf400881d7022e012402282750d7202cc06381390dc602dc07985ad2ce60bfc1558461078a1d3c2828423086621b42b741398dde04c63e58bd4818f0cf42aa85b32ce60bfc11f40b38a7a149c029801100920524022833d0aaa0f5c18183bd215e)) (q (ReplayFast.packedGroup 6 0x1f3c1238deb03b220e45dc85c70d02136a082c7f70209044e12f8112822f045c87685dd0b9e17640b485c31b1a30b46ef8dd52b12379c6938077024105a62e785d909b5040e3fb8103077503e632087f700220cdc0b481950fa6194c07c419582d2010c29c87f700220cdc59a86530c822f2c19b8d550fee05b42548391032a021c218954e832b2ee486986810ddd05b632087f70776131c029911721da34846c482871f6905a60218011066e190406587d301f2117c1ba85390fee0cdc59a84af0fa6190407c8be1022736f410f825504b609246588c2d19fe0fbc231813f092223ac43a816d02d2042c08881131b1a377c5a785cd044a06bc03b80368267065475440578a72012c2cb81d3030204cc02b925e832b150c0d080311f6904f63408bb8822b3cac0de8ea88087070c09e8043022a00543fb86530c8e14f41a08fd3091e36c435f86f3088e10c4a3e9328827b010c0e18011022a06d48138ff50352244442a8ea3296e3f4c18895331f5d0366016850b2c45010e08a80150fee027c3298195038604f47fa833900864e440e7932701b2391c77184bf010904f69c88ff51eaa391c976813d1dc5065608a8ead022a00543fb809f0ca606d40e1801120723fd419b80f90f9e00cc0ca800d179606fc8058f2503ae0e444a841d79b6207041158c2b030a172c2ef94dd01d5070e00a81151f1506d60088015022a3e0481c8ff51d4600ccb7181948333167434a84fe81f31fdc07c8def0912444cad28d2903de0eaa0a4d3b70fda1ea41a6413d81b22f2a014c55700d61f4c2a18641121e00a4a22890706861a5489c946b0a01045632080150fee004432980cb0fa604166f785a72226040e08b8d28819700448164015802a408a014c55700d619042a687d3122e243ca228939120e1a5491685010a3e10f200ac7f7002203d408280290c821f4c00a811501961f4c3208def0206003471e41038206547208acdef0a9a01c428594d71baa040c28b41058fee004407a8029002a19043e98def001a54747f48103a88a1a540a7406981b601a2065c0db17c101f659a8d5e80d31fccad281ff019500d60448fc8805300a42a18641002a004406b80351a463ac201ac011002a19042a18ffb01ae3aa401a8fb50ad2244442a94b7061e23d40199651036e02f42f9819902e6140cb2e8114806b15a44888855296e0c3c0199651036e3ed42b4891111ea142c06b81732a660682014c015002200d47f1401580523b8c00a801100fa00a48138ff50682560403494d50a16391a034c90f20d249a47234015802a3f74014c0290fa6190403e87f700d2005400881030a7a46941a08105166a37bc6af825f06f236f2082c53d234a0d049ae81d5166a37bc6af8d7504be232c6de909306fa349a081c0151da201f401485430c8215a448789071ae21f4c320853d014a087c3fb8011234a0d040ea8b351bde32c412d824904be30b467f8dbd03da0fbc24888e9110a070a014c07d0fee01a400a80111de63ed47fd91a526ba03840148e4c81f337bc2d38db080fb1fdc0348015002203e403e90271f5e3b8c7ee8ead001a0d2401c85450fee004418895fd264a0c04b40900b05ae216c723809722f2004c1c08803065605243f68d5e80fb19042a18015020601f47688d231cc501f608180f9007200543fb806900fa150c320810506920c042b4890f20d24c8409e8e7a820b040c07c8039002a1fdc034807d0fa6190400881050a8619042b4890f120e35c409e8e74820b150c10f96511a5a06dc18795cf1bde2f84124825f01da096c67f8dbd00e230b40f681eb07de4352081c7f700d23b2c00a87f700d203e403e85430c823e5c1a48569121e41a4990813d1e7d01f60088fb500223ba475480390c820c047ec40298142150c32084c10a160144a6b807d00523c6207cc7f700d200540088189200615a4488885501f23f1c74a93251f4103e60c48011002a1fdc0348ffb200615a448888550fa6243c834890702060cac08281d32b9e37bc5f0824901f233fc6578e5f03d239da082ce6b027a35a408296510792397a09ec32b0d7e09fa082cd692ca239da081cf931d924e846b881db195e3cf207ac7f32b4a580200ac1d1002903767d684211e2500563fb8011008a444c25780150b32039c7fb8e49015f39bc75240379a2a330c6934015808a01a40088337095e445cb1090d301ea0d0c1d9840b07c60f5c87683752226087c365800d0a9202bc2e785d90b86092412a813510c6005495e81d71ad205c401b968b020a13e40d08569009e1a5448b890f127241a438294b50fa63bb200ac0110cd208d485080150a7e157c0da856909fe2444487804f10aa41a406e94b51f2102be6d88d551bde3624690846509220a1c47688af0631011602283412c525a4c1da4045827a011408180ae837304a45dc40af8022169c00680af098a097c2a48086815f14e45dc88390d0204a426d80ed0bb2143c0578bca827b0044022810300d204f408b839501da14e41a38129261634ca09ec0110b0e36ec07687f3276e1fb402083db07aa1ea417c9301012e157a081c53901730cdcb0d40458022011409e85870b4e1312022c06903720114008813d06561bbcb49964105921fb46dd80b904be096424f8507010e040c0ae95df21263dfc00680ae827b01a4022813c83af32a40eb41b9808a) (q (ReplayFast.packedGroup 6 0x57743ba851100ca13940388047099a408c02b80490d1619749c192e5022e16e42de8d891b9237ac286948c809314ecaee80492c15015e29d960b0cd204f407095dd2ba6190c76180f51f0e01841898f6d009319fc086401f8002007c00680571c823e0ca5391c9001a0f3200fc0012046012402b80f1214e42cc15f844f0892110c21b821517be2e1c5ce8b9316961d7c1f28797046e007c7618e0703be3afa02bc141000101260248103000101260008049202e061c0004049800214ec03e902e80033a9408590230002012418a805710aa4c94055814f1eda06ec08c4057922254ac7c14049801a0c54000810b2046150c0248f830c8654ac6898911005e215405584cd025a3c7a024c3150002042c0328511009203bc9a4925302922dd414f85bf00ae582a024c10b0002408c2a181671a2615a40178911122e215449c8315015614448e38695032a0124795860706861262000d0230216000475241058aaa066a02bc52309f500061e383150082150c91e809705ae015c69185691a26244448b890f000200bc42a917920d202ac1c281b7091204147db883d0ca2446409081db017e3ad2082c1b703161254082865104920b0a082cd5518560a7c14e8de91b121d8c0914057820a048402b902e8243165c09040578a2a301c0208315012e0b5c41e814f10b645e41bf8385068612240ba863f00ca062c28a8056820b18fc020809705d60bcc0c692a1080a165c291812922c246548a281052141063641e8041012e0b5c18a818d1dd63cb42508973206a0fe47ae418d907a010404b82f305ae04140bad02d09423b92085c10b1d4905ae3218e808217408c085817502d6150c1578d231c5505d618a854302d60abc2b48d13122200bc42a80ab1c3a0d5c708416b8a86009c68981678c863e0a0a8c2fb16bd042e817810b078d04c60e991888217408c0858130829f4c949df8f0c8263143c3288ea509660bec18a954316be292c07691c70d2a05ac7248027026240b2085c3c7029e03b4287827d043e13345d48ee502a2042c0c08597163618ec5da8589124a211443d922302ce2e1c03b82a116bd054602681510a1e194425981c92896099c25c909d03ee05d403f84dd0bae1fd20bac5230a5215949a3942f0fe905467528f2727663d5a0a7c04d0a1e155c03591c700fa149c294814f02ea06042cb863b21464b0409a82a5217101f6287804d09be1374343807c829f53742d885a9238e155c32884b3029e04240fa820b130e05440c68d60829f53742d491c700d6498c366816f0d49035606a814e834301942bc85750826008a02bc10500ae15541d1921d0f161c6c2d483870bd5065628891c700ca432402485972c2a45820bac5550a1e19449c185970302093c29485eb12c61e2c07e416fa32e464a0b6c04d08fd05ae8c994dd2a3e16a48cb416981c204f20b2c74727ad05460fb841b036104868b085150082137429191950cba48f40c5941f02421ddc118840480fb155c03594dd238e480c2dc85bf0cba01f4117413d8a765774b0590a724a604f4a3140f58a7657742c885111f56582c02383a301ea08720a7c51520a649fc85390b3008e017c8f493c5053e41e4a2c82c7034657ba0a4d5dd0a46010428884e124a62dd499d813d853e0e72099c09f1795048602095dd09c2148c92b9194822f529411280988227022c7ff4111a66214bc3319194820b14542aa86c5074601fc8ca85f722fd023636294b30119040e28780f9a0a653f48e3865d250103d692d80650eea48740f880cf80ca16fc0a8834f288d02de2878ba881173e6cb44404980ca145490e85b10b5201242ca85bf0d82511c2a096c0809314542aa824f2bba458429480490a8203f203ec3890b7220ac3d3808b0699016618a86af0692154442e84a1211241c487c93a12afe1c0415d952100b211c495d4053862a014a02bc5112325014e1918b74808b173c0b440439f5a3a846918fd0806f14e4952401b808a010c3fb801b006e014c37590a722ca09543294053808e138c2e69052806f006c3fb8653043e006c00680110fee011488980f90c82010c29c87c308be014c3e98be1022e044c6fd825f04aa096c12481751b7a30b467f813f06d23634225807d06f20df46ba8037058a033a029c00d0a72004402b813301ee0bec029954316bd014e076901d029e01ac2ab850f041613ec85185b909b5006e00887f7008a444c3208043020a1f4c00d80470c820d049948d55088e05b200dc0110c8204143e98bcb0fee011488980f90086014c07980b700be1fdc07a81c1088211146c48d5500363ed41438d21080205bc17c401b8d0a006c90540f5a22e434c205816480a7004432081050fa61f445e587f7008a444c07c80430fee1f0c07a805301ef0d1c9c5822681eb37ac0e08447088210c41238259194236246ce8cf1185604441f487590771014e02991171a4205ac7f140458022190402287d3020a1fdc329800d0022190402287d3020a010c29c87f7022e03d40b440878fee041408187cf0372021a022c641008614e43fb8011008a011c1a080f7166a1bbc32983bb027a021a022c0f90c82010c3fb8011008a194c6f6810502062f2c3fc80f3037237aa022c00d0c82010c29c87f700220114090901d0a1e53742ab85c3029205a66dd825f0989048629c87f71bda04140818bcb0ff2) (ReplayFast.packedGroup 6 0xf47ea40b18a8604e2051d43f25f9023618a84d6807b005401e80e1013100f601e80db002a028ca0680b100220232058c72d0e16144c8e340a381ea00f40338011011a0f1a01ec03d1fed026e9ce8ffe807b3a9401e801501361cb477280a3007e04941e340a3878e3c9c289939d1f62408c188897301663d5a04dc015013200f4008809b001a0094806409b8fee4de4a5b885b10ae3ec4793902b22ce23dca9796990db24eac35886b30eba1614af440258966155401f8513074602ec91e80972aa650a42d485b12d821c240124095a0d64e8200dc5550a26554c384870b003500f675281d302fa005404c84b30ca209940ed803d01460f0c69a8017026a1cb42c18ee5001a151c05885030306066c806403d802a0264259817d03a6194413281db001a00f404d8011012a015e02b8edc81374de4a5b8ee510a641a42a380bf009e40ac0a78fb0812b07149ce915d02dd018e04a809b00c60be2059ccaf05920a0c0fb852d2b16554a04cc73300221cc202cc85b00b2214a046d31701b6062c00a851301aa5034a6e91c70842026c89b94290b5216c4398878b0e8a194416740258ca2465c06887870e9e1074243823d08aa0a7422b401b80ca144c90e85b1049e129c32885a90aaa13f41d1818b232e03443c3878b0e9e051417c841d1efe026c2438b4f047a115200ac025078e0054066939d00363f4a00ac015004a0f1c00880cd2592319c0b48041273a025c00d902705ae3ab404683491dc5023684f8fae802b00941e380cd273a005202bc00d20223e9c18891dd0a060262012c025011a3f82012c0cd004a015c04681690166010404b82eb05e61444633827306460322059d39d020a319c7538ef106623eca02bc057011b009404680e5019a009428a883d01660234020810b273a025c09582f305d63b4474784b71e2a00bc696830f04e603260cd81108167009441e808d019a1fdc06484b7024200340598515107a0104139832302260efc76e8f1f062a00bc6ad88051a590326012808d019a1fdc06487f702320486094814a8233003428a80b3107a010413983231aba0c5474f8113812e066c08c40c984e60c8c62b87cd0e8e1d145f3408d804a456401280c918ce0334046939d02563a3c7cb8317006234b476840c9821602367528025019a0234064939d02423ebc786802f1a3103260068fa6811b00c40c64025851a00947f080251f8a00940898e9122d6032401980cd001a00fc7e7939d0a26025c7ee82f305d619040468d2c822700947e480251d2245ac0668025001a3b4c0198fb11f9e0c5c9ce812b1a5900960129005004a3abc012916b0312033402b845d007e025c17582f30a264e74089808d861e09cc046819b867601fa0cad4b31a15062601280cd03123a647d2800d1fde4e740ca9000831300940c48eae832b150c3208d2283130094066845d00ae4e7433c8113806634b4082c641206d00960ca80251d2501a60178d12804b00340ca80cd020a0094034851303cd01a63fb8ed501b64c5c4ae8feb00d258d47f84025801a3fb49ce818901b64e7c08980251a3106267648ed900623462082c195019a041401f80f5012e0bac179939d0a8e0c540c48569226a0d0c191888f23a214bc20c8144820b151c3fb80f5273a04147d841959d4a0334019818d9a3238941e3414f807a216c42b889f11ee4eac84b959905290386070814e81330d24992909f10a60b5c8348099009e4222066c0cd03030034722417589f6555c2a540cd82464b5406641398a8e1962066c123031605d441e93e5019a3f947558011001a407ca2382d7208606047db40cd907a004409c83bf0022157c11386810cf614e49508347001a08643a7930b02e21efc379830f0156033442941398a2a062c32880411a9a089c340867b068e20f4a2380652c2a13fcaa985b10b7a14bc3a787bf106a20ac09c84a7257e3b320c0d5fd1dd505d681781230ca2004425987c9106a20c43c392bf065658e4377416f89661944289818b1efe34d40e9965d038a0be48ad8264824b049404b4167aa02479a0a7c1d5068905260338fc8827b454c9f4412d8a1e074c9c1804b030201ec2cb91890a4613842f5801724ae13f2091c0011fa904661758110821b0c5c6d4410b801a3f3a02cd179127241a402c410589b2348a061c15b0c860faa00fc643003d0186028945480030004815401f834a5472000c0011fee408c00f806700c2041477285431f0654ac0f2890f20d255ec06194cd2059041603080672046007c16585431dca3924045c02d01b2142cb61954a80c3408c2a18061011638ac7cd80d8811741d4724406180ce408c00f800101163ec41898673001a40347c18ee50c8654ac0f2951300c2243c28f86ad020a40b2045c0e1011503d60068fe8803f007c1e340d5807e4e7a00fc01f1d490236998852f0cc6554a00fc0d501ea408c2a183150066344cb1b86430a0602347c1863f003e40b49a68fb0803f019490e824f205e16c4253801e811b019c7c1808d007e025c16b8174811b00fc0328555243a40bc04b85b105e60234b6040f5a04603547528543062a5a0472440d580023fda03ec8e50115015e006901a8093190c7c24001800240aa00fc065243a0e8c2d4816e8003012400f8001204603548ac8f832a5600344878329239245940db80cc8093000429d801f2c16)))) (q (q (ReplayFast.packedGroup 6 0x514c88d96cb0a4e0482047cf9b0db102160088eb080ab01549da808500263b94008902b0166142cb129096810b3b94050805500260214028850b08723e0a042c0c9011e021404f40a18026015406d80a120563b94006900d0a7a142c7c186bf26ce3d5c9c3935d1e4d036e05080c983a240aa05fc08b1f65028604780851dca027e0458fb0811f151c2a28ee8810b142c71390972c4a3ba202ac01300aa3a9448f80112055015604280552056003480680a1011e027a057c1b702e63ce2050c00d248e4032047c557011d0216057801280ab004c02a891f077d0156009808500aa247c7584055923e01549238e82810b004c48f8eb10026247c59686af0a16535448790691222453c01696230cd619bc7b484c11cc2028402880c7010a06b491394b5249e0fcc36a846d027e0d2c3ca8740815b036c0ba40a38d96040a009cfd500263922025c6430219004e1e3801300963fdc008853b0aaa0324a0980cc8097004c9da83c700263fdc7728cbd24d6014428790530a763e0ca2a804b0a3a03447aa404ba7063c9a009cff700263a9405683c701be02fc008850f2a3e093c035820906c6233c02595e301be3e0c34b8f8306c644e40ed8f270946043a025c04b0b2e4d3c07f80a309c204dc3bb868a817f578c7c19023121a3d5a056cff71d4a004c0568ee5002202fc8158317016502fe2a3917110a641a491381db235e0d0c42a89111f0657ac4b48192815b0f1c77280112056003c0568317061e0d64362941323e60c1c7d7801d01ca04c48318f0c815b003c8b88853204641a42a793cb1ead028e2cb846a813f155c03588c31ec202b470f8693033e085a04bcd2d0c8e3fca009c0131fed005e91b931f239d004e1e38017002501be95f8452802f005caf1902b0a72155c03588c3248e04140834017a05a01549238f8280270f1c009801701c240aa00bcee5002e013428791252ad601bc03680d10cc648dc41f9240802f01442a38ea5002e3ed461b885310aa41a448880bf03b6003c7c3938512d23d6c1d69034802f003c00b85031f621abc0288547004e30dc18b885b10a634b449c90690c7e494200bd4d503220ec47b64013878e005c009407b837e594200bcee51d4a1b2c04b809f0a1e028c18b830f095e005c03d8fb0814712bc01391711a5a216c429916720d246bc1a180a3204e40a499e96c50ff619a4404831d20f634fc9db830881471b2c320854f01463d7204bc0511d4a1b2c04b830f062e03542588651025a005e8118f271f62418c1398f572c0a0724a3f841f002e114204bc051016245c44299069017e076c06a917110a641a48d783432046153c04b8f56802f0d4c00b40e5883e3cfa04fc0eb013e194c3948bca81ab408ca2a8f8280c31f24089401380260394757806101623b9c8128f5920c6153c7949069121e03542b440e59d4a14e435f848d01ca4a145fa8f572046418c77240e5804e02c4b288569037a243c4839285022a2fc41608f251ae23ae2009cea5004e004c81540619dce40940308f848027107c18e80b10a721afc246830b002609ec95180e5013e59440db965f0ba101260249024826b05ac7514133805206a2095c0990e121e2cacd40b58aae01ac28794dd016a03cc0238fab02e904a60239329065a1afc1da92a3212104861958120824f1cb409187f70035049629c86bf06563ee4a5693b104c5048638890a304dd04660088fe0822f013485d8685064e09cc62682ac82271c9ca0b40d58c7e04b2007c0d5001d0396287811281470724257831d083e039422887730145005e20f81c92a16071c1de852f0a6a1c44b1f81b3002e1402051c7cd0d92028a089c6bf083e0b24185852d04f60b4a088c98f0aae01ac0884107820e387c10b4111820e0a0206dc5390d02036a083c3df02aa14043528663020d041681081ab1f71034628780d1224903de294850f279903960e4969a801f143c2a991250b5a1934ab5800f00de428435284df0e92149c88d863304061fbc86081792321038629c812681b74c2c02e40d58a1e093c2aa864d0b5a55ac0e5869f02f20f4c77740cd8a76143c82994fd02ca1dd494080cd02cd0346ab5806f2141033628794fd20a614ecab583cf2401032618f91f304f2069c1cc40b58aae01ac2d885ad050102cea098fb0812f0cd429a80b4811f08b4b6540638642553a02bc3430505009629e832b0d7e0f7437a87c90131006e04c86530265005600a800d003600f48ac939d1d3d00561e3803d0a2201940478015013212cc0208651012e009400887c9259251b411381170dc258540648452804b005404c80250e59006e00a801b0e5a026401e808f00c6015c00a801b0e5a00f405992c9021502ce04780150132006c39687c9007a14e4259804101660194288946d2c16045c370867b0ca20332059c10b00af005404c801b0e5a1f2401e85390966010402b80650a224b2406840638726193c3e484b30082062c28a822701ee353437087dd105e1e2c2de8b4f00c618dc11e845a80af005400d872d007a0e4c41e80410316015a047c03d002a02cc00dc015007a006c02086c52a72284462b82730e160d9c1b58195244a088c1db808f24b5006e00a809900360f1a012c02500350346a369285022e582c370867b0ca24e74066c09708a64134064d2bf23ca4b92059d3550e59015e0068056807b) (q (ReplayFast.packedGroup 6 0x3c05886cb000a1444829872d0cd2048c3fb81010ca615a4488914f0da21ec404340198026003c1ba86cb0032006e07781268033003c00983750d961cb409187f70202194c77490271f0e07940698cf08027003cb45800f0d960dd439681230fee194c080800500ca15a4488885500260c5469193bf1aaa00640128f2502da3eba00cc3231f69004e00786cb06ea1cb409180052ba63aa474081331d45003e9ce80059c9200b47fb83c7000a00b40098375004603b400c801b008a0c54013817f10a641a4015850f00a2093c772800f1a5a46bca3090230c821b141a181db03d240bc8ce8f57084a05e403f83d9227d0146015802d0026006c365800506ea008c0768045009b1cb4029402b803600b4009804502fe215c426885320d2216c8bc8315000a0dd401180ed00323ec40158ee48047008c01680130036011418a802702fe58dc42d88550a36459c48886d30ac219a4028804d0a1e137a028c01b005a004c18a80272c6e150c002837510fa3ec484f834328a6408a011c50329ba155c0358019000a00b4009837500a20134139802302ae15f402a917b06da093c8ff820b258207fc12081090b2e11a202ac045004e00b4009837500361b2c39695e30246346481140518a06471ca6e855700d60064002802d0026006c1ba86cb05f621f47d88045213e0d0c89c945304164b04668952d03fe0144396951f02a616a40954051803600b400983750d96048c690837b0fee06f40968bf4808b0014752401980320114002802d0026006c03c891110aa05fc752404580320014016801306ea03cc00d86cb281a0db439680b68033006413e8005005a004c00d86cb008a01547728051000a006c01680131d4a0c5425082711a2240b202acf83003200b4009801b0d96001413e804500ea3b9403982731d4a035418a80a906be01642d69125205e40b435b806d0422579a022c50306ea03cc0358557131e5034a6e91c723ee0b440aa963f2ade0dd40228b5f1c86457c0e6404580ee2c6c20583fd03990066016801306ea0014079801b00ce0264365872d22f63b9402880d50b5a449410886b7003201b4af34005878e0154022802d00260dd402e814100361b2c0228005057e033203cc5670a8e3b92023d52b1ffd01160168ff7000a484c051801a800b0f1c0168ff7013a011c29d850f09ba137c9c1859501a201140c3800500f1011600d86cb005a004c1ba872d02461fdc29d804709be137417d887d00ce345c04580f10fda1f3432080451a41027600d86cb005a3fdc2ab806b008e14ec287938301f24a640ba4005a0a619a4016801300360dd407890a721660c3c0db809d0d5e020499e951302020014761409d9e563e1c774815f0c8601449a5408b828201e68298669005a004c1ba801b01e2429c1879027267a02044ac906924d20364762402b85b655e4244802b0a8e014491380791a5900962a280290139006e1e380af0036009405a802d00260dd404580ac816b004400d8025005a004c1ba80b5022e02b205ac02500360044016801306ea02d205fcd231f6102d67038e031c56550cafe8e4c8037006c057c0251c95006e00d80af0022011c04f40af804a02b200dc0251caa006c056c02d1c6d027e28794dd0b524a1429c806b0aae02b426f405d864a429c0a080f0804b40ac02e8025005a004c1ba80550117011c144402580ba035c2ab8011005a004c1ba8025025202d2012c02d00260dd404580c50aae0ed48e482350049022e01680c90025019e1ba887d02a10176815802d00260dd4008805d017a03b4033811705f63a9443e813b1f61019e0168e97005a004c0088051017a0dd4013900721120d2443091a110aa3ec405395172176047420f96b917e5017602a8ee500371afc2ab8539002200b400983750656049403380f3003604443e4805d0de9019e19583650d7e155c980801117fa540435288d680ab3fdc016ce4900aa02bc04f80670a8e142c2b3890f20d20144a5a8343018e0b6c06f802d18e21354752808b017e47547cd40bf8a8e02fa045c5470115037e2a3802d0a16037cb1b40d98c863b8a057c055013e0dd445b40679c92027c02a837500ce02ba04ad4e103ba0252064c3750191027e04f8e48815f468c772408b81163ed204fc0cb00aa151406c8669013e0dd40128ea4813f015404f80af001a004407080df1db90386006802d0a16388480840af813e01540068011015e404206dc3272a2e42ec97a84cb06ca11ec72140af814a0034016850b0a8a535471080d91ed2244418886690b06215492681b7015e05c4431953303ea25fc7b540afa49a06dc6978fa6813f0154008809f015e036c77480df8a16151ca4880c7121e0ddc6e640db8a1600b481880111de502be016850b0a8a53548d18e2101b22444188866910aa4934765953329ce124a04fc0cb013e029402a8375005a142c2a294d51c420364488830f0cd2215492681b701b603cc057801b0f92595c2e840db8a160154a6a891110aa4934016854501b219a471083111f620b64a9981bd1e4d027e03580a500aa0dd4008809f01e6361481680af805a142ca6a8e2112220c3c7c1831110aa23d492694e1015e3cfa04fc0a500aa0dd4100864d013d032619683650ab6004403585ad0a02428401240b3825e107ca3e405580aa3f52050c5450a863f7a04fc55b0022) (ReplayFast.packedGroup 6 0x6c75b864300d1003e0018ffa8013000c002800901120522004c0031db6001e00980a5000a02f42a3800906ea0c5400a8007001e00cc6988d130566216c429850322f241a40208643003a0f1c032939d269240e40c7819a80830014013c375004d003e0028007017a004c052800906ea005400580650a264d240c7817b032a004c0048005000e02f40528375002a03bc0264007878e004c004800f1a62216c8b3854700660acc28180bd014a0dd4002801501de0c54001868d1f36001c0478fb1011a22b4369872d01321acc2aa87f72aa6417c384870b13162f645c08995012100761a493a104520e02007c0bd002602940048375000a0054077800f0842002a007c0090a8e004c0018f091a26002c00786430006026c002400f800600240028375002a3de2004c013017a0294002801d00ca0024007801501de3dd401bd39d0a2610847ee934901863c5a00bc1bf1e21003e002800905e200fc00e80030636263400b85131efe020c3a686c702f6542c0844009803a0024002801500263ec47ba93e910aa4e74488952b1fb9002600e8013004a151c17e8033000a00340388f9b1f6222b418b93e910b6214c42a889f20d2241c4888f832abe25a40078037261a0794321800900b65254148829307ce0b9c45090bf293a187c30e85730b4500de00281470a0640ec81c87250aaa02ec12783830b621f8c25289971ab100b642a8911008d0076085801d000a0bc401f8013001a151c001831b24ee473c00b87770d8e024c8e98343081e00b47c195872a163d42016c00524ee0c6c01f82f1239e1ddc00180170d8e024c1aa82732646039c5088f64803b004c0068003003a3e547e1912712d500760098037005a3e0c00680410066051c8fd801d2029010600680031f3a012c7f5401d862e007201bc02d1f0600dc00680410066051c8fd90b5062e0b847b18d2c808300340018f9d1fe200c418b82e1012d00de00680031fda051c9a691fa805b003400182fd1fd9006637f81990c3d004e002802522d63b940168023004a3a940099023003254ac487906903ca52541a18fd5003e4754816402d8046009475280050026009a00cc00522d63b940099023000a00548b58fb100323f5418991c9042a54ac48888f527563e6c8a786d90eba544c28f86430102243c48390690a86000c34681e519f2525430e809908de1fdca4d4019804e0012009c019002600148b580030d1a3e6c8118f83000a038c03882e303ca00b2017c00506ea00540018f78805b2d240f182148057000c26c402580063fda00dc0030a86151c76c401982b20012009c2bd0009002e00180f4800f01f4001c00b0022008c00d80050026001c00c8003002a409402485431a465adc7d9401b800e000c08c800a8007002c00996b7001600441e380050aaa465434f92cb0a4e008c01280190056000c00c80250046050a001cfaf0a86190ca958d131222000c017887f033a006c786402b800a001c013c0151f05009600580132d6e001c0118019000a00547e98f731f2e04f4a9540238302001200cc005078e004cae98ea4802700141e380650a22001c00a8013001600640779253243a008c9a440198aaa465434f80650a224874020853b20a653f434381a103c207c400c4023829a101c0ca40199f56033a009c00b000a15548ca869f0a22001c00a801100820e7410e853b01dd001e00980050112002c020831d279600648f9840f078e14440bb8ee5014a43c4a098fb10062029c429906520d2151c7ab8f8303ba001a00ec6431a59004e009800b000a02ec2d8801d0032265a00ec0050026002c02080e900330c7420c91f2802700149be83be8017003480680050082002c04f80131f0640b400780192046007c772401980160014288853924961a0433d801300ca0104a368037003203bc0d0874f2592047c007968b1da2046c7e981e5004622449a98f1526520cb40db823302b64664b0a933125ca007413b859d060a07ec1ea821b1e8e0dcc5b54023a0d252541a19329065a553c0db842921563d1a00cc0050032002e009800b20550066288853924961a0433d803728da019408f804106420684014874f25ca16fc8cc838d074a018c3d280b88027001403280fb0029002e00c800f00261b2c005811b0e5a048c3fb8fd91fa63b447b986530fa6079467894c51bdd002e00c800500ca1444022800b004601447da4023801e002c8138f8700323ba43218005008a0434754400b800a011400c851100ca01447c1800b001e1b2c0028511180e00947d7802b0c86008c187802c804b0c5c8118643004d002e3578005008a003c00c86cb00ca14447518e811cc204d40f2952b28aa243c0059069120a525473d8343004a466494d8397180e00ac18340259d4654ac48c8897000a056c01282330cd206dc040830f184901469a48025065e01041398c57005a03dc92d40458a22038c829946329f900b6288806526460c1c1aa852126ea0e348cc402b8a2209ecaab8523259500a634993232141009e00280650a220204334924b2a4e0094291858323324a6c27d8397074a351a012c0650a2249f2011c0052a3a0204488866910aa492c9f480ab277e149c78681bb003750d479f401980261b2c0028089001e02843968fd9000a022408d85690d96048c0148fd280271b2c1ba800f0026006c1ba80130032))) (q (ReplayFast.packedGroup 5 0x1c0028fcf00ca00da009c0070002004c19f80168027003c0048005077e4e740094019801e002400180051f92002c9ce801f1ffd005e00080072656003c002803f017a0044a8b90bb04e610cc08e82a8801f009405e801902c2140c0008007000a4e44004821f2d0e01949a48001000a42ec1aa82b680133e0c0008003000a00f4073800706660bc401f91b10a064ac4a48804f2452243c16683a8800f001c006821f0a8e02f4000801100060014004801b001e00a400e80a5002e03bc0218d2308423c24011401d800e006c00780290a8e00742b4890f000a00ec0008011204e4ca40db90ab099e3d6a014c0010022190c8134023801a000400880051f76065c06e4017817a087c05280ef001a151c0008011000a3f447ef842103ca54ac00b8f18803b006c0428000801f006c002939d001d006e003801b003e008c811401b80123f52009cead003e3a42004c001002240b4003800d0026002400c854700724034002939d00024e4410f90230d7e0c8432194652ca23d5c0598b18803300141fa80008013004c003800d0a8e00040018005003600cc7d38065273a144c7d7864328ca0794a9596511e7e00644bf80c10fa606140048fb68037001400093911d11004e00280012722001c006821f0a8e000c00d801300623fa49ce86bf06423fd43218fa32ca23d2c059888c8033245c4878939120e3cc400c401b8006001400093911d25001e0038f828013057445140078012001a007c00d0002004480e4009801e00140c58003007a039c05e81610a0655a49ac80092d0d003e2a380130062003c00d802b0ad259444879069000a062c001803d01ce003400e84211fd100760db8003000a00f4073800117e612bc13081db00ae525200dc003000a00349ce8fe8801f000c002803d0a8e000439384d103f2076c0db8f112922140c0b1800e8027000c7cf400f800a000c01e8651097607e400080e700220c841d783550fea18c403087c900dd001e0038f828013001417682f50a26000400886bf06424bc41c7835501fa265c95e85b100524b92003c0050002000c1fa803c800340ac009800f00020024002916b000e029400d8065003a4e742899349030a3aec216916c803b001400d8013001e00048b580071f624e7421693e880370034000800522d6001c76f400f800a004c000800922d6001c76340098006001417e803c8003004c004800700360074b5b8001001d007600e80050006002c9ce802d0026002400193251f3d000600280130012001c00d801d00164e741ba80030df21cb400081331ffd00760178008803700340028375002a02940018ed501de3b049ce84211db2) (q (ReplayFast.packedGroup 3 0x53748e385b1000e408c3218009017d001e00280270025000e00780030066004c006800506ea00540528545000e03bc7638edf08424e7475d81971dd9000e002801306ea00540078545000e000c76d800b273a144c01094dd238e348c2d880091f61004e00785450002004400280130066005c02f8089002a3dd40068fcf273a144c2ab8fdd2aae190ca338f49018201ec78b4017800e001403882e31da5004e0038003000a00d476d400f800200147528909000e3b92004c005007e000400890bb2146036a003c00701960002003c009000e000400c8013001e0254a998f56801f02f40078009043e004c05280ef001a) (ReplayFast.packedGroup 0 0x8011205a00142a2800f0026000c1e3939d0a26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38294 : (runProg 6 (evenMask 217) (s38294,get4 s38294 0) p38294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [4, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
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
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h46 h52 h56 h85 h94 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6657 u46 46) u52 52) u110 110) u116 116)
  have u89 := (R (R (R (R Z6658 u46 46) u52 52) u110 110) u116 116)
  have u59 := (R (R (R (R Z6659 u46 46) u52 52) u110 110) u116 116)
  have u123 := (R (R (R (R Z6660 u46 46) u52 52) u110 110) u116 116)
  have u40 := (R (R (R (R (R Z7804 u46 46) u52 52) u104 104) u110 110) u116 116)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38294 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3271,Z7760,(R u1 Z3 1)⟩,⟨Z759,Z4140,Z759,Z759⟩,⟨(R u91 Z1425 91),Z4928,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),Z6721,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R Z167 u8 8),Z3446,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z887,Z4416,Z887,Z887⟩,⟨(R u91 Z1596 91),Z5131,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2584,(R (R Z6940 u46 46) u110 110),Z2584,Z2584⟩⟩,⟨⟨(R u65 Z441 65),Z3651,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1041 u116 116),Z4688,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1817,Z5315,Z1817,Z1817⟩,⟨(R Z2829 u56 56),(R (R Z7196 u46 46) u110 110),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u108 Z604 108),Z3862,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4820 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2112,Z5595,Z2112,Z2112⟩,⟨(R (R Z3074 u52 52) u59 59),(R (R Z7474 u46 46) u110 110),(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3305,Z7794,(R u65 Z33 65)⟩,⟨Z778,Z4208,Z778,Z778⟩,⟨(R u94 (R u85 Z1482 85) 94),Z4999,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2411,Z6776,Z2411,Z2411⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3508,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z924,Z4488,Z924,Z924⟩,⟨(R u94 Z1636 94),(R Z5174 u56 56),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2639,Z7007,Z2639,Z2639⟩⟩,⟨⟨Z484,Z3712,Z484,Z484⟩,⟨(R u85 Z1125 85),(R Z4753 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5399 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2887,(R (R Z7261 u52 52) u116 116),Z2887,Z2887⟩⟩,⟨⟨Z644,Z3902,Z644,Z644⟩,⟨Z1244,(R Z4857 u8 8),Z1244,Z1244⟩,⟨(R (R Z2193 u44 44) u59 59),Z5699,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z3136 121),Z7526,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3331,(R (R Z7849 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z808,Z4280,Z808,Z808⟩,⟨(R u94 Z1539 94),Z5074,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u40 Z2443 40),(R (R Z6852 u52 52) u116 116),(R u40 Z2443 40),(R u40 Z2443 40)⟩⟩,⟨⟨(R Z323 u8 8),Z3563,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z956 27),Z4560,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5214,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2738 101),Z7072,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3762,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 Z1141 94),(R Z4769 u8 8),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u40 (R u37 Z1959 37) 40),Z5467,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7316 u52 52) u116 116),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z4024 u8 8),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z1347,(R (R Z4879 u8 8) u56 56),Z1347,Z1347⟩,⟨(R u108 Z2254 108),Z5751,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u94 Z3188 94),(R (R Z7563 u52 52) u116 116),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3384,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z824,Z4340,Z824,Z824⟩,⟨(R u27 Z1558 27),Z5102,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2523 121),(R (R Z6895 u46 46) u110 110),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z390,Z3595,Z390,Z390⟩,⟨Z1010,Z4624,Z1010,Z1010⟩,⟨Z1762,Z5251,Z1762,Z1762⟩,⟨Z2792,Z7143,Z2792,Z2792⟩⟩,⟨⟨Z579,Z3817,Z579,Z579⟩,⟨Z1183,(R Z4796 u8 8),Z1183,Z1183⟩,⟨(R u40 Z2016 40),Z5506,(R u40 Z2016 40),(R u40 Z2016 40)⟩,⟨(R u57 Z2954 57),(R (R Z7392 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z729,Z4084,Z729,Z729⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z4900 u8 8) u56 56),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2270 108),Z5814,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3245,(R (R Z7682 u52 52) u116 116),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3280,(R (R Z7765 u52 52) u116 116),(R u1 Z10 1)⟩,⟨Z764,Z4156,Z764,Z764⟩,⟨(R u91 Z1429 91),Z4934,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2388,(R (R Z6744 u52 52) u116 116),Z2388,Z2388⟩⟩,⟨⟨Z183,Z3460,Z183,Z183⟩,⟨Z896,Z4432,Z896,Z896⟩,⟨Z1606,Z5135,Z1606,Z1606⟩,⟨(R Z2588 u116 116),(R (R Z6953 u46 46) u110 110),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R Z455 u89 89),Z3666,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4704,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u40 Z1825 40),Z5325,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2837,Z7205,Z2837,Z2837⟩⟩,⟨⟨Z608,Z3868,Z608,Z608⟩,⟨Z1231,(R Z4839 u8 8),Z1231,Z1231⟩,⟨(R (R Z2139 u44 44) u46 46),(R Z5634 u56 56),(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u108 Z3094 108),(R (R Z7478 u46 46) u110 110),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3310,(R (R Z7836 u46 46) u110 110),(R u1 Z37 1)⟩,⟨Z787,Z4224,Z787,Z787⟩,⟨(R u85 Z1493 85),Z5020,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2418,Z6797,Z2418,Z2418⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3514,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z930,Z4512,Z930,Z930⟩,⟨(R u94 Z1643 94),(R Z5179 u56 56),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7025 u46 46) u110 110),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨Z498,Z3718,Z498,Z498⟩,⟨(R u94 (R u85 Z1129 85) 94),(R Z4757 u8 8),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u101 Z1892 101),Z5415,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7280 u46 46) u110 110),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z656,(R Z3976 u8 8),Z656,Z656⟩,⟨Z1248,(R (R Z4864 u8 8) u56 56),Z1248,Z1248⟩,⟨(R u108 Z2198 108),Z5705,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3143 121),(R (R Z7535 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3351,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z812,Z4296,Z812,Z812⟩,⟨(R u94 Z1543 94),(R Z5084 u56 56),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R (R Z2458 u44 44) u46 46),(R (R (R (R Z6870 u46 46) u52 52) u110 110) u116 116),(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩⟩,⟨⟨Z336,Z3569,Z336,Z336⟩,⟨(R u91 Z971 91),(R Z4576 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5220,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7085,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3778,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1158,(R Z4778 u8 8),Z1158,Z1158⟩,⟨(R u37 Z1970 37),Z5478,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2939 121),(R (R Z7339 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u94 Z700 94),(R (R Z4036 u8 8) u56 56),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R Z1357 u89 89),(R Z4883 u8 8),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u108 Z2258 108),(R Z5770 u56 56),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u94 Z3199 94),(R (R Z7648 u52 52) u116 116),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3390,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z828,Z4364,Z828,Z828⟩,⟨(R u27 Z1565 27),Z5107,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2541,Z6903,Z2541,Z2541⟩⟩,⟨⟨Z400,Z3615,Z400,Z400⟩,⟨Z1016,Z4640,Z1016,Z1016⟩,⟨Z1782,(R Z5273 u56 56),Z1782,Z1782⟩,⟨Z2796,(R (R Z7161 u46 46) u110 110),Z2796,Z2796⟩⟩,⟨⟨(R Z588 u44 44),Z3824,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u85 Z1188 85),(R Z4802 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),Z5523,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,⟨(R u121 Z2974 121),Z7399,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z739,Z4100,Z739,Z739⟩,⟨(R u27 Z1397 27),Z4904,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2274 108),(R Z5839 u56 56),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3252,(R (R Z7735 u46 46) u110 110),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3295,(R (R Z7785 u46 46) u110 110),(R u65 Z21 65)⟩,⟨Z770,Z4172,Z770,Z770⟩,⟨(R (R (R Z1468 u21 21) u25 25) u30 30),Z4979,(R (R (R Z1468 u21 21) u25 25) u30 30),(R (R (R Z1468 u21 21) u25 25) u30 30)⟩,⟨Z2395,(R (R Z6758 u46 46) u110 110),Z2395,Z2395⟩⟩,⟨⟨Z187,Z3469,Z187,Z187⟩,⟨Z906,Z4448,Z906,Z906⟩,⟨(R Z1627 u30 30),(R Z5153 u56 56),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2592,(R (R Z6978 u52 52) u116 116),Z2592,Z2592⟩⟩,⟨⟨Z471,Z3690,Z471,Z471⟩,⟨Z1107,(R Z4720 u56 56),Z1107,Z1107⟩,⟨Z1848,(R Z5359 u56 56),Z1848,Z1848⟩,⟨Z2845,Z7212,Z2845,Z2845⟩⟩,⟨⟨Z612,Z3876,Z612,Z612⟩,⟨Z1235,(R Z4843 u8 8),Z1235,Z1235⟩,⟨(R u108 Z2145 108),Z5674,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z3106 57),Z7486,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3314,(R (R Z7840 u46 46) u110 110),(R u1 Z41 1)⟩,⟨Z796,Z4244,Z796,Z796⟩,⟨(R u94 Z1530 94),Z5060,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2428,(R (R Z6823 u46 46) u110 110),Z2428,Z2428⟩⟩,⟨⟨Z289,Z3538,Z289,Z289⟩,⟨Z934,Z4528,Z934,Z934⟩,⟨(R u94 Z1647 94),(R Z5189 u56 56),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u37 Z2706 37),(R (R Z7032 u52 52) u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z506,Z3724,Z506,Z506⟩,⟨Z1133,(R Z4761 u8 8),Z1133,Z1133⟩,⟨(R u101 Z1898 101),(R Z5450 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7284,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R Z668 u69 69),(R Z3992 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1252,(R Z4869 u8 8),Z1252,Z1252⟩,⟨(R u108 Z2205 108),(R Z5734 u56 56),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3158,(R (R (R (R Z7553 u46 46) u52 52) u110 110) u116 116),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z816,Z4308,Z816,Z816⟩,⟨(R u94 Z1547 94),Z5090,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u108 Z2480 108),(R (R Z6874 u52 52) u116 116),(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R Z350 u69 69),Z3575,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u91 Z980 91),Z4592,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1732,Z5235,Z1732,Z1732⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7112 u46 46) u110 110),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3786,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1173,(R Z4783 u8 8),Z1173,Z1173⟩,⟨(R u37 Z1974 37),Z5485,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2946,(R (R Z7366 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z708,Z4052,Z708,Z708⟩,⟨(R u27 Z1374 27),(R Z4888 u8 8),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2262 108),Z5778,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3214,Z7658,Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z141,Z3432,Z141,Z141⟩,⟨(R u65 Z859 65),Z4384,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),Z5112,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2559,(R (R Z6913 u52 52) u116 116),Z2559,Z2559⟩⟩,⟨⟨(R Z404 u104 104),Z3620,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1027,Z4656,Z1027,Z1027⟩,⟨Z1791,(R Z5294 u56 56),Z1791,Z1791⟩,⟨Z2802,(R (R Z7167 u52 52) u116 116),Z2802,Z2802⟩⟩,⟨⟨Z592,Z3839,Z592,Z592⟩,⟨Z1194,(R Z4806 u8 8),Z1194,Z1194⟩,⟨(R u57 Z2070 57),Z5545,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2978 121),Z7408,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z749,Z4116,Z749,Z749⟩,⟨(R u27 Z1401 27),Z4909,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2291 37),Z5850,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3260 u123 123),Z7739,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3300,Z7789,(R u65 Z26 65)⟩,⟨Z774,Z4188,Z774,Z774⟩,⟨(R u94 (R u85 Z1475 85) 94),Z4993,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2403,Z6769,Z2403,Z2403⟩⟩,⟨⟨Z191,Z3486,Z191,Z191⟩,⟨Z913,Z4468,Z913,Z913⟩,⟨Z1631,Z5165,Z1631,Z1631⟩,⟨(R (R Z2616 u52 52) u59 59),Z6998,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨Z478,Z3696,Z478,Z478⟩,⟨(R (R Z1117 u21 21) u30 30),(R Z4741 u8 8),(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R u37 Z1879 37),Z5372,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2855,Z7236,Z2855,Z2855⟩⟩,⟨⟨Z630,Z3882,Z630,Z630⟩,⟨Z1240,(R Z4849 u8 8),Z1240,Z1240⟩,⟨(R u108 Z2159 108),Z5684,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z3116 57),Z7507,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3319,(R (R Z7844 u52 52) u116 116),(R u1 Z45 1)⟩,⟨(R Z803 u8 8),Z4260,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1535 94),Z5068,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2432,Z6843,Z2432,Z2432⟩⟩,⟨⟨(R Z297 u69 69),Z3546,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u27 Z941 27),Z4544,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1651,Z5193,Z1651,Z1651⟩,⟨(R u101 Z2729 101),(R (R Z7047 u46 46) u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z510,Z3756,Z510,Z510⟩,⟨Z1137,(R Z4765 u8 8),Z1137,Z1137⟩,⟨(R u101 Z1937 101),(R Z5460 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2917 57),(R (R Z7301 u46 46) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z672,(R Z4008 u8 8),Z672,Z672⟩,⟨(R (R Z1330 u25 25) u30 30),(R Z4874 u8 8),(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨(R u108 Z2250 108),(R Z5747 u56 56),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R Z3182 u30 30) u46 46),(R (R Z7557 u52 52) u116 116),(R (R Z3182 u30 30) u46 46),(R (R Z3182 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3376,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z820,Z4328,Z820,Z820⟩,⟨(R u94 Z1551 94),(R Z5098 u56 56),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u57 Z2497 57),(R (R Z6880 u52 52) u116 116),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z382,Z3589,Z382,Z382⟩,⟨Z995,(R Z4608 u56 56),Z995,Z995⟩,⟨Z1755,Z5240,Z1755,Z1755⟩,⟨(R (R Z2779 u38 38) u56 56),Z7132,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z560,Z3810,Z560,Z560⟩,⟨(R u85 Z1178 85),(R Z4790 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1998 101),(R Z5495 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2950 57),(R (R Z7385 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z719 u110 110),Z4068,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u91 Z1381 91),(R Z4893 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2266 108),(R Z5798 u56 56),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R Z3234 u59 59),(R (R Z7676 u46 46) u110 110),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3437,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u65 Z872 65),Z4400,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1586 91),Z5120,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2565 u52 52),Z6923,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u1 Z415 1),Z3641,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1037 u116 116),Z4672,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1812,(R Z5299 u56 56),Z1812,Z1812⟩,⟨Z2806,(R (R Z7184 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u108 Z598 108),Z3858,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1203,(R Z4811 u8 8),Z1203,Z1203⟩,⟨(R u121 Z2100 121),Z5589,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2982 121),(R (R Z7449 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z754,Z4132,Z754,Z754⟩,⟨(R u91 Z1421 91),Z4919,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),(R Z5869 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3265,(R (R Z7756 u46 46) u110 110),Z3265,Z3265⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3274,Z7761,(R u1 Z5 1)⟩,⟨Z760,Z4144,Z760,Z760⟩,⟨(R u91 Z1426 91),Z4929,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2325 u110 110),(R (R Z6725 u46 46) u110 110),(R Z2325 u110 110),(R Z2325 u110 110)⟩⟩,⟨⟨Z172,Z3449,Z172,Z172⟩,⟨Z890,Z4420,Z890,Z890⟩,⟨(R u91 Z1597 91),Z5132,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2585,(R (R Z6942 u52 52) u116 116),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z443 65),Z3658,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1070 85),Z4692,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1818,Z5318,Z1818,Z1818⟩,⟨(R Z2830 u56 56),(R (R Z7198 u52 52) u116 116),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z605,Z3863,Z605,Z605⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4822 u8 8) u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2117,Z5596,Z2117,Z2117⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R (R Z7475 u46 46) u52 52) u110 110) u116 116),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3307,(R (R (R (R Z7833 u46 46) u52 52) u110 110) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨Z781,Z4212,Z781,Z781⟩,⟨(R u94 Z1483 94),Z5000,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2414,(R (R Z6787 u46 46) u110 110),Z2414,Z2414⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3509,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z925,(R Z4500 u56 56),Z925,Z925⟩,⟨Z1640,Z5175,Z1640,Z1640⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R Z7022 u46 46) u110 110),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨Z486,Z3713,Z486,Z486⟩,⟨(R u94 (R u85 Z1126 85) 94),(R Z4754 u8 8),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u101 Z1889 101),Z5401,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2889,Z7262,Z2889,Z2889⟩⟩,⟨⟨Z645,Z3906,Z645,Z645⟩,⟨Z1245,(R Z4858 u8 8),Z1245,Z1245⟩,⟨(R (R Z2194 u44 44) u59 59),(R Z5702 u56 56),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u121 Z3137 121),(R (R Z7527 u52 52) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3337,(R (R Z7851 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z809,Z4284,Z809,Z809⟩,⟨(R u94 Z1540 94),Z5075,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u40 Z2444 40),Z6853,(R u40 Z2444 40),(R u40 Z2444 40)⟩⟩,⟨⟨(R Z324 u8 8),Z3564,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z964 91),Z4564,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5215,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2740 101),(R (R Z7076 u46 46) u110 110),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z528 27),Z3763,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1148,(R Z4772 u8 8),Z1148,Z1148⟩,⟨(R u40 (R u37 Z1960 37) 40),Z5472,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨(R u121 Z2931 121),Z7317,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z4028 u8 8),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R u94 Z1350 94),(R Z4880 u8 8),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u108 Z2255 108),Z5752,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u94 Z3193 94),Z7643,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3385,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z825,Z4348,Z825,Z825⟩,⟨(R u27 Z1559 27),Z5103,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2525 121),(R (R Z6897 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z391,Z3596,Z391,Z391⟩,⟨(R Z1011 u52 52),Z4628,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1763,Z5253,Z1763,Z1763⟩,⟨Z2793,(R (R Z7158 u46 46) u110 110),Z2793,Z2793⟩⟩,⟨⟨Z582,Z3818,Z582,Z582⟩,⟨Z1184,(R Z4797 u8 8),Z1184,Z1184⟩,⟨(R (R u40 (R Z2032 u38 38) 40) u56 56),Z5507,(R (R u40 (R Z2032 u38 38) 40) u56 56),(R (R u40 (R Z2032 u38 38) 40) u56 56)⟩,⟨(R u57 Z2955 57),(R (R Z7393 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z732,Z4088,Z732,Z732⟩,⟨Z1394,(R Z4901 u8 8),Z1394,Z1394⟩,⟨(R u108 Z2271 108),Z5816,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3246,(R (R Z7683 u52 52) u116 116),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3283,(R (R Z7782 u46 46) u110 110),(R u1 Z11 1)⟩,⟨Z765,Z4160,Z765,Z765⟩,⟨(R u91 Z1430 91),Z4935,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2389,Z6748,Z2389,Z2389⟩⟩,⟨⟨Z184,Z3462,Z184,Z184⟩,⟨Z898,Z4436,Z898,Z898⟩,⟨Z1614,Z5136,Z1614,Z1614⟩,⟨(R Z2589 u116 116),(R (R Z6955 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z459,Z3668,Z459,Z459⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4708,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u40 Z1831 40),Z5326,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2839,Z7206,Z2839,Z2839⟩⟩,⟨⟨(R u108 Z609 108),Z3873,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1232,(R Z4840 u8 8),Z1232,Z1232⟩,⟨(R (R Z2140 u44 44) u46 46),Z5636,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u108 Z3097 108),(R (R Z7479 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3311,(R (R (R (R Z7837 u46 46) u52 52) u110 110) u116 116),(R u1 Z38 1)⟩,⟨Z789,Z4228,Z789,Z789⟩,⟨(R u94 Z1527 94),(R Z5038 u56 56),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2420,(R (R Z6800 u46 46) u110 110),Z2420,Z2420⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3515,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z931,Z4516,Z931,Z931⟩,⟨(R u94 Z1644 94),Z5185,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2646 u123 123),(R (R Z7026 u46 46) u110 110),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z499,Z3719,Z499,Z499⟩,⟨(R u94 (R u85 Z1130 85) 94),(R Z4758 u8 8),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u101 Z1894 101),Z5416,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2907 u116 116),(R (R Z7281 u46 46) u110 110),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z660,(R Z3980 u8 8),Z660,Z660⟩,⟨Z1249,(R Z4865 u8 8),Z1249,Z1249⟩,⟨(R u108 Z2200 108),Z5711,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z3144 121),Z7536,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3352,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z813,(R Z4299 u56 56),Z813,Z813⟩,⟨(R u94 Z1544 94),Z5085,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u108 Z2467 108),(R (R Z6871 u46 46) u110 110),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R Z347 u69 69),Z3570,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u91 Z973 91),Z4580,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5221,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2753,(R (R Z7089 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z546 91),Z3780,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1167,(R (R Z4780 u8 8) u56 56),Z1167,Z1167⟩,⟨(R u37 Z1971 37),Z5479,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2940 121),(R (R Z7356 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z702,(R Z4040 u8 8),Z702,Z702⟩,⟨(R u27 Z1363 27),(R (R Z4885 u8 8) u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2259 108),Z5773,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u94 Z3202 94),(R (R Z7654 u46 46) u110 110),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3401,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z829,Z4368,Z829,Z829⟩,⟨(R u27 Z1566 27),Z5108,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2547,Z6907,Z2547,Z2547⟩⟩,⟨⟨(R Z401 u104 104),Z3616,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1018,Z4644,Z1018,Z1018⟩,⟨Z1785,Z5276,Z1785,Z1785⟩,⟨Z2797,(R (R Z7162 u46 46) u110 110),Z2797,Z2797⟩⟩,⟨⟨(R Z589 u44 44),Z3830,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u85 Z1189 85),(R Z4803 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),Z5525,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56)⟩,⟨(R u121 Z2975 121),Z7402,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z742,Z4104,Z742,Z742⟩,⟨(R u27 Z1398 27),Z4905,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2275 108),(R Z5847 u56 56),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3257,Z7736,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3297,(R (R Z7786 u46 46) u110 110),(R u65 Z22 65)⟩,⟨Z771,(R Z4176 u56 56),Z771,Z771⟩,⟨(R (R (R Z1469 u21 21) u25 25) u30 30),Z4983,(R (R (R Z1469 u21 21) u25 25) u30 30),(R (R (R Z1469 u21 21) u25 25) u30 30)⟩,⟨Z2398,Z6759,Z2398,Z2398⟩⟩,⟨⟨Z188,Z3470,Z188,Z188⟩,⟨Z908,(R Z4456 u56 56),Z908,Z908⟩,⟨(R Z1628 u30 30),Z5156,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R Z2593 u116 116),(R (R Z6995 u46 46) u110 110),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z472,Z3691,Z472,Z472⟩,⟨Z1108,Z4724,Z1108,Z1108⟩,⟨(R u108 Z1853 108),Z5366,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2850,Z7213,Z2850,Z2850⟩⟩,⟨⟨Z618,Z3879,Z618,Z618⟩,⟨Z1236,(R (R Z4845 u8 8) u56 56),Z1236,Z1236⟩,⟨(R u108 Z2147 108),Z5675,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z3110 57),Z7502,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3315,(R (R Z7841 u46 46) u110 110),(R u1 Z42 1)⟩,⟨(R Z799 u8 8),Z4248,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1532 94),Z5061,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2429,(R (R Z6825 u52 52) u116 116),Z2429,Z2429⟩⟩,⟨⟨(R Z294 u69 69),Z3539,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z935,Z4532,Z935,Z935⟩,⟨(R u94 Z1648 94),Z5190,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u37 Z2708 37),(R (R Z7033 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z507,Z3739,Z507,Z507⟩,⟨Z1134,(R Z4762 u8 8),Z1134,Z1134⟩,⟨(R u101 Z1899 101),Z5451,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7287 u52 52) u116 116),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R Z669 u69 69),(R Z3996 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1253,(R Z4870 u8 8),Z1253,Z1253⟩,⟨Z2207,Z5735,Z2207,Z2207⟩,⟨(R Z3179 u46 46),(R (R Z7554 u46 46) u110 110),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3372,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z817,Z4312,Z817,Z817⟩,⟨(R u94 Z1548 94),Z5092,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R (R Z2485 u104 104) u110 110),Z6876,(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩⟩,⟨⟨(R Z352 u69 69),Z3577,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z982 91),Z4596,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1734 u38 38),Z5237,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7114 u52 52) u116 116),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3789,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1175 85),(R Z4784 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1995 101),Z5487,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2947 57),Z7367,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u94 Z709 94),Z4056,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4890 u8 8) u56 56),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2263 108),(R Z5783 u56 56),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3219,(R (R Z7673 u46 46) u110 110),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z151,Z3433,Z151,Z151⟩,⟨(R u85 (R u65 Z862 65) 85),Z4388,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1580 91),Z5113,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2560,Z6918,Z2560,Z2560⟩⟩,⟨⟨(R Z405 u104 104),Z3632,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1029,(R Z4660 u56 56),Z1029,Z1029⟩,⟨Z1799,Z5295,Z1799,Z1799⟩,⟨Z2803,(R (R Z7168 u52 52) u116 116),Z2803,Z2803⟩⟩,⟨⟨Z593,Z3840,Z593,Z593⟩,⟨Z1199,(R Z4807 u8 8),Z1199,Z1199⟩,⟨(R u57 Z2076 57),Z5550,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2979 121),(R (R Z7428 u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z751,Z4120,Z751,Z751⟩,⟨(R u27 Z1402 27),Z4913,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2294 37),Z5851,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3262 u123 123),Z7740,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3301,(R (R Z7791 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z775,Z4192,Z775,Z775⟩,⟨(R u94 Z1476 94),Z4995,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2404,Z6770,Z2404,Z2404⟩⟩,⟨⟨Z192,Z3489,Z192,Z192⟩,⟨Z918,Z4472,Z918,Z918⟩,⟨(R Z1632 u30 30),(R Z5168 u56 56),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z7003 u46 46) u110 110),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨Z480,Z3707,Z480,Z480⟩,⟨(R u85 Z1122 85),(R (R Z4747 u8 8) u56 56),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1880 37),Z5376,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2856,(R (R Z7251 u46 46) u110 110),Z2856,Z2856⟩⟩,⟨⟨Z639,Z3883,Z639,Z639⟩,⟨Z1241,(R Z4852 u8 8),Z1241,Z1241⟩,⟨(R Z2168 u110 110),Z5688,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u57 Z3117 57),(R (R Z7508 u52 52) u116 116),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3321,(R (R Z7845 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z804,Z4264,Z804,Z804⟩,⟨(R u94 Z1536 94),(R Z5069 u56 56),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2433,(R (R Z6844 u52 52) u116 116),Z2433,Z2433⟩⟩,⟨⟨(R Z298 u69 69),Z3547,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u27 Z945 27),Z4548,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1652,Z5205,Z1652,Z1652⟩,⟨(R u101 Z2732 101),(R (R Z7049 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z511,Z3757,Z511,Z511⟩,⟨(R u94 Z1138 94),(R Z4766 u8 8),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u101 Z1938 101),Z5461,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2923 57),(R (R Z7303 u52 52) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z673,(R Z4012 u8 8),Z673,Z673⟩,⟨(R Z1331 u25 25),(R Z4875 u8 8),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u108 Z2251 108),(R Z5748 u56 56),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R (R Z3183 u30 30) u46 46),Z7559,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3378,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z821,Z4329,Z821,Z821⟩,⟨(R u94 Z1552 94),Z5099,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u57 Z2499 57),Z6881,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z384,Z3591,Z384,Z384⟩,⟨Z1001,Z4612,Z1001,Z1001⟩,⟨Z1759,Z5242,Z1759,Z1759⟩,⟨Z2784,(R (R Z7133 u52 52) u116 116),Z2784,Z2784⟩⟩,⟨⟨Z565,Z3811,Z565,Z565⟩,⟨Z1180,(R Z4791 u8 8),Z1180,Z1180⟩,⟨(R u101 Z1999 101),(R Z5503 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2951 57),(R (R Z7386 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z724,Z4072,Z724,Z724⟩,⟨(R u91 Z1387 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2267 108),(R Z5811 u56 56),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3239,(R (R Z7677 u46 46) u110 110),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3439,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4404,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1590 91),Z5122,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2573,(R (R Z6926 u46 46) u110 110),Z2573,Z2573⟩⟩,⟨⟨(R Z429 u25 25),Z3642,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R Z1038 u116 116),Z4676,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1813,(R Z5307 u56 56),Z1813,Z1813⟩,⟨Z2817,Z7186,Z2817,Z2817⟩⟩,⟨⟨(R u108 Z600 108),Z3859,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1206,(R Z4812 u8 8),Z1206,Z1206⟩,⟨(R u121 Z2102 121),Z5590,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2998,(R (R Z7455 u46 46) u110 110),Z2998,Z2998⟩⟩,⟨⟨Z755,Z4133,Z755,Z755⟩,⟨(R u91 Z1422 91),Z4924,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),(R Z5870 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3267,(R (R Z7757 u46 46) u110 110),Z3267,Z3267⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3276,(R (R Z7763 u52 52) u116 116),(R u1 Z8 1)⟩,⟨Z761,Z4148,Z761,Z761⟩,⟨(R u91 Z1427 91),Z4930,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,(R (R Z6727 u52 52) u116 116),Z2382,Z2382⟩⟩,⟨⟨Z178,Z3452,Z178,Z178⟩,⟨Z892,Z4424,Z892,Z892⟩,⟨(R u91 Z1598 91),Z5133,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2586,Z6949,Z2586,Z2586⟩⟩,⟨⟨(R u65 Z447 65),Z3661,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4696 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u40 Z1819 40),Z5321,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2831 u56 56),Z7199,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u108 Z606 108),Z3864,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4831 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2126,Z5611,Z2126,Z2126⟩,⟨(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R Z7476 u46 46) u110 110),(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩⟩⟩,⟨⟨⟨Z35,Z3308,(R (R Z7834 u46 46) u110 110),Z35⟩,⟨Z783,Z4216,Z783,Z783⟩,⟨(R u85 Z1487 85),Z5015,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2415,(R (R Z6789 u52 52) u116 116),Z2415,Z2415⟩⟩,⟨⟨Z247,Z3510,Z247,Z247⟩,⟨Z927,Z4504,Z927,Z927⟩,⟨Z1641,Z5176,Z1641,Z1641⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R (R (R Z7023 u46 46) u52 52) u110 110) u116 116),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨Z488,Z3715,Z488,Z488⟩,⟨(R u85 Z1127 85),(R Z4755 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1890 101),(R Z5412 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2894,(R (R Z7278 u46 46) u110 110),Z2894,Z2894⟩⟩,⟨⟨Z647,Z3934,Z647,Z647⟩,⟨Z1246,(R Z4861 u8 8),Z1246,Z1246⟩,⟨(R (R Z2195 u44 44) u59 59),(R Z5703 u56 56),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u121 Z3138 121),Z7528,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3339,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z810,Z4288,Z810,Z810⟩,⟨(R u94 Z1541 94),Z5076,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2445,Z6854,Z2445,Z2445⟩⟩,⟨⟨Z332,Z3566,Z332,Z332⟩,⟨(R u91 Z967 91),Z4568,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5218 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7077,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3775,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1154,(R Z4776 u8 8),Z1154,Z1154⟩,⟨(R u40 (R u37 Z1961 37) 40),Z5473,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨(R u121 Z2932 121),Z7333,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z698,(R Z4032 u8 8),Z698,Z698⟩,⟨(R u94 Z1351 94),(R Z4881 u8 8),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u108 Z2256 108),Z5760,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3195,(R (R Z7646 u46 46) u110 110),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3386,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z826,(R Z4356 u56 56),Z826,Z826⟩,⟨(R u27 Z1560 27),Z5105,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2529 121),Z6899,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z393,Z3613,Z393,Z393⟩,⟨(R Z1013 u52 52),Z4632,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1765,Z5255,Z1765,Z1765⟩,⟨Z2794,(R (R (R (R Z7159 u46 46) u52 52) u110 110) u116 116),Z2794,Z2794⟩⟩,⟨⟨Z586,Z3820,Z586,Z586⟩,⟨(R u85 Z1186 85),(R Z4798 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u40 (R (R Z2033 u8 8) u38 38) 40),Z5508,(R u40 (R (R Z2033 u8 8) u38 38) 40),(R u40 (R (R Z2033 u8 8) u38 38) 40)⟩,⟨(R u57 Z2956 57),Z7395,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z733,Z4092,Z733,Z733⟩,⟨(R u27 Z1395 27),(R Z4902 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2272 108),(R Z5819 u56 56),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3247,(R (R Z7684 u52 52) u116 116),Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3292,(R (R (R (R Z7783 u46 46) u52 52) u110 110) u116 116),(R u1 Z18 1)⟩,⟨Z766,Z4164,Z766,Z766⟩,⟨Z1446,Z4940,Z1446,Z1446⟩,⟨Z2392,Z6749,Z2392,Z2392⟩⟩,⟨⟨Z185,Z3463,Z185,Z185⟩,⟨Z901,Z4440,Z901,Z901⟩,⟨Z1623,Z5137,Z1623,Z1623⟩,⟨(R Z2590 u116 116),Z6956,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z460,Z3670,Z460,Z460⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4712 u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5340,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2840,(R (R Z7209 u46 46) u110 110),Z2840,Z2840⟩⟩,⟨⟨(R u108 Z610 108),Z3874,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1233,(R Z4841 u8 8),Z1233,Z1233⟩,⟨(R Z2141 u44 44),(R Z5649 u56 56),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7483 u52 52) u116 116),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3312,(R (R (R (R Z7838 u46 46) u52 52) u110 110) u116 116),(R u1 Z39 1)⟩,⟨Z790,Z4232,Z790,Z790⟩,⟨(R u94 Z1528 94),(R Z5053 u56 56),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2424,Z6801,Z2424,Z2424⟩⟩,⟨⟨(R Z272 u38 38),Z3530,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z932,Z4520,Z932,Z932⟩,⟨(R u94 Z1645 94),(R Z5187 u56 56),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2700,(R (R Z7027 u52 52) u116 116),Z2700,Z2700⟩⟩,⟨⟨Z501,Z3721,Z501,Z501⟩,⟨(R u85 Z1131 85),(R Z4759 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1895 101),Z5417,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7282 u46 46) u110 110),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R Z665 u69 69),(R Z3984 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1250,(R Z4866 u8 8),Z1250,Z1250⟩,⟨(R u108 Z2201 108),(R Z5713 u56 56),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3150 121),Z7537,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3353,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z814,(R Z4300 u56 56),Z814,Z814⟩,⟨(R u94 Z1545 94),Z5086,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u108 Z2468 108),(R (R Z6872 u46 46) u110 110),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R Z348 u69 69),Z3572,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u91 Z977 91),Z4584,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1712,Z5222,Z1712,Z1712⟩,⟨Z2760,(R (R Z7091 u52 52) u116 116),Z2760,Z2760⟩⟩,⟨⟨(R u91 Z548 91),Z3783,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1169 u21 21),(R Z4781 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1972 37),Z5480,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2942 121),(R (R Z7358 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4044 u8 8),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u27 Z1365 27),(R Z4886 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2260 108),(R Z5775 u56 56),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R Z3205 u110 110),Z7655,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3412,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z830,Z4372,Z830,Z830⟩,⟨(R u27 Z1570 27),Z5110,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2548,(R (R Z6911 u46 46) u110 110),Z2548,Z2548⟩⟩,⟨⟨(R Z402 u104 104),Z3617,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1021,Z4648,Z1021,Z1021⟩,⟨Z1787,Z5283,Z1787,Z1787⟩,⟨Z2800,(R (R Z7163 u52 52) u116 116),Z2800,Z2800⟩⟩,⟨⟨(R Z590 u44 44),Z3833,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u85 Z1190 85),(R Z4804 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2064,Z5526,Z2064,Z2064⟩,⟨(R u121 Z2976 121),(R (R Z7405 u46 46) u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z744,(R Z4108 u56 56),Z744,Z744⟩,⟨(R u27 Z1399 27),Z4907,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2276,(R Z5848 u56 56),Z2276,Z2276⟩,⟨(R Z3258 u123 123),(R (R Z7737 u52 52) u116 116),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3298,(R (R Z7787 u52 52) u116 116),(R u65 Z23 65)⟩,⟨Z772,Z4180,Z772,Z772⟩,⟨(R (R Z1470 u25 25) u30 30),Z4988,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2399,(R (R Z6760 u52 52) u116 116),Z2399,Z2399⟩⟩,⟨⟨Z189,Z3472,Z189,Z189⟩,⟨Z909,Z4460,Z909,Z909⟩,⟨(R Z1629 u30 30),(R Z5161 u56 56),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2594,Z6996,Z2594,Z2594⟩⟩,⟨⟨Z473,Z3692,Z473,Z473⟩,⟨Z1111,Z4728,Z1111,Z1111⟩,⟨(R u108 Z1859 108),(R Z5369 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2853,(R (R Z7232 u46 46) u110 110),Z2853,Z2853⟩⟩,⟨⟨Z621,Z3880,Z621,Z621⟩,⟨Z1237,(R Z4846 u8 8),Z1237,Z1237⟩,⟨(R u108 Z2157 108),(R Z5676 u56 56),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z3111 57),Z7503,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3316,(R (R Z7842 u46 46) u110 110),(R u1 Z43 1)⟩,⟨(R Z801 u8 8),Z4252,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1533 94),Z5065,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2430,Z6839,Z2430,Z2430⟩⟩,⟨⟨(R Z295 u69 69),Z3540,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z936,Z4536,Z936,Z936⟩,⟨Z1649,Z5191,Z1649,Z1649⟩,⟨(R u37 Z2712 37),Z7039,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z508,Z3750,Z508,Z508⟩,⟨(R u94 Z1135 94),(R Z4763 u8 8),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u101 Z1901 101),Z5452,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2915 57),(R (R Z7288 u52 52) u116 116),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4000 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1307,(R (R Z4872 u8 8) u56 56),Z1307,Z1307⟩,⟨Z2211,Z5736,Z2211,Z2211⟩,⟨(R Z3180 u30 30),(R (R Z7555 u46 46) u110 110),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3373,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z818,Z4316,Z818,Z818⟩,⟨(R u94 Z1549 94),Z5093,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2488,(R (R Z6878 u52 52) u116 116),Z2488,Z2488⟩⟩,⟨⟨Z380,Z3578,Z380,Z380⟩,⟨Z985,Z4600,Z985,Z985⟩,⟨(R Z1735 u38 38),Z5238,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7128,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3791,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1176 85),(R Z4787 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1996 101),(R Z5490 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2948 57),(R (R Z7383 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u94 Z711 94),Z4060,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u91 Z1379 91),(R Z4891 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2264 108),(R Z5785 u56 56),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3220,(R (R (R (R Z7674 u46 46) u52 52) u110 110) u116 116),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z157,Z3434,Z157,Z157⟩,⟨(R u65 Z866 65),Z4392,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),Z5114,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2561,Z6920,Z2561,Z2561⟩⟩,⟨⟨Z406,Z3633,Z406,Z406⟩,⟨Z1032,Z4664,Z1032,Z1032⟩,⟨Z1801,Z5296,Z1801,Z1801⟩,⟨Z2804,Z7174,Z2804,Z2804⟩⟩,⟨⟨(R u108 Z595 108),Z3841,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1201,(R (R Z4809 u8 8) u56 56),Z1201,Z1201⟩,⟨(R u121 Z2093 121),(R Z5583 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2980 121),(R (R Z7430 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z752,Z4124,Z752,Z752⟩,⟨(R u27 Z1403 27),Z4916,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2296 37),Z5852,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3263 u123 123),(R (R Z7754 u46 46) u110 110),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3303,(R (R Z7792 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z776,Z4196,Z776,Z776⟩,⟨(R u94 Z1477 94),Z4996,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2406,(R (R Z6773 u46 46) u110 110),Z2406,Z2406⟩⟩,⟨⟨Z193,Z3491,Z193,Z193⟩,⟨Z920,Z4476,Z920,Z920⟩,⟨(R u94 Z1634 94),Z5171,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R (R Z2619 u52 52) u59 59),Z7004,(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨Z481,Z3708,Z481,Z481⟩,⟨(R u94 (R u85 Z1123 85) 94),(R Z4751 u8 8),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u37 Z1881 37),Z5381,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2857,(R (R Z7253 u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z640,Z3885,Z640,Z640⟩,⟨Z1242,(R (R Z4855 u8 8) u56 56),Z1242,Z1242⟩,⟨Z2170,(R Z5689 u56 56),Z2170,Z2170⟩,⟨(R u57 Z3118 57),Z7522,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3322,Z7846,(R u65 Z63 65)⟩,⟨Z805,Z4272,Z805,Z805⟩,⟨(R u94 Z1537 94),Z5072,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2434,(R (R Z6850 u46 46) u110 110),Z2434,Z2434⟩⟩,⟨⟨Z300,Z3550,Z300,Z300⟩,⟨(R u27 Z951 27),Z4552,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1657,Z5206,Z1657,Z1657⟩,⟨(R u101 Z2734 101),Z7051,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z512,Z3758,Z512,Z512⟩,⟨(R u94 Z1139 94),(R Z4767 u8 8),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u101 Z1941 101),Z5462,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2924 57),Z7310,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z676,(R Z4016 u8 8),Z676,Z676⟩,⟨(R u94 Z1344 94),(R Z4876 u8 8),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2252 108),(R Z5749 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3184 u30 30) u46 46),(R (R Z7561 u52 52) u116 116),(R (R Z3184 u30 30) u46 46),(R (R Z3184 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3380,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z822,Z4332,Z822,Z822⟩,⟨Z1553,Z5100,Z1553,Z1553⟩,⟨(R u121 Z2516 121),Z6887,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z385,Z3593,Z385,Z385⟩,⟨Z1003,Z4616,Z1003,Z1003⟩,⟨Z1760,Z5244,Z1760,Z1760⟩,⟨Z2790,(R (R Z7139 u46 46) u110 110),Z2790,Z2790⟩⟩,⟨⟨Z570,Z3813,Z570,Z570⟩,⟨Z1181,(R Z4792 u8 8),Z1181,Z1181⟩,⟨(R u101 Z2000 101),(R Z5504 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2952 57),(R (R Z7387 u46 46) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z726,Z4076,Z726,Z726⟩,⟨(R u91 Z1388 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2268 108),(R Z5812 u56 56),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3240,(R (R Z7678 u52 52) u116 116),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3441,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z883,(R Z4408 u56 56),Z883,Z883⟩,⟨(R u91 Z1591 91),(R Z5123 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2574,(R (R Z6928 u52 52) u116 116),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z434 65),Z3644,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1039 u116 116),(R Z4680 u56 56),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1814,(R Z5308 u56 56),Z1814,Z1814⟩,⟨Z2824,Z7188,Z2824,Z2824⟩⟩,⟨⟨Z602,Z3860,Z602,Z602⟩,⟨Z1212,(R Z4815 u8 8),Z1212,Z1212⟩,⟨(R u121 Z2106 121),Z5591,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3052,(R (R Z7457 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨Z757,Z4135,Z757,Z757⟩,⟨(R u91 Z1423 91),Z4925,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),(R Z5871 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3268,(R (R Z7758 u46 46) u110 110),Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3277,(R (R Z7764 u52 52) u116 116),(R u1 Z9 1)⟩,⟨Z763,Z4152,Z763,Z763⟩,⟨(R u91 Z1428 91),Z4932,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2385,(R (R Z6742 u46 46) u110 110),Z2385,Z2385⟩⟩,⟨⟨Z182,Z3456,Z182,Z182⟩,⟨Z894,Z4428,Z894,Z894⟩,⟨Z1603,(R Z5134 u56 56),Z1603,Z1603⟩,⟨Z2587,Z6950,Z2587,Z2587⟩⟩,⟨⟨(R u65 Z450 65),Z3663,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4700,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1822,(R Z5323 u56 56),Z1822,Z1822⟩,⟨Z2834,Z7203,Z2834,Z2834⟩⟩,⟨⟨(R u108 Z607 108),Z3866,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1228,(R (R Z4834 u8 8) u56 56),Z1228,Z1228⟩,⟨(R (R Z2138 u44 44) u46 46),Z5616,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u108 Z3090 108),(R (R Z7477 u46 46) u110 110),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3309,(R (R Z7835 u46 46) u110 110),(R u1 Z36 1)⟩,⟨Z784,Z4220,Z784,Z784⟩,⟨(R u85 Z1488 85),(R Z5017 u56 56),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2416,Z6794,Z2416,Z2416⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3512,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z929,Z4508,Z929,Z929⟩,⟨Z1642,Z5177,Z1642,Z1642⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7024 u46 46) u110 110),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨Z492,Z3716,Z492,Z492⟩,⟨(R u85 Z1128 85),(R Z4756 u8 8),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1891 101),(R Z5414 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2900,(R (R (R (R Z7279 u46 46) u52 52) u110 110) u116 116),Z2900,Z2900⟩⟩,⟨⟨Z654,Z3966,Z654,Z654⟩,⟨Z1247,(R Z4862 u8 8),Z1247,Z1247⟩,⟨(R u108 Z2197 108),(R Z5704 u56 56),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3142 121),(R (R Z7533 u46 46) u110 110),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3341,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z811,Z4292,Z811,Z811⟩,⟨(R u94 Z1542 94),Z5081,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u40 Z2455 40),(R (R Z6869 u46 46) u110 110),(R u40 Z2455 40),(R u40 Z2455 40)⟩⟩,⟨⟨Z334,Z3568,Z334,Z334⟩,⟨(R u91 Z970 91),Z4572,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5219,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7078 u52 52) u116 116),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3776,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1156,(R Z4777 u8 8),Z1156,Z1156⟩,⟨(R u40 (R u37 Z1962 37) 40),(R Z5477 u56 56),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,⟨(R u121 Z2933 121),(R (R Z7337 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z699,(R (R Z4033 u8 8) u56 56),Z699,Z699⟩,⟨(R u94 Z1352 94),(R Z4882 u8 8),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u108 Z2257 108),Z5767,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u94 Z3197 94),Z7647,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3388,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z827,Z4360,Z827,Z827⟩,⟨(R u27 Z1564 27),Z5106,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2537,Z6901,Z2537,Z2537⟩⟩,⟨⟨Z396,Z3614,Z396,Z396⟩,⟨(R Z1014 u52 52),(R Z4636 u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1773,Z5256,Z1773,Z1773⟩,⟨Z2795,(R (R Z7160 u46 46) u110 110),Z2795,Z2795⟩⟩,⟨⟨(R Z587 u44 44),Z3823,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u85 Z1187 85),(R Z4801 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),Z5509,(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56)⟩,⟨(R u121 Z2973 121),Z7397,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z734,Z4096,Z734,Z734⟩,⟨(R u27 Z1396 27),(R Z4903 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2273 108),(R Z5834 u56 56),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3251,Z7686,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3294,(R (R Z7784 u46 46) u110 110),(R u65 Z19 65)⟩,⟨Z768,Z4168,Z768,Z768⟩,⟨Z1447,Z4967,Z1447,Z1447⟩,⟨Z2394,Z6754,Z2394,Z2394⟩⟩,⟨⟨Z186,Z3465,Z186,Z186⟩,⟨Z904,Z4444,Z904,Z904⟩,⟨Z1626,(R Z5144 u56 56),Z1626,Z1626⟩,⟨(R Z2591 u116 116),(R (R Z6976 u46 46) u110 110),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z463,Z3689,Z463,Z463⟩,⟨Z1095,(R Z4716 u56 56),Z1095,Z1095⟩,⟨(R u108 Z1846 108),Z5341,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2841,(R (R Z7211 u52 52) u116 116),Z2841,Z2841⟩⟩,⟨⟨(R u108 Z611 108),Z3875,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1234,(R Z4842 u8 8),Z1234,Z1234⟩,⟨(R (R Z2143 u44 44) u46 46),Z5671,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨Z3105,(R (R Z7484 u52 52) u116 116),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3313,(R (R (R (R Z7839 u46 46) u52 52) u110 110) u116 116),(R u1 Z40 1)⟩,⟨Z793,(R Z4240 u56 56),Z793,Z793⟩,⟨(R u94 Z1529 94),Z5059,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2427,(R (R Z6802 u52 52) u116 116),Z2427,Z2427⟩⟩,⟨⟨Z287,Z3531,Z287,Z287⟩,⟨Z933,Z4524,Z933,Z933⟩,⟨(R u94 Z1646 94),(R Z5188 u56 56),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u37 Z2703 37),(R (R Z7031 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z504,Z3722,Z504,Z504⟩,⟨(R u94 Z1132 94),(R Z4760 u8 8),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u101 Z1896 101),Z5445,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2909 u104 104),(R (R Z7283 u52 52) u116 116),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z666 u69 69),(R Z3988 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1251,(R Z4867 u8 8),Z1251,Z1251⟩,⟨(R u108 Z2203 108),Z5716,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3155,(R (R Z7552 u46 46) u110 110),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z88,Z3355,Z88,Z88⟩,⟨Z815,Z4304,Z815,Z815⟩,⟨(R u94 Z1546 94),Z5087,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2471,(R (R Z6873 u46 46) u110 110),Z2471,Z2471⟩⟩,⟨⟨(R Z349 u69 69),Z3574,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u91 Z979 91),Z4588,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1726,Z5227,Z1726,Z1726⟩,⟨Z2771,Z7108,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z550 91),Z3784,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1170 u21 21),(R Z4782 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1973 37),Z5481,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7364 u46 46) u110 110),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4048 u8 8),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1372 27),(R Z4887 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2261 108),Z5776,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3211,(R (R Z7656 u52 52) u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3415,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z852 u21 21) u25 25),Z4380,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u27 Z1571 27),(R Z5111 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2558,Z6912,Z2558,Z2558⟩⟩,⟨⟨(R Z403 u104 104),Z3619,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1026,Z4652,Z1026,Z1026⟩,⟨Z1788,Z5290,Z1788,Z1788⟩,⟨Z2801,Z7165,Z2801,Z2801⟩⟩,⟨⟨(R Z591 u44 44),Z3835,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1193,(R Z4805 u8 8),Z1193,Z1193⟩,⟨(R u57 Z2067 57),Z5529,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2977 121),(R (R Z7407 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z747,Z4112,Z747,Z747⟩,⟨(R u27 Z1400 27),Z4908,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2290 37),(R Z5849 u56 56),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3259 u123 123),Z7738,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3299,Z7788,(R u65 Z25 65)⟩,⟨Z773,Z4184,Z773,Z773⟩,⟨(R (R (R Z1472 u21 21) u25 25) u30 30),Z4989,(R (R (R Z1472 u21 21) u25 25) u30 30),(R (R (R Z1472 u21 21) u25 25) u30 30)⟩,⟨Z2401,Z6761,Z2401,Z2401⟩⟩,⟨⟨Z190,Z3475,Z190,Z190⟩,⟨Z911,Z4464,Z911,Z911⟩,⟨(R Z1630 u30 30),Z5163,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2613,(R (R Z6997 u52 52) u116 116),Z2613,Z2613⟩⟩,⟨⟨Z475,Z3694,Z475,Z475⟩,⟨Z1114,Z4732,Z1114,Z1114⟩,⟨(R (R Z1867 u104 104) u116 116),Z5370,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2854,(R (R Z7234 u52 52) u116 116),Z2854,Z2854⟩⟩,⟨⟨Z628,Z3881,Z628,Z628⟩,⟨Z1239,(R Z4847 u8 8),Z1239,Z1239⟩,⟨(R u108 Z2158 108),Z5678,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z3112 57),(R (R Z7506 u46 46) u110 110),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3317,(R (R Z7843 u52 52) u116 116),(R u1 Z44 1)⟩,⟨(R Z802 u8 8),Z4256,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u94 Z1534 94),Z5066,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2431,(R (R Z6842 u46 46) u110 110),Z2431,Z2431⟩⟩,⟨⟨(R Z296 u69 69),Z3545,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u27 Z938 27),(R Z4540 u56 56),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1650,Z5192,Z1650,Z1650⟩,⟨(R u37 Z2714 37),Z7043,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z509,Z3752,Z509,Z509⟩,⟨(R u94 Z1136 94),(R (R Z4764 u8 8) u56 56),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5453,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u57 Z2916 57),Z7292,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z671,(R Z4004 u8 8),Z671,Z671⟩,⟨(R (R Z1329 u25 25) u30 30),(R Z4873 u8 8),(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,⟨(R Z2222 u123 123),Z5737,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R (R Z3181 u30 30) u46 46),(R (R Z7556 u46 46) u110 110),(R (R Z3181 u30 30) u46 46),(R (R Z3181 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3375,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z819,Z4320,Z819,Z819⟩,⟨(R u94 Z1550 94),Z5096,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u57 Z2490 57),(R (R Z6879 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z381,Z3579,Z381,Z381⟩,⟨Z989,Z4604,Z989,Z989⟩,⟨(R Z1737 u38 38),Z5239,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z7131 u46 46) u110 110),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z558 91),Z3792,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1177 85),(R Z4788 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1997 101),Z5493,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2949 57),(R (R (R (R Z7384 u46 46) u52 52) u110 110) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u94 Z714 94),Z4064,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u91 Z1380 91),(R Z4892 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2265 108),Z5788,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3233 u59 59),(R (R Z7675 u46 46) u110 110),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨Z161,Z3436,Z161,Z161⟩,⟨(R u85 (R u65 Z868 65) 85),Z4396,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1585 91),Z5115,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2563 u52 52),Z6922,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3635,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1036,Z4668,Z1036,Z1036⟩,⟨Z1811,Z5297,Z1811,Z1811⟩,⟨Z2805,(R (R Z7182 u46 46) u110 110),Z2805,Z2805⟩⟩,⟨⟨Z596,Z3854,Z596,Z596⟩,⟨Z1202,(R Z4810 u8 8),Z1202,Z1202⟩,⟨(R u121 Z2096 121),Z5588,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2981 121),(R (R Z7447 u46 46) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z753,Z4128,Z753,Z753⟩,⟨(R u27 Z1404 27),(R Z4917 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2299 u46 46),(R Z5859 u56 56),(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨Z3264,(R (R (R (R Z7755 u46 46) u52 52) u110 110) u116 116),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3304,(R (R Z7793 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z777,Z4204,Z777,Z777⟩,⟨(R u94 (R u85 Z1481 85) 94),Z4997,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2407,(R (R Z6775 u52 52) u116 116),Z2407,Z2407⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3495,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z922,Z4484,Z922,Z922⟩,⟨(R u94 Z1635 94),Z5173,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2632,(R (R Z7005 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨Z483,Z3710,Z483,Z483⟩,⟨(R u85 Z1124 85),(R Z4752 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1885 37),(R Z5386 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2858,(R (R Z7259 u46 46) u110 110),Z2858,Z2858⟩⟩,⟨⟨Z642,Z3886,Z642,Z642⟩,⟨Z1243,(R Z4856 u8 8),Z1243,Z1243⟩,⟨Z2188,Z5690,Z2188,Z2188⟩,⟨(R u121 Z3132 121),(R (R Z7525 u46 46) u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,Z7848,(R u65 Z64 65)⟩,⟨Z807,Z4276,Z807,Z807⟩,⟨(R u94 Z1538 94),Z5073,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2435,Z6851,Z2435,Z2435⟩⟩,⟨⟨(R Z322 u8 8),Z3551,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z954 27),Z4556,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1659,Z5213,Z1659,Z1659⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7062 u46 46) u110 110),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3760,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1140,(R Z4768 u8 8),Z1140,Z1140⟩,⟨Z1958,Z5463,Z1958,Z1958⟩,⟨(R u57 Z2926 57),(R (R Z7314 u46 46) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z682,(R Z4020 u8 8),Z682,Z682⟩,⟨(R u94 Z1345 94),(R Z4877 u8 8),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2253 108),Z5750,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3186,(R (R Z7562 u52 52) u116 116),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3382,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z823,Z4336,Z823,Z823⟩,⟨(R u27 Z1554 27),Z5101,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2519 121),Z6891,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z387,Z3594,Z387,Z387⟩,⟨Z1006,Z4620,Z1006,Z1006⟩,⟨Z1761,Z5245,Z1761,Z1761⟩,⟨Z2791,(R (R Z7141 u52 52) u116 116),Z2791,Z2791⟩⟩,⟨⟨Z576,Z3816,Z576,Z576⟩,⟨Z1182,(R (R Z4795 u8 8) u56 56),Z1182,Z1182⟩,⟨(R Z2009 u104 104),(R Z5505 u56 56),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u57 Z2953 57),(R (R Z7388 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z728,Z4080,Z728,Z728⟩,⟨(R u91 Z1390 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2269 108),(R Z5813 u56 56),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3241,Z7680,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3443,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z884,Z4412,Z884,Z884⟩,⟨(R u91 Z1592 91),Z5129,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2577,Z6932,Z2577,Z2577⟩⟩,⟨⟨(R u65 Z437 65),Z3645,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1040 u116 116),Z4684,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1815,(R Z5309 u56 56),Z1815,Z1815⟩,⟨(R Z2827 u56 56),Z7193,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z603,Z3861,Z603,Z603⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4819 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u121 Z2109 121),Z5593,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),Z7458,(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩⟩,⟨⟨Z758,Z4136,Z758,Z758⟩,⟨(R u91 Z1424 91),Z4927,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),Z6714,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3270,(R (R Z7759 u52 52) u116 116),Z3270,Z3270⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38294 ok38294)
