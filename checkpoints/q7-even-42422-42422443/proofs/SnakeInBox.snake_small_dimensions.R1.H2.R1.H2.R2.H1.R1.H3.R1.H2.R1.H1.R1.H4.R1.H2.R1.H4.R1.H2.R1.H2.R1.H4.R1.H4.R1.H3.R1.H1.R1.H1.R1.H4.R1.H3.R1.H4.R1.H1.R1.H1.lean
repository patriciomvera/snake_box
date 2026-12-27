import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s32189 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 57349) (lf 57349)) (node (lf 11342766217) (lf 1135012668878323776) (lf 11342766217) (lf 11342766217)) (node (lf 106115490054320) (lf 12013928496) (lf 106115490054320) (lf 106115490054320)) (node (lf 15436906664) (lf 129754989428796) (lf 15436906664) (lf 15436906664))) (node (node (lf 92919001391241) (lf 3211631) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040468655) (lf 9150449837458353291292) (lf 16040468655) (lf 16040468655)) (node (lf 6375989263) (lf 135802840416324) (lf 6375989263) (lf 6375989263)) (node (lf 62129856946225) (lf 8707755023276515573828) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080579607) (lf 1116999921246863400) (lf 2080579607) (lf 2080579607)) (node (lf 134702859460773) (lf 1035923578652524590) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711868569) (lf 7305604284502109274124) (lf 16711868569) (lf 16711868569)) (lf 16980599003)) (node (node (lf 999886538786652302) (lf 123158389456992) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 68723570860061) (lf 2023475) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862871) (lf 7305703364793423233038) (lf 140202833862871) (lf 140202833862871)) (lf 3326211))) (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 128654538801314) (lf 1144037460319125600) (lf 128654538801314) (lf 128654538801314)) (node (lf 954875284410613892) (lf 14764925020) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16846282987) (lf 130856648556636) (lf 16846282987) (lf 16846282987))) (node (node (lf 774704907479523460) (lf 3449251) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35737416622125) (lf 774706004842872862) (lf 35737416622125) (lf 35737416622125)) (node (lf 13826097296) (lf 6936606350433440595976) (lf 13826097296) (lf 13826097296)) (node (lf 2056419) (lf 8781650099156684619868) (lf 2056419) (lf 2056419))) (node (node (lf 10268893321) (lf 1026927929101942830) (lf 10268893321) (lf 10268893321)) (node (lf 1466519) (lf 1035933474257174592) (lf 1466519) (lf 1466519)) (node (lf 6376087635) (lf 8707601870102859120652) (lf 6376087635) (lf 6376087635)) (lf 139105067180221)) (node (node (lf 55528894308389) (lf 1135043458626453624) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916399599773) (lf 98415418540040) (lf 103916399599773) (lf 103916399599773)) (node (lf 1843421) (lf 96767358402586) (lf 1843421) (lf 1843421)) (lf 3211535))) (node (node (node (lf 1155205) (lf 3408215) (lf 1155205) (lf 1155205)) (node (lf 11879686309) (lf 9371810764144247308312) (lf 11879686309) (lf 11879686309)) (node (lf 40136939708425) (lf 1048695) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639781) (lf 7305793448880598712356) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 927837190414786694) (lf 13087408200) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318524526737) (lf 92366493515816) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832804051) (lf 107761266884616) (lf 14832804051) (lf 14832804051)) (lf 16712114405)) (node (node (lf 837756402579759250) (lf 107214866874426) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825541145) (lf 9372081002112122585152) (lf 3825541145) (lf 3825541145)) (node (lf 68725718605909) (lf 8781532961585907662860) (lf 68725718605909) (lf 68725718605909)) (lf 140203773386943)) (node (node (lf 8412490009117514285188) (lf 1134992877669023772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592315) (lf 12013649934) (lf 4362592315) (lf 4362592315)) (node (lf 15369789637) (lf 7305757414586021543962) (lf 15369789637) (lf 15369789637)) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3391845) (lf 13355786375) (lf 13355786375)) (node (lf 103915460010125) (lf 8264916049926136627228) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053962173398220994) (lf 135800692932644) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 69826438291503) (lf 8191237171017337569328) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269907) (lf 107212853608476) (lf 1269907) (lf 1269907)) (node (lf 417827) (lf 9298023798844391161900) (lf 417827) (lf 417827)) (node (lf 52232641372183) (lf 7231970428395444469768) (lf 52232641372183) (lf 52232641372183)) (lf 2023655)) (node (node (lf 14832345229) (lf 125357412614216) (lf 14832345229) (lf 14832345229)) (node (lf 94905178124558541550665754) (lf 8412724220483030745172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265136760400524181660) (lf 90169483231246) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926889590897)) (node (node (lf 15503581351) (lf 94567664255020) (lf 15503581351) (lf 15503581351)) (node (lf 12819226783) (lf 78073916481550) (lf 12819226783) (lf 12819226783)) (node (lf 13208400242012120989734) (lf 122056797306916) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3375413)))) (node (node (node (node (lf 286727) (lf 3375425) (lf 286727) (lf 286727)) (node (lf 101716168319113) (lf 9664593992) (lf 101716168319113) (lf 101716168319113)) (node (lf 811075) (lf 12617932860) (lf 811075) (lf 811075)) (node (lf 1925227) (lf 120959433146436) (lf 1925227) (lf 1925227))) (node (node (lf 756688309476966532) (lf 3342703) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131404458762415) (lf 1144000075715379228) (lf 131404458762415) (lf 131404458762415)) (node (lf 1958095) (lf 1062970470351863900) (lf 1958095) (lf 1958095)) (node (lf 958563) (lf 8781641078763290329156) (lf 958563) (lf 958563))) (node (node (lf 10671562903) (lf 878300894926897196) (lf 10671562903) (lf 10671562903)) (node (lf 516153) (lf 1144009971320029230) (lf 516153) (lf 516153)) (node (lf 16711950489) (lf 103363488743436) (lf 16711950489) (lf 16711950489)) (lf 17114816699)) (node (node (lf 1335331) (lf 1144037459110920259) (lf 1335331) (lf 1335331)) (node (lf 68723570810909) (lf 806222407751811080) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699579551) (lf 7305757407988951777294) (lf 140202699579551) (lf 140202699579551)) (lf 3383707))) (node (node (node (lf 873787397950718084) (lf 3424585) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1417261) (lf 1144039659342381156) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 14899142750) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 14899216478) (lf 1941613) (lf 1941613))) (node (node (lf 918828892453707908) (lf 3187075) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 62126769446959) (lf 86868935376926) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 8190984947447971807240) (lf 5839167571) (lf 5839167571)) (lf 9224480056518695862450)) (node (node (lf 1515673) (lf 1144021519413788718) (lf 1515673) (lf 1515673)) (node (lf 1368215) (lf 1144019866924679232) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 7305703363693911605260) (lf 14832853203) (lf 14832853203)) (lf 139104127525053)) (node (node (lf 88255274378863047984037892) (lf 756688309945958424) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557138589) (lf 16577036300) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023779) (lf 120956614574106) (lf 15504023779) (lf 15504023779)) (lf 3326223))) (node (node (node (lf 1613957) (lf 3178845) (lf 1613957) (lf 1613957)) (node (lf 12684992677) (lf 9298167903037351002136) (lf 12684992677) (lf 12684992677)) (node (lf 876635) (lf 882803944261713956) (lf 876635) (lf 876635)) (node (lf 1135037413930598604) (lf 8117459195324550135844) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 97316511015053) (lf 136352529252472) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751766697) (lf 9150593959243499175976) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832804051) (lf 129751499767816) (lf 14832804051) (lf 14832804051)) (lf 16980549845)) (node (node (lf 981886983952621714) (lf 107215269199936) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416622761) (lf 1117015860944044104) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 891789700623810572) (lf 68725987057693) (lf 68725987057693)) (lf 1148553160883421374)) (node (node (lf 3154452519) (lf 1008893187614048286) (lf 3154452519) (lf 3154452519)) (node (lf 4228341807) (lf 806234502782550030) (lf 4228341807) (lf 4228341807)) (node (lf 15906676933) (lf 8707745992987516633114) (lf 15906676933) (lf 15906676933)) (lf 3408169))) (node (node (node (lf 13355901063) (lf 3359079) (lf 13355901063) (lf 13355901063)) (node (lf 8707709976289488437388) (lf 783712101901647900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679501) (lf 1112510066051481648) (lf 1679501) (lf 1679501)) (node (lf 110621361578709332299202606) (lf 8781541988576371720240) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12147957907) (lf 878307491057238046) (lf 12147957907) (lf 12147957907)) (node (lf 1466531) (lf 8265096202707324796972) (lf 1466531) (lf 1466531)) (node (lf 14967038163) (lf 8117459179931387346952) (lf 14967038163) (lf 14967038163)) (lf 13872528070710259515448)) (node (node (lf 1302559) (lf 136352529055816) (lf 1302559) (lf 1302559)) (node (lf 16845873339) (lf 1117015860944175200) (lf 16845873339) (lf 16845873339)) (node (lf 9298167940976408625308) (lf 108861181181966) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926889525313)) (node (node (lf 26940786663461) (lf 1026915282704957484) (lf 26940786663461) (lf 26940786663461)) (node (lf 70922862583857) (lf 10335739930) (lf 70922862583857) (lf 70922862583857)) (node (lf 16040911047) (lf 103365904662576) (lf 16040911047) (lf 16040911047)) (lf 3506485)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 11879653513) (lf 1008922874427998292) (lf 11879653513) (lf 11879653513)) (node (lf 1859779) (lf 13154803780) (lf 1859779) (lf 1859779)) (node (lf 7449960547) (lf 13154385988) (lf 7449960547) (lf 7449960547))) (node (node (lf 122891) (lf 3391859) (lf 122891) (lf 122891)) (node (lf 12819226767) (lf 9150593952646429409308) (lf 12819226767) (lf 12819226767)) (node (lf 13893165199) (lf 1062971569863491678) (lf 13893165199) (lf 13893165199)) (node (lf 2023669) (lf 1062957272789778500) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 1026927928967725100) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 1144013269854912564) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 136353804877976) (lf 122055186694156) (lf 136353804877976) (lf 136353804877976)) (lf 68727732019293)) (node (node (lf 15235063971) (lf 1135032463510175844) (lf 15235063971) (lf 15235063971)) (node (lf 95509714830349899516968988) (lf 9127780360) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161129118) (lf 8191237152325639897102) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326217))) (node (node (node (lf 4630585349) (lf 3244363) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350157) (lf 1135043455203901560) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217785703672605851654) (lf 15838666860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129722662957) (lf 6936768495413189017636) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9961593105864873598986) (lf 3416479) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 62126769446953) (lf 8412490009113151242280) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134419) (lf 8117206978352254140424) (lf 14430134419) (lf 14430134419)) (lf 8121131061)) (node (node (lf 32437673631771) (lf 1008913530995081268) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515577) (lf 9298167925027583557696) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 8781442889593360089100) (lf 16846151899) (lf 16846151899)) (lf 1139548160517701820)) (node (node (lf 125906229436579) (lf 1134990678645768216) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472861) (lf 891811141905858572) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930162520101) (lf 10335813658) (lf 59930162520101) (lf 59930162520101)) (lf 3473689))) (node (node (node (lf 1543577607) (lf 3293533) (lf 1543577607) (lf 1543577607)) (node (lf 15906349229) (lf 9298275989428408090648) (lf 15906349229) (lf 15906349229)) (node (lf 1794253) (lf 990890335318802468) (lf 1794253) (lf 1794253)) (node (lf 9298226494919463764140) (lf 8781641061171104284708) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731940489) (lf 107212584845336) (lf 9731940489) (lf 9731940489)) (node (lf 864788446912544936) (lf 1134999473396514856) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1810645) (lf 7231862342004387381256) (lf 1810645) (lf 1810645)) (lf 16443416757)) (node (node (lf 51131384569883) (lf 1026927930309902400) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526425) (lf 126451354222664) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861148) (lf 999876091680899084) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023841377)) (node (node (lf 6912598055) (lf 1134993977180651550) (lf 6912598055) (lf 6912598055)) (node (lf 8523341855) (lf 891811142040076302) (lf 8523341855) (lf 8523341855)) (node (lf 15369543845) (lf 990876589007536154) (lf 15369543845) (lf 15369543845)) (lf 3408175))) (node (node (node (lf 40134926082057) (lf 3391851) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026184060943) (lf 9297969746852769595420) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906611405) (lf 990895278289027123) (lf 15906611405) (lf 15906611405)) (node (lf 140203773255855) (lf 8781650074967428808752) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14295670937) (lf 878296496611885096) (lf 14295670937) (lf 14295670937)) (node (lf 93091568025198314593337380) (lf 1135001672419770412) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430036119) (lf 990866693402886152) (lf 14430036119) (lf 14430036119)) (lf 2039993)) (node (node (lf 87421577519247) (lf 116561319690324) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227824150620029082) (lf 9372063005305799114848) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701855) (lf 130851414065166) (lf 69825498701855) (lf 69825498701855)) (lf 70926620958785)) (node (node (lf 26940786647049) (lf 1144008873016803372) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806492703664705568816) (lf 846775146571595802) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 131407143297191) (lf 122057602613296) (lf 131407143297191) (lf 131407143297191)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 12550774947) (lf 1008923973939626070) (lf 12550774947) (lf 12550774947)) (node (lf 11953940559313576148996) (lf 13289021510) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726115) (lf 130855172161606) (lf 15906726115) (lf 15906726115))) (node (node (lf 1206988890263601156) (lf 3252619) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131404458745999) (lf 9298275991627431346204) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101190289) (lf 130853897240686) (lf 15101190289) (lf 15101190289)) (node (lf 2007219) (lf 990900778263347270) (lf 2007219) (lf 2007219))) (node (node (lf 7895918115861830975622) (lf 1144021519279570988) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 9298185936127558189114) (lf 1515671) (lf 1515671)) (node (lf 6376104027) (lf 6493992581253686394892) (lf 6376104027) (lf 6376104027)) (lf 68727329366109)) (node (node (lf 24741763391523) (lf 1144040762276560998) (lf 24741763391523) (lf 24741763391523)) (node (lf 139101174472891) (lf 846751500763291656) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329693) (lf 8707854072781503954958) (lf 70925010329693) (lf 70925010329693)) (lf 3260685))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723173) (lf 9297942723055982067736) (lf 59927477723173) (lf 59927477723173)) (node (lf 963883583311200390) (lf 15972884590) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429734148749317144620) (lf 8707655926492527198244) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 96217938927759) (lf 3178881) (lf 96217938927759) (lf 96217938927759)) (node (lf 11216124835161333678120) (lf 864783494948585512) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 64327672045637) (lf 8707556831907562078216) (lf 64327672045637) (lf 64327672045637)) (lf 7852564565)) (node (node (lf 85232590957989897410068490) (lf 1135014320561684532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639541) (lf 1135012667536048192) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 7305793435686459179020) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70927023726687)) (node (node (lf 125906229502117) (lf 85771571232796) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100905906333) (lf 98415686975500) (lf 139100905906333) (lf 139100905906333)) (node (lf 13134568224772871192612) (lf 8191093043734633545754) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3277083))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577765) (lf 7084306414808068325404) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925327) (lf 1062947929356861476) (lf 1925327) (lf 1925327)) (node (lf 69826572574827) (lf 7231970450385677025328) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1204243) (lf 1144021517937393688) (lf 1204243) (lf 1204243)) (node (lf 864788446778294416) (lf 9372080988917983051816) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 134705007206597) (lf 7305703361494888349704) (lf 134705007206597) (lf 134705007206597)) (lf 974951)) (node (node (lf 14832345243) (lf 1135014321366990912) (lf 14832345243) (lf 14832345243)) (node (lf 16711622809) (lf 139646433361992) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218701) (lf 6051225688587089690638) (lf 139103322218701) (lf 139103322218701)) (lf 70927023808577)) (node (node (lf 15503532199) (lf 1134999474738790440) (lf 15503532199) (lf 15503532199)) (node (lf 17114341567) (lf 999897533097164814) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 103365099356196) (lf 1892455) (lf 1892455)) (lf 3211569))) (node (node (node (lf 79791760605869319544422404) (lf 3260781) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11142328850567594819598) (lf 7822284264148849655836) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6375989319) (lf 1112511166905303108) (lf 6375989319) (lf 6375989319)) (node (lf 1144045712696787118) (lf 8781532987974186729532) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 954862087519273106) (lf 954870334661230632) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12685090997) (lf 837765193034842158) (lf 12685090997) (lf 12685090997)) (node (lf 15101255893) (lf 8117206980551277395980) (lf 15101255893) (lf 15101255893)) (lf 8389615675)) (node (node (lf 122608365592731) (lf 117660831318102) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723839311931) (lf 1144050653250650224) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424664121374) (lf 7231862345302922264590) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162371)) (node (node (lf 10920724719606218145800) (lf 1026922979286351930) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 869299194305118384) (lf 12013830180) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16711999657) (lf 107764756545596) (lf 16711999657) (lf 16711999657)) (lf 3359035))))) (node (node (node (node (node (lf 155653) (lf 3309885) (lf 155653) (lf 155653)) (node (lf 101716705222821) (lf 1144019868133081152) (lf 101716705222821) (lf 101716705222821)) (node (lf 565315) (lf 11812134960) (lf 565315) (lf 565315)) (node (lf 136354878750888) (lf 130854501072956) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 6198790635083801870468) (lf 3260783) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318524477583) (lf 9298023790048298139676) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731087) (lf 990900775847247923) (lf 7449731087) (lf 7449731087)) (node (lf 70926084202545) (lf 8781541999571487998020) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 5838675991) (lf 1135014319756378152) (lf 5838675991) (lf 5838675991)) (node (lf 16443220149) (lf 95665028399150) (lf 16443220149) (lf 16443220149)) (node (lf 16711950549) (lf 8191048000041778364428) (lf 16711950549) (lf 16711950549)) (lf 16980598971)) (node (node (lf 999903581552459926) (lf 1117015865977405536) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723839311925) (lf 135800692301860) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862815) (lf 8117360104038119899150) (lf 140202833862815) (lf 140202833862815)) (lf 3449251))) (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 128655344124076) (lf 125353990160484) (lf 128655344124076) (lf 128655344124076)) (node (lf 1026932878448541828) (lf 16577691740) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958123) (lf 14764998748) (lf 1958123) (lf 1958123))) (node (node (lf 918820095555379332) (lf 3473785) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 62125695688749) (lf 9297933719155262193694) (lf 62125695688749) (lf 62125695688749)) (node (lf 123159128408208) (lf 7231754255613330292744) (lf 123159128408208) (lf 123159128408208)) (node (lf 2056403) (lf 1062970466929311836) (lf 2056403) (lf 2056403))) (node (node (lf 1253527) (lf 107214061568046) (lf 1253527) (lf 1253527)) (node (lf 1564839) (lf 105560633049152) (lf 1564839) (lf 1564839)) (node (lf 8255168603) (lf 738667313292935180) (lf 8255168603) (lf 8255168603)) (lf 139104664527069)) (node (node (lf 55528894341157) (lf 1144050657881211000) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021037) (lf 9395658764) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859683) (lf 103364428267546) (lf 1859683) (lf 1859683)) (lf 3244303))) (node (node (node (lf 11074117765) (lf 3473751) (lf 11074117765) (lf 11074117765)) (node (lf 12685025453) (lf 1143997876692123672) (lf 12685025453) (lf 12685025453)) (node (lf 180324806475844) (lf 2023552) (lf 180324806475844) (lf 180324806475844)) (node (lf 139104127639725) (lf 8117450188125295378468) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927837191354318991) (lf 116561319952468) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 106114751783081) (lf 1134999473396187176) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916741) (lf 108860778528776) (lf 14295916741) (lf 14295916741)) (lf 16712114389)) (node (node (lf 981871590655615122) (lf 1116999922454822970) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639529) (lf 1144030862041055304) (lf 8120639529) (lf 8120639529)) (node (lf 51133398294557) (lf 882782501369053196) (lf 51133398294557) (lf 51133398294557)) (lf 1148555360443678942)) (node (node (lf 8412526037914533249156) (lf 810734804009386014) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592303) (lf 9530433550) (lf 4362592303) (lf 4362592303)) (node (lf 15369789605) (lf 7305793443383040573466) (lf 15369789605) (lf 15369789605)) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3457381) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 774704905331245084) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679557) (lf 846773490995847216) (lf 1679557) (lf 1679557)) (node (lf 110621361578709332567834702) (lf 8707746005082144538672) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1728659) (lf 1116999920441557020) (lf 1728659) (lf 1728659)) (node (lf 417811) (lf 9371810775139363586092) (lf 417811) (lf 417811)) (node (lf 12618104422856248672278) (lf 7305793433487435923464) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2023639)) (node (node (lf 14832607389) (lf 126456924258376) (lf 14832607389) (lf 14832607389)) (node (lf 12819341499) (lf 9298185950421209350228) (lf 12819341499) (lf 12819341499)) (node (lf 9298167940976811344028) (lf 96766553096206) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926889590881)) (node (node (lf 15503515783) (lf 954857688666898476) (lf 15503515783) (lf 15503515783)) (node (lf 17114325167) (lf 135799216537614) (lf 17114325167) (lf 17114325167)) (node (lf 16040911075) (lf 129753378816036) (lf 16040911075) (lf 16040911075)) (lf 3391797)))) (node (node (node (node (lf 548871) (lf 3408193) (lf 548871) (lf 548871)) (node (lf 12416524453) (lf 136349106503752) (lf 12416524453) (lf 12416524453)) (node (lf 1614019) (lf 12617441340) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 122058944790596) (lf 7449976939) (lf 7449976939))) (node (node (lf 756688309946753158) (lf 3441009) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 131403519221903) (lf 8412670146501176623132) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695887) (lf 1112518865097424988) (lf 1695887) (lf 1695887)) (node (lf 1007667) (lf 990899678751719492) (lf 1007667) (lf 1007667))) (node (node (lf 10268893319) (lf 878307491996762156) (lf 10268893319) (lf 10268893319)) (node (lf 466967) (lf 1008901981559586862) (lf 466967) (lf 466967)) (node (lf 136354475983060) (lf 107761535320076) (lf 136354475983060) (lf 136354475983060)) (lf 16846119099)) (node (node (lf 2617548835) (lf 1144037463741677664) (lf 2617548835) (lf 2617548835)) (node (lf 95507501207548606221221916) (lf 693629112828510216) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161194702) (lf 8117414147233648443406) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178761))) (node (node (node (lf 1089541) (lf 3490121) (lf 1089541) (lf 1089541)) (node (lf 33538393350181) (lf 136349106503792) (lf 33538393350181) (lf 33538393350181)) (node (lf 56630687899719) (lf 16577708126) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129722712165) (lf 130857722298476) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 35737416605737) (lf 1144001175227007006) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 8781280757807751200776) (lf 14430150867) (lf 14430150867)) (lf 8389599349)) (node (node (lf 12416393353) (lf 878307492533633076) (lf 12416393353) (lf 12416393353)) (node (lf 2023591) (lf 9371900858127027437632) (lf 2023591) (lf 2023591)) (node (lf 16846135515) (lf 8117360102938608271372) (lf 16846135515) (lf 16846135515)) (lf 1139548161054703836)) (node (node (lf 88255274414894044026257412) (lf 774702708455473176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472885) (lf 806234502648332300) (lf 139101174472885) (lf 139101174472885)) (node (lf 8634112179769926238370) (lf 122056126218266) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490067))) (node (node (node (lf 13221798021) (lf 3195229) (lf 13221798021) (lf 13221798021)) (node (lf 11611185293) (lf 1116976278525575192) (lf 11611185293) (lf 11611185293)) (node (lf 12175328519692063621130) (lf 1112496871106445348) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1135037413930598572) (lf 8191246171619522560036) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9731956877) (lf 138548129792067) (lf 9731956877) (lf 9731956877)) (node (lf 97318390276241) (lf 9298167911833444024360) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295916741) (lf 130851011411976) (lf 14295916741) (lf 14295916741)) (lf 16980549813)) (node (node (lf 1286173) (lf 954870336271843392) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 1135030259721961544) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 8191345237617185357836) (lf 68725718556701) (lf 68725718556701)) (lf 9408965512754617893054)) (node (node (lf 6912548903) (lf 1026907586123563038) (lf 6912548903) (lf 6912548903)) (node (lf 4228341791) (lf 846754799298174990) (lf 4228341791) (lf 4228341791)) (node (lf 15906676901) (lf 8191246166121964421146) (lf 15906676901) (lf 15906676901)) (lf 3424553))) (node (node (node (lf 13356032135) (lf 3408231) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 783712104586002460) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 882808893070671932) (lf 14832738501) (lf 14832738501)) (node (lf 110621361574202983892762670) (lf 8191345257408394657840) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12147990675) (lf 1026927928028200990) (lf 12147990675) (lf 12147990675)) (node (lf 1466515) (lf 9298113870836938735660) (lf 1466515) (lf 1466515)) (node (lf 14430134471) (lf 8781541966586139164680) (lf 14430134471) (lf 14430134471)) (lf 1693419988264583224)) (node (node (lf 52228882915343) (lf 138551552344136) (lf 52228882915343) (lf 52228882915343)) (node (lf 138001394393243) (lf 1135030259722092640) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 120955809267726) (lf 1826911) (lf 1826911)) (lf 70926889394241)) (node (node (lf 22542605918217) (lf 94567664582700) (lf 22542605918217) (lf 22542605918217)) (node (lf 70922862567473) (lf 16577151002) (lf 70922862567473) (lf 70922862567473)) (node (lf 16040911015) (lf 107763951239216) (lf 16040911015) (lf 16040911015)) (lf 3522869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524425) (lf 1026937272937513044) (lf 12416524425) (lf 12416524425)) (node (lf 1613893) (lf 13154312260) (lf 1613893) (lf 1613893)) (node (lf 8255299691) (lf 120959567364166) (lf 8255299691) (lf 8255299691))) (node (node (lf 221195) (lf 3473779) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 9298185919634883772444) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 135804585246814) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 1071964472044535876) (lf 2056437) (lf 2056437))) (node (node (lf 10671546503) (lf 107213927350316) (lf 10671546503) (lf 10671546503)) (node (lf 1515699) (lf 864793387868880954) (lf 1515699) (lf 1515699)) (node (lf 136354475983000) (lf 129751768203276) (lf 136354475983000) (lf 136354475983000)) (lf 70926889492573)) (node (node (lf 1368227) (lf 1144039662764933220) (lf 1368227) (lf 1368227)) (node (lf 106115557187765) (lf 16577003528) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918370892693662) (lf 882783600880680974) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3178765))) (node (node (node (lf 2483134469) (lf 3260747) (lf 2483134469) (lf 2483134469)) (node (lf 59927477755949) (lf 1144050654458658936) (lf 59927477755949) (lf 59927477755949)) (node (lf 98531217821732469624815622) (lf 16577822828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930605) (lf 7231916400593078714404) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 81605370723245044522893318) (lf 3441021) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11215908654132681343016) (lf 783718698971414568) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8043744303020015894674) (lf 84671522357256) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389566565)) (node (node (lf 85232590831888008332066826) (lf 1026927929504596020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543157) (lf 9371954901322555981888) (lf 4362543157) (lf 4362543157)) (node (lf 14967070875) (lf 792710508821479436) (lf 14967070875) (lf 14967070875)) (lf 9335178535360133824700)) (node (node (lf 99517413531813) (lf 1143997877900525592) (lf 99517413531813) (lf 99517413531813)) (node (lf 103915996946589) (lf 990890333708189708) (lf 103915996946589) (lf 103915996946589)) (node (lf 64328745918533) (lf 6936714446720102334490) (lf 64328745918533) (lf 64328745918533)) (lf 3490073))) (node (node (node (lf 2617319431) (lf 3342685) (lf 2617319431) (lf 2617319431)) (node (lf 15906218125) (lf 7084261378811794538524) (lf 15906218125) (lf 15906218125)) (node (lf 1925325) (lf 1112510065246175268) (lf 1925325) (lf 1925325)) (node (lf 1135037413527748780) (lf 990882086565675044) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11879456909) (lf 107212585173016) (lf 11879456909) (lf 11879456909)) (node (lf 797232803100295312) (lf 1144006672785473576) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443416773) (lf 8117306057544056471560) (lf 16443416773) (lf 16443416773)) (lf 9298276040562678857908)) (node (node (lf 51131384569869) (lf 1035935129564659776) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711688377) (lf 1144040757645852744) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 1062926486464200716) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023841345)) (node (node (lf 11342766243) (lf 1144001176435408926) (lf 11342766243) (lf 11342766243)) (node (lf 12953575611) (lf 891790799531458574) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079461) (lf 8707863086577828479002) (lf 134706081079461) (lf 134706081079461)) (lf 3457327))) (node (node (node (lf 9740061028098481635332) (lf 3178861) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026049777679) (lf 7084387479601361141788) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738445) (lf 1071960077420576828) (lf 14832738445) (lf 14832738445)) (node (lf 1144045712696983758) (lf 7305793462074738245692) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14295670941) (lf 878300894658461736) (lf 14295670941) (lf 14295670941)) (node (lf 11363716799950966136882) (lf 1144008871808729132) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 118211661586583) (lf 8707863076682223829000) (lf 118211661586583) (lf 118211661586583)) (lf 2056315)) (node (node (lf 122606218076311) (lf 1117009268907638868) (lf 122606218076311) (lf 122606218076311)) (node (lf 1548349) (lf 9372081019704308629600) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 9530507278) (lf 69825364418591) (lf 69825364418591)) (lf 70926084087873)) (node (node (lf 31339370061833) (lf 95667175882798) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691421873) (lf 1062947928685772826) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870067985174806694) (lf 129754184122416) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473719)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 12550791331) (lf 1144031962760986710) (lf 12550791331) (lf 12550791331)) (node (lf 97926681115941660810297348) (lf 16577511494) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846266603) (lf 13288603718) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206988891270258698) (lf 3375481) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8781505959783715618958) (lf 9372080982320913285148) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101173905) (lf 76974940848136) (lf 15101173905) (lf 15101173905)) (node (lf 2056439) (lf 8707863110767084290118) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 878307492130979886) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 954868679756546112) (lf 2023609) (lf 2023609)) (node (lf 6241869907) (lf 6936714439023520940044) (lf 6241869907) (lf 6241869907)) (lf 68726792364093)) (node (node (lf 55528357404707) (lf 136352529055856) (lf 55528357404707) (lf 55528357404707)) (node (lf 103916399665325) (lf 882803942382665736) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101321437) (lf 990869991937769486) (lf 15101321437) (lf 15101321437)) (lf 3293453))) (node (node (node (lf 1122437) (lf 3391829) (lf 1122437) (lf 1122437)) (node (lf 59926403915789) (lf 9371729699350954491928) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035941177349128326) (lf 16577839214) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314407980) (lf 7231970443788607258660) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 113810124972175) (lf 3211649) (lf 113810124972175) (lf 113810124972175)) (node (lf 11216124835161333661736) (lf 9298023796645367906344) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1531287651155091538) (lf 90169080578056) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 7852564533)) (node (node (lf 102815008792731) (lf 1144021519816441908) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543145) (lf 1144019866925006912) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 8117450174931155845132) (lf 1810525) (lf 1810525)) (lf 115457138711704186634616894)) (node (node (lf 125906229436549) (lf 954848892573876252) (lf 125906229436549) (lf 125906229436549)) (node (lf 7084401006900703232156) (lf 135799082319884) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13134604253569890156580) (lf 8707601877799440515098) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3293467))) (node (node (node (lf 9597689991) (lf 3342687) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511117) (lf 756690504137375772) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794243) (lf 1112518861339328548) (lf 1794243) (lf 1794243)) (node (lf 62129856929839) (lf 8707709976285125509168) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1812127763) (lf 878307490923020316) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 783720897994670124) (lf 1466419) (lf 1466419)) (node (lf 16443482325) (lf 8117360100739585015816) (lf 16443482325) (lf 16443482325)) (lf 974935)) (node (node (lf 103914386186381) (lf 1144021520621748288) (lf 103914386186381) (lf 103914386186381)) (node (lf 9150449853405299277976) (lf 1135043453861691464) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218653) (lf 7231817309306648477710) (lf 139103322218653) (lf 139103322218653)) (lf 70927023743073)) (node (node (lf 11745419427) (lf 1144006673993547816) (lf 11745419427) (lf 11745419427)) (node (lf 12819325103) (lf 1062947927880466446) (lf 12819325103) (lf 12819325103)) (node (lf 56631493189671) (lf 107763145932836) (lf 56631493189671) (lf 56631493189671)) (lf 3244337))) (node (node (node (lf 9740205152083657170950) (lf 3309933) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879702695) (lf 8265006121918684200988) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 1062957276212330564) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712428351662) (lf 882808889648119868) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 954862087250788484) (lf 1008913530189774888) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12416622757) (lf 864786790799114286) (lf 12416622757) (lf 12416622757)) (node (lf 16711868629) (lf 639588121490604044) (lf 16711868629) (lf 16711868629)) (lf 8523833435)) (node (node (lf 122606218043535) (lf 1135024766928781398) (lf 122606218043535) (lf 122606218043535)) (node (lf 33539064504365) (lf 1144052852273938544) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658223678075989245982) (lf 7305649321597894688782) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195139)) (node (node (lf 92919941079177) (lf 1026926277821235264) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115624304824) (lf 11006828580) (lf 106115624304824) (lf 106115624304824)) (node (lf 16711983273) (lf 108864268189756) (lf 16711983273) (lf 16711983273)) (lf 3391803))))) (node (node (node (node (node (lf 286725) (lf 3326269) (lf 286725) (lf 286725)) (node (lf 97318121808009) (lf 123154966773832) (lf 97318121808009) (lf 97318121808009)) (node (lf 581699) (lf 16577331248) (lf 581699) (lf 581699)) (node (lf 16644882600) (lf 12617515068) (lf 16644882600) (lf 16644882600))) (node (node (lf 684626317392527492) (lf 3285391) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403519221927) (lf 85769423749148) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695943) (lf 1062958375723958342) (lf 1695943) (lf 1695943)) (node (lf 70926084186161) (lf 8191345268403510935620) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5838725143) (lf 1144021519011135528) (lf 5838725143) (lf 5838725143)) (node (lf 16443154597) (lf 1116988373153153070) (lf 16443154597) (lf 16443154597)) (node (lf 15101239449) (lf 90169349013516) (lf 15101239449) (lf 15101239449)) (lf 17114816747)) (node (node (lf 999903581552459918) (lf 1135030259721961539) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 68723839311917) (lf 135802302988339) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699612375) (lf 8191147080333092323342) (lf 140202699612375) (lf 140202699612375)) (lf 3514795))) (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 128655344107682) (lf 1117018061578109028) (lf 128655344107682) (lf 128655344107682)) (node (lf 1026937276495052932) (lf 14898937907) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925347) (lf 129757271130206) (lf 1925347) (lf 1925347))) (node (node (lf 918828891648401540) (lf 3506553) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416622121) (lf 864777994706092062) (lf 35737416622121) (lf 35737416622121)) (node (lf 15034073232) (lf 7305541231908302716936) (lf 15034073232) (lf 15034073232)) (node (lf 2056371) (lf 1071977666184069212) (lf 2056371) (lf 2056371))) (node (node (lf 12416393353) (lf 1116999921649516590) (lf 12416393353) (lf 12416393353)) (node (lf 1564823) (lf 1116998268757803072) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 6936768482219049484300) (lf 6376087579) (lf 6376087579)) (lf 139104664527037)) (node (node (lf 88253503491431971867082756) (lf 1144052852273938499) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021021) (lf 12013633548) (lf 139100906021021) (lf 139100906021021)) (node (lf 6913040483) (lf 107762474844186) (lf 6913040483) (lf 6913040483)) (lf 3260687))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (node (lf 11879686285) (lf 1008889886931681304) (lf 11879686285) (lf 11879686285)) (node (lf 180324806459400) (lf 792723697793630244) (lf 180324806459400) (lf 180324806459400)) (node (lf 139104127590605) (lf 8191237164420267802660) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 927837191354310790) (lf 125357412974692) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 97318524493969) (lf 1144006672785145896) (lf 97318524493969) (lf 97318524493969)) (node (lf 1745107) (lf 120955406614536) (lf 1745107) (lf 1745107)) (lf 16712114357)) (node (node (lf 981886983952629915) (lf 1135014320964337722) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639513) (lf 1144031961552699464) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 8117459182130410602508) (lf 68725987057749) (lf 68725987057749)) (lf 1148555360443678910)) (node (node (lf 8412526040113556504708) (lf 86871082860574) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592287) (lf 16577052686) (lf 4362592287) (lf 4362592287)) (node (lf 130307497681061) (lf 8117450182627737239578) (lf 130307497681061) (lf 130307497681061)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3506533) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 9297933718055750565916) (lf 130303739076749) (lf 130303739076749)) (node (lf 1810637) (lf 882803945067020336) (lf 1810637) (lf 1810637)) (node (lf 110620845065368920025317422) (lf 8117459201921619902512) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403111059) (lf 1135014318951071772) (lf 10403111059) (lf 10403111059)) (node (lf 1482931) (lf 94565516771372) (lf 1482931) (lf 1482931)) (node (lf 12618104419007622332438) (lf 8117450172732132589576) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2039929)) (node (node (lf 121508719730829) (lf 7516782603) (lf 121508719730829) (lf 121508719730829)) (node (lf 105016045559963) (lf 1144030862041284692) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811278492) (lf 103363622961166) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926889590849)) (node (node (lf 8486285992611741450374) (lf 963864887921655852) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325151) (lf 10335182874) (lf 17114325151) (lf 17114325151)) (node (lf 15504007367) (lf 130852890460196) (lf 15504007367) (lf 15504007367)) (lf 3424565)))) (node (node (node (node (lf 286731) (lf 3440961) (lf 286731) (lf 286731)) (node (lf 11342749833) (lf 138548129792072) (lf 11342749833) (lf 11342749833)) (node (lf 1630403) (lf 16577429564) (lf 1630403) (lf 1630403)) (node (lf 7315742819) (lf 129755526299716) (lf 7315742819) (lf 7315742819))) (node (node (lf 756688309946753156) (lf 3482023) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11745419407) (lf 8412724189696705167388) (lf 11745419407) (lf 11745419407)) (node (lf 14966972615) (lf 1071977669606621276) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 8707863109667572662340) (lf 811059) (lf 811059))) (node (node (lf 14429659287) (lf 107213927022636) (lf 14429659287) (lf 14429659287)) (node (lf 417831) (lf 864790089333997620) (lf 417831) (lf 417831)) (node (lf 123159665344664) (lf 108861046964236) (lf 123159665344664) (lf 123159665344664)) (lf 9372081034554964132026)) (node (node (lf 11208532131) (lf 125357412712548) (lf 11208532131) (lf 11208532131)) (node (lf 95509714830349899919687724) (lf 9127223304) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8265145767599913156766) (lf 7305793436785970806798) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211529))) (node (node (node (lf 872488965) (lf 3162443) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 138548129792112) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768226848834) (lf 15838576691) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 59930565189677) (lf 15838740588) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 9961593097067773902854) (lf 3375485) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62125695672361) (lf 9298185920734395400222) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698586323) (lf 630578723212591112) (lf 14698586323) (lf 14698586323)) (lf 8121131109)) (node (node (lf 1269787) (lf 107214463893556) (lf 1269787) (lf 1269787)) (node (lf 2023575) (lf 1008911877164236864) (lf 2023575) (lf 2023575)) (node (lf 14832853147) (lf 8191147079233580695564) (lf 14832853147) (lf 14832853147)) (lf 1139548161054703804)) (node (node (lf 88255274414894044227608580) (lf 810731505474502680) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557073053) (lf 882803942651101196) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876069) (lf 129752707727386) (lf 1876069) (lf 1876069)) (lf 3375385))) (node (node (node (lf 1105927) (lf 3244381) (lf 1105927) (lf 1105927)) (node (lf 15906218149) (lf 1134990677303492632) (lf 15906218149) (lf 15906218149)) (node (lf 1695949) (lf 891802890870874148) (lf 1695949) (lf 1695949)) (node (lf 1067481769849749676) (lf 8191345250811324891172) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731956873) (lf 138551552508028) (lf 9731956873) (lf 9731956873)) (node (lf 106114751766673) (lf 9371954888128416448552) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804037) (lf 9127854088) (lf 14832804037) (lf 14832804037)) (lf 16443547861)) (node (node (lf 33537051025421) (lf 963877535526600768) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622837) (lf 1144037459110920264) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861204) (lf 8707854071681992327180) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023841401)) (node (node (lf 3154436131) (lf 86871083188254) (lf 3154436131) (lf 3154436131)) (node (lf 4228243487) (lf 882783596854009870) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 8707755000186771390490) (lf 16443547845) (lf 16443547845)) (lf 3457321))) (node (node (node (lf 7305658333200028598407) (lf 3457383) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189316623) (lf 6862999529118679597084) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480325) (lf 1112496872717058108) (lf 15906480325) (lf 15906480325)) (node (lf 140203773485231) (lf 8707854091473201627184) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12147990681) (lf 107212987826206) (lf 12147990681) (lf 12147990681)) (node (lf 1482805) (lf 1008900882047959084) (lf 1482805) (lf 1482805)) (node (lf 14967038151) (lf 8191345235418162102280) (lf 14967038151) (lf 14967038151)) (lf 2040053)) (node (node (lf 52228882882575) (lf 139651063988296) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325083) (lf 1144037459111051360) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701911) (lf 122055320911886) (lf 69825498701911) (lf 69825498701911)) (lf 70926621089889)) (node (node (lf 26940786663433) (lf 1116987275252531244) (lf 26940786663433) (lf 26940786663433)) (node (lf 96718788228421268288241712) (lf 738675004706947098) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15503777959) (lf 108863462883376) (lf 15503777959) (lf 15503777959)) (lf 3359031)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 6789194545579406164104) (lf 1135023663994601556) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 55531042054213) (lf 16577495108) (lf 55531042054213) (lf 55531042054213)) (node (lf 13355992209000642732130) (lf 122059079008326) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1155085) (lf 3506547) (lf 1155085) (lf 1155085)) (node (lf 16040452239) (lf 1116978477548830748) (lf 16040452239) (lf 16040452239)) (node (lf 14966972559) (lf 1071986465699643500) (lf 14966972559) (lf 14966972559)) (node (lf 2007267) (lf 8191345269503022563398) (lf 2007267) (lf 2007267))) (node (node (lf 14429708439) (lf 1116999921515298860) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 102262098165818) (lf 1564857) (lf 1564857)) (node (lf 136354475966616) (lf 130851279847436) (lf 136354475966616) (lf 136354475966616)) (lf 70926889492541)) (node (node (lf 1859747) (lf 126456924340326) (lf 1859747) (lf 1859747)) (node (lf 106115557187757) (lf 738665109102297096) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371950412022486253726) (lf 8191246159524894654478) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3195149))) (node (node (node (lf 4630618117) (lf 3293515) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416781) (lf 1144052853481914492) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217821735768159698950) (lf 15972810803) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792429613) (lf 7305703376888051138596) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 87420906365063) (lf 3359103) (lf 87420906365063) (lf 87420906365063)) (node (lf 11216124826914795126824) (lf 837761894499958824) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1744981) (lf 6493947543058389352456) (lf 1744981) (lf 1744981)) (lf 8389566549)) (node (node (lf 85232590957989897477251082) (lf 107214464221236) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825639465) (lf 9371972915721065496640) (lf 3825639465) (lf 3825639465)) (node (lf 14698569883) (lf 7231970430594467725324) (lf 14698569883) (lf 14698569883)) (lf 1139544861982818492)) (node (node (lf 125905692598437) (lf 711654512695427100) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100905971885) (lf 1112510063635562508) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930162274341) (lf 7231862351899992031258) (lf 59930162274341) (lf 59930162274341)) (lf 3162395))) (node (node (node (lf 4764803079) (lf 3162463) (lf 4764803079) (lf 4764803079)) (node (lf 103915728511141) (lf 9297870667660967264284) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695939) (lf 999897534573559844) (lf 1695939) (lf 1695939)) (node (lf 1957999) (lf 8707863092075386617892) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 1116999920173121560) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 9298275998224501112872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1745093) (lf 8707601867903835865096) (lf 1745093) (lf 1745093)) (lf 991351)) (node (node (lf 10537361549) (lf 107215269527616) (lf 10537361549) (lf 10537361549)) (node (lf 12416524441) (lf 136347495825480) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218715) (lf 1071933685718958092) (lf 139103322218715) (lf 139103322218715)) (lf 70927023808625)) (node (node (lf 11745435815) (lf 774711504548495400) (lf 11745435815) (lf 11745435815)) (node (lf 12953575599) (lf 990869989521514510) (lf 12953575599) (lf 12953575599)) (node (lf 130307497435301) (lf 999883788262293530) (lf 130307497435301) (lf 130307497435301)) (lf 3522863))) (node (node (node (lf 9740205143286557491204) (lf 3195245) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61027123585039) (lf 9297996768450533867548) (lf 61027123585039) (lf 61027123585039)) (node (lf 15906480269) (lf 891820490371940420) (lf 15906480269) (lf 15906480269)) (node (lf 1144045712696983726) (lf 8117450201319434911804) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 810733705035399300) (lf 878307491728326696) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11363716797751741530148) (lf 9372080991117006307372) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122609976533143) (lf 1062924287440945160) (lf 122609976533143) (lf 122609976533143)) (lf 8523849851)) (node (node (lf 105014032031887) (lf 1135023667417153620) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026805) (lf 1144039658134306916) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664186958) (lf 6493992582353198022670) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 116061638510497148122693696)) (node (node (lf 10920724719606218145828) (lf 1026919680751468596) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115557171377) (lf 1112518860668239898) (lf 106115557171377) (lf 106115557171377)) (node (lf 16711999717) (lf 130853695766576) (lf 16711999717) (lf 16711999717)) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 15772115119) (lf 1026943870007279712) (lf 15772115119) (lf 15772115119)) (node (lf 11953940565910645915652) (lf 14764703795) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941739) (lf 122060555403356) (lf 1941739) (lf 1941739))) (node (node (lf 9887652997285959254020) (lf 3408249) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1450033) (lf 756691603649003550) (lf 1450033) (lf 1450033)) (node (lf 15034073292) (lf 6051162634893771505672) (lf 15034073292) (lf 15034073292)) (node (lf 2023651) (lf 999907977518104646) (lf 2023651) (lf 2023651))) (node (node (lf 153935386189846) (lf 107214061240366) (lf 153935386189846) (lf 153935386189846)) (node (lf 1564851) (lf 1008911876090298432) (lf 1564851) (lf 1564851)) (node (lf 8255152219) (lf 7231862344203410636812) (lf 8255152219) (lf 8255152219)) (lf 114852675792889672658288700)) (node (node (lf 29140078370853) (lf 138551552344176) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399665309) (lf 891787497708085256) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101321437) (lf 999877191192526862) (lf 15101321437) (lf 15101321437)) (lf 3326221))) (node (node (node (lf 11074084997) (lf 3490133) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723149) (lf 864774698855563288) (lf 59927477723149) (lf 59927477723149)) (node (lf 1035945575395639430) (lf 1048627) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788191944845590572) (lf 7305757420083579682852) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 783713206245908614) (lf 3309953) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 97318524526761) (lf 9371810772940340330536) (lf 97318524526761) (lf 97318524526761)) (node (lf 1531287650685304900) (lf 96766150443016) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 7852433461)) (node (node (lf 102815008776339) (lf 878307492936286266) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543129) (lf 9298276011418640646208) (lf 4362543129) (lf 4362543129)) (node (lf 53332555817045) (lf 8191237151226128269324) (lf 53332555817045) (lf 53332555817045)) (lf 140204578824415)) (node (node (lf 6641602578041397330052) (lf 1008892088102420508) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808194401697964) (lf 693632411363393550) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13134604257418382180388) (lf 8117360110635189665818) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 130304812916909) (lf 756690506821730332) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925315) (lf 1071955128611618852) (lf 1925315) (lf 1925315)) (node (lf 69826572574823) (lf 7305793455477668479024) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10109185075051814371347) (lf 1008913529384468508) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 434227) (lf 864785691287486508) (lf 434227) (lf 434227)) (node (lf 1761367) (lf 8191147077034557440008) (lf 1761367) (lf 1761367)) (lf 2040055)) (node (node (lf 121508719730843) (lf 117660831105096) (lf 121508719730843) (lf 121508719730843)) (node (lf 1531963) (lf 1144050653250650184) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 7305604285601620901902) (lf 139103053717661) (lf 139103053717661)) (lf 70927023743041)) (node (node (lf 15503515811) (lf 837764098355052588) (lf 15503515811) (lf 15503515811)) (node (lf 12819325087) (lf 1071955127135223822) (lf 12819325087) (lf 12819325087)) (node (lf 13208400242012121219110) (lf 108862657576996) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3309873))) (node (node (node (lf 9740205152083657170948) (lf 3342701) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12819243183) (lf 8412580074508629049372) (lf 12819243183) (lf 12819243183)) (node (lf 5302181903) (lf 1112518863486812228) (lf 5302181903) (lf 5302181903)) (node (lf 9372022478413690945710) (lf 8117459212916736180292) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954862087519223940) (lf 1026927928699289640) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 134702591025317) (lf 1008901980485648430) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711950551) (lf 84671790792716) (lf 16711950551) (lf 16711950551)) (lf 17114833147)) (node (node (lf 122608365592719) (lf 1144031966183538774) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860085) (lf 9372081032898448162936) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025195735) (lf 8117306060842591354894) (lf 123710025195735) (lf 123710025195735)) (lf 3227907)) (node (node (lf 11342766245) (lf 105562780860480) (lf 11342766245) (lf 11342766245)) (node (lf 106115624304816) (lf 16577232932) (lf 106115624304816) (lf 106115624304816)) (node (lf 16644882660) (lf 120958896275516) (lf 16644882660) (lf 16644882660)) (lf 3440955))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 11879653541) (lf 125353990062152) (lf 11879653541) (lf 11879653541)) (node (lf 680003) (lf 12616958003) (lf 680003) (lf 680003)) (node (lf 16644866216) (lf 108864805060676) (lf 16644866216) (lf 16644866216))) (node (node (lf 756683911430455428) (lf 3309935) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 105015240155279) (lf 1134992876326420508) (lf 105015240155279) (lf 105015240155279)) (node (lf 1827023) (lf 108860241657907) (lf 1827023) (lf 1827023)) (node (lf 1657395039200706608) (lf 8707854102468317904964) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 10268893331) (lf 878297596391964716) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424759972) (lf 1135002771931070510) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711852185) (lf 96766418878476) (lf 16711852185) (lf 16711852185)) (lf 17114816731)) (node (node (lf 999903581552427150) (lf 1135030264486920288) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723839311901) (lf 806221308240166920) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699612319) (lf 7231970431693979353102) (lf 140202699612319) (lf 140202699612319)) (lf 3547567))) (node (node (node (lf 1597603) (lf 3375433) (lf 1597603) (lf 1597603)) (node (lf 128655344124066) (lf 1135032460087623780) (lf 128655344124066) (lf 128655344124066)) (node (lf 8412670172895966150788) (lf 14899634270) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056427) (lf 130856782774366) (lf 2056427) (lf 2056427))) (node (node (lf 918828892453732493) (lf 3539321) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 62125695688745) (lf 9298023791147809767454) (lf 62125695688745) (lf 62125695688745)) (node (lf 15034056848) (lf 8117197971152999383048) (lf 15034056848) (lf 15034056848)) (lf 1859763)) (node (node (lf 1253513) (lf 1135014320159031342) (lf 1253513) (lf 1253513)) (node (lf 2023615) (lf 1135012667535720512) (lf 2023615) (lf 2023615)) (node (lf 14967087323) (lf 7231916387398939181068) (lf 14967087323) (lf 14967087323)) (lf 139104664395965)) (node (node (lf 88255274414894044227608610) (lf 1144052856904466556) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557138605) (lf 9396215820) (lf 106115557138605) (lf 106115557138605)) (node (lf 7181492323) (lf 108861986488346) (lf 7181492323) (lf 7181492323)) (lf 3293455))) (node (node (node (lf 1351813) (lf 3539287) (lf 1351813) (lf 1351813)) (node (lf 15906250925) (lf 9150593950447406153752) (lf 15906250925) (lf 15906250925)) (node (lf 876623) (lf 846766893926080548) (lf 876623) (lf 876623)) (node (lf 139104127590573) (lf 8707745998485074772004) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 79724190736521) (lf 13087408240) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783057) (lf 1008898683024703528) (lf 106114751783057) (lf 106114751783057)) (node (lf 121510330785989) (lf 122054918258696) (lf 121510330785989) (lf 121510330785989)) (lf 16980549861)) (node (node (lf 981886983818403986) (lf 1144021520219095098) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526453) (lf 123152819290184) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 8781541968785162420236) (lf 53332555767837) (lf 53332555767837)) (lf 1148555360443547838)) (node (node (lf 8412526040113757855876) (lf 963857191340261406) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523358271) (lf 738668407637180430) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 8191237158922709663770) (lf 16443613413) (lf 16443613413)) (lf 3375401))) (node (node (node (lf 13355835527) (lf 3539301) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884109) (lf 7084333436405832597532) (lf 130304812884109) (lf 130304812884109)) (node (lf 1941709) (lf 891809487940640816) (lf 1941709) (lf 1941709)) (node (lf 110621361578709332567638062) (lf 8191246178216592326704) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161240211) (lf 1144021518205829148) (lf 14161240211) (lf 14161240211)) (node (lf 1532083) (lf 1144008871808401452) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248573974) (lf 8781532959386884407304) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1693423836756623476)) (node (node (lf 990895282651873420) (lf 13087146056) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685107355) (lf 9298185957018279116896) (lf 12685107355) (lf 12685107355)) (node (lf 9298154428528259072156) (lf 107761669537806) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926889525345)) (node (node (lf 1384489) (lf 1008900884195442732) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 12013748250) (lf 1581121) (lf 1581121)) (node (lf 15504007335) (lf 11006902308) (lf 15504007335) (lf 15504007335)) (lf 3473717)))) (node (node (node (node (lf 286739) (lf 3522881) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 139647641436232) (lf 12416589993) (lf 12416589993)) (node (lf 1728707) (lf 13153894451) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 130855037943876) (lf 8255283307) (lf 8255283307))) (node (node (lf 106507) (lf 3359091) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 1008892085954936860) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 120958292590684) (lf 16040714439) (lf 16040714439)) (node (lf 111830139851395718072385586) (lf 999906878006476868) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546515) (lf 954870334929666092) (lf 10671546515) (lf 10671546515)) (node (lf 516119) (lf 98963563282484) (lf 516119) (lf 516119)) (node (lf 1117015867253227672) (lf 120955675049996) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 2072701)) (node (node (lf 1351843) (lf 1117018065000661092) (lf 1351843) (lf 1351843)) (node (lf 95509714830349899919622172) (lf 12013600776) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918371161194654) (lf 8117450176030667472910) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3227913))) (node (node (node (lf 2483101701) (lf 3195211) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416805) (lf 139647641436272) (lf 59926672416805) (lf 59926672416805)) (node (lf 98530627489893313900199942) (lf 15839158380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930661) (lf 15972958318) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9961593105863866925062) (lf 3391869) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 62126769446957) (lf 774711499716657192) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698602707) (lf 78074452492296) (lf 14698602707) (lf 14698602707)) (lf 8121131093)) (node (node (lf 17044376608787) (lf 954870335466537012) (lf 17044376608787) (lf 17044376608787)) (node (lf 9076653869361316282518) (lf 9150593972437638709312) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 8707655913298387664908) (lf 14967070931) (lf 14967070931)) (lf 1139548161054572732)) (node (node (lf 99517145063587) (lf 1116976280136253464) (lf 99517145063587) (lf 99517145063587)) (node (lf 139101174472877) (lf 1112496869495832588) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162520133) (lf 130852219371546) (lf 59930162520133) (lf 59930162520133)) (lf 3408153))) (node (node (node (lf 1006706695) (lf 3277149) (lf 1006706695) (lf 1006706695)) (node (lf 12684992653) (lf 1143997876692451352) (lf 12684992653) (lf 12684992653)) (node (lf 1679555) (lf 990882084149420068) (lf 1679555) (lf 1679555)) (node (lf 1135037413930401964) (lf 8707854084876131860516) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11879456911) (lf 878307490654584856) (lf 11879456911) (lf 11879456911)) (node (lf 106114751733905) (lf 1116985074618597416) (lf 106114751733905) (lf 106114751733905)) (node (lf 16443482325) (lf 6936714436824497684488) (lf 16443482325) (lf 16443482325)) (lf 16443547829)) (node (node (lf 51129237069837) (lf 1008913531800387648) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526441) (lf 1144039658134208584) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 8781641047976964751372) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023841393)) (node (node (lf 3154436103) (lf 1116979578671136798) (lf 3154436103) (lf 3154436103)) (node (lf 8523341871) (lf 882803942785318926) (lf 8523341871) (lf 8523341871)) (node (lf 16443547813) (lf 8707854079378573721626) (lf 16443547813) (lf 16443547813)) (lf 3391789))) (node (node (node (lf 1122313) (lf 3539303) (lf 1122313) (lf 1122313)) (node (lf 61027123601455) (lf 7084360458003596869660) (lf 61027123601455) (lf 61027123601455)) (node (lf 13758931085) (lf 891816092325429308) (lf 13758931085) (lf 13758931085)) (node (lf 140203773452463) (lf 8781641067768174051376) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12147957893) (lf 1135014319085289502) (lf 12147957893) (lf 12147957893)) (node (lf 11363464596172608782372) (lf 9298167914032467279916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14967038103) (lf 8707854069482969071624) (lf 14967038103) (lf 14967038103)) (lf 16712114361)) (node (node (lf 52231030431759) (lf 1008922877850550356) (lf 52231030431759) (lf 52231030431759)) (node (lf 16845856923) (lf 9298276029010826690656) (lf 16845856923) (lf 16845856923)) (node (lf 53332690001951) (lf 129751902421006) (lf 53332690001951) (lf 53332690001951)) (lf 70926621089857)) (node (node (lf 31339370061861) (lf 1135001673762045996) (lf 31339370061861) (lf 31339370061861)) (node (lf 11806492703664705601592) (lf 846761396367941658) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131407143526599) (lf 120958090969136) (lf 131407143526599) (lf 131407143526599)) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 12550791341) (lf 1144030863249358932) (lf 12550791341) (lf 12550791341)) (node (lf 11953868501719538221060) (lf 13288128563) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040960235) (lf 129755660517446) (lf 16040960235) (lf 16040960235))) (node (node (lf 1206980094170578948) (lf 3539315) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131403384938639) (lf 1134992876326748188) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714383) (lf 129754385612908) (lf 16040714383) (lf 16040714383)) (node (lf 2007251) (lf 8781641079862801956934) (lf 2007251) (lf 2007251))) (node (node (lf 14429642887) (lf 1135014320024813612) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 1144016568389795898) (lf 1515687) (lf 1515687)) (node (lf 1794139) (lf 9396289548) (lf 1794139) (lf 1794139)) (lf 70926889361469)) (node (node (lf 1351717) (lf 1135033563021803622) (lf 1351717) (lf 1351717)) (node (lf 106115557187741) (lf 806234502379896840) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 891790800135438350) (lf 1843297) (lf 1843297)) (lf 3244301))) (node (node (node (lf 4630814725) (lf 3342667) (lf 4630814725) (lf 4630814725)) (node (lf 33538124849165) (lf 9150368770466037219352) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035945575865442498) (lf 15973376110) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408036) (lf 8117360116132747804708) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 96216999387271) (lf 3383707) (lf 96216999387271) (lf 96216999387271)) (node (lf 11216124835161333678124) (lf 864783492264230952) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 51132995625029) (lf 8191047997842755108872) (lf 51132995625029) (lf 51132995625029)) (lf 8389566517)) (node (node (lf 85232590957988797898440714) (lf 1116999922052169780) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825639449) (lf 1116998268758130752) (lf 3825639449) (lf 3825639449)) (node (lf 16846119067) (lf 8117414146134136815628) (lf 16846119067) (lf 16846119067)) (lf 2089087)) (node (node (lf 125906229469349) (lf 774704907478728732) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100905971869) (lf 999897532962947084) (lf 139100905971869) (lf 139100905971869)) (node (lf 13134604257418382426148) (lf 7305649328194964455450) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195163))) (node (node (node (lf 1543626759) (lf 3277151) (lf 1543626759) (lf 1543626759)) (node (lf 97318390243469) (lf 6420223628153316507676) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794255) (lf 1112511164757819428) (lf 1794255) (lf 1794255)) (node (lf 62129856929895) (lf 999889285820432420) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 792713258540826760) (lf 1135014318682636312) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 864788446912512144) (lf 9372062974519473537064) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 2007253) (lf 7231916385199915925512) (lf 2007253) (lf 2007253)) (lf 1040503)) (node (node (lf 12684861595) (lf 1116999922857476160) (lf 12684861595) (lf 12684861595)) (node (lf 16711622825) (lf 138546787516488) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 84671925010446) (lf 139103322218709) (lf 139103322218709)) (lf 70927023808609)) (node (node (lf 11342766215) (lf 1116985076229275688) (lf 11342766215) (lf 11342766215)) (node (lf 12953575583) (lf 990890333842407438) (lf 12953575583) (lf 12953575583)) (node (lf 9003074083391570215076) (lf 96768029491236) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178801))) (node (node (node (lf 9740205152082650513412) (lf 3244397) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11142328850567662002214) (lf 864776895194464284) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695823) (lf 999906881429028932) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 8707746011679214305340) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 954848893111255172) (lf 107213658587176) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 103916265447589) (lf 810743595270570030) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 78074720927756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389615707)) (node (node (lf 122606218076303) (lf 1144030866671910996) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738222026781) (lf 1135043453861691504) (lf 35738222026781) (lf 35738222026781)) (node (lf 105784551419033653416149022) (lf 6936714440123032567822) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 116061638501487749844697152)) (node (node (lf 10920724715757726105608) (lf 102264245649466) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 869299194305118384) (lf 11006271524) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504023721) (lf 11812208688) (lf 15504023721) (lf 15504023721)) (lf 3522871)))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 102266259734690) (lf 1135030261064368224) (lf 102266259734690) (lf 102266259734690)) (node (lf 1026937276964839618) (lf 14765416540) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040943843) (lf 129757136912476) (lf 16040943843) (lf 16040943843))) (node (node (lf 95118293082253) (lf 3424633) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189365801) (lf 7084324430306089467934) (lf 26941189365801) (lf 26941189365801)) (node (lf 123159128408208) (lf 6493884492663606050824) (lf 123159128408208) (lf 123159128408208)) (node (lf 2023603) (lf 1071965571556163654) (lf 2023603) (lf 2023603))) (node (node (lf 1261038683667218440) (lf 954870335063883822) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1466535) (lf 1026926274868215872) (lf 1466535) (lf 1466535)) (node (lf 6241869851) (lf 8117306059743079727116) (lf 6241869851) (lf 6241869851)) (lf 139105067180253)) (node (node (lf 55528357437477) (lf 139651063988336) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021045) (lf 990866690986631176) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843423) (lf 90170288537626) (lf 1843423) (lf 1843423)) (lf 3162383))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865974057410596) (lf 9298023787849274884120) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8486466157489704943750) (lf 1466496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314358828) (lf 8707709969688055742500) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 927828394321764486) (lf 107213927612460) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 106114751783085) (lf 1008898681950765096) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531287651155091524) (lf 103363220307976) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 16980582645)) (node (node (lf 120409073901723) (lf 1026927929907249210) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120705081) (lf 9372062987713613070400) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057755) (lf 8707745985290935238668) (lf 68725987057755) (lf 68725987057755)) (lf 140204578824383)) (node (node (lf 8412526040113757855906) (lf 1026906486611935260) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564735) (lf 9529876494) (lf 1564735) (lf 1564735)) (node (lf 15906676963) (lf 7231970438291049119770) (lf 15906676963) (lf 15906676963)) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3375461) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577741) (lf 7822194192156302082076) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925339) (lf 98417297588260) (lf 1925339) (lf 1925339)) (node (lf 62129856897071) (lf 8117450194722365145136) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1237139) (lf 1026927927893983260) (lf 1237139) (lf 1237139)) (node (lf 483379) (lf 864785693971841068) (lf 483379) (lf 483379)) (node (lf 52232641470535) (lf 8781442887394336833544) (lf 52232641470535) (lf 52232641470535)) (lf 2089207)) (node (node (lf 12684861581) (lf 123158389325896) (lf 12684861581) (lf 12684861581)) (node (lf 11585104751533025091634) (lf 1144052852273938504) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298167940976811344076) (lf 8191048001141289992206) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023611969)) (node (node (lf 11745419399) (lf 864785696119324716) (lf 11745419399) (lf 11745419399)) (node (lf 17114325179) (lf 98415821193230) (lf 17114325179) (lf 17114325179)) (node (lf 13208400238163494748198) (lf 120957285662756) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3326257))) (node (node (node (lf 92918464454791) (lf 3162479) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879702671) (lf 864776897878818844) (lf 11879702671) (lf 11879702671)) (node (lf 7449862223) (lf 107764153057348) (lf 7449862223) (lf 7449862223)) (node (lf 70926084202605) (lf 8191246189211708604484) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 954862087519273092) (lf 107213658914856) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12685058213) (lf 1026916379263565870) (lf 12685058213) (lf 12685058213)) (node (lf 15101255833) (lf 7231817308207136849932) (lf 15101255833) (lf 15101255833)) (lf 16980599019)) (node (node (lf 855771350710796430) (lf 1026943873429831776) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 33539064438813) (lf 135799215906830) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862875) (lf 7231916388498450808846) (lf 140202833862875) (lf 140202833862875)) (lf 3252619)) (node (node (lf 11879653543) (lf 1116998270368809024) (lf 11879653543) (lf 11879653543)) (node (lf 106115624272048) (lf 11811577904) (lf 106115624272048) (lf 106115624272048)) (node (lf 136354878750888) (lf 122058407919676) (lf 136354878750888) (lf 136354878750888)) (lf 3473723))))))
set_option maxRecDepth 524288 in
private def p32189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x54c0a88cfca0b3343c0a68da8a0af04a4197505585ce0dc2829c2950c460882828c7150e36366a827c7150e36388a826c6270d51412e1f5838ea093092c823c18f0449411631182228fbf201c3ef504385f606f2820c4ab0d513f962cd8fe4a07f188c7da489191221a3a81ec04102aa40ee07080fca073007c0e05021852a188c8105037899240d681686a8a0671cf4354407d82ee3f4203dc07d000201ea818c0d1093d20a64508828a05f032c24f502d8822189423050298c4e40a2815c05b019a02fa814c6250d51409e00f821ea04b0a547f350238c42187c3545021844e007c062501f881600fc211501d89a2157a41dc01f044d1ebe3d7883aa03705847f55019823603da80bc533028940560ca82269fd7010c7f5501388221aa2808c6232019403e01180f4a01b092c799500b831e087a804c18f0379401e1a883f6a00b0dd40d250038b321542800c2ed03593ffe1a783f89ffb0bec07d4ffb803e3f4a7fcc017028d3e262058f889fef092c7934ff5896a154a7f0c043031e3f827f9c0cb1e4d3fc602d80cd094d3fbe07d84d102cd3fb643c838f10032214400479d900e1e727f5c24b01513fa63118fb7844e3edc111484b9156212a7f3c6230cf13f9626885609fc7188c2304fe1849606f27efc2950c463cca7edc40b08de01147ed4fdd820a20fa7edc5d108453f6607087349faf00b47e54fd586ba3f4e31182269fa3038429981429f9f2b8404f8a009f9b00b404c4fcb888e3ec27e4c451089a3f1e37186df0b153f160be83e301893f0e0c780289f83114c2268fbf8bd219da7dec28b01813eee01680769f7303dc1d480fa8f7322143dc4fb7831e09a27dac18f044d3ece124818f03813ec67d480989f5f1c6c11e81530c763b0c04d4fad90f621427d5c2eb05d200a27d4cec30c753e9e0f881a49f4b0a4c33c4fa38bd210ea7d0c29501811f7642c87dc9f0b00d47c24f9f88ea02a27cec213024a02227c4c04908d63e227cdc4711e053a9e0e58ea690f7216443d459388de02a22c7c59308ae163a7a5c6df07be3d2a3a3c6df0e8d3e6626885668f3f1e7c454878a9f2f341c0a78dee906f20dc2254f9587b20fe23c7c8990f1d3e4e3d08875915621d27a6cf4d05e50d8616f813106c122de18c831502fd22d645b88b49f2314940b581329f1f0c941ff4f8d9f0602627c5c7a1102b22ac40a4f89899a10827c3c7b50f253e1604b84171f071e74403881c9f030eac07a4f7f904622643d14f7d8db23a9a7bdc12701091f9645087e48ff322dc3fc47838fca0d7c3c187fc9ef3053c6594f778b7e1aa27bacf5d05e53dce1dc864c9ee313b42c644c189821aa27b7c3d707fd3d7e36a83391ebd3da61f18676907f1b543578ebd0dd63da441f4ed783ea1fae1888ed70f8d1e1e3c387ea85e70b741794f6d8dbe1bf43a14f6b916220ea7b4c8b711353d8e1a186d51ec51f3644687cc9ecf203444fc8a1113d3d96363872e9ec707e437588a38f9a22344514f6186861b5416e86b1033a3d7e37582f11ebb1f8c44e4f5b87ca05fa0c2c4d101f906060c0832503093d66350872a9eaf1b2c397480f8f0e203a7aac3d907fd3d4e2d08560911f210c436c88d10d91ebe45887ae8f131e24447868e9ea33ce43d64f4f8fc61eba7a6c80b0fc722c43f14f4b8e121d1a3f6c7890fda0c423e5c8a10f9521a645b88689e9304741888ed70f593d1e3e6888d0f613d1637e86a89e8717ac19747b3837a175a3c2c7850f653d0617386df0e121aa2183c2e5060d3cfe09380889e7b0f2437c835f85be0d7a79dc869116e1f1a79cc8b7107d3cde37e87449e6b1874799c18f04413cc60c681e48e6b14b40a147318e6a1a4c39844018d921cca1f8c3c307e20c4476b880887fb100418a83fc9e5f2ccc5b6876f16e13cb659b8b770ea62de2795c0e102853ca61ec87469e4f010c7604f258082028a791c4ed08713c8613284750086029278fc877102f226440b4f1d86460fe2273c6db09cd3c6e239804102c2028a759c0451d6510ee206843a9e33095c05247d3911a1f4a78bc033045a026478ac2b51e271e5445587d89e230a0433b477f81321e5c3bf881708313c3e3cc8f0d910a213a785c4030b6a1062784c4030b6a00dc20c4f07895a1aa2782c1dd03b619da781c61d08c13c0630b84609dff06543544efd84a6193277dc81b0f8721643e14ef98a5e1aa277bc6170c993bd613880ae9de7122c2504ef18a66118275fc0331d7e0262777c71b0c79026604780989dcf034c7734eed806e07c4220805500ed3bae1298ec0815f02440574ee989163b92773c2451d813b9613f80c09dc7007c00c8ee18422021a76fc35704293b761a883fe9db7138c34788411162224240fc8a9103d3b6634086389daf22dc3f64ed5840a021a769c059015d3b4610680869d9f119c766c48909413b2e1f286fd1d753b263c98ec791521e7a3dac8a90f693b163db88ab0f413b0e43d88590f353b0623480a49d7f06a43cb87c191321f02253c48b018112962298459093d0c3e252844d094d0c2e185830f07dd3af625484e29d771b7c2c187469d731b840ec832e9d6f0f7c38483709d6b125c0624eb388de108a758c6df0cde3abe0f085f29d5b197c0e88276821b13dc08685149d5716942db4ea9841e07fc19743ed86660dd41f64ea78b4a1772373c6d50dcd) (ReplayFast.packedGroup 6 0x451e240816b016106be07080f5035e00a2368c0f50da203da8a2c3d507f13e8624b8fa0a2870d241835141813244fe7c18418a27b1e843ca8098a277186c89cc6190d5144de07a80f70da20c1a89ac43104d6176433b5001896a105480080f881ff03fc0d251338c36186426951318a561aa430d8460a25f0a54113512d8b5a1062895c40b08da1182894c6bf0e5d449e29b836f028d44962408f90a247091c32644d588da13522eac46d0ba9448630b8fbea21b1204886511f81c612ca83ec61720f917562ea804aa23b10c47bf8ed281ff0bb407cc0ff002e03e288dc24d0381446611681f11f9a41bc7dd51178c3a091c110511584520262889c22d1f99216629a86a88b6f21ac42c85b6a22311c4324906d8e461c7c295906d0d51443e1168eed20de3f3287bd0f71f9944360b580aca21718743265109849a1932883c24d21e7063c10690f2a20b187412390e2a2071e4c04e510187be1c243a54f778b8e3dda417c5b710c620ba87fc44d08b219323f7c86d0fdd13562e484d5083d431e24190c689a7130c26986a8a1fb147c09b50fb903a43e63ce8096a1ef00d4220908721eb067c20c50f3807a43c62e581c0a1df172c32650ed84d63cd2875c3db20a943a601f90d2a1cf1b2439750e5903e1e2a871c46d0b921932870c70b06e1437e1978113821e044c01450dd9d8e02b286dc7130d0a18fa86cc5e9086d435e176903ca1ab108c21084c30d9a17043544ef189263bc2869c4d50841434638986850c75433e2768436a19b07c40d450cb9dda42ce8598418a193110420b50c7809e3bd27cec1911f394316438886aa18719f42c785d92183137421a50bf8a3220da85ec51f026942ee2f58676a173006411050a98bea19da008c7b50a3e04dc00887f0a147176439b8662a06f00b404b502588d6012485450218c463efe2478fbe9f87013c0564fa3846a3f327cec5c30bc616aa7c8c04f015d3e1622c82209ebf124403380c49e470cbc2f581e49daf09c47694ebd82d6224400380ac9d4f182c1388666917b124403380be9163013c3c98ec7015d22be030840d1f8522ae24b9020915300b476b48a185ce40da44cc08f1f091dfe01a877e821b1b8c08648978d623d7a44ac4032145224e01d8f9c9123024c7c8488d8db23a9a43fc48d1e45177e36c85de8bc31b642f045dd8db2177220bc403082d106e201841a883b100c20e441988061062271c6db09c5217636d8ebc8dd31b5437446eb8daa1baa272c6db09c91cee36b873a886b101421a4139812604e209bc093026d04d60498134885b10142164433880a10ca218c405086104ce04981328163024405842ef85ba0bba178c2dd05e10bd616e82f48167024405940ad812202b2217c405085d0fb61e083ec812f023c04b409b811e026a04ec08f0139204624b9024900f123c7d147d590221f523d5c8a10f551e064038780900b201c40247c5900e1f123d4c8070f511fd645587f4802722ac00947bf91561efa06ec85d01b9211642e8844907b217441e482b90ba20aa431c88d10c521c645888908c2b22c430a4861916222ba42cc8b110c11fee45887fa8f9f22c43e7485590b222f2401c85910051df644c877c9047226441147f191521fc23bcc8a90ef120d6454887e906722a442a468f912e1a3a418c8950d1d20be449868e8c2b21c430a444b9066112a416c83108951fd6417844a8fe720d422547f1905a112a188c7f506211fbe3f983108f571fc4188477b8fde0c4206ec7ab01b9004e3bd80128f031e04009477d8efa004a3bcc77900253b4e23e80911da53cde36f8f369e531b7c794443f881a10fa21bc40d086d1d0e36f87428e971b7c3a547458dbe1d12259c40f0965108620584208e931b7c3a44eaf8dc23aba2f9c6e10be510f6206843c8873103421c45ab882216aa20fc40b083d109e2058426884b102c21244238816108a27bc6e309ed40ae245902a9e6b093479a4eb388163aca85bc4b50ac1221603384911dc9220e33385791106215e44288568433008c10c8146a16b090479950b3902a1e32858c241038142be10381c0a0fb123c230452b8a5641f2856c60904493f0e01e8fc29ee312347b850ab889a115c2b0428385060cba443c859110d17362e085cd0d5142a620584cd084d429e39c86669f7b125c7de50a5808e0702851c035047616d43bf50a18e06089284dc05d2135427e0f3909d8bb2180284dc05f065d426630586669daf3eec03a83411dad3cee79d81f4a12f3c7c31c50958072028a849c4b521211e464038790a123137408d850ca11f08a4304826b04410236108808b81160054046508d8d8e1cb2845c62305020882844c71b0aa1421e02a8fba838f082c19741bf838e00640df508586a203d2841c34901e942062568538a0ff05c4197507d8a521aa2109c213065d1fde18888110fed1ede45587b6a0f7008c07d50158c4a405283cc32f00ca0a3406250778c0e18142d485f2a0eb102c2318420a0e73424838cdfd029e368a837c78d0f2b22ac3ca506d881e1182835c59f0939012e205804b084539ee73a87131cf53ade1738eb6909f213c44288189faf1c547eb5069803a02fa833c7070e8d419638d863aa0c72b54565875715b141862d681c2a0bf0a4419750378aca158438186c9206d0dc617383dd06e141761f58b38a0b70a5475a5059a0b2)) (q (ReplayFast.packedGroup 6 0x3ffe1678ffea553122424e52a786823d22285c14d1d790436086850aa54b0154220807480a7014c3f652a3840e06fa950c023003203ea83dc04720f60712451c8a30dd54a7e0c781c4a53b13b42854b35890e1272595cb2b166a105459444bb895212ea94dc2c704414a661f58df2a52f067c6f1529580ce124421c50d9891e436253ec2cf0c0d29e653b8a79082a29f2949c35107f54a4600a9174a51f121c24f528d859a0ff2945c04701f6008c0e1528989ba4a1e23e9240a50b052c07c528382d63f0a940c4650b4249fe242849c943b26e44dd8415137d28165028a11082a287293ec16301f149ee35786e8a4f3155c364872aa4ef160c93ac3e50e91479e02791e700ed061617282eb030934be71c8d2e8217042c0838028a2bb00d404c4293851e0a4c1974ebd8f6a3b1c2408ebc8a1f1b8c36e850e9cb7013c02c8ca49c7f00d48ae4111822200a2692c2e9032a14aa68ccd191a4938c611e823b1c6138e671f8e5b046e38e271fc231045a38fa939c22b1a4149c61f083dd1fa549be267852a8167016423e80b29a3708d411782331a35468635891a0a4db1fe4456526b806a3e3420b526988be115c933c6e10dbe19ca66cc059009e3362932c04f00ed498e22f84510152498600c8224a4bf053404d4d198472346292ec0690875496e02380f48eff100c3bf4ec5856e473476948919d8a2242642cbdb1da6321292cd09b0111495e3c9809890ff10348d1887f00ce035a92ac04f21ba1e4a929c2350d0218ea928c1690b19493e787854e8ad3016421845638ac611442b4524d88d2032c051524b88be04fc113524988d21282923c085010e07548b652458916127a921c7390af13ea67d4809ca4830164217523f84a648f630e8224a4770fac5534805900a214a91cc02d009e3e440568fbb00ea0f34080829f039222a291bc125246b0be407a523388a611441b381472463008c112522f80aa10ba916c14f245700d404b522981c20d9c0a35227839607da329c6ad0dcd192e32584530ca53d8e0388f62a44b1604794522380523eac0ed832ea4431bfc3808460a43f0184403521d881611ac230521b8c4642d290cc6fd0e55485e35886eaa42b0ea41fd521380ce124406052118d6a0cf41c182f2a41f018421c84ff01094836365870320aa0c541ed8f35060d482e1e383eea4130f141f7520788c6407a7b3c765067e1ba47b383eea40b185c32751c18dfa1d1a801c46709393cee28c90029e1702440b58525238202b23e7c7970f2a205c7858f3b083108fe0fa823f0f9e1f22901c52709261182900c03323ff08ec04c51fd896644e28fdd0c50bb947e602c80aca3ef1824387864ea27712cc89d51f58fe221cc31d4f1980863c628f9c58b07ca1d1279dc0550f1a208403a807708620d0479d51f18c2e192228ec0550a3214728f7c7cd0fcd46668cc8f2aa3db117c32651eb8082058405451e982aa3caa8f3d0dd0f15479622591e39e1a15328f0c6dd0bfd44e6329864d0dfe44e2812c5c92049477e3be8796a3bb21ec31c47c58f8a21f28edc4950b19476643a8638a3af00b431c91d59d8602628e9c51f0fe9474636886a8a39f0ad405891cd9d8e1f5a8e5cec72351472600e8088a38f14cc0c351c5898a1aa28e1c6170cf147063d48836a37f00c423e84411f863e2e7c58418a34f1b3c8d3512f8c4644ba8dec00900ed42ce2208031216546ee3819054a37308bc30591af23193bee77d81a8a367032412291b2a36f1e4403b51b582f602fa8d9c27f014a0304229801f044142ce77685b5216546c640a8418a32b14c48ca51af90f61fca8d6c0370b6a10728d5c18f226d46a602c847d0159406627884389db700c420b901900e9147628e851b00621104217807502063b6a80cc4b520313b6e20b8419085e10c425c85a51db53f9629381611fc9469e0dc8306a34b09c405851a380c2466a77ac4831de9468619c86e8a33f16d486d412b8256417a8cec0672337103443f43df8e120f7c3a24595829245cc2ca519987ba051a8cbc25f0149134e31384d2a32b189c23051938cca221c3d35191848a02a28c7c04508de1334210518d8b6a084a2cdc59b0abd3b66238864c8427182c76c42018402084a8b6c12b22d9462e2938f9aa31311fc3f84283817e0a0c0605187a27e02728c2c41512a1446e0c7911aa307149c2cd8560a0bf0a3482f518182f605f4197428387c20a0a8bfc78d0f2a40da8bec32f0de2181a0d8c1b1005145ee18a81829ffb149409944e382523ff2219c431086611e4271507f80c601941974f6b82ea41fa79dc1cb1e762232420c4a909c612ec7b58840a1d311b4874517988da434a8bbc125213545d600f81c2a2e70db48b8c36f0e891cd60948123065d13ce014852d01c2051c39a83dd09b610347cd9127032a12343548187099213cc259507d881a41f28b7c5c9083d3cfe01d8f3ea2db0484197516b80d60cba8b4c0e10076459e268812701ed459627484b2a2c702b47648096a163063c85844db88e21c8c26d85669de3185c7785161a23e1aa28afc04f00e9457689f80969eff10c47bf80aca2b7188c7785159844208940ea915787b60a6a8aac5990a99453623a914ca2a7010405451518bd218028a7c47504ca010c054514d84a602a221ec5ed0879452e1168098a29306542d5513da27a3b4a13dc27b0441) (ReplayFast.packedGroup 6 0x18563be87a31de90c360a793b88027004c18686148c5b03547704615a43e305a186cf87006a100c04882e305c2016423e877d23be1e8c0a581531da647e4135816917ca12246038f2b26de117c385853306ca1d1c33c40138caa00d4201809105c60b84841805908fa1de48ef87930132004c2208b8c80270b8420182e3002620843bc88130f021a2c186868d082e106421885430bba20dc435862d0c29420e60b8091100e4ea4244840305b6007400a804d23be052c841916b21b217a47b48453093a13e427f80f6a46b04a491a50838bd21bc4302835521054ea637190d89dab00f476a41ab846e06aa916c22d0f361f0c9d44f87829e48b47c393b985c60b7c87e53b780b2477e17182e1006a477c9154f699ed219ca9dac8130831434e024846321a54ece0708132a763014c1b3864f0c9a449c29a82250d8e3bfa976c04725d94ebe17082dd006606aa85bd2cd216e48aa44cc40311314eb623480a88b2701142c953ab82b23f627d3c2e105ba3e9a9d4c2e105ba00cc0d2518d845e46322cdc5270b354e9e121836304fa087a9d2c61d06c6088a33dc0cd0cf53b5606a8ed4a587119496153a3890e4b1a7bdc03b019a016c7bd53a18bb243042c6539f84e23c5a9cec0d504224c129cdc6950d8217cc3005399a2da02228b3c12722cd4e5e24284389fcb11cc7f2539584a64bd284ac0d121294e4e409881d1d8e1e4491c539181d200a22aac55508c13b6630e8ed8914303840a385a111414e3e02390aea71b129c06182d305aa018c1eb8ea8a71709342e5938988ce442a38ec46704b2187487745218a421e24456871ca70f1184809c40f20254e1685592c6a05f11a4245902ea707032c2459248a7034d0c3c550cf80e600240d450a3891a13b486790a30b1d134e2058461205a134a788c6231e2117462e8804aa6ff118c9bec48509414dee27c8436a6f313e421c5377880a146423c87f0a6eb14642a9516f88da45ba9b9c61d044143862428f9a827f04fc8704efb9df61062920c44124814dc62c8917326b303840a45313890202b28dbd1b71039462628c9188a5ef08b404e524781a24c4a33dc05b2056491c97b46758cf6116433a4f5da6b23d748d0536f81c20502338c4ef0b1919b6336867108c1486e140921aa6db1be438e536b8d760bca9b1c6bb06f64d8a839d05920e54da62b7885ca6cf151c25d536583a2197c7be536383460bc23c1c6f90f060bc29b0c07103f14d7e35586e8a6bb07240fa535b8d6e0bca9acc6b105e14d5e1a393558d960c1a9a9c77123414d461f187488e771d4c37ac6f50e754c0e1da8730a4ab495481b486190c222728ffc48326053e0e01a91ff1f0646b27b3c6ab1ecd4d3e8ef8098a69b0f8c8e052e38a3e4b8c7c3809aa69712d420e517f805a013c8bf8076a69316b471f534787ae0fea9a2c34d0d8a0c1a9a1c47d1f0920064008798a68322d43e3533f8f1e01ca99ec7290c9d3e561a98f94a48f0f84923533b88be014a97ac0d125e94ce6268850ca66f00ec7bd53358f52216a999c16b154d4cc61d683fca2cf00ec8e49166a39b02c48e682b68eeb0fac38b8774a65f00f417b820903794cb615a833b056d39de73b82311a7d4c5e0b29316a65700cc8a5532988ca1684922532785fe06fa992c32f20be0d8c10f522983e208b415d413386ce050206dc0db020204ca029c157245101460288052a6470bdc10581bca6430554792531fa18e09c498d528389024a0a98ec4ed21b14c6e8e682b4a62f010c98b4ff781963fda98cc04304c2029298bc26101514bbe1f592eea62b0d5410a531388d2483a33ec6230cf94c4624690cea6074c0c057459589da14cc00e8594a61f0db410f530d88a60892824c35d20914c2e7c881c9009e02b4016807502020f3495353098452052c04d530788ba00a2064c24501914c16093808aa073005481c53038f4e221c333530188f64afa97fc03d21614bf624180aea5f71214030843aa5f3121424f52f780b6129a97ac0391d814bce0a48023043d4bc678a809aa5df1c5c1c752ed85fe06f2975c2491e654ba60338806a5cf055c03e52e583f606340de52e3829e04ca970cf0f01354b7e131861d25894b762e985c50d51220e05f80c102d209ac44151ed88a247b296dc71b0c163ea23fbc2df07961fda96cc1cb0b4a177a96bc3af0e614b561b38222a5a7103c0738535028611840b4847701594b2623e92c8a5a3119c25050918f2e1e3c3c9881f00aa11ec03a9091085d46ce12690468097118c02551358c16184c41750b98b9611d41328ef69f0b0164763881f226a02ba064c0c904fe42e4052801500323e1406050b984fe113422990b923654a3e23480d31e31483e2cf928ea06300e40688485241e40c2967c039049e3b02966c035082d4b2e231841ea18b169430790c51ef94b2640f8ec700b2490405684dd24a14b1e23285a109394b160c7836704494b0e24292c18b42127a95fc05508614af62ce849ea57708d404c50b7829642da7e5c2351f954ae620b884f0a99493e2e5864aa06311a481850f98aa243e442944b381ce12ca1fad24f0139080e1fa820305b14ade927809aa56b0cdc08e485d820a217225fc5450d6a12fa84ac46921294ace9388186887b01ac21e516b80d245aa958c46f08414a6694c8e00a55f0f940a452ad9d7a1e4a955c7390cc5))) (q (q (ReplayFast.packedGroup 6 0x2e0618785090115004e0098bbf041e2e04107824717fd2f2e30e864897032e041268bf69703083c1148035246e0262450c16910031cdc2bc420f8026083c5df438b813a20041c5438d831e2f5216dc8330ae9083e16f82dd006a083c16d921517da228404b879b10062f2c2d6838d188d2286233848b02964ee45c08be50a5a22825e5c23117952fb676c82db841e0b7c01a8c1d242a0b6c04b879b10064e242d6838d188e08c49778c3c8ba7145c39b81690b8b167c2c842db82a6301a107c48b041e2fb47c38bff0b5a0e345fb85c50ba60b6c5c0852b0d1a3e6c1b4840f25b943ae29680529f0f2fb42d6820f17fe0e34875914897db2fb4627c7290c952fb692090eb189e3e1c5bf8beca1d749048754c4f96fe313a92fc0e102ae011c17f80fca4834854116932b246f1e6c3e18fa7171a485e0669164a42b083c5ff51f98a6e21628a4d1f91f0e45228fcc5cb17d943ae96f8bf697ab0894875822097970e2c1f58c3c977b18748fc4b7f808e0bfc94f430d808e0712107c20f00262dfc5e5861d08ce19342d6830d0b962f1a5bfc20f00262dfc16d861d03562f547c38bbd02ae43de91990f6a41b13ac35451eb8036009c0de51e18d9e0c1a8efc6e3022a0cba879c6e123c1083e30e827f0442007c06780bd01820b4c16a83d7089a083c87983faa3671de43c550a788fe429a8b2c48b25a145262e58c4ea1ef03840ab861d276143ce30e827f0c9e088c1cc82d49df700dc77d50ef847a4b6a785c4811e1500460498010a1c31af49b35097829e4b8a753c6811d4d3ebe0478fae9f4f00bc7d34fd988fa49027aec3391eb93f162cf929c9f3b08f492f4e31846a38c2643c03b246d320e1a3921498e3096487740dd85c6037244bc2dd112d319e12893a498c700f4972473b878e1cea2b4c47d0ad1313612492c4988b03449674c17873e48325cfc339242d2e7629791649733425c20c4b95892a3f125c5c47323d52e0e2399316946b0eac9ab468d8c3a46ca30fc04525611856312914889e7187c7ce438d806a1a32073ca3314061d9451a401381ce094430e8013035711c499e40e78026185460b80350806024417182e117060e340738229049a02640d58793081a1de40278b8b0a5a4382073c61d002611c407380ab09e6172c79a818f23663bdc1ed829b03fa4292279c38d0c3a004c23880e70c2a00d4201809105c60b845cc80990f361e4c3e18779009e2e549d785ad0c990e365c1861d0026039c30a8c17006a100c04880ab05c60b845ce8229049a02643cd87930f86200c3bc804d09e608a46338c4d275e16b423882df05ba0e343244b9da1e62e0c30e801308e2039c30a8c17006a100c04880ab05c60b845cc80990f361e4c3e188030ef201345ce84f38076103416d8b8117ca056407084f2973b2e6416f82dd18ce31349d785ad0ca20e363878c8707d60e325ccc231046e31125c1cb830027004c60e4b838c2a305c01a840301220b8c170805908fa1de43be91df0f261e8c0a580991da602b411b826b02d23f6479a8bec81cf091c07341ab806a100c04882e305c22e74626804f046e4d3a073c61501ce2e0c23881ab182e1874877864d0b5a0c345f68c4d0a5a10348704b83802600d4201809105c60b845cf804f0ef21e4c04c8237189e063c2e5938e81cf091c0d58211173211c430a8c1701560b6c30e864d21de193c2d685bf0b8e1c7c1868bed189a2e0c35480e700c200ec0ac840d09e50c3601a8237061a02625ccc0132776320a0d5c0350806024417182e100b21de43c991150c2a00d4201809105c60b8402c877910261ef45cc8471170a187401a82e105ba193487785ad083211040d58b94973300d4201809105c60b8402c877d0f461de4409878b0f2611f40098b85173e3e4487b826b1e6a313a5c2c21101aa022c16982d907aa4a4a30acb8518c618540278c711731185601a840301220b8c17087790c2a1e4c88a4c71802631c460b8bef22d305648b4514b8212061a30ac01318e211c401a840301220b8c17087790c2a1e4c61a914b1dee311e2e58c46970b18740098c71182e2fbc2388b85006a100c04882e305b60b84123864d0c9e1b1c2df871f0d524ef45cc804f0efa477c3d1814b25a54ef600993b718e14eee0308f3ea76f1684918c0d5061d305e9dc8403012248c49db8c16a46312142068013183a48ac3c98ebd24614ee60a68c06a767121496853a981aa4b42918d18b1849420e34086648d1b452c116830d8f361f0c9d741af8c3a193a009c1af103a1e7491581530296204c3da830d1d8e004c61a8483210609c434680b0a107420c0d78403006a024417182e110261de40268bff01aa00ec043821117fd48b6106808aa11f14642bb4f0381aa3b8a770c40d090a119c78141af9dc21464841812700763e1c0098c35006a100c8478f3f010a079c06a8be517fe1854918840d090a10e40d7820d02962fdc916922a835f038407b84b5035e13e45fb9003235a30b230ac09105c60b8430a508f802630d424180350806024417182e1003e01343bc877d0f261e8c4168099211e02ba770cc252106468c0098c35090600d4201809105c60b84770923180b2305a8fcc36724620502841c013186a120c01a840301220b8c1708b8d009e3b863be8f8723be1e8c0a58153015a1a360b48be52766301a345c5992485) (ReplayFast.packedGroup 6 0x122c13f84a70186007400a804d00ca018c7dd807503ce046c87982d707ae03ec9c6c2e528211f3e01a8f85013222543e74bf785023f4a3e7c29d006a2fdc5fd8d61288a37943e794371bb9496e01a932705fe4bb42d680230832496c40e811b0f22457a7c2c2291f0a4e34067820728ed4e3644a823d1f0a081c85bc047006a486c85893670b5a35947018c071816106424193929f0b08a444a8bf917fa3e146b080cf091609fc9c64f85809e22545fd8bf704520a7401a90b71bca1224a1b862321163774011801908fa1f3ca2a8f85012e20543c593c6a16f013c11e88951bb22fec5fb829d006a023c201860b1152120ca319455102a1fd420b85170a86014c6ef8d9f08ca3c2c85b859d1bc13f9e1408fe6a90b0e5c07a50a5840e42943bf548380a6117c96a437186e2422aa40c895197551fe11e820726ce32fa852c5ad21493cc60328f30a8fb1d347ae512d902a44b21b8c28b1fa62044121870906e151ee17382e9044d51e638a944aa8ef09fc16951d5a3aa18faa3acf4b029151ce24087f0a3cb11fc8f254718e26512aa37c79d1f9951ae2f48807091e43648a8860509d6173c378902328d551b612a82d0a8d73da48b550a5831e090485254698bae180a8eec67f23b9519e8cd9311002a01a403586e1037a4c8c172832ea4c709ac93151e58e26182c04784030b3214648c491e510e61054a3054658d461caa97fc20525fd518e4548096a8c3182c33f8636a8bf1c5431f545d8dbe19d2a2dc23b047a35daa2cc20726cd515e011801901f951563c687a12471514e3898a2ca8a3115c22884a0a89f090411247cf806a1f3a9e1c5b527863c22a26c2fb22d5512e33f93d2a89316b485847cf88fa1f3aa23cfcd20de457aa22c8a91f994c9e12a9326a88716b48a051d78c16475a454c483009e1e4c3cb8ec70f1e02b405788a900e9475601a91d4a88345ac8cd543f8f3a4572a1ed1f9029143be0a990eea87750e43638606a873181c30285a90bad22a608083cd04e622a2a1bc48f0bd23c42a1ac5b50c79128e22a844f094550ce2e794318b861aa2267c12909ae1452260c4cf098150be36b86d90cc550b601d867aa5b70bfc96d46d380b6033476843058dda0c1426b86d2a03b11942d0901ca09b089c80a904ca85711942cd53d58b5a4f5207fc00901fd50a675b88aaa7bf0bfc9ef542782c6158aa12c2ed003a005407d435b8de20d6aa0cd4190a29508e220908689c7011c271542188f23e1aa0fc213283b21f43ce92ba8c273dac7af45238c26148c3f846598cb215d2a0dc6c70bad506625584f69e2b3c5495d53fb824e4feaa0bc5e30c09311e28a8c470c0d50563118676a827189c1105411868e0cbaa07c5ad0efd3b4601e8ed0a81b1bc4289540b88fe3e1aa04c47f23e9501e3788604a80b135c18280fa9f5b3eb431f508f89ba05a4847540384664f96049851f27c950062a28416a7ff08cc38d863ea7fb1c3c25a8562a7f7134428a53f98e3605442a853f7892210ea9fac6f1065d4fce75b8fe8a26b184489a53f184923ada9f7c6dd0a254fb63059188a7d7182c23d87f0a7d3182c23d87f4a37b00c478485b5045e07c440e8efb0f2246f29f3c23327cb1c6c8fa53e383ce4d9a9f0c3d90e914f7e03a80770236079c9454b9d898a2e729eec4e90d514f6e30a86a8a7b3466c7134b9d81c62e72423c7f7108d228624b82951022228406253d7876a03e20c8c1910b554f5625a928aa77b010c9de4fed87d63fb29e9c60b0c754f2e9e58638a7a31cf438653cf8386008c07e45b78b4a16dc2ee53cd8b9e408a9e5c5ad16fd4f2617f928aa78f052c76d42f7831e092417b81c4a78b125c36f86e10cfb0a5433e4b998c161a045cc41398046036409c53a5824a4e929e1c81b10f618fa9e0c3831eb903960728028973300dc2da822f17314ef613093bca77f0bac17280faa77b057c05053b985fe037c92d4209841207ec19753b182ae051a9d7c109065d4e9617d925aa6cf063c9b3538f841a3cfa09ec02901be417a090c12101be046205ec0c108aa116424a8029044e02f4087c10f02794d9e12492eca6af058c2b04fdf84923f7a821c03d0412410a9a7c02303792dfe1248b7ea67b0bfc93e443f892210fa832c23320c941a624a817720d205227eac4150aa504e67ea8138a62f1b1c7ac85d6a3eb182c34091f49fdb08cc34287151fda18ea867c7c30f1e433a7fccff90c7d406e239901aa373100c8dc5263831e498a0e3c1fd038d031e063805b266d4b9601b85b5231a1f140d4526386ce48ce124821e9e6317ac798507189a241c27fcd2e50575056e127836702b648cc9318ff901514b9643a87d8a5c71ce459d52df81c2055407b52dd82be03f296dc0e102ae496a7c3c0931f0d4b4e2999358a59f173c35443dd87ba060a937c5b5045e18e209ec3dd027a060a838d0710ac21c9c29550718aca49bc2b142d580b600f47d541bb850e030c1eb82d4836306ec0d85059812a416483852c5a6b2059a958cf0f013946d603191b4a53f147c0a78550a53b114422f864e85070194141443f8dc21b8c033843ea483380c0a98e20996f147c28c8cb6a2471874891523780c605ec27780df02460462917c6e1087d485612e81aaa26311c4898514988f648ba7c3c5250fe1311e08d81e700f52ffe17582e7028d2fb66ef814f1b3d)) (q (ReplayFast.packedGroup 6 0x4cda184c30906bd44c62e39130a7630c5c19183fa86d703841b593b0a93b46243c95397847a51e217ec6cf0d5106fe17e85cf037d0d161a29396a93703e407d80e102cd403e01682ff008e0154843807503ce046c80792eca9331c5c2a851db8a6605dc8ed45bb8f12217c2dd5497a2de44cc871549584fe090c1b3821ea907227c3295027a04e03128cbc475232d52060bb92d2a74f03849d85057a74e415aa30c71328c151fe12192d4950f1cc45435469868607d2774c0cf1dd1216e3ce885aa8ab00fc33d49099212068448854478d461cb2a07c23d047638ea9c3c7370b1546d624a91b4a22f09fc88b4723807a522a38fc71f0e46190c9c353c7985e30cc1975397820620fa9c9d1e126aa192a8b6d16d03ce022a9c2c6dd0dc21a4434e9468a693090c1104f2b9e5635aa987c533170a466c0bc916aa52f471c0a35239876603ea90ac27d261d47f670081531c3d3d4e2688f52a31701849cb42d385a643fc2df85091d5e18128b0d1071af944e691181df065d08fe0cf823ea25b142430350b78b420c3a858c14f1d7907ae8508bd4825f04bc01a9443181a07aa1e6c341009e3e4405681c90799136e23884db0ace1c7c8b0509da272038c8f65043a91a3f4602f850920ed3d26123864e9e57054c6b24f07890e167c8014f03806a054c9588cb98e2e3cea606c4672245302e1428676841f16b484e41eba73a07ac1038047025e410a0f5c12f041e07ac3e78cc897f73af465c41eb8f9e00d4a238fcd0f261e5c763878f102e499420c85ad03d52e162cf8f7083d730b41a081e7009e378c618949703d602bc05683cd82020f347a4471d8326089a23bcb470ed22c72107c7cf1add04be097837304522e14605871d1816119c097820f02a64d22107cc0b08ce04bc11b8c0d224616fc2e38cbb006a302c23391230b5a10644098ec7102a1874114820f025e08dc9e38bfb17f22ff46ef937328aa14ac013847708c1303638e8d60981704bc1b98229170a04bc11b87cf1ade302c1038c0b008e1f3c01a921b216216b420c8813103a3b1c3c88c31185a332471584832471302e3e78de2980f499c78148a9890a41aa3c0c51927250b660b1819b89a206662d09384825f08a40cd812f01aa3034604821105a60b641ea9176825f066c3e78035025e079c65f8d651c02013c233912d00ed04be0cd82290f9e00d414e8cbf1aca38046038c0b08ce04bc0a58e3f22fe025c2d6819f11523bdc701412f833635940978197216d04be3e78e0108ce013c6048c0d045200d4201808f1bb21874891864f0b5a16fc2e384191c7e204c40e8ec70f2249948af819902361de406c87811bfe12047c8812f015a09ac6d1816905a24dcc8938f2b146a3c1c95047818f0237ec23e91a9025e05a47e88da28f03121c233840d232a462c397419ba73a066ca07819b292a066c90a91fd252e081c2338229006a1874891947f0c9e16b42df85c70e42106440e87910f014a5e114819b2902485423391fd006a1874891864f0b5a16fc2e38721083220743c8878100a60d9ca418bbd0a6a14cc112827d030e0ba419686a88f03119c1148035011e2fb43c0814f19662fac5f3915f0d52046c92dc4c5182d1e0630e8229198a308c60f8da922be1aa4809812f023611dc60b84ad08c1066e8fe87cf0336052c664917f1c7e079c2d6819f264e378a0cdd1fd0f9e066c3c051d19c3e053c6d6419b833608a43e78e1f185e30cc0a78dad00a6520c1b380e108be14d429b853304fa4dbc1128187003246ce0ca810923a1066e8fe87cf03361e063c081e722fe33223c0c2290f9e332492d917f252e38fa0cdd1fd0f9e00d40478781040e43ac664819b1bc51e0611487cf006a023c664925b1bc643ac0cdcdad025e11f42418e17286e38aa097c04f0806066c20c8813103a3b1c3c880ad24ca04bc0cc87808337067c0cd91b2a92f11f42418e1722a238aa8fec7cf1ade47f4a07c14b292947f6a0787cf292a35ba8f6d1ed23f952562339349a692448aa07c7cf1ade4854a079494a8ff014ca418457058a4b42a07c0e1242a119c5e28bc1281e449ca3f9122a92b35ac0a78d56a25b1e348969122a92709f463354918a66014aa47cf7723d952062e59326a8ff14d47bb51b1a3625152a24c72908e2194290ac61d24293de67bc8cc4a81f35ac0a780531aad439687292be982f187407c8c17044a008ca075243890614940b59242a367013c8f38077025e46caa07c01901ed4e4e39c8574a2ef00ec04391770115223e4479368a5ff090413e82d29e070cbc14282d707b219e23e7cf030f9e4bfc9c95043a8921dfa781c7cf272600f4108822929160354781862d05a60b64a46904307aa426a9c9d4810f9e0844314841301aa4e4a142c28528fd4bfea0792fea90f055c7955393861e022ca439392a91b1b8436e8604a7271dfc9c98a08a9170b9417481bca91312540bb80bea9031f3c06a862908260844045830f2902521e284943aa90328243198a0ca8ff0a24197547782a632faa08c3e50b154296769865f0ad11f3e3e790a52821518e1c983fa8f9f1f3ca3f9410a88b090ca4154118f9e5202101c485087506ee10181bb065d4f1e1358d611f220a042418de49f0b167c18747cf8f9e3e1485253938c5e283295ec46525791f3e01a8f8501321e5c3c7926b096a1dfc2d687cf019e) (ReplayFast.packedGroup 6 0x3a2c74889bd1a854bfe1a5954125260f5453283072a7e4bfaaa0d29307aa29941a583070592402aa9fc2cd201544ee327929d227554ee1eb953aaa7b1b7c1ec938caa774a5c0bf539187ae4dbc8394acd8e9a2b3294bd29702814c2e0ee81e3261502f60c98065017928462a58549142129961e99292937b08f438d8a649377287c4de85451375287e4e08a150a8e287a73bce77046608d469a4a618cbe16da52fca6114ca151452f530b81de4e428bfc031090245fc04b87970f1e1e4c763930aaa733814a9bc7131e7554d61298e00a4a3024476387f1015a145c928553389ba4ce232bc657257d54c67b491c0aa5f14b454f513f806244fc7e6511d80b211f488e540985024112926c1b32a491ab635686e8a30f1c143a150bd841a4c12824c03502a6461a802c1d505353c0624b8f009f13118c76641ad8ab60ec439841a78c3a088a002c1ad000a069a790c70b17a93c6e34986a10bad33ae2c18182953f1034242846093a310ac675426782be099a465c323062a0852007c4692a5a38a40078ccd01a23c6c9908f251c4636c470293951c5a1cc438d88cb1ae606040b589d0919730fc621942c801f232c0078e230bab094c5c5400f919601040078d7301963baa007cdf7015654b471488cb0baa379c01781f10082094c8a6814b02be05541fe8e051b620604115928302d63af454f87a10f7a1edc7fe90bd001e40122eac5d51e42453c70880cb029605542018d731b62013c941816b1e161e8430487b7209242f2465d52d1c5211a46fb8e2d1f12388c4658de71fee35cc1258feb02be055470287311b620604119871b02d62a8a465cdf71c5a08bca968e291f12388c28c8469008254bc6b9924d0196057c0aa8e050e6236c438d813f0126232ca048e2eaa5f37dc716952d1c523e24711851908d2024424090d31c2242cc8dc8e1b1c5e406e20684850bd2188c9c08fe29f133c6c0658d730902406c7c48e10a0373c6c0658d732036379c048816108d213442d085612552145c8dc8e2eaa5b11a4835552b82aa3faaa70c15f29c154a62d09002aa1311a4a8451539e4a04fa75ac2991d69099e23a826722a54ab6a62814f2559549e14b8f6aaa4b0d249aa552383664d125b9c75d16e55486245849ca9cb0dbc8264f758d623dd48d04f2d9e623cb4a728b3aaa2f0184044550b88d2545aa73c4692a153cc639b94e68ddf07f479844cf8dde133a182c5cf060950862029420a80b011ca024bbd84a22ef2753c4831d4d544e2449512a9ab11a4a6a519981c24662a68c6bd29a106fe10581bea57b121c95e544f831e513a090c05d0241547e12c924e910711fc44150c38926430a862c5b32189400601b9000aa3b1c142305277a4ee4d44061478188fe1e0228ec47b0a3911de23b8b4a96172c2c9a88b6caa3703547c255198f421e54995506b890e41aa99cc5a12671545e24280cb09414cfe0f8802d26563afc3cb8009267d447633c867304d6176488e551584d640829f5c40527d5544e20584631fc554460bc836d25a5543e01781f100ed44c62df9130909f10644278550a1eb00c43c7881721ea499209fc497027d514e3989452aa1b182c8d78212aa170344250550981963b329c0c6731ed2419a776ceed08824e028bcc04522f1541e06592d0aa0b092c97a451d880a00c4220841708323bb428e84b7097244d441b550389f24a52929c60b24a5501e22c86489f7f11049a142c5900e17a47df8069058a501c14255018c3a448c111864f0b8e0dbc39754ff8082465aa7ec0411dcd532611d867f0c165322a7dc35d0d1904fe7d08623052a007c0108461018604fc7e954f9831e07aa8d2c483234953de24592c6a9eb033c25354e38b42119426894e2a9e71c4c38d8e04a08f09248234d339aa634cc3408d54a9e30eb4a77c397044938e61f187449c6338c471c54ed845a08d472754eb87b60892a74d4e51e5a2df6a728b7ca9cf53a479694e529cd53a63aa875d0e9e2cf25bec76916f953963b7875929c9539e3aa874d167153963b28b7a95e32b7c578875315e543ee01a90fb08394c6e98d80aea9c714b40ac8560a9c3093c2c9436b8a6e0daa80bd2c5202d537e020914ca9bb3b1c77a54db806a100c047851f29b54d5e2ce9356a9b71fc43c994c49e4b057c79254d98c161a0483254d782ee1642a6ac0d31d99424625a9090a9a700b404e413d831e04f29e0c7652781534619b82f4a99f533c118822d1c75533e72c82371c652dc6a6794d1165e1d745b854d18eb61dcc59f54cf8ede1db43aa8b32a99b011c17f81c4a9971d3450045ab8c3216aaa64c7131f61531e06083e1017d45d601e9175011153160a78096a9870534118809ca627013c98954c187b20f4c38653f780ce4fdaa5fc5e90c0952f60f88f16a97701444044c9584d609c464a54b988a23dc2a5bc60928f552d617482e7225d325617482e71fa63252a59ceb10c0952c623685c90c9152be114923ca95b094491ec2e905ce48f2a55c24b063e0c7417482e7043e0894311829aa47f0ba4173923ea9533b2491551c782ae2ffa5fbc2e905ce2fda5ffc31d06420b9c1758141238e2ffa8e5d1cb0f25529e2fa8510a94b0ba4173824724791c8e12082050e4541a638785509e9b14cc83443ed86660dd47a683ec94e72a0c1be8a72a94700ec09393bea94302e4a3d549f80c2)))) (q (q (q (ReplayFast.packedGroup 6 0x26f60678ef293771224a7349b79e6253a45a048cb81963c92459c047037922b6135886191623f322c9cbd728e22f7a2b1c02d0882424493541d7805a075c04c45479f9a3b0c10943c984e2120c98d41d7a0de508a0d7c3eb056d066698d82b5088e47643ec40f1900e005486c84530c42108421184ab0b9903be1a5819903ae03bc07482ff01e2164c19383fe81e30f2445682c703320bfc07480f101de158c0d781d7074e0ea41c983ab0b26308c2a38bfd0476069c61943c98332075c1d383a9079221822c2c58520cd22b60d7830e90c3066407780e905fe075c2c9c6cf074e0e4c1728a5f271a0f5463390150446175c229862721a912fe1c9904683ff00d47c6841c835f049c0eb84bf069606dc46581ff069612fc0cc81d7036e232c1f982c301de0e9c1c981af0a0a1b3c9c6869d0b2506be233819907560e9c0d7456d8a664e9a25fc19905fe03bc28281d70d9e15b42d484bf20ea175a25fc34b0332523454d819901d20b941d583a703ae1b3c28282ff07e613fc9c684bf261615b241cc74d13b51b9e205844f0c9e175a2c9c2230bae114c210456d8ada18122b9c3d5058e0ffa1e4c6cf0d3a2ea417f857286bf0f241af457384ce164c2eb456d8ada06641d381d701e203a417f850101de0e4c4de85728ca7110474a457387561b3c36e83a707260b9489d8421202a175a2b6c2e503320eac1d381d70d9e1b7407880e905fe140425f80ef06960f5450c9222897f102c208844f2276175a212d3ad01ad0c263838ef883af03c40cc83a9074e0d2c07781d706120e4c1ff83d513a50c260cc83a7075203bc0eb80a9089e15cc21282ff16ce0b3c9c2856c83af15cc25f819905fe0ea41d5834b0612075c8968a1083af2d9c0eb819905fe03bc21286528ae703bc0cc83a70752028421282ff03ae2d9c2b986539a26342c2da8d048ae703bc0cc83a70752028425f80e903ae2d9c1c983ab06960b94508859f1a262ea468b85730e26288467e8aad152604c458c44bf81de06640eb8563074e0ea425f80a11a1d15ce9b793a72a763dac22b845b137512fe09384bf03320bfc0eb856316ce0e9c1a5857301960c2468f8ca7019e34ac75c81f1156115ce0cc80e901de075c2b183a7072615cc5da8ae901ad15ce0cc80ef074e0ea49d644bf81de10940cc82ff03ae158c5b383a707524eb425f456d83320fcc167938d2616180225fcd4d1a7616d468f430981020b3c46541d7861212fc0cc83a707260d2c07780e905fe181c04082cf03ad0c262b18b6703320e9c1d4839307560d2c184856d0ca6049c27f80ef01d20bfc21288390dce4dbc1eb953b252a218411a823b1bae376c65d85731bb9218652f93c6907327044df8a1d0c6a3832373cbed04764742329c9ef136e152c4f1457388821f3a2b6c4bf012a06641d3839307560dcc2b986530476158c5b3819901de0bfc575856c8ca7158c5b38e1e8ae727b44f489ef0dce1d844f54309897e06641d383a907260eac1b983090a8e27b44f489ef13ce1d8c3298e8a861306641d483ab0ae60c22329c8610ca515b675c8e368613158c5b38199074e0e4c1848839047603bc2128aeb0ad920e67438425083e00649864309897e158c5b3819907520e4c1d58373140a287450a883907ae272c31a8a25142627e43b186ab0df229f445988ad113e1fe4184927a9397158c5b38199074e0e4c645938d01de2a2a41cc39306e620e431a8e1e907328944fc89cb0ec61aac37c836124da29f22b6ce87046a397a25fc19907560ea42848aef0ae6140436e856316ce0e9c1c980ef05fe10942b689e113ca27a44f789dd13c6279c36d84a90d660b7c37c8415097e390c74388390b621e222b6c19905fe03a407780950ac62d9c1d383931d72297ca9e938d07ae0fcc2c7856d1cd52bbe36e8199074e0e4c07780e915de2ba61f98ae895df06640938095074e0e4c06b848b15de0f5c1ea902695df0d2c1ff4aeb83320bfc07483a707e6158c1c98c5315d3297c9c64a8b81d2297a373c9ef13da3a2c35988b3113e1b9a508ca111515297e575819303be087a0ebc21503ae2baa2a3ca5f15d2151c5774ae98a9615245744eb9a9da35341178d1e90b34e9c1b5885895d7064c98382248a8f151c5754e8b93de27744f686ab26d928a67458606942f28a450b8415141d285650a8a27082a28322b1c5a10ac53a2e75c85fc9197232c1ff456383320ea41d580f10ac52d9e0cc83ab074e192a5b1c4670ca12a6e1ff83d518cd0a0e19582829377019454d45738ae626ea54dc32306562a6a5b0c44f08ba194254dd22301812a3619183fe95172a4c545854515190d861e583608deb15c41e886f494fb0e049b64a658ade2cd250fc8cb0c0d286e70f8e0102a236b2508ca110a8e15245b14a1196c2152c5b349d3937a02a24e3cdf91c1205446d2419983320ff22b9c14b1422287a2b7c44d08a216422b6c5730ade274c2b689c68adf15bc2b88a1a94430f5c0c14a1987aa077c9c649bd88a6088a451c14d1b491abe0e4946906861abc451419981e203b40cc92ff0d9e1b1453e89bc93933aa430349bda5fe1b3c07880ef084a03b436286cb0d222994172860705923aa432580a107b24e4450e89bc8ae7288450c8573139126f639889bd153639ee7458e7b1c013a2e38b87151d0d2a6e54b8a990eaa2a6a4dec7311c0a) (ReplayFast.packedGroup 6 0x17346d5419984b236840658d57009e4c7c0cc95151b5d17361698cfd01e2164c65984690882369c20182591b4207c476692c31b5e36a4305918d25ca11fc28c887b001a1fca2c9c2d319fa00e412c8da117d62f9c81880d10cf6369c2e68d571b5e09c43408ed70f4e31143ee8da3056e0fac6d840f185a633f412c8da101e236942da8f09103621ec1098daf0b2626ec65945cd88d23b322c9c259237a3682078c0f11b4e164c659805504b236840f882d319fa11bc2e08f891b5e1a041e48ef31aad170602a82591b4207c401780cb00ee355c3c5847d1d8e207c95f8ed3218e17641358daf091250522c9c2d319fa164c6d780d11f11164e1698cfd008a2fac5f385930cf6355a2c9c2d319fa11bc80f85ad01e2369c12c8da104e21a0476b87a10f4e21d43ee8c4501a24bd431f82b71b4627cc10b837913ed03c61698cfd01e240c465940f185a633f4759861f08de09646d0802f03e203c46d786812a164c7c6ab44d384b2368402680670792355a078c5c10b5a1b3420582591b422fac5f392e901e2123c6ab846124ca14ac3c68da910ea1732169c4d31b5e09646d082d319663f343cb878f0f361f0c0f890d31b4a508c2da81ff1b4e4cfc00284b5100e046ca1244d384b236841698cb31f9a1e4c3cd887b011e46341098da50b5a3b1c12c8da1218e355c5f58be708c6122c20f85931b4e4fac28b84d28b27122c231929509f21272169c03304b236841698daf0b2636942da8489258e36a404c879b10f6173686d8db08b270b4c6d7921f1b4e00cc5f58be7081600fc83a8463142251542448d5701321e4c3118fe31d8e12b476985cd04d61c1c33c42d380660b4c6d2803f04b2368450885ad283d0b4e01982591b4250748c6425984b24e746594259942a369c1698d9f04b236b48698da508821f3c7848cfd1026034c23494d50b260c3c4de8daf090e355c3058dab01224ddc2d08da8942b121450e859319fa118c9bf80d51966127450a8daf142e16b421192cb002a4de250bc2d31b3e09646d6823b142d287650e8cb300c200ec3164a1d85a6367c12c8dad090a164c67e823b1b4a16d450a8daf142f475c33f8db0942b285c6d2921f29aa4ba46598a1519f9285e242840d17d62f9c23185e901e243643398f690cee15562c2866c85a70b4c90d8dae85a74a3c67e82591b5a2fac32a82070ba236943e782d31b4e110465980d51daa022c7e8830e85a736c412c8dad251e33f410385d11b4a1f3c24292c71b5200d48f2867f1b5643bc8cd84ed20d6167c6d1801f08a2162c12a946707ca3dc212cca171966035412c84850aaa0844187808b048e0b4a50bca211b3e285c50e4a2184b211642338c70942f09642428da70882122c6ab8a1729fa33f250ed1051b49096696880d3019e035467e8cb3200644146d28a1d1b3e096409785cb040e110430390391b4e13f421c4a1da20a36948018597019e355c06a8cb301a633f4016846717d62f9c50b84410c3a091c8918da70c9e171c2df840d153e4b1c38792210d52145c6d4872f095a12bc87c843d0872052c00f806920ae305a2aac48920063b3c06a8cb301a633f450c8555142a36922aac6170912119c20590e30b9252c412e841f244215548734a1988ce26f250ac12f0882285250bc06f08ce0254055812f1b42035c887937d1b4d2856a1b8da6942708349b34a1188c6108a503c05304a24a72502c7210d5127ee0489472827b011c09e455987a60e641fd45558ab215524fcc55721cd27d617f8047279d27a61f090de93cf0f849d749e58d6e0e0c17849e3895212f21dbd4d11e9e4ad208bc3b71ead044608b811090c7218c3f349dd8206047a4edc103095213947a8811e93a70e948dd49cb81ee03ec17f816691671c3c87c48378b5a07fa416c441025d1a9e22092be8b27034c92442bd857a300418f831d06260c84a5293c687db11a49be42bd857a53f460042bd98020af43e78ba4857b1c8c15e83ed171d0af65d284850d4a0c7415e931d09da41ac2cf84510e8a162a15ed2810d4e205c15e8403183e023c61385190b26272c41646a7984e0af431490d318021a9c34c82e905ca20dc2eb8207116520de94082bd18020b949518035011e100c60f8bf90a3216d411d91ad0b26272c41b87f10f3a21cc04e854b0c79272e240847f17824ba461b459385d20b9c85642bd9802434c35386990c520af412085d6857b3004120822918020af406782cb0582164c18f86a70c022fdc2f94593890a45449638ba5006a02643cd887b296e272c2c98bdc9397272c2da8bf8939700d404c879b10f61e74047840303fe18f431c89cb191a19fc64749cb8e26150464c88b18c16120c41b42bd845218a43918c010d4a1a6418e82bd116200d404c8797061e205c4e58b970b6a46b451184b51f0a16843a3872b1742285c3a78a2693970fb43e748b1970e2eac5d885b50882281a1f6c44118310af6600937d08a60af49be846508a608a4314872318021a9434c82e905ce0b948a889d30e662214113826b057e272c45885b5144627e44fa89fb144e19fc35b83ec91632eac5cb8bc91f9a120c45849cb939616d462e49d384863002391c723180252944e947238e4630024e9d0d30d32300406a8211170250e24e5cbf70d4a1a643148733191a31cc38d8a26857b0af4a3d49c19d924c4a4dfc1692145)) (q (ReplayFast.packedGroup 6 0x16b42648095011e48ac3c987970f6a205c20e84b5008e4d9c92f82590b6e387c28f85c1208e3ccc1ae836303aa04dc06c84e31396048c9e345c1985e30cc30486230c4a1fc471586a908f611fc3608e171f8a38922dbd25f04b20bfc9b380470f6a30bc619846502c64cf48c180fd06aa389400e802501b23af47fe8d6f02d2122c09e80c48afb08d4186822d1bc608c47008a13061a00d42d6822d046a378c1188e01199215f42e084191c7e20743c885b7029608a480745c1888216de70b84eb252915f611a830d199216b41168de3046238046168c311ade15f470b848509d610dc2fb93668afb00d423e84412361158e9b380df041113263138369208d11b6071846c89872f1421f8c1a88db011c0b182ff099203f2186c30d045a11b42e584c28997121c2978460898717246ed446d861a08a41168231006a119c91e861d0b962ff46ec85c71e0e193c0d58de10e1e377c6f385190b3243e42aa8bec884f119c2e38a050c9d0c36114861d16c6130c116822904623b641868de70e4a1c843878ddf17fa48f430e855504b22fb428f84cb044a0d7421390f90b323c1c6f044278a3e000c015803521fa376c3da846d084e21247fa44cb97fa00640ca86a90ac643e401a8ddb08da132c21345638b322e746f0455586ce08940ca8858898708a411682311db22dfc186c61d1bb22d8c0c7830d0d1a1c0c7ab425984b2368407485551b3e08bc6d684c30456099c6d14555898611a426182591b4203a411484d31b5a08cc6d1851d82be3faa269c61d0d1a3cd423a914f0b960f6c4e98650898703a411482591b4233f411682350462367c6d68da3031e172ca6641db83b60a6a237c48104e21ce433442d3a98e060a0f6c4671ded03c603585f1087503a60788d9f08de134c6d680f101d2369c1698cb3098633f412c8da103ae07b401880990f3a1e4c40f87970f1e205c220926b08321ae428e8da908e2168495485628a3b36b40188441083209646d0808f00aa2f945f4851d0b6e10c423c8f071b55134e1698cb30062130c67e80e91b4e110404c8797102e10642d6878f24d612d402a80f11b3e134c9ef8da289a7130c1698cb301d2369c22084d31b52130c67e82d3196600c404c8793103e1e5c40b878f0aaa53dc6ab45638ac636ba269c3730c5233f429d871b02a6059c54344c381e2367c26180f11b3e03a46d384d30f421e8c40a878f104615561698cb301d2369c23e8441257e1764018805500ee079c20c85ad0c010b4e0788d9f2a0a0b4a269c2591b423b4c76b826b202236ba169c0f11b3e33f4169846f8ba23692169c2d31b5e00d40788d9f01d2369c36984891aae44f4135818f207e188c11093f10cf10b4e01a80e91b4e03c46cf82591b4202643c98ec70da63b5c6ab40e981e2367c12c8da105a6487c01e820d00c236bc04485d12062369467e803501321e6c883818f115e21ec6d680e920c2084a169c46f01e2367c16984c39fee355a169c2d31b5a03c46cf846f08d212146598beb17ce130c6d785e921b24aa492e946b09d613f40e385fd279a3da2261c04f04b23684340860b218e09c48ff87a10f4e21d43ee863b056e1d4c6d8446f99fa32cc1698dad04b236847d1879b110e11bc974919d27ee36bc6d585d90d02182c23f89f30cc511be67e8cb305a636b412c8da11f461e4c76380f11b3e2fac5f38d5701ae431c6d78db10bd24364a35868513d60c3c27e82db836a17f2169c0f11b3e172c12c8467090a400c2cb82d31b5e0b6c132910a85b74df4659825919fa035c8ce929525023f346d584dd1b5236c43c9847f0a321ce416d42d388ce4df485c92e901ad03c60788dad05a636bc30b8467091211bc6d3840d224217a486c86731ed21552237c2d31b5e12240788dad0c2e11bc26190e929ce485c6d28cfd1aae00dc9a19256898711bc1698daf01e236b4659848904b236845f58be709863b3c6d285c1221e33f2237c2d31b5e12240788dad17d62f9c2378cb30882130c6d2446f85a636bc24480f11b5a185c87494e7242e369467e8d57006e44f41358f07258e19e46d58db11e9636a40d38f0304a2368a169c0f11b5a09646d082d303e232cc8748da5006e11bc6ab827109a611bc6ab848301e236b430e82591b420b4c0f88cb321d2369401b8467231640c493f8a9f09ba33f42cb85170afa02646d58793106615d44f9c7391b6111be0788dad04b2368416981f1242e32ca169c0f11b5a0b4c65990e91b4a00dc12c8da1242e355c138846f09a7369c89e939519f911be12c8da101e236b41698cb3242e355c138903119fa11bc78b42d381e236b412c8da108ce0b4c6d3937d090a400c2cb92c71e0e36a46d58db10a3211fc39c8683263e134c6ab84390196137467e857510b63f3231fc04f24ca1e7c77a44cd8e721a0c5ac42d381e236b412c8da117d62f9c02a82d319fa443c6d28db10d060f246ab848b0987119c2e4841f081644cc26684c31e0e52c489592210a710b4e12c8da105a611be3418db085a703c46d691791b4a11042e0805504b236841e491651aad03c61698cfd01e211bc6d245cda55217a49bd446f88de36ac75985ad0c3e12d412c8da1231e36a46d885938a32436c389859923c621e2237c46f20d50666340931e81e309646d08593196607c407882d319fa16d42208da708d236c43428199241e) (ReplayFast.packedGroup 6 0x27ee2058d670c4a03646b08d6f1e1220743ce803708aa22bc6b191bd195e539c117809919ed22be00d8a21142120660978cf68713093c052425f81b235842058d670b6a35bc2d68625071211742278bc51782193432489f71aca35cc1f58d63025e097c67b462581b235841c4840b1ace10346b4845d089e2f145e08441142e32bc6b18d7307d635943d686250b5a16d46b787b193ee19223d6c229020e4bd467b4625881a35a42058d67088232bc06c85db9ac210ce22a843329ce33da219c40b1ace00dc227801b08aa009406d81e70942020404c81ff0f3612d43e180fb05da001206dc0211e7d03662058d67081a35a401080d901b6092c67b89fb0816359c01a88ae84af095c5108cf681b703642d6840b1ace0e2406d8cf7006a10cc20c881d0f3a189408380988867102c50a8d6681b7102c6b3840d1ad2036c220843281b7036c219d2f5195d036e207841117822f1400d85cb0b9e1aa4379840b1ace35bc2d68197081a35a4013803100aa106440e879100ee079c19d81bd0816359c018840d1ad2015400d844f083220743c8807500ee20647868813103e1ed440d887b0152052c5df8bc302be2e2c0aa8d651ad6096438d851f0aa6036c25c84b7023a1eb43d88f390f121f34219860d0bb618f451181f481b30e2406c8cf7143a092c2058d67081a35a4013801b038208346578a278882243250ec0d919ee113c013801b045202a40e281c1143a35bc51182071ac5288e114845d004e08cc6b2839d873a089250ec44f08ba193206cc0d9020e18965108d6281b3009c00d8625127a070c18086cb01b1189622e844f0822103c5e28bc10d5218945118d6518e22872511c9f704c62d82510c40b1ace285c09746259ade18942648d65048a28766b183eb1ae524f62058d67081a288c6b446258816359c2068d69004e006c51181c0871324f467b862506e60e246b7840b1ace104450e81631ad628846b085b50476254448585d707660ee4360892b12b2255c3898a2586723dd2510c625127a33dc17f8a210816359c2068d69004e006c5124a1d927a33dc312840b1ace10346b480270036287417f8a21144b07140e182291447079c10681d7195d28863128411081e2f145e085cf09921aa250ec3891ade102c6b38411003600946b085b512a2175c36686cf01f924f631283891ade102c6b384110036009449e8d610b6a25442eb86cd0d9e4b7249ec625089e1472312c9490816359c49e83891ade3594312824504d228562068d69004227ee220938f195d24f61c4840b1ace10346b4844f08aa25242208caf01a24b0439880d8848b102c6b38a17048918961c48d6f0036242c119823d1422358a1c4c38908ba113c5e28bc10c4a1c7e4fb864e8c4b03641c4845d089e1044013840f178a2f0432685c707174284354438984a2036422d844f08aa2f145e086470e3e25544a88d730712252c87386fd12b6400c3aa850312ad0e262058d67082a25220acc5cb0c9103664fd8a1501b235cc1fe8d651ac60fac1be893d0712236c38b8d6b02b23adc4ad83818e9e255206cc0d9045235946b98a151ac60fac1fe89fb0e2a35bc2058d6708ba009c495838b127a0e041298cf7006a02743cd87dd049a089c6b0934504d6255c3b08624871735946b98a151ac60fac06c822913f61c5c6b587151ade102c6b3845b089e0d741298cf7006a0e2c0a58f9881b335946b98a151ac60fac1fe89fb0e2e35ac38a8d6f16c2242c06c8b8b19ed28566b98d6513f61c546b7845d089e3d224fdcd650816359c4fd8a15142e09141238d6e942f102c6b3840d1ad2006c01084410c5a32ba50ac01b122e28146b7823d14233b9c67b4a0588ba113c32749fb9ae635946b183fd07d625624fbc7210e4a404a122c7cf048a33da4f9c5190e2645524e9c193051a4dca465c1f1005e18fa427c64f0c9a1c3c2d6884e915f08a4a2146f983920a9ca34465183a219847be463b87863d9a312c3eb04560ada2f8c84b0fea47dc2a845c18a3227ea2dbc67f0b0b1c4c7d695368afb08d4109887310fa3b1c3ce8ef500024aea0ccc22f03e206622bdc1eb0c9d0d860aa94de861b1be41b0421f875a0fea0fdc1070452344c0fd8e010456378c0218e01053a3c9c23493ad01960ff471692991716055470f87310e2e41ac12c8d6f1c4a060499941fb820e344c0ad8259043e35bca708e0d061a3324234804f080607ec2208e17090a38b48358e25250605ac2928f0b0f4e1e94304888710ae2a7c2bd8e2b0bd243643398f690b0915ee24086830e7211bc2bd85d90777137421b41fb820e344c0fd8de30452056c12c821f1ade5384706830d199211a40f88037053a499487a878b0f464a0c8638e251c56121c3118fbf1c2e4df4020815f08490c36114810725ea344a10fc469119507ee0838d130452063c02181fb2646087a0fdc29d00863fcc0af9367277a07ec212421f80860c341dd844f043d0eee1b193c7031e010c085815f27710c360c78043044a114c10fc15f0151041e1868235046238041168de316fe036611a830d045a378c06c85d11c1903662be8235061a08c4700822d1bc613246178c3301b21b34a1840d9845208d418682311c0208b46f1857d01b2497c12c40d981b2052c0c78c2f186604b48e8804726ce0bfc99e80fd020e071c1b1821f07aa0eea06cc0350806))) (q (q (ReplayFast.packedGroup 6 0x1f9e30b87d3891219e23d5c5190f551ebe28c859925711eae2cc90f88efb38141188df68d6703ec06c93448c3f187c75984b50b5a3eb42a9464b8d0208d41e4827100023c520e7c26908ce2f2a0e6c1cf039a1df22aec35511bd152e2ae90e6897b1bf41d889f889770af48698c10861b063c124932e85931c0c39940e580ba039211fc533092a535a08ec3d707aa030a080c4a913ba1ebc25e40ef86a604040778b0907aa0afc1ff40ef820204740778a4306a608fc5628b5903920a9c3ff8341075e0eb41ca83a716be2a2458b8b11150e1f843f387f90f9a0c340fa8aab07ae283c57483fe847f04040778a4306a60b242fd85f916b20ff41ff8b4f16a60e541d383d70db207449b28b1716222aac43783370fed040608e80ef14860d4c57384bb020217ec2fc8b59169e2d4c1778b0926ca08fc4358b5f0fc60eac1cc8b11162e0cdc9b142ef87aa0b0c1ff423f8d6618c40e8936514c221ac0d187fb16223cf42a5410196b203bc5218ac506820d4c08e84bb15ce0ab45078573047e2c241ff8df703920bbc1df83d707a62d7c5558b170ece040416f8f3d169a1ff427e87ab0db62d1211fc0ef14862b141a9811d09762b9c2b98b0905de08fa26dc6b7033a136c17842ef86820eac588819d05de136e8f78a9a847f2b141a985731612072457382ad01de290c1a0811d16be18cc26d823f169d152e1c98b1689b72b9c5af863306a615cc584811d09760fcc36e85f516a619d432f8e2f1c5630dc3b3929d2a3e16fc5a68de50a0613f45748b431622320c54484db0a96388225dc3fd0c960fea08ec37301de290c1a983fd268e0fec14e8aab07aa040458484bb16224d140cb8207158a0d040e4811d1e8e07d225dc35306e60fec1e98b1706f61ffc57340ef89762c4409180ee8977211c3e98ac5066a14245a683530a0e0fec2808b4306e62d1435e82f30fd220f487084bb151215141d88b5e908f1f4c56283350a122d341ea83d707a62c245558b170392141c2808ab116862d149b486db108d1f4e5ac8509169a0d4c28385fb0bf214045a18b4f16a62d1444787d307fd223e1ea83d716122aac447936495d30b3c1668ac5033a2b9a431c2f110c63aaa558c101020a290c2808b44955b0ed492647ffa51a283a325c64b158a1f4e1678a0e8c970f541e983bf161207245738b171c0a0a745ac8aad0e1e3cf431987610ffe38045ae87d30c9617d47568b52955b2d645738b09162e381414e8b5f034e380433f863104ee2d3c3e886c70ff61cb4379835e95370a7c9ae4a938a4e1592545d07f01892a1e19b935a81d304c40744a7d80463f4a3fbc1010fed288e012801b01e928861a383a707f1287633981e10cf1285e5918b5706f22c5250ac033046e0262508d195206927ee30b867293cf145428686ed27b91e7e2328f528d13431c1388483232516f63cf92648b7316e434485bc927f0cdc3f7493d807e41d2475c6e327dd127e22b8451093d237e0ea89e6915f09443274837806a4aea40dc14b03363de240ccb6916d61d9459647ad896a20da322cec70c161fc40058ef48c4b187412881aa872f1b8c37084368107094430e8f9b01065122147c4852005098695d8ec91de9097e116933e84b7119c326424586320c540c340db8c82191423040d9a47203da041c52908ae44c201bc40b1ace036c04185ad115e358c01b8cf7020e1dfa01bc0d9049e036401b845d089e009c00d94ef0151036606c8d6f006e117422780270036096c510824519ee4a6c052425b87fa00da12bc3d307aa3f4a041c0d91ade00dc00d8021004a098412b8d6104b635943128239122209146b183f7200e09a41a3834f11fa07c465780f5013e020a12dc03708ba113c013801b04be358c5108cf704b6029405482c7072e089a12fc40b1ace03646b780db04ae3584784881b10f6098401b845b004e006c0128bc5178208bc8c689111ae20eb41d383951fa6237c0a3893f051e096409888eb116e279c07a425784ae092412f425784ae006c01380370f5a18941fb4257806e113c013801b1442095c67b81c1059e3c623d6c347069e070a312c0370bb71174013843284c303646b780370816359c22e8027003616d46b082610382070c12b83a7068e12fa130c40b1ace03646b785b51ac200dc22e8027069e081c13084bf87ee10ce1e9838b87aa089a130c0d91ade102c6b385b51ac2097c1148261127a33da12fc03708ba009c00d84bf0389036e06c8d6f0816359c2068d690042110465780db0b6a4e3c6b040db81b603646b78a171ac635cc342898c81b710346b4840b1ace285c6b18441195e1eb42d684331ac2083406d40d9806e102c6b3840d1ad211742278bc5178203642208a17195e358c1fe87ad13ee19242d685cb0bb503662058d6701b233dc01a845d089e104422a8bc51782097c20c881d0f3a0e2c3268649222208a44fb8624871711742278411004e103c5e28bc11032193c363838a9033102c6b380d919ee00d412f8419103a1e7488a425f8b5a036467b80370816359c22e844f0c9a19241d7825e8c4b3cac04e425f825e0ff206cc25304ce006c22780a5006e034c1fe40378816359c2068d6901b2358401b862504be27ec40c8d63142233dc12992f5219632ba508c8191ac6097c312840b1ace03646b08037020e450240cc6250816359c00d8ee71031) (ReplayFast.packedGroup 6 0x176a5b1cc6507d631aa4eed4ad13ed23ee205840d18ea27dc5b1485d8036009442e88fb0a1203ea42ec77311fd10ce42e8411081a2ee42198eb10bf910ce5d8843313ba003a5dccbb10866003c4ee89290c8e171c22e8411004e103c7a08224976310cc47a800f0816115420689551762289c4ad85f90eb625244fd8953129e197427e8e83085625325d8c92910ba0f8c78391c0925324a400784331772237a5b1c40b081a39741f58e72925310cc0078bb111e92176219885d11ea003c22e802728f6089c5b18bbb125223fc3b789009777003c5d8c9030ed223fa494c6dd08ba113c20884550e0641b4894485d88ba1044013845528f6089c5b1885d0dba17ec5dc91110e0644a242ecb6308ba009c1138f350866003c208840f10ba255c4768eb71e963d048b9856b17622554a9286c90eda24ac4a5894f06723b2c2c088e91fba2532476ca2712a921762198929001e27745b1845d004e089c79a8919001e10442078eb71e963d048b9856b176254943648bbb126a266c4b8877113022e7c7658581113623b44bc8f3910b92eee20582a90bb63962494cb6308ba009c113800f08aa246c5dd89291d6e45cc49186770ede17e44924bbb8eba248a5dcc45d089e17ec3244a059bf2176e1f58dea8867246422e802708660d3c25f85db04a228125d8c45d089e115433b85f70c91176e219834f1232117401385db07f20e661cc8bab875e08925cbc45d089e17ec3264433972e1174013843312320ffa5cbcb9712322e8618d831313ee0ff25cbc919001e240c47f87610e9e24044828b8786a63d525b0cb8116c2240a5c0c8ff069e25525b3c25107f12d8e22e802704a208825b0c76112012d4e18b8f1c969f167c3a34b4d8dbe1bf480949e5866627923d8c45d089e1ec25a2d4cf1a6a349c1158d1c968717ec0de4b17924624943b0892687e30b341f84919801e246458b94ad0e3d2c5e22e844f04ba193c36e86df162e2c66513899f13361d644aa4b1787322aaa588c2cd118d2bbe0078f57268a1bf45134aeb88ba116c1a994c107f5237e46f899d13361d944aa4ae98042115415f82cd01812b165628983130e1d844c04ac5958a26743b689a0958b1d9c3b1899a92bf257c4b5876712cd2776513899f0eb2266a48cc00f123252944ee491980362b1422e844f18e2102c36e86df175e312c6368237048e2464489875512292b1606991969557117401382470449289e513875d0ede268a4eec24713b92a6e54d875d0ed2269a54dc99f0ea62672539c07111a5289e4ad875512ad27e603888d691bf237c4ac876112ad237e3b78769134123363b789828f23003c1f8c8c90ec22332180d2b10aa100de0a78dbe801f1174227840b004e103c01b800f060231fc64088df1d210c060078e2d158a00d453983f1006e1174227864d0b5a0c043cb881715d21062180cac5060237dc22e8037089e19342e5864f006a4cac04c8c5f18c227dc3be4301958a29cc013879108820c023c8c3f119990c0688b812e801f102c708800f060229cc1f88ae90f9d003e1808037001e102c013801b1a861e442d685b5215e348a3c8c40b001e350c53983f1195a110401884190602204c205800f1a8629cc1f88cad0882113c4de8967155633ea180ca7307e200dc007840b004e37dc4fc8d43195a00c422080552166348c18085ad083220743c8807703ce4bb448682331c090c0600789f914e637dc1f88cad0816350c8598d2317762ee401b80270036071451382331c0a0c0454d4a27806e003c1f88cad0816350c5138a7293f3102c70883f114e62ba44fc4a9b8992404a4fccdf7046a00dc48643f1881a386c1f88021003618b21f8cac508160fc4708845d004e00dc110826b1bee00d4083913d1ae50fc601080cd266d0df61a782ee806f00dc56242c1896a036201bc22906fa45743c982c107e200dc1288e2c806f00dc2068e1b1d8e117422a8a9b0f9e27e46fb4a9b881a386c769826b08ba113c013801b004211542208ccd0c5a37dc76b8a9a87e330fc621840d1c360df400d83f1088219ec66643f1881a386c114837d22ba1e5c1f88e2d05821e3c01a801b004a49ac44a84b51bce1b4c666805500ea046c06c43f184a20b06227845507e20b041f8801b004218b401083f129ea2b14539837d025e2ba62208ccc85830b042504ac5801e345a555c00f08ba1154763881f268642946aa43f1801e345c1f883fd1bee29cc114840b1c222aac666844103ae0ac44a44aab9512102c708803508ba113c0138455019a00dc89e827115552ac62cf92a89513113c22a84a087e329cc0078ab11bee2a24463928d05960b0406a895511fe248c1be83f1158a32b21f8c1c9067629cc114915d0f263b1c40f8c3d188200dc1f88ccd235204147ec4ab1801e345c53982290816231c7088ab1019a3334562c44112cd2ac62058e1122ba1e4c763803508ba113c0138455006e44f476b8aab84d62a6e71782270cf241ac7a54a89819e231a53ac1d90be529ce2068e1a94c30e941124a43873a06f2508d1851295003e007801b1dcd0df62058e1086f70dec1be8916814b113c00d80a5075a028a4fcd3431dae38ba4eec45d089e009c20788df8c9a193c8508f768e3f1174227825d0e3d223e7648fcc908f0c647c747ff94e60dd41c18a748ff7149c20584d9098e28423fbc697288d)) (q (ReplayFast.packedGroup 6 0x67c1c9439d8bf225544a989490ece23ea1c9c90b076624aa0e1c00f0e1e0afc46f800f033a0ea42058e7b0e1e0afc22e802712aa1d9c4a784fd129a070c1d9839c83870afc4a480270036277421581c30bf2254a076c2f50816003c0ce80ed1cf60e4c1d981b90492102c007819d07e20ea43b58769020226044c6893509fa25e40d083d511fd0fc672387131c850f562fc8967085626521d4c40b081a3a043898e7c8727003c3b4819d075206e40808913131a0fc431a839312690ea6205800f033a39ec22e80270036290c205800f033a39ec22e8027003606e42fd839d038906e6007870f037103b622e80ed05ea07d60ce87310772009c53040ed81da003c0dcc2bf11bd03b617a83a903ea03b4007801b004a26743b989870a12140c35941018822102c25140ed801e1044205801b081e008407681b90bf61b0449c8903153626747a08773056225144c383750a1224a40448ce104aa335a076c197132203b449c86bb0202261c28189750a12235ca6887e9107a13f44f1897a82030f5400740ed801e06cc076890301e60cec4ba86b9020215964c383d58ee62672080c8d709fa24a4080897a83eb0ea40ce840b004e006c48b83d503ea26440e08207133a0abc3188e6283eb065c48b800f0822103c2fd85f50d82240c4cb8a9b133a0cec15581cb0db23d043b981f5128a261c3e382df0782142427e87ed11ae040c4bd43d585ea0674208840b07e20f54251c6c10bad0fc622e8027073a4d121eac3a91322245c0ce840b1272068c723863113390ea617a819d08ba009c39886bf0e561c0c1dc82248727102c72381a312250bd615f819d001e236c17a839311c60ea43b5875f11ca239c1d6c6bf24310ea61c988e311ba0e6628480250036140c07b4393857e236c1c9800e85eb0afc46d800f05ea238c1c9c76f11c10bd615f88db001e0bd446e877311c10bd615f88db05ea006c01285570717142407b42f5801e116c227856511ca159c3b2850311c50b0e4cd899f0e9a267215fc45d004e0b0c11082bf07160b1c46342c3857e2c441c542bf8716067422e802705ea0e4c1cc873105860b3415f8ae909464af40d6822708b600941e9870320aa156412281428587067422e8411004e1034110822521160b0c7578703211a17fa1ccc2f508ba009c1cc439385ea067422e802708aa0d4c9638a8925ae0eb217ac2f5068e0b941c5845d08b6113c013802108aa00941ea86dd0d8a404c544906b15d612744de8573059e0fcc1c983a90a1213f40a3870d030220ac08c8f2287ab0bd41a3838b08ba009c42f879085eb0e2c0ce800f07aa219417a88bf0cfe22341f887b0911b102c013801b04522234773908b281e350245fc01b081638041f887b1111a391c77382371a7d223610391ea90cf1154963486586a60e2c22e80271512217e16683ac905741ac9f043d5801e288c00d802501fa141c2198ac48147113c00d80a3059a02a21c5c01b004a0ff41ea9331074e0e541c5908507fd0e2e22e802707150f5622e802710560ffc1ea822090570ff41a3835108ba009c00d8025290a08923d8c917097f24543b08912888b160c7a544338036009407a850501f90eb62b9822085eb117401394f0853f117401382510449067622e844f033a192432784451232103c14f83ad05ea3ddc1938b6685eb0bd41fe43ad888a246418e83fe85eb1174227864f072a116c7aa870c853f1174227864f088a246400d802506a20d1c1fe83ad01e90676222843303ce246417a882b1742111451a87b108662464205885f122624d414f819d1246312462584be90bf0ab415389070ae622fa25fc9f722890bd6222891908ba009c1d782f506a612fa17ac919088a0ebc5a9843303ce191c314800f0822115420685ff10be17cc8e183d5228a2884198886505ea264c4c68755131d219649a89370eaa24ea42fc43303ce191c8798445075e246422e844f0822006c22a802507b21bf451083f906260d4483685dba1ce03ea222c44504a2176a222c4450bb7176c48584330f620ab44aa482b804e006c87845b991be003a222c00f088a219c126934511bd111643387b10bb610cc314800f08221034323895112aa0a9c34189f91236065c2dc885f10ca21a4415888d12a63ac4476895b0eb625244a784450a1201c446748678bb610cc314892b066a289c323895105eb068435d85b910ce1e1c17a4a2788ba113c32485db12b210cc0f3800f0816006c010840d12aa237c3b3894f0a12252446789dd011201c467149f9801e1174208845505ca4d1446f8a270c8e2bbc36f9110921324240ce819f126527764ac800f11be25542fa876712a623ee4a7842b09fa25323d8c919081637aa2edc91908161ec42ed843303ce003c00d802111f6022466b89290ed229cc4b3492993f225aa47dc00f0bb60f9c46f84550a12400a3d8c5db07ce10cc0f3800f0816006c01083eb056237e460a87b10b96376c0f88cc111be26743b580890a1226023d8c40b18221ec22edc40b0bb6305460889f68bb7102c6fc89190bb6003a42ec455200510ce48c800f08aa24a45d8843310ba140c801485d90ba1afc36e82e513ee404c37e88fb120a1d7447f48fbaa462e5a42ec6dd11f61afc205845510ba17e44ee8b6320261bf44fd85db1cf23964341899f12ce26543af842b130213f44bc45db8816) (q (ReplayFast.packedGroup 6 0x7d404f89588587027c16189a68947343c38d8d08830b165c0c2445b80624a92179c6bd05e50fc620784ca87ab092c269434386864d7a184c6df061102f614680bc873b1d745be41c98a4e07221c5c03508310e063a886f486831224801433588ca460a198c04125bd0a5e14b86ee81e3123c078409f8e1e027a188c0191dd50bd6a46946a843f182c86241f9a91a41da0e4c46526ad068e23f8522833f10149f44131845e4b92077c13104b1029622e802705dd027e04f8341058607d40078411081a067c1ec80ef12d2068c1ff834f06a22d8446a8071014a52cc49240a5813e0d0400782c3033e0f641ff8347126e0d4446a81f5069e2d8419883fd06e6266c15381c903f202943e441a3813e03bc1a0844f08aa068c48082cf0941068e04f80ef001e0b0c0cf834108ba009c0f381a3043e0bbe1668220843f027c46441a388221034a5940ef8682003c161809f033e0f640fa8411081a1aac3b0896701de0a740d183fb06e6087c47f83430dd6226c3fc82ef29662c5a177c00f118e0b3425f84db1e7a24d41c08940843f0d0400782c3013e067c1ec81f50d561d844b380ef053a068c1fd845d004e0bbc9a441a3882210341a88b8111a63d8c0e481cb162e3ac44ca40ef801e1d841a082c3013e067c1ec83fd07fe0dcc1a8834711a624d40778b9e833f268c3b0899e81df2274052c7e3150d027e10f850306820d4c36e82c301da027c57583fb063a0f6480986c1057d028e48488fd11e6068c478409f843e140c1a082c301da027c18880ef057e25dc49d85fb0bea13f42848905133225f446c833507a9027e1b9821f0a060d041a986dd01da0f647aa829d057a1c7c17a819f0146029404f8c830ae60e7408083f0833f0d0410f83531eaa0bd436e80ed053a0af438f83d906e6117422784550942033c2b982cd105642a428180ed003600940cf8c830715067e00d80270382067a1f8c45b09461054486891d11ee0fc4496419f88b6128c20a8967121a04bc47b862f033e3482251c92111fa24441f8893288b723e448f890f07e224ba17ac50301da17ec16788c511821054461421f801e0d0416182f506a60f641fd845b0a0e1b0c251840f08223d0422e80270036009407a821f0449128e20784110d863d0422e8027074e089222dc00f12be0d041a982c305ea3d5436e83d907f603b414e82bd0e3e009c22d810104aa17ec976445b81da003c0ce8767034306844b743f1866a136a1bbc16b04b10d062dc81f501da003c4aa8767129e140c27e8509129625344678949082a12a408189510bf617d44ee88f512a613941a081cb108621b43e685e10d064d8217ac99f0ece262a161c00f0e6e0bd41bb82c287030d1c1e9946286ef1d543a789a085eb1cdc00782f506ee140c1c0831107e224e407684fd0a1225ec4b588d7082a0cdc4c885fb0bea240c1ea89968623140c172831087e3003c3a783770a060e04076893509fa14244bc896711a6067419b85fb0bea23fc4ca83d580e210ac4ed438192ea1d3c4b8437786ee1d3c3a8898086ef26743ad898686231b7422e845b0036009428486c520261c341e98c8301ed0bd60fa800f070225620fac00f03ea1cdc54d41f5801e0f9c46f81f5134e003c208840f062217ec36085f512063d044cb82f5133a0cec15881cb128a1b6427e850905be0f044bd88d702061fb43e3892903f10c460fa80ed001e264417a896b082a140c4ba41f5801e0bd40fa85030622003c3b4837701d90c4600787690822103c2fd86c10bea142454d897111fe234c4ca84fd1e820cec36c81cb12f22504254810305be0f04188884509ca10ac4b34377833a259a15fc96d132610544bb41f5801e0f9c46f41b987ca3aea0d0c41512fd06764c6841512e106160e181a081db0f540ce845d004e06142b380ed07e21cc2076c1b901da052c22d844f0036009426880f70a1215820c2c00f030a2a6c0c282bf001e256c4ac875103ea253a0c2c2bf001e06141bb895903ea253c3b3895487ab06e4076814b0753006c01280fd0a0e03d20c2c1b901da052c0ce801b0d7e1bf45a681850e550dde00781f505eb15943b4876b130107d60dc80ed02960e620dcc2bf001e06e446f414788b600940a38445028506e617a81b9033a159c07682bf001e07d41ea873083eb0b943658b4d004a052c22d814708ba009c00d81f512b61d5c4a7855701ee0fc41a5814b089e0c1c7f5840b06ee228c6854377881637e20fac2e50d962d34205875906ee251a0dcc0ed0296006c01280fd09a203b40a5801b004a03f436482bf033a003c39584330dfa07d40dc894e85eb03b40a582bf001e006c012895705ea0ea42ab80fd01da0afc4ab819d0946159e3658703073e1cb2251c40b12860dde1bb8df907ab117401383f08753003c07682bf12ae0bd40a5819d08ba009c39883a924f21c0c1f884328753067439880ed08ba009c1d4870307aa0fc61da822487ab052c00d802501f90ea60ce80ed0296006c012872b0d9603f217ac2f51305070e0e187730eba262a1cec02700362d0c0e2439385ea23344c042f58ee61dc44cd41f583ea262c3ac898283eb1dc43af89a28387267c3af898081db219c07641b98eae256a0d0c95b0eb62552076c2f501da117415f81a103ea25620d0c40b001e06740e183f1075239ec15f81b9020225441ce88f50342) (ReplayFast.packedGroup 6 0x3c780440b801e3bc209ec00f027906c600781b085ab003c16a43fb801e19b21fcc00f1fc50f1e0078faa8783003c91043bf801e480a1d5c00f23290ea60078f9a8737003c2304029801e00a21ccc14f04b10e4e26a8cc886ff0d8c148822286f7161c051437184c6493a1afc81507150d1e448910c866b094c6f9430784661c6c30f42ef9e4208920edc22507c2076a145c28b092e030c7de801f24e2188c11380631d523f9c1b882d70e1205dc794413f849e04fa171c61d0af50b86a9889fa859f1b84a2e42cd808a4352163c02d0062342a161c15321110afea378852853f1a5c29c42198bee4bb20d6c515035a144a0fac51f04b1078e17082e30ef1070e1da9354837305ac240814f22c506de083915c835b1b3482041a182c22e2c296819d801e038402081432332061c10c8112830b1d4c3ac8a308203182c340868881df003c1ef915b1e9503b61a481b723c1029600781dd03c600a2051c00f20ce54743a3409f88d612543fd408983062a2a013cf9704b100962c390668043119419a84870ff5006e113839b0441003e076802103ea156400785030145003e1f38021004a0f6400d80a5004e02241ff83fd001e027c48b8347069e2d841b989a11ec224e2013c01b00420c1a00dc0251512117401382ef07b23e5476e801a811303bc1fe402580420b0a00dc01b004a3ee2010c0a3034200842278455093a06b41cc81b880431afc0d0845500421bf4963872a8043070c0d0845d0036008422a840d001e0614284850309fa0efc0ce85f50bf604043398089032e0afc14f88f5119e25544a6895300e219744e8429f8dae1d741c9894111a625e44ca88ff05be0a7a15fc95b128e25f446c890513320e4c16f86db053f01c419e810303961fac91341a188ba009c42e80a30d7e070c0078503053e2d340d08353033a191c11241a181460a7c0d0885d01461b7414f89f70d7e2d34281800f0a12006c012819d0c8e172c9c980fa853f217405181c30d7e1a942d0829f0e5d070e17387030dba1afc80941b98752028a0cec3bf142206743ae82be83431b7435f8411081e1aa438189f715560ff2079c2070bad028e07980a315121044205801b0042115400782c30d8e2c640a381a1059e0df41a783ff07fa0c9c1eb83b1075e27dc0628425041a175a0d0c0a3001e2c640a380f3001e2a2458c82c308ba1154206948d03420ff41638679276207e20d0c6c70822102c013801b075e0eac4fb87b2828f0c4c18e8506823f09c4082c035227903ce07980a3089e1154082849d0aae0b0a082c0f30146113c22a849d0036009400782c31632047c28283b11f0103ce27283bf01460afc2b2819c814703cc0518607151207d408283d9059e0ffa082c1f5069e181a051c0f30dbe117422786fd0342041405186c90aae49e41e3872e8147003c05180f3077e06743b784e4820b028c1f381c3001d028e36f86fd034203cc1df8105014624cc4958415125e06e40a3800e83731b7c37e81a1097a10ca0d0c411081e0f020a3c9350eda24c2082c0f309ca255c26983d90a45028e37e80f3077e0414269819d14220f64007876d03424894051411f95121174227928d0c9a1cc2051ca8905da14449498edd06e60ebc16780a3112d041619c86b1057a0a7418e831305ce0efc22e8027001e04145d583f881e703cc2b386fd063a113c22a8b4f0939041618e86fd03861d1c76585810ad623a44a681050dd620fc44d88a512963ce43c284e70a0a110408f88ce81e703cc183814703e902060409314828f2a241ec809f13420ce40a3894503724a347ff891706f617fa0dcc09f07b20bb422e844f06e603bc327835f1e5206e416688ee86bf102c78d91eb0416081c1ff42cd86721174208856b0b0225ec0828897107e065c4ba86cd0dcd051e04f8411081e1c247a08f4b088a4894366856b11de25ec7ee897481df027c54483d9059a4cc41ca884711ca051c4a280ef19d623ba183cac5001d03ce04f80f285fb0c5c1a481f881e724e40fa86df05fa1c244a286cf133a2684208840d068e0d7c1b98307234e065c0db8917120618141bf82ad1d62239449380f30d5e25d21afc34707b21b7c17e8709128a1bcc36789a1133a2a2422e8411081a003c3288eb1162e0fec1ff83a7059e1b9c481835f032e1ff43e586f88ca30d1c54483ff059e18122ffcf61120517868d68f1f24dd16e608485128acf1b1c5a643bf877e15662278455093902960528a8885df0b1c17740a5858e029454443bf92ce0efc4b4855912da15963aa800e8ab3259c2ac83bf12d22a24007876f12920b3c1a78f54877f0efc4b6809f0a0625ac2848566877f15642fc89630db20d5c4b38a89013e25ac28488d1001e17ec27e875d12c225744a48103059e0df41cc83ff123a24b41df81d10ca20b7449f45598ab2027c4b545598aca25a44b38a8908ba009c284800f0a06159c4b6875d12920d4c2b98559044d159e35f801b277e2d322b2c6e50c0e259c007809f0ede1d544b5894912da1b1c1ec8b4d0a470c4c283c2bd053a0ffa272c97312d210544c743c79ee610ca1e0c2e50d961aa21c9c3c70782251a0e1c393129e255c3b68954830b06140e1894e89b708cc0fd44d38d922d321ccc45d089e0eac51a839907fa31c40d642fd8822103c17282fc8997380471892731a5d12fe1ed868c83eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b244094921846a015c04c48c99192451a02bc79b00ae1e4a48fc7210c9d247630e825122b1001e398836b0e55000e0a790970006001a48dc20d22e90e1e138868104621e843d388750fba494c1c382b6911b101448243038606223248cc51f0a32372a48bc03325ed00de01b8e75029a371201bc153006d238e471911a922b472c04d40578fba221c763805692270a549f988109147342c4518df89223142c3c98f9c815b0ddc056490d807a2432487d19922964b6a486c20d2a2d178630585e0921716b430a490983ae0a9c08249078b6a32ea47cc40311f2431a482c8f91dad240e3fa88810cc5240694a908f1ebd0b0e0a992e1058515c65768aa10ae22bca47fc60b293903fe08d80fe91fb17f453a860691f740a41cd47ef8cee219c7a140178046005a3e2d3ff0f8a00121e8d0292439015e11a86810c1609c4241857d0c963bd47538ed7234a4cb433281cb25b2015c1e887ee91f31ea4458439f8d960e7a1bcc37916e62cc22efd1870e861c1c1cd44b1a87a008c25845a7829a40da1f4c84b117507be1288af283d309c4341847f0e72004c116932b273e04143cd879303de07a43ee88871d8e0adc2378667234a0fa436c85a70bbe05b43f748f7829632e247ac9c11f99236638b88d891e744049a881a691e32854787855691df29040388abc91db4a0c464d3352485217e0478ec70fe2196c7c8429f853e0e6a3abcb7110be1d5c3b8875f16f11d5e42f8b7116761d5c59b46e38dc62322474c4eb086d0e7e381839f0e5d239e5918b550eb22d620acc61d02b123965aa8b590e9a2d5a3e3cb230f8e2c3a471cf3511c312fc80248db96461dac5ab444d889a501a291c4970532148a309c76f169110fe21f861286f7115c1bd472d88ae4e02351c2310e59158e11985628a0f09342834027812a009a145d3c505150bf61a682fc89631a8c46d4017802e12c21c6c45f07191d6e3b3875a86f31da41bc48658dbe2192361c5cb0d850bbe22f82ee85070c7c14148a58c42229246fc4d1284d143e28789e6884f16fc21346458122191246ec0471395218e35d886291b71a6ca72421f8db2087a041d4ad010511be341846e91630244458428386520a0a170c61705c123660a990f891af131488f48d58d2a1a8439743db9e960f6c33a44b1896213da448c891141913de08884f691a7382c1bb8d66918b1d9c46248d1872e2322467d0630ea21d8c56b4471919e11c454a877114fd11c63b98470919f2a44547876f14f523365b68b6b0ea62cb2464d16b20320cba1c6c70b071903ae07588c688c327f42308a2c918f005c9a744af895e10e2436c86d118e1dbc3ae8a32918f28ac3ac8a2e918b1db43b98b3c91872d6c3b68b569033206453f8a5d054a29aa40cc81905520a9c52c481994ae0ac453347ff90321ffc5b7876f16611ffe3b487670ec22cba3adc7730eb62d021bcc74f0ece2cca0c2c7ff14da29c41bc8a6e81cf039c0c294cb13fd20e64ec883913ad23068318acd159122fe1f280a2914b14c49e8489194161d34507488d89ae03e2371c6e3245d21b64fe89ff0eaa280a433c3e507c219e2432c6c91e89050e8fc814290bf2dc47978b690eb22cb21cecf31136e3cb41ce8761167d21765a5876116910b4614491c307b20b42427c47520fa211624786170bd24e02421c04102aa3e7a41fca051c2120f638788ae90570fac6ff480580a632fa3fec80700d245ac75486f1297d1fee0a88ebc85a70b4c05f47f9a1d23972003c00722c51fae01d86e68fd31f246bb82311ae91f363e48e35046238f23e5c0f72002079c21947c9846e08b46f447c787062d5a3d9c51f029e0fd21a5c34b052a20447d08eb71ff5139e23a84e6883716b420d4347868e3af400191028f6332e440292ee8f5b094c427434b8c2e3e84128834a8f231bb428844718eda2a020d5c47104a6453400c81aa8f0b11c432487ad0abd1de67ad858a8e5b054c977471f8b3237da386c5eb27e91c26a6282588dd7014c2aa836b0a66135c37546f984c60bfc83d46f5895e0e6a379c1c30c911bbe07180e10a711bae34b83030a7203840ab80fc8dcf0384014429f87820a7c39746db81a23b3a366c031236e1062362cb7f0d811b0e1318ef68d8308f411a8de88d671bb430346b1814a17ca2b1c715209504661fe89fc82170bfc023818f0c460924823830d25d6318c1b182930822426c2b1810b02220462357c0e109c51a2639e911c8cdb1c5c700465d8a3e4fe232bc61d0cad0d2e00f834a8caf094496a465189ae21622ffc3e51d6916069d086768af708ec11b8e008acb10142b24567a85220422b2c7f1103e195a2acc3c10e59155e0a98cb88a471d0433c451587d628020d5c61d03560b8a283c18f05c50d1e02c834689cf094c30e83110af513963118c4c89ab466419741c5808e063c3468f35049a07141ed81c10692071c269c063027912f629683f888d7149c24a839a88c31d4c517445d84860d9c979445594fa0522227d0511b1510b636c86db0859111624992691f8d10ce00b91c886d311d430e8efc86970a541104331866240f41a5935485af024c8e941378f6a001c09b42578512095c16b422386d2088a212c3c10a71039609392da801f003c0724083801e020a06dc00f01b5044e00781128823003c4f4440f801e44e2088c00f0221042e007810a881b) (ReplayFast.packedGroup 6 0xec244861724ce119c070815725b60e6c91a86d101ea2ffc39691f90b521bcc0f6410b8bc647e2007c0ab13fa003ca7e89bb198e042c0c08377049e33246628cbf0e3632f439883fd24763332085d4fd02b633246628cbf0e3632f439883fd199a0fac3428b38801f27f45138c9b0156344c6838ba91a22343c007818106ee1f2c085907302ce128c3988a548f97344c0938d051a2e1f0611785b500761c4c34290db0b2616149e18877096a052c3e087ca801f341c05583e1001e09a468484db1a26128c39883fd1a2e0fac570400f81c22ea45d2800e87c3049c0ab830307c11b9e31192670215003e093803b031e5014373800f145b4acc515c489245a13cca1e91f906da0dbc1fc909b13ea126c37881ac944f326c14e82bd0249044e055827d0225288e055882c8d671acc3544a21896a13cc287470d8c0e1c34300417382e619c250acf85156211a406b49bd8926110422d89bd0f1528463429452941b11045044a0b8bb21a9a0d7c233035d27fe7a58fb493fb122496349fbaa6e38424fcc3fd0e622a0a2c0c59f091241ac228845300b211f4763881f23523b4c0b4826b0b0127d6106803d0c02181c2f586f113e927de25986a893eb426c9cc49e98b5a03c24f3c469263a406a4f1c1db1bd10b8624482e093bb0fac3428ff893b7118c95449d788fa101404887f10c124d0a4e8c69728c9272e6e58e9d1232053c38990f893831204a8a8860937b4b2422f8fbe81e303c42f491511dbe17f21dfc465077d1a2628e8688936f1b048248de88a17142c88149a79982331c2018f0a934714b41cd49a18912119c1fc485984a2258a3f5c4670c2e07b41dc8648884b10941cd440188ce24fa058c4811d8e20cc058857904d61cdc3f343e181c2055c6438bff06ce21649b7869d032a40541f087ea86631004198466da9e619b24cfc74108a6122424d88670add1a26125818f1fd60fe40aa82ee849f057c020824e8217188c82382e702151886a2880528b9b12242e64257815609f2092c12504ad12f63108688840b122425e4125840a03542448ed1245a3b3402f805d024a114c603425781aa0844771938504ae45da25ec4650979248670480351241267665e8b8d172233246608057036d266e0688cda83b7187412883670cae076c5de47eba1361faa127c24f27592166070815706ce2ffc42c832d064e4a5a4ccc161212920be243882e932f4e5c6f44995857a2e6a4c9c207008e0904a45893884fb090c1b3805302ae117c5ff82250032090c0708053288a0dac0ab836708be14d413e929726de089419691b28447090c111494da3f22a7a48fc25d123d15ee2bd894c9273011c120818f201224e437349918b6a51824c5c157131518b624383aa87db0fb431648e3806a02ac79a88e304d616b47c59124931f1874129831117a926362e5861d22111fbe3059082884f0fc4213446d88da170c5bf407b805e01ea167c2cf0fdd262e12890f6921f055c487419d82aa06724c3c033299102b624080ac8b2b4c742ca472d88be1cb2168c48905a10a2ea5a828a87db03541f6427b832609ea361c4670d850a0e18b828292c7119c90244b38a6a12ca206c4670819102e233840a835b23ac0d646eba1d61baa213c42704b519162418644920b1014482851712c5260e3608fcc93030f043954011829e0044a6249799c0e25e46f5445da8fe117c22e4921983a308470f89211bdd25fe2ec846e92fb114424e497b9eee096a4bcd5191dad25de6098c0f1c1a24846f5497582d24eac1bb49738cbe10d24a6c94d19a925c611e809c92df035c968443b890a10ec9bd801520e925b615e8bac92d72c0c55982b115f525a62ef8a4e8b3b16745494967998238340cc8dda8bc31a042f0462d81a60c3c01c82110c5a410c04549638d02182c13880591dae47fc3d1873710464a242c549618a4e121c1d445a58d7216924afc3e12879257637881f8824313bc0b98120835705840d5495b86c20962495cde9125637da208c6630e72345a186c03d031e0a34186841092b3346c68c46378c6e4ff420e4929847224a248ec24306c6502210cc21929991f160be82911ebd0bde11787c4817b063c05e824905ee4c92417c53307351bee6fc822b1bb51b5e12980fe8cd3187412886ea81ff187400f806b044a455c9b9407b83e2543c07f807a8ccf063c48e93668b7b0a8c15685bd1f21169633491350fea199c33286fb0b4a20ba334c6d70db219a232cc8330cb1044e02080e102aa464422891e9233209140c381092356044a4abc169009a437232cc5190cb246224aac14b13e90286020815526420284228819c8dd71bac1b3926092a7009c9154951848e298a4a7c0470dcd06fe0c784c9049206fc992446d89922dfc23692ce929b08f4667494b847a3f5a4a4c23b047a38f24a3c377262525160a88258928701c456349418d2a3d6249fc61d1e910b0e11e82c287b74c741ed493b8922019c27884ed05a51656246859487b7123c1cb85e9091e201c3fe801d05120f6c7b4867508be4aba0dfc1bf0d5124e690a944c8b2b16548cd4937848e069a49ac26b0cad24ce27f929492634cec626401180221e4a487c90f290d24be2999016925b14e437784ad01ed24ae38a87171cd9157e11882351c0112ae255855e925316d4a2f492787d61ce459441ff846a07fa492cf091247)) (q (ReplayFast.packedGroup 6 0x1e4c7638e2506ee3af48d48dcc8a0f141c6f68e131c3637743e08e148a0f016412c8507046a08ec6eb4507a2ba1e6c3c9887b1d8e44346f88e1d1bc2467c71441438076025417f820d123610cc2d680f506622372092c9fd024a4e7460881431c1a003c90d940f19823f343cc8f0d1c12382c70885571bf114167e68cc0828712240558115024a003c4fe939d0285138e8d487a10f2a132e9008dda8287381c05588d323521e843ca8cc1005a04be3848e08824b0a7400782bd024a050c055812f0996385c2208cc8899727f4055812f24360d961b2844112920fce70a8e131c363c0c6fd43658af633146638303999a3c0c65f4223903e3b1c070847d00b246a4769816904d650f47a586790cea408c2ec84c5218212ca0a1c00f053a0af409280ab025e27f42448143022a06368e8922b0f263b1c0c68bfb19e506364a384411d35050e0c6829d057a27f424480ab0286045608a92670281050e01a81430476088c38487931d8e32ec4a384411c95088e724844119a5050e24481430b2e4aa422982228287050c8ae87991e1a1e4c7638035037a251c22089ca837b3de465b85510e2633320a1d15d0f263b1c66289470ca50506070811506d6055c0a087470ce628742f187350606050c354824523be1314259414186ca219c0a0418d853a0af401a89fd09120254055820702264c9ca4685ad031a12d420e90fb102620747bc8ec70f3a251c3848e1c831b095417f8047037a063446384e311ba048c39a828507e651b2198c14b096a43ea104c95909950686475832f0de25064289412188821a145ab410b83e20012007c10b1e0e042c2338489001e14147058d0b1bd6099c1b094e704b2330494187a10f7e094c1b4850705c616b46ed86fb031200bc866410b8156141408582090216141428a800f0a0a042c0558205142a2eb45d7812082171414007854b049e042c7068e0b04b227f44e38e091d7a21244fd410b815601040aa93ad033a14dc05080d10342093c23484890d120cc4085454b801e342a282c00f29fa342a0e4c4d10391044e96d925f121e14144be400f801e3c1c00781130a9602ac104d247142907969338209065e426c20780a51e0a07922a5c113001e02ac2a5806f1429152e089800f0b0214560558a15024e00ec7c28ab1133e167c22289fd174a124c1068515086649640b393a48927049c01d8f851562267c228859f088a2e74249854b063213bc92c85130b161bb42fc85fb0e7a4f6a28ac0ab142a124c373412182422ac47c2856d08a6267c28a4581815608140078ba519362ea41f0856d8242049c2cf80e1173a2ac47c2899f0a9613cca0286a90e620dbc452454b824e00ec10092590de2133ca1c4515807614cc07084930ada055ca438c8705ce103c1674113a9fa044a25ec59f061e49fc8cd899f08a201a40bf8b8487b714cc2cf8b9d092613b498793110b16133c2f790328227003c2cf8a2700620a7415e8493263a344c68684410b0212f44de81131026046c2da841714423412089c031088216049da40b189ae497c3988304800f1b1c003400f801e044c1ed94d50c2e119c244839b0a2e0d8413390b913fa279c1a0872d0b2e17640588df11bc23bb470a40b1809e12041bb80ad01621e8c42488230d4e37ec7098e1b128a52621edc113001e122430b9267009e01bc0558ecf0682035c2cb829d057a0b140d582591a223434292848106ee02b422087a5223a215c40041ab9d9e119c244861724ce0e6c29a85370e5a25ec7bb85e305961aca089c00f0356093c08994fd091211a44fe92a907fa1cc42cb83db1c4a37c47148dff1c3a136c38a83eb128a3f3c4fc43db84b2013c24083770a4a02b43d087a30f4a212c41188570af215dc39b84dd21b20f6c7008e1f1c5a286c65c43db8902013c2018f0b0c1219cc2ec86a71bf619747094113849e01bc05581a102261cc4085c469255201040aa8bff275a042c0ce81290a12141429a92690e5a14dc81e85eb0bc61aa48d38735060a287a085c04101c22ffc0ce86d124d2042c39641ab801e06ac6848d1300de02ac4fe84a307b6035c6838d1707fa1cc428a43db891234442a58d131a2234245d280e107b6343422089fd1a1e1464244804f13ae1e2c40988491e1234140238d1711ee3b6a140c44108fa00c47e191bf23ce1e8c2d681e71046282c30041ab801e01bc0558d131a2206ac0c083770502035c68389cd0d0a345a140cd110912152a111cfe70502247411187468a97120402780ad0f46208c78894370bb21a9c686429f880642fa0d5c25700de02ac06b8620822b055c5ff845f290e46640c3914b065a045418188d72045003e055800f0c2e1224233854b29fa099ca7381ab06c206046638377197e331465e83fd199a1c5c1f5829f154d06ae24484670c2e268c0d5454b801e326c23384890c2e02ac01d8127258e0d049d48597174a341c6888d0f1a2e14642d483fd1a121c5c1f5839b0e5a152c0c0907302ce0ddc529454b8912185c933846701c214dc49689bb029608a42a888511006152a2d4cd1109124b1c68785190682165c05586f306ee02c442485a90296154438788588b53122496381270076119c30b87ca8a970e4417680fb09ae152c2d491f8937707b47b28962925b14dc0708bff0da247e439785a98b5219223e5c8590e4224b41cd46f3824e) (ReplayFast.packedGroup 6 0x24411a92bb24d61dfc08287930d7216bc136881f03c610b4943856909523df410f886b1f621fc437b887080bf206c915405d8e263f5486d400788fa01647bf4003801e0254055800708ce3c1c24489fd25523b342cb800305d60b94189831d0d4a1d1c3f3857300ba035c01d8127294652b41fc80f5295e12d428190e70a2e052c95b839d191d017614e82bd1821000e00384671d9a4aa42cb89fd1e0e185c00780950156017406b803b024e000c02f807f1c0e02540b39059007648ac3cc8f0d1c2624642a78551096a1c3c07b80f90c9203b4219407f8c2e1224933846701c20e6c29b85350e5a3ddc4968649022e176a02fc46707fa3b34055800f012a035c093803b13fa3c1c02f807f030241640b388d3107e294a03fc4670c2e122493389fd1e0e003c05581a107361e4c29b872d13764c24496405f80b211f4093803b08ce185c244926713fa025403f905902ce48ac3c98ec7103e3b4c13587e70cee17642f1843509ba017c219839b0da203dc38391c480ff119c30b848924ce27f478380ab03420e6c3c9872d2456052c4964003800e119c76680ab001e025402e80d70c2e122493389fd1e0e1b0c0a080e511a601fc3fc8e7f1c82370c73e8481000501fe00789fd08ce02ac2448f070c2e499c0a081231d9a025406b807f1bd61e4c08a41238732382208ac10701350396003848908ce3c1c30b80ab001e025402e926702820e6c39685171d9a035c09389fd006a02c403f80e50f321c2470940e59e1a384c1cc84672552165c834803b08ce185c4b186490b5a17dc87d8433058102c63c9922b22ba041c013407f80b211f405584891e0e119c30b92670282049c01d89fd1d8e207c769826b0fce19dc2ec85e3086a137402f843307361c1c29c90810d2e0364a5391ec80bf17e42fb85110c921314432405d800e119c9548597091227f47838617001e02ac9ce8c710356017482c805f11a6381c660847d24a9017e82c803524561e4c02f8e131232088c6ff88d91d39017e76380591f7e02b4663405d88ce185c24492671e0e247c12e81ed12c625ec17084c50bee17d416880b10dea1442003c05d1f0a2ac44cf84510b3e27f4244800f012a02ac00382eb05ca0c8434c805f02fe16340728a150076049ca5183c701ea13ec03f81672872050c60840e5853a12ea02fc2e70156471c5ff92d3029605a402f8c010abe245460c405f853a546c4ca82bd24aa11f463a400780ba3e14558899f0b3e11145ce80ab000e017c50a803b024e124c279820d13ea173c92c86a9116e1cf4532405f815601740038f851562267c22984510b3e11145ce84890162017c277858b0a261cf437686a90bc63c42058c12302521cd414290ba80bf3e14558899f08a6167c222848902fe3aa4532870d0e7a017ca0b81ac800f3e14558899f08a611442cf8445091203840b98007142a00ec093849301ca08040f282fb07fa0d6a003c4890b3e2ac4228817301c23e144cf8453088a27f4a8d8ea90e1a001c02f86050bd6178c39a806d035a3c6c39e88a5008e06c4532813b01e9017e37885f51815017608a812513fa003c04a805d05ca0b9c189831d0d321a9460083f70e66157c3a3805f20b2059c0c28dff17e20d1c637405f81560c8418e818705ce0bac2448bff0292052c22f809b0cf21e4c1358ec71da6306202ec115024a27f4244800f012a02ac058818120b2059c02e80d7061e3b344da89b90b2e114c46981bd03190176007809513fa0454058816720b202ac0c081250e620ff402e8e011c4a0ddc52a8a5312560fac716405d93fa045400780b120b20494360809b0f263b1c24480ab00ba234c8d48e0680bb1cc4093803b012a059c28384f3041a4e3c182948d0866017c02e93a501ee0cbc26290230d521cfc7d240b1822a0494244800f012a02ac07080b106ca035c70394511d9a114c70686c10a0a1e4c7638ed3235209ac0b494750cf10d960078125022a02c47068115024a003c09380b11c0e0ef426583650f250ef609380e1015608349c79405291a007c02e8a2c816327f42448095015602c48fe8e0124561e4c3cc8f0d077a035c7668e1708a63efc6628cf50aae33ca1dec1271c2e0d9631181a0816327f404a80ab0d8202c413483bd01ae0d944f043bd824e02c401a86c101321e4c4fe86230342384c70a82239bf637744788e1a83431224933881f1d8e11f402c8ed304d619dc2ec85e3086a088c26e84d70f2102c601a86c101321e4c4fe8489012a02ac27981a101ae3b34058845324ce088c1f941a181c21224093820d271e5014a46805f00ba0ef495481a108a6219c51543bd89e60834a4680e1024e50148fc90bd0912126c1fc4003845a000a08ac125001e045460880ab238e3004352869905ce0b944fe8489012a051c39583bd045245743c98ec709c6145406b830f1d9a165c22981bc8a2b049c0a1850689c702ac64a8c84822b003c0928515091202ac08a818111a638341b980950156381c2b680d709c6065c17f89c326ce2dfc44b85fb139d15b68d487a10f2a48043738dda8a2b27f424480950156145406b830f1d9a165c08a8453030206f40c68e2506ee27120dec0350a961e4c3cc8ec71e1a15b42bd8947037a33a22bdc9cb1d2915b67df81bd198914564fe84890a29152e01a92bb12a5145609380ab022a050c28391d12456))) (q (q (ReplayFast.packedGroup 6 0x4411092830f421edc3ca802d255a14940b5812d04ee07a416881490452187434694f9071a4072168c05f25061e843ca802d025e00440b585250f6e08849568277025a02548128b451146534a0f4cde9029a07a409a835d0d1a434c7194277805a09dc0a694c303d204d4a7d8e3684ef434c73a4221a5061e843ca8fcd245605340838de8802304bc096805f009e037404a8011250614943d087a90f2a205411084031f9a48ac4588f0b045205343048e0108ce19342d6838b088237ec94090728443017c00890d3025e08846fc802d025a434c95692830f421e5413b87b70a4a05ac0a6891103d204d4723835d289e0b0622c92c684ef00dc73a89711d0d088602f801125061e843db8795005a4ab4292816b21a604bc0968221006e39d409a81e906ba1a347214221a5061e843ca90d3025a00b404a88a31bf2142c0f492c7080208a46ed845929f1004602f80dd025e434c11087931d8e120c7e1879b10f637fc0a6812d012a02ac46984030022378411b882d1c2a4a040b38e1d0a3e078c42f89511c49004602f80dd025e08843c98ec709063e44135802d0482402c85a835d08b2182496380111c3908862d38dfe825f09dc16c805f01ba120c09787931d8e3e4413592830f3a04b48698e0b1852309470e840329b60b44121851f1162182470a82211c4a1214770801f08ce24fc257842484ef017c06e812f0f263b1c94190c71be104be16c827700be00b4a6280dd025e3f3491582291c3a308c0a5829d057a100c096802d009e4a0c78587a10c12182c40a91d12926303413d8467127e16b439a934b182d04be869805f005a04b4097427784ee017c01694c521a638240db8dee84ef025405580d70b42058c24f879e83d308dc0a694d283c716d40f1416f8a321a2a02fccc702de063401a805f01ba330c6649281198a333428c859904ee32f495688d903d2187412c8cbf189a32ea13bc0ab00be330c9408cc5199a166428c818d006a4ab446c825904fa32fa0b7ccc701ba017c0c6816f2502330a0b7c60b0c52104c241899d006a02440558cc5053e4ab43ce8259245609f4a3b405f831a331c06e805f0c1602ac0b7841300b2120c04889a704b209f4a718cbf198a08f4a1f829e80bf017c664416f8826017c4ce80dc80bf05bc0c687a110961e5402f922b04ee538c40d4277a456052c06e865501563de413b81db039909de0db8cdc80bf05bc06e818d0f421e5402f8277198d017ea71805e84ef212c23384050906024405581cd04ba331466685190b3217c413e881a839b33146668557197d06368698cc082df331c86980dd1dae265476b8cbd1726119c02c8483235202bc056816912ea063206ec00f01ba3884160800f1c4e168423294e302de058c3cf825911be1c9c394816302d623d41148e2b187630dc11d90711a4a37942e194cc82df05bc0dcd4e304b105be240816b24aa053470141138e52237a06ec1b904b20b0400790d303720b84089826d06b6100c240802d0a7630d40488e2b1872379417585b51f0608ec3cd87930f2e12dc25c88f510c21f0c2e0816f02da183c306887110621f4406e81cd04ee1dec0f8825f066e00121adc00f21a60b84089826d080614ec71582eb0f261e642e08f0d0c1231341a3d2412a6e38ba175c0ab036e48ac6fa827d2481044e0dc825905d6121416082e1005a003c05583470a3238bc2cc88d90226380a1a3c485072e30dc6f28e2f11e2262c70142eb850a0b0417090d3001e0d1c13680ab05d61104023829d11c50d1e1368de50156443c175c82d1be90b860078e2683730b04007802d009e06e471342d1805a53143cb878f0f263b1c23e845b079a508a160c00f19950a264b4807115a50a160078e1884db000c70742239e6a376a076c45d01d908463348de8811b0354108808d225a48c210fc16903cb14cc9b841e38c1608f477741bd88c641aa0c6c26b0cae303449f818d1ec906b6306860f23f5068633f90a6831b1a4c350836f0961061620188b082ff54e46ff414f8906182c4df92548293013c4478ef4828716b4a304141a9523b5a09dc51711664a72094c681056e1cec84c412583e208b4914865b056503de27584b2801f434c001c003263a003c07b8125012a02ac09480d71d9e383400781250252000c07b80ab012a035c66092c31c1200b40278e0b0372096400781250252000c07b80ab012a035c0a08cc08253000c0928c110229049607b8003001e0254055813b0252049406b8ecf258633240a191d124561e4c76389471c49050e055809501ae3b3c70f8e2501c233246f98e2d020e3c0c47a8e0102d2055c099413b891e0e5c7c2887f053a0af41ed84bc8253000c00780f7012a02ac09280d7258604a42a5879b0f261e6443d8ec71e1a04ec4a382591be238747148235029e147c342871321b63f54504413b84b233148588cc68253000c07b80ab001e025409280d7258618a4094813b028237c4714862114210506240862120421b04456413b9c3a270411a823b0d82139471b4129800603dc055800f012a049406b92c3197a33146638ccd046a1a143898f0323aa32fc27289e8824b000c14e82bd022b123c1cb88070bd243643fe801d002a23a41448f691f82408c95485cd0dda13fc2fe86cf01f503de90f800281db47f47008cb91c59039600b80fa80ff016423e80350806) (ReplayFast.packedGroup 6 0x2b471341419fde061a097c0010826000c07f80dd08ce10a40c581131e0e1874093803b22d203840c380fb025e052c25a85ad2456050432487990e1e3c3471393751c41062e17e935523c22f2a0c3c0f505fa44da089c0ff1e0e03746f88dd7022637bc312819b12ea1f240a589148227000406e8dd701fe3c1c6f8803501564ab412c83e1022504be07a833101f5037601e80ff0002104c00180ab024e037207fc0ff030e1b0450980ff030e08ec0978dd6830f04bc6f9412982d204a2097c10701ff03fc000812f04e245743cd87930fba3b1c77a804d1e7e079c15a86831e7e079c3258e2c825f37cc07f8001030e375c2da860b025d061e07f8001041a45743cd8df726ce21ec4cb412fa2ba1e6c8ee8df681ff0004209800301fe041c6fa40ff8002104c00180ff1bea38ac6f288370f323c343c98ec70f36200c2098003186e30ec093890d271e0834142801d003e3b4c8d4940504d605a49b38e03025e389c5ce8129209a09641ae814d0ac638ba097c413000625d41a38e208253167c082c48703c903fe0008413000603fc2da8e2a81ff03fc0008413000630d4093803b1bea38ac61c932b03fe3afc3cd8793096a00240c587c31d8e207c00282ed0d7a03ec0708259015a389c8d1859f27460a142868e2108fa1374a6d84b7035a10d207fc12700760004209800303ce4eec6fa8e2b050a4cac0ff8105054e1e6c25a826b1e7e10cc43d801f01f649bc71786091252006c7014001a1a600dc07f8f3f009a03b4000806f1dea1e843d3879510ea1f74443812f02523c1c706412984e2120c32582350d02480492987ef03964cb40fb9341025104be0008e0a81ff03fc7068467000241ac70540ff83ce03b43258dea81db003c02fd0d31c1d000601b856b0002434c70690d3024e00ec00780ab01da376c02f822281db434c1368271020e25e499593bb0f36079c70887dd0d060ad206ecf3500bf07a4470843280030044000803680af4eec2fb92fa800308d4314803b21a609b46078c1300ae192c2be89772402026c0f385ad0002376c7d98ef5070e37e201bd0d31bd5004606e805f005a03fc869818712ee004412c94e303b602ac04a818701ae00dc02f80dd01da182c86980ff005a19546fb87390cfe04bc1b58743141e479449041db83b6061e00881b9030e0044055827d04b1061e02f80dd01da182c8698011005a120c0558187042208f48778fcd0cfe1e6c3ce887b04423a3c6ea8c93105a078c74e89931cad0886048829f1c21084607690d301ba37fc7028df923ca1f3a0c3cdfd01da017c06e823d1f9a1e6c43d94791c4504be360892b1f6103b607f80371be6004412c80ff29c6387ca71812f01fe017c06e848304ae47f491592550f261e640b48ec71e1a3e4413580ed01fe38920a4c157290e4664122818706522342097d0d31c1a03fe86980fe822737a44788df681ff03fc089812f29c600dc15e805f005a05242cb8df703b630146f7851911b208420edc0371be10526055809501ae04bca718467006e017c06e92f91bda37c422080130caa02ac6018def22fe052c0a989e2822704bc055827d022503de26280f6822704bc07094e308ce017c01680dd09063034089893f04d63e443d08795012e052c8938f64825f004412c40ff8022096401b805f005a037424180ff013221843cc826b1e1a195ca71812f1bd2398472f85571bed04bea718113848e044a07fc05f005a037424180ff012e1e4c7638f9104d6195c09790ed299d04bea7182290227119ca8040ff81fe052c06e8655015609f40ed40ff81fe538c6fc8153046e390a07fc0dd0c3a119c32a80ab01c2011c63881e8806f004402f802d01ba1954055829d218e1e843ca80ff025e00dc86980e11f9a025c99582310296076c1108e3a806f431c3d087950156434c01b85a109a2044c6df823129a6052c8559002806f0a740168655012e4cac01b86671b6904be027802d04c204bc8698dc8825f431c3d08795009e00b4130809521a631f463d8fcd045204b473b40ff80be037486387a10f2a013c01682611f9a4cac118814901fe3804498822918b63164096d33b0dd503fe06e805f025a052486387a10f2a3f34114922b02961e9c443829d0caa02ac009812f04ee076c3e680ff040625fc3be427781c20a74110c04703d33cd40c784bf02d700a40ef829a8293017c06e90c70f421e547e6823104524cac09680110292157c5f78db3025e1a346e0838d1dc1052606e805f002204b486387a10f2a3f34114932b0f52013c0168261053a120c32a8091015605246dd8bf317ea4d9c0c7846d22b2373c304829e8293037402f8011025a431c3d0879526563b1c14e86550156004c09786671b6e4a04058412fa18e1e843ca932b1f9a100c3d188230f4e221c40a804f005a09841388483012211047ec84df07164b342de85a4825b017c06e90c70f421e54027802d04c2004432a80ab025e37fc096932b053a05246e986671b710526915814b26560a7449881db1ca904b602f801101ba431c3d08795025e37fc027802d04c2434c0968e8d1b8e31e463b853b0cd104be11894d322ba054c096d0d31b8e538c742401180be00b406e812f025a37fc00890c71d92530a008c12d002237c2096c011025e017c01692830f421e544c18221025a3804a6190d31cc504b606e805f025e)) (q (ReplayFast.packedGroup 6 0x349c30581010d02176498881951a7901860e180010122100c07f814f0906182c08080611a5a14643f988871bee19fc9554061838603fc0a78101180201840ed406986320c9403486e280d701ac2f6820281ff076c0e1800f000234542ec8485086e13749888403009e000404884830c1603fc6968519053e112c3d4885725fa198438f857481ff182c2ec820300d60054242925d26220e5c00090c70d0223e43d085170a3e146443a8bb71a06419407f8dfe83b7070c007800103d2076c2ec81e51956329464f84830c161a04138866511121ea476b41e583d2076c2ec81c3001e07940008d47020234a20f2c1e903b6176423e86a7104a1ea40f28ed304e2053a0f4c0011cb6070c869800f015635046518d271a7206644468ef51a3a147c28c87a119fe34f443a859f29b2035c2528c4d1a69076e0008e5b03b607dc4398001193e003c65581c30d02182c93781f50b5a07fa0edc0011cb6070c01882070f16204c0f485ad0c02079c0ed844100ed076e40981e9001e00046a38d491a5219fc0ed4207801e3b1c10384410386003c00080ab042234c46aa868501ae28220f4c031000207a20fac1c3001e00040fa81f710e507a608981e91a51084676390c703c9081e0008d47218e34a20edc60b10261f5c13881db00221d6415c41ff800232740fb88730386000464f800f195653645bf8ca083ef00040078cab29ba327a0faccab28c232b20f4c00f000200c40898d471a92431c7c9946083cb0004683414f801e053a0edc0010062076c20b81e3888234320edd0c70f4e21543d0887511f214640188001082a150429e863f27a60aac3bb8d511a92121c2cf89048397146424284830e7211bc2cc85d9077615d2030c0ab00c1070e00080b31a2506b64c48f6d130902ce007800101663c1c68841a1a006172c87f41958002350c65187390021061e2b587390b321a0c58540b3830e053c059853b00022e945d48d0704e2065433482591192345a0cac0b30002061c0a78d170002342468385190ad6120c341873907d60ff43ba88bb1172212c7638833106a431c0b7857508de326c0b4837709ba462c65c8d0d029610ac9b791011651062e34192e2830f00042cc8d1682d705ac1128a5f032a257c14d416b86da086c0b5414f800234520a0c923022502ce000800f1a2a119c49f82470c3a303436394a5090600040a08519029e24dc112826b004606540c38ba91a2e2534a1e87390b3234340b48579266a02ca0c3c0011a2e09642cc88c8829f091c60694a508ce24fc30e827b0d8e14ec000870302521cbc1b183a517523ddc39a925a82833c1c097c0011a2104a638183670e5d047e30581a081cb100c8d780e4822f07d444641138882106207fc0e102ae48d426a40ed8f421e340278483015e499403a8273254d039611c943481bb12341cb94408057112428b93870cd50046027827123fd000601580011e0e0042015c02b00024e8c00840ad81363b0c92940618b3e121c1cb806101ae127a015c02b0002004404a80ab01ae3e1202bc06108a241aa015c001005602ac008829d097641ac6118cc5037a11440308e09105a384a015c0ad00ae0374305802b21a6120c000825929b63302015c0010022167c24385331f8e05cc02b8483037a127422980ff005603b404b80e50f26466c4ab859480570a744ca802b006a00cc66880e12a22090410390b520120bec20740ff82a62012076c05900ae000400884830caa04a48b140e58002330a06ec001199102b600080110b3e037402b84830156039441680ad23a249540b48e17297241aa072d0d31c1a037605690d300ae182c24180dd01ca015c1cc802d0e121e4c3cd888710f6434c00080110b3e03b47089461130e19fc2d68b7f029e3902076c24300ae120c7638f91103e000400884870c1600b40278091080a4fac928851f09ba516421a8db50cbe08ec7d8853f15d9037602b8483005a1c243c98ec71f220e6440f879b110e21ec00080110b3e121c305804f012203b407f840527d6494428f84dd01ba36fa07fc0010022167c02b8e11272e19fc0a78e7281db015c241860b01cb536c12c40ad800200442cf848700ae120c32a80ab0a665444056925502d24b4c8b8859081bb25cc87740ada92214cc07090d30296054c8938df9015a20b46fd4057801e015a058c207127102b624384ed0b3e47cc5c240618b3e121c2768b85282213b421e806080af000466580ed00ae00040088c3700ff466c0358487072e13b42cf927f08a22e142c583e500c3510439a940c80af015c511828480af00040088f07050a37d4715844100fe08d4484400387c20e62000d39d024e00ec06e80ff0002104c00184671e0e015c03084d10c4a4ce40c580e480c30004209800301fe037402b80b11e0e02b430e8467006a02540558061096a06dc3cb8799102e3c3420e85ad04b61924128870f1c2637ec70a815326e9018602b8467024e00ec030818b2935018630e812704a20f843278c170e42045c1d292a10449015e783861d08ce049c01d806100ae462c7709281051e224c12d86490e021bbc27c81c301f502c66f680ad80b203fc0008413000602ac7838113023e18941f080b11d8e3b5c056411f822603fc78380590852119c093803b01ba00042098003012a062c09781410046005c1719339045202c408f8ec7015b) (q (ReplayFast.packedGroup 6 0x106c30040af823654ca036c04102aa067405440618a621c141cd403f88d254aa017c73915a5001e0038469015e03ac017906b1c4900be07580b3015e01b4030803f000e00bc0768cbb1bc2431c08084870b3e1e842ec88752622038ca308ddd0b5a2414759844112cd03b601780eb016601b4030803f033208bc663848701c651c44398ec7106a19148d285d31d4d00be07580b300da018401f800708d212ec6028df11bae038c316802f059a37aa017c59f090e00fc65e802f009e01843058483080616d44c8887310ee494440b84ed022637b2075c0b3015e01b4030803f000e146407585ad1d6603b40828dd70b6a37aa082c4830122259c8dc88f9197503b605980af00da018401f80ec81d702cc057806d00c200fc07580ed999237cc6f1804f03e207ec1e486831c5903ae030860b0a3215ac059806d090600fc007809101c61c4c39c85990cfe5184439883527d646243228663080606b46f58ded0bb210ea071cdf71bce066466640b3a9fa001a057c0b3000e14ec0578df7014f034c05340af81663c1c0038061007e038c0698df10b3202bc4ad40e38a76029e968845908d2094c07183110c9e029c53084e6816702cc14e800f000e11a429d80ab04a648fc30e836902b6193c2e381290e5e089434d81a7004600640b540e386d2171c12984690c3a193c1888129044902ce0308271090609640598377228e1e843d2881510ae05bc14e8f07007e003c00384690a7602ac129861d06d2193c06e8ccd0b5a001c8bc8e110062044c70d40dd8c3a11a424286d7087213ac21240b3853a3c1c003917900da018401f800f08d214ec0558de11c16331c46584411c2a121436b843904a6187477084eb0c9e1c0429c40af997a37c44768df680db001c2348feb02aa001c94780ab0ba2018401f800f0a7609641ea851f015e010e1ea818f08d23fac125928f2956010c28e8731060a01b4806915929d63f840e080eb0536077c0d8406d80da40a2057cc151726301447c8c3280db189c17784c501c6447c983811109d601b4191905514bd018601f800f000e11a40558ccb009e01841368403015e37949478df50a3a380c0598e2b09b61c6c1258feb02aa09648358e2703020ddc7858aa30c1253e2059c00f000e02bc6f280b184ca210c1ea40af801e001c05794fd1be902be007806104da00fc66581f1000e093c701822b015e38ac2da871b13ba38ba057c00f000e093c701822b00c209b401f8ccb03e200c423482530c3a0d84783825b04b20b8c71385ad0ff606243de81a880c3003c003804500c23b9c6fa4061801e001c0228469084212d421185ad186e30ec8bc8fdb21aa38ac6f2822f0c5a389c2c98e2e807f003c00392f5007e01841298e2a80c3001c01f90950296491c97a800f07da3114a9a8007066a001c1298e251c5a1a0c39c859919720fa43ba403f800e40c401f85ad1d66018420184051c0d0186003803f0b5a3acc923800f0122018424180af1c1616d4a828de0815f16b4759924725ea08a4305918910e651c44248519212a052c06884691c2216d46f383ed263237dc9f3817e80c3001c01f85ad1d66003c13685b52a0a379201fc007248e40c40078007212a052c97a822900c200fc2028e150b6e386a030d09502964bd41148e271c5e161434283ed1be900fe00392f504520244241860b007e14648c4950d10e651841f68df6807f120c00392f50452034423480911c520fb43898df123ea147c9908258800f018400380b3001e00046898ba51a2a2ea46858463007e481c49e90d50b5a12d468b946110f23c344f9862d1a210186003800100c23444a8d80070002468c68680b3001e34546898d07022e001c000859f090e2e94007853302e6167ca88812711d6468c01d820124b20c5c4ae40618a32120420180070166003c00080911a26345430585c10fea21cc44080611a0e09c4046c11f1a2d018604681431a2d001e0e1814f0c16120c06e800700c203fc027800121a60a744b6853b012234445d48ba3174e342c1638519053e100c3fa87a9015e3f0c135827502d205b422e84a31a1203940768d050162078a06ec00f000234540e1860b000e03fc02780010282100c6888f0b04b1001e03080ff0002434c14e896d038602cc243859f20d6114408286f10dda053c0a0800703b613b47b8941101b9050686980011a15001e24184870a760244018844125921e2c40992650226105c0f385ad0c0217643538007104205a40cf8a650a8214f490c8b4a820b01842cf906b1f92114424380ff0002434c14e896d001e06540f2807f020a27240f485ad1a82351c0188441028104162cf8179020907a600790d300c2000414e896d03ca01fc243859f20d611440ca8fc9139216b410f848301fe070c86980011f861e8443a94611a860a046a441e5890e167c8358451032a02ac0f281db09da1de47b841e5829e096420281c30c16120c2b580ff21a60004048851f05ae1fc468582c71a2e1e3441088130882116c33f8fd9082e0d145aa41db800234320e5c00f1a29065627785b90ce103fe0008c9a80c3076c24281c3001e000405580611956327c30582710d0203fc654859f233613b406b804d093e4e1c8ff40ff8002434c65184030386003c655860b0906024428c844b0fe6215c44381cb195901860ed81c321a6003c00080611a82) (ReplayFast.packedGroup 6 0x172c0f641f596b2159440941e982ae03e20f2c46302d5078e387804e80030004a2d41df80021fa20edc0010985072e0008f2a838b00045ed41c3800233da0e0c00117b106c60008278835f00046b741ad80022f3a0d4c0011ab5069e0008d5c833b00046ac41998002357a0cac00117a106160008bd282ff00046bc4179800235da0b9c001195d05b60008d7282d700046b34165800235c20b0c0011b11056e0008d86829f00046b241438002364a0a0c0011afd04be0008d94825700046c24129800235b208cc0011b21045e0008d9c822300046c0410580023632081c0011ad104060008d9681ff00046b040f5800235ea075c001171103960008be081c700045e240d580022f8a068c00117ad031e0008bcc816300045e340ad80022f7a055c00117b9029e0008bc08143007400a80f48123172c0e2408d803e44ba03fc93b252901b6526874d1495013e11a80ac802300046b14007800e004402780011b0631a4391942c809f4e74008c001000e336c6588011008b033c187401180021954658800719b6033c245859f24ee33b46788739002233bc33f80011962033c51740118002001c66d8cb10022007c88b40118002001c66d8ee91961001e6628011000e01143698001008a00f4340860b2a0a33e410685d11b1e00d48ae8fb10f3621ec10985ad1f66113a022c681008a013c7f8828d1bbe016c24580cd00b23fc413594c70d02182c704926f10fa1e743ef8837056a2ecc5da916c80b3118c250404f80021a043058d7d19f24cac3cd887b042649bc2d692071b1d0116000829d018e31146c58045188a034408c404580020fac6cd4011802200de0008d6a8023331400880cd20563fc490b86d304d63224645867b1c9e00e46a68f1703ce022c084812a8057033418740118d06004490b8ea2802300043418d9a801f0cbc2698a8a800f00041148007001e4bd467c8235045a45846cc400f8452485c97a902b1fe23ae416a800f0abe08d4645830c801f08a497a8eb905aa3fc48158d4d176a08cc1868d36800f00040038cef1962122c0839507194d001e0008cb1045208d41178ca71fe6334a000c00f000e013c0008cc4801f0004003800f005600dc008952d1d4100ae015803708d2000400880a7000e066402c806d1c9a390c6288c53008a18b486a406d80b2000400385d11c11016601580a7020217640008011000e01649888e1c80b3016400080071c250166053802b0062431c3d188230f1e1e8440a8011000e116c7ec84410206105c20c85b31081013e01b80010022001c9238e1c806f03ac000d3a3002200046888fe5006e00444cc8cc6806f00ac0278271014e004401b8dff0d02431c3d387dd035e0044714404f801e004471340378022003c7138b8302ca11cc0158011014e182c34090c7020206643d085d918ae315443a8815231e168472290710062242c31b402b806e02cc0154037806e00440974037a74600ae008800f000e00040158e6f1a9e00dc750402b800e000406a8d2b0056351400380010022352c5d9807e8057001c000802b1a3e013c65380111a96167c24380a7166a06f42288d3b08822492015c0070002013c65380111a96167c24380a70c16120c04882410ba22cd469d845308063ccc1358f910f421e9c02c87f5110e351498884ed0bb200aa027c00700020044a8d8d4a806f034c7c2401181c602c4071808d08d2028401b804f0ad6029c00380ab0c161a04008873901ca100c47c8f0b0a2e01b46e840e581c6434c0038e0881c702cc046c14f011a00de01b8141006e028400780070002038c6a7897525020a046a340e3814e100c050804f0c163c2c01b80070002343c01b80a10002538c4ba92810502340201bd4fd006e03544ba80a126261ea4082851729fa003c0718df481ab53f40038dee8143035407280a7001e434ca7e80a102c2538c84a8cdf196a335c30584031e164a0466c40a181aa53f4234804101ca15ac053800f000e02ac4cd8e6f19b63b04a4f80a11e4a182c1148e651b7a37a4a10887328f237da06ac0e5000e000406a8d2b273a329a06ac0e50002326c00090b701aa341a072d0d301ca00040e5808d81d625d4053800104e246943d388870119039624080a7000e024407f81110166045c84a80d102be42f405882591bfa377c3058525209e0392088c0b3022209c4053868101fe0ddc240800719ca4bd406893050452079c8e74111801e001c744899919cd03fe234800729c64c840688cc481c70614053c0ff0222038c9ca80a7022f001c66240a7814e02c6003800f1c41029e08880e3000e02c40538dee816302c4465829d0156001c32a811101c611a4129861d247e308c8bc8f0704b6382432785bf0b8e1104709894d01b9044600380ff1c3d04160b0879e81ff02cc071c00101c6344a075c00701d5038e00380e301d7000468740e3a9c6038c2d093b71e0e0004869928101fe34446868d0b00b2251a071cf07029e038c0008d071a12344468b80b1045609c400380011a1e120c23383eb0d0618748e68ec506ee54bc68640e3800e00043128d0e8163038c07580b101d6092c5c580071c3d03b62428396816705840cd40598f46208c02c847d088210c47ec85d909ba00c43d087a3102a1e3c8af8077023602ca075d38b0002344a071c0011a0a378c00385d51bbd02ce28681e7096a))))) (q (q (q (ReplayFast.packedGroup 6 0x22ac00e8015003e0134031835d20a6430c3518741197e061c83c40498c4605cc14a8029198e33341df8cc50066032c64d80cf197a041c075809b0f323c3466487130f3621ec86884490aa612d43c987b517262e3c0b4817d02ee096409a813906ba3f4c8228fe90e3a006439a80d88067188c0b982950052331c66683bf198a122c7d080c3002a007c0b48177044e414c12c834b05160d741148cc9197a00cc64d8469027d00ce28f8173236a2e4c5c780eb026a1eec3dc887b10061e6486d86a3122e16b465f80bd197500a60b982950c46122c2b580291f42030c0c0801f00c649c4a8983f9044e414c0c18cc108d211941b3822919360c0c662402982e6032c64d8029031e32ec019801f20b6033c65e856b0916012412c8525016a332495d87931066201c66184791142165c4ed8cc1258e063205ac295091602d2024c2050092331205ac467117e1f9a024c1730196326c0678cbd020e00a40c78cbb006602643c988330a32007c82d8169100e2044661873708f215e42cc8ccc805305cc0658c9b0ad60a54311822720a602d482d9271021e00a4024820524963314a89840d1982051c664404982d2089c1ae81730196326c0678cbd0ad609640c185250212011c0248cbb198206dc3c987b5026a3de40a68cbf04a2006c93e8cc9096a3e0a05ac62302e60a5411380b503120db41b18566831305cc3118295044e0d740658c9b019e32f40838189040a0d9c6628cbf02a61ec4666418982e6032c64d848b0312544c20683f919823324232818d828e33120c4cb93171e05cc0318065065e005400e8623052a089c829870b20aa061e1d0923483030a547d080c3003e018c938924b0305051e0b980cf197a06dc3cc8f0d0f3621ec0838179199614ec66681cd21b63f7c48340d19e0e332466680d1028d013e0bc817309162e4c5c781811992182c66681470cfe261c8da804f1f5e32ec65e8cbf050609540dd418182f245940b940e38e8a05f4071417982f206f408f839282f305cc0678cbd198206dc3cc8f0d0f3621ec0838ccd0d0651c4664846720d6119c66686550a7605cc2458cc70bbe073439c81ee823f05cc0658c9b023e05e4662411f999a047c6608173019e32f40658c9b198e11fc39c8463020e1a04305817309162e4c5c785d1197648043cd887b110e18e433185ad0bb2107c30a84d9098e14ac1e8411f82e6033c65e80cb1936041c3408cc708fe182c2018035106e3ec43cd879310f6221c7c3918d04b232ec6668715023e498c65f4179999a051e6638147197a041c28c847f011e1c4c8fa84030319051e28c853b0c16023c0b9848b019e333433f87390b32220c00f806719864ddc4249537039a52541cc4121a33a330a075c14b00fa0e62027c60b02e6013c03e948125ce052c1ae8fed197d013e3898399009d03468358ccd08c6330401a93a3198a05cc33f90ef197e034428f92e704b103469d18cc50e2605cc8ce808f02e6330c9f588731f0a494c0678cbc815b122c93b849b0bbd02ae83781b6814f0114835846508ce029c02281bd0d4a1a647c280ab18021cac0a3931d02f252d407581ad01a206540568713024105e60a3846705d20b9c89781c4828f01140de8f850156114405384870d4a0c743a285c508d2035c22994a081570a7406782bd0359029e022859f0056029a022c0a7296a051c05590d318020af402281ac8157051c055848b205e4b1c801849d08a6118c61b817919223224a3d826b030e325a0bccba5182208d4047840322ba1e4c61393ed183d02ae056829d063a0c7c14d80ab0382051c352874b0e721a0c5b6859901a20b04a3d4147863a1a943a590d3184e30fc2d086a50d320c7c18e8313064212ec60f8c3718221ce4341814716760fac60494ad0e564f1c3898b7a82bf071c17a4137891604dc0b641518d0652f209bc4870b32122c094412f88f211fc734412b87c6028a071c3e3018501b60368a4e81bb2b4c567874d15a1034e05480cb091611d425040a981523c1c09440a981660544054816501a6165c1a040d38ad6034c427810281a70d8436d81730062099c0a789450c2e146423a84410f5902a605480d329fd02a61b082670c3a094c234864f06d216b405980a90a7604dc91f812f002219541718189025607c477d844101c6040c02b80dc8257094c09580fe82ab110410140a984ce00dc12981370c3a0044234865512c20604479864f03d60064054855b025205b434185708257063c09541518baa00da09bc2670022094c095818f029e08ac07f412f84a64bd40b9412b88d20b8a059d0d302d5010e28f84190d9a04dc409403fa1a6010c059812b02e605aca7e80110d0200fc07f824f0bc207c42da814f096a435c17b403f807e010e02194fd0021010e34080b30086093c0978155045e053c38d82590a3e054430f816a82ab06740bf817902a2147c183412f8086100c34084690256182c07f8b9924de21cc0b982590882502c08188a90251010e059853b025619540718042816702cc01b412ba1a6311484a815502be100c10d8211248e4bd41149031025611fc28c8011029e096404993e6825704ac0978dff033211ec9f2415f8436084484a903102be0554103421b80de266400342118caa0fb2103c10502b606a40a0840508f6500a101c0550d9908061e0927883ff1b244c041f7849a) (ReplayFast.packedGroup 6 0x258c324825d0b5a0584089815a802f00cc008816d0002001400581af0066035c7668453002e00840598685141a040a019d0d302d6002c0e18021105a00a60008005014e0454081401780020014244926721a6029c035931d022a17a403486731ed2057c3a38f1b01e1002e0b6824f013e53f400880010e2653f41fe80a90a761cc4342905d029d000601b803313fa002c00b802102ca032401994e321a64a04963819b08ae11640a5901d012e1c3c3cd879310f6207c0148163000100a6305863d289616b40a180d10201000611494f90001005e314803709a21684232803b024e4fec99c86ed005200fc10692810336005c0b1914301f500fe093803b1e7e459ca8b801f02c613dc29480bc805318a42688465090e07242ac859a801700dc232906b006e434c014816b273a42dc0d7800b2a5100a601085a10066434c0d7928101ea00a2019c1c3015206bc0e1803f13fa0592009d21f091202a430b92d1058a12144b7400b8912059422c84570152070c0088107025212643c2816d0e523db4019814e80130a945604005801605b40b28005004206340e1802d0cfe43bc004814f01fe5164008400b82ca00140c681c3130e06340e180090016008400982bd1c5237dc06a882d00ae0402009c00b0026167c08b401381b2045a004c165000a182c0c681c3004200b47d182350d023ebc7d8879b0e2621ec3ee87c30c72004c91481f1056a09bc0728045034a00247d1879b0fba1a0491481f10f2e1e3c0168073067a3eec11a82b504de182c43d86390b621f0c8c68fb10e261c4438c87931f5e023c1f780f7101a146c41493eb0885011619983ef101a1f949b54013831a070c00281650d02182c7d7814f01fe00140b28681031a070c11a860b00423e8c3cd887b2795002e0b280050c1606340e18021005a023c28c847f00263e8c11a86811f621e6c3c9879d0e321c4443d888727d6462414f8639285e102400584070b5a01142dd80c7009602c2022cfa30f361f0c11a8fa7008a446207bc02d1f4e48a40f8878900e60ad4404833d04de0fba009c165031a070c0028013016501163c488270885004e00887cf23ca05b2002c1950a3215ac0d78021031a070c016853b08ce011409b8199000a128406b816b00260e5c49f870f21f20e640e5814906d603dc12e948e800b06340d781950a3215ac022819903860084242800501eb05ac009c82d020500160108165031a070c0d781950a3215ac0228199090a116409b846708fe00b40478109000a43fc32785ad0b96004c0ef87210e8603d40b68739020a0444089844103e904163418a2f09322db207ac141045a05fa009c46708b20014327870f21fe171c2d68485026e15ac0228519005a3f343cb8799102e3c342a8929f02a6004c0d4812d02b5004e08981a70aaa0582002c519033a121409b853b04523f343cc8f0d000a1134387855104a2072a002c7991e1a1e5c40b879b0f861f743ce87930a3200b42d685cb0c8e00142a8929f02a605ac3cb88170226069c5038160800b08a423f802d011e1ad408284030026044c14f84b70346061407a81110c221a3c0f8812504be1e1c9088004820b08a4047810502fe05049bb81f1024a0014128838302b5067622c813708ce00b40ce81ad04521ecc7e687970f32205c786854f0a9a054c38786490b5a10740d48a0702b506b622c802d21fe193c2d685cb0e1e15344268853102e1e7420e817f222605020cec459026e119c016819d21fe193c2d6870f0a9a213440b841d02d5067629d822904ba072c1fa4199826e070c01085c922de12d40cc844d21fe1c3c11482bf0a9906668b785c908ce400c250850301ae181c2fe82cb0dc2525a09bc597026e400a0cac1291e0e06ba0c6c165015200fc0d741898a3223620c3c73501f1060682983a3225d05e60bd867082e71a147d8416f862e0d3c0fc4147a7da38a209fc0cf1f0904e630d8120826b11fc0b7412189160e6a08fc61d07e1043e128938882130cb418d832706561a7c36e948d1452172c10a40eb90220a541288c6706f6414c00f905a81b3079459a40d18882075c84f9300819300b401040bd8fee12aa05ac6bf0e55027e05481ae813711045cc404f852a188c4ff88108093204429985870acd00ce1f583fd031500a62339521061e02a406b4021804205cc24592d102e6122c01090030052332c0b980cb193605e42d08cc4804300a466580211992047c0b9848b006633140279249193500ce66480291996008408f8048804300a466581730066033c0658cbd1936041c0688cc508ca11ac3048021198200d48ae879b10f63c1c66486811f621c3c2ce8ccd28f2058c65f40218052332c0b980330196326c0688cc50a4e122c01083a9199100860148ccb02e600cc0658c9b01a233140678cbd17262e3c04f80212856052c0f140338052332c0198c9b01a23314024d32902e500ce2348f2502e6032465e846909160eac0198259012600a46658cbf131e332495e8cc50a3e536443993eb024100ce234848b02ee3d34417821d018500a60b98623052a00a4663803308ce10343f3840b0a460dec82d8567003e094482940338066188c0b98029198e0efc66280cb1936033c65e810701d6026c3cc8f0d0f26207c3cd880310f60a54666848b17262e3c664871321a2111c22485510b2e4674661804920b6)) (q (ReplayFast.packedGroup 6 0x57c28c85990f5e236487c84b512aa077a044c08903ce057c057808f00ea00c42018115029e11040eb9087040608a43c6878b0b5a07b43ca8815028648ac864847b0a861fc4304825a821318744574089839a02bc03a815f006203c480185970292077c04489a10a2e23640a7408982be00c403a80af039a3c1c07890030b2e077c08b844100de042400080890a12140c378812f0c0216b42e591e1250a38fa08bc1190312045a0a4c11500de04240789003015e01d40af84410292053408d850908b6181c3c685ad06bd05260af844100de042407890031e0e07340578075014e0004044850309fa1bb409786010b5a16fc71f802706d627da097c6ed01e2400c27e850302be110403781091e0e119c05780a70bb217d484e822922ba1e4c40f92bf260204bc0a4408981e2029c30281f90c0e015c1948317064607842f385c701b647e4044414d81e2400c783846702be029c4d0872d0bc6053430385ad0b8e38fc8fc8026829b140c2fa87eb23e24f5c0f640af8196032203ac115037201d44fe814280eb057c22093a302c2149406580c9011e01d43ca8815033e48ac8ae838b02ca053411485ad189e077a03ac15f088201549d1816108f200c43c6882100ea02bc217421da4ea4d44061415fa1a6057a0d4c10101ea06a410e80c284bf097c54c876f152d097e3b4876515290976233861d0241095e07892d0832b065401041bb81e24b1a075c739165502b60dd858e806703ac4d0400b8066002a000c0ad0001038e0718000821300cc0844121824200020bcc17900010236046800084ab4e0c000425380663eda024c0490001013e027800081d703ac000418183020002126cff7000104be019812e81230244000400f801e0002125c0331edd091e01989b6848b1f140004243806624aa0dfc1bf000109064808000847f44bc000423d887e000211dc523000108e62ff8000846f0b4c000422b80661b02112c0330d89088e7ef8000804f00cc013422186fe000210fd153000102060198080843700cc5024215847e0002108d0790001082682d8000839f00cc0e742078066211a0fac9d3000107be5458000823b047400041eb80663b720f2c033170d078ea85800083bf00cc6f441cd806637da0e5d52700010726a908000838b476c00041c3a7ee00020e0d4c7000104f609e8000837b522400041bba30200020d7d295000106b68ce800083573e8400041a99e9a00020d3cf6b0001069691b8000833b3d7c000419b972a00020ccd217000106567bd8000831b49140004185a42600020bfd2e9000105f6992800082f700cc94c407d80fa00020bbc8bd000105d60198fe882e32044000416d91560002060c0c1000103160628000816f02dc000406580ca0002031c063000105ae24b800082cb00cc6f94163806639aa0b0c0331be1057e0198dea82b700cc737414f806637ba0a4c0331ce1050e0198df482830a64000413f851a000209cc295000104ce01983fc825b00cc1ff4129806609a2092c291000104660198e64822f00cc7334115806637b2088c03304290336066800080b7016c00041058066375a061c0c3000102fe05f80008207129c000410182ee000207fc17d000103de0bd8000817302e400040bb81760002065c0cb000103d624a800081e7124400040f189160002033c067000103963cd90cf0f2d036638993ed0e72269206bc67d0001035682f8000805300cc01440cf800201940ea84a6819300cc68340c780660c5c54640bd800222fc09580c28167414c00040b1800202e409940a9806634ca04fc0331bd6041c68540979c1a110470b407f80fe0002019c001019e122c7c284a108a60004067848b006609fc77280c3003e018c1ee822681130224000406b92660002034c31922f50166a81800080af239402b8b5f0eaa2d6a02bc74f0ec22d72025c7ff118a012c3b58763166d012e4628b390ee22dda022c379119900de17c81e88067000406788850002033c2458045006600dc1458001019e012c053848b0506015c18d86910d3a1b74a4680f31451015e1978ea912b9012e000848b00b10116000806302e202fa01fc00108ce14dc09c40378002033c245828702ea030a019ca19000100ae0a9802d060100a67188208802f00048ce8e16802727f470e80010022343c009813f1bdd004e000919d1c26167c60f8c23092e041c558845108a6119c0bc8e1f0056148c01090b303ae110489f8ddf03ce16b414b917c80235424000400b92260002002c2350a8d000e0f3811b0b5a12d49e44001800205b400187170e261c3c0d7814f08ce22bc000816d00061c4c0d78f070252434c0b580130016070c91587930806023c304861723120592001c0050002002c0e1853b0006005c0028127273a00a4094859f11d606bc00880290252167c00581c3016600d4002816d0002029c91582350d0a1e6c7d4887b0c16436c0b285ad0b6a4aa47c2899f13ea03fa014c00b038602cc01a816d0f56000200bc0b31e0e004c000816d0016070c91587991e1a3cec0944013800a002c0e180010a76000e00181ca800b05b4000800b0386434c0538021000a00b400b8f071d9e035c0d583990e121e64786801300523cec41681188027000400280171d9e002c0e18021005a029c78380d703561c243cb88170912185c933801308ce05b4869870f0e2e) (ReplayFast.packedGroup 6 0x4f47e6877f0f2e383c3c7817f210e381a09ec0cd0196434c6858d1502aa05fc68640a98106014416382b3164e1f643ca88151f9a344c685862f0831014615781650c662c9a021c26b03ce2d1c5918aa9078a020c163805116ae02a41c2810702ca027c0648d091a1e313431a90470a9209641ae804281530b1c04182b50fb21e5440a8fcd1a1650046874051858e020c13581e70326014457282b5042e2ab43ec87db162a2c3c3ca878f05be0dd41998fcd00ee0fbc5d394ba80a3020c08380c917522e94105813c8037126c232846708a6033406590d300362d1c5918b030152064c02882a1039901465728aad161e0ccc16e819316060f0c0f382c7032e2d5436a8d171f9a1e5c3c7807700a2226c9a941979606079c2fc83ad0312070c5a88b590cc2386468a81d71c1d064e3b8875f16aa0eb45ac40a996462c0c1e18b4716ae02a45aa83570bf206240e18b51004e1b640e882a115ca064c094806f029a0e8454285491c42382470f8b991bbd064e5ab82191646065c0d98b0f0f8e0b7419989e50fc21f8c3f6880b061502a65ab8b4704322c0c59186e50d56089c1508ae501522c0c1508ae5067e0f0c0fe86e90252229c1b9880f07dd02a63728b57164602a40378349044902a60cb81b327822c3a00dc1e7093611942338453019a032c869801b163a2bec0c98b250eda06c41138b27054608ac3178681163e17dc0c481c301523a4c0eb8e9e84573a447518d53036b151493541b18936006c58e90d3019a114c233846503262c943b68afb03622c842fb8b1f036a2b7415186310d0e520c44541b58036032c229846708ca126c58e8193164a1db45568b0d036a08ac1b98a2484570b2412941b580361b2458d801b21a60334229846708ca126c58e8193164a2ab458683390eda2bec0d88b210bee2c7c356889d0fc61cc41b982f28363176432f81d10386009c1518add155a2c348d0889b10d24d942ee8b1f0b4606d4a0d419395f617e40c48b210cbe07440c98b27075a2ca40d893650bf62c7a0d8c3cf10de1f540d841938bf22c8432f85fb163e18bc715401b893611942338453019a032c1158afd045e070c5808027055e2b6c00d8357032604a403785fb029a2bfc1d183a1160e29a431785491c3d064e1578adb0ee6065c0d981b515ee2bfc19986bb0326218c178862f0fc62c1c40583ad24162c220c9c37306ea0e0c57c8b070d7e0b2200dc1c3004e0abc56d8afd0ee60b6c56d81c3031204a41b9823715ee006c17e819300dd08de5128b04845f126c1158afd0ee6119423380cd019607642fc8b05039a0abc56d822f00de04a41a48373144a2bda117c1cd055e2b6c0cb81b315ee4f047ae8b0706e61cc2115c49b019a0aa401381c30bf207343b98612844f012c0e642258f8e2c8c5818b570c762d52004c96b044a00245914225854e0aa455b421991b61dcc3b38b26841b28fc0388aba83972ae43b58ad08233250c52240a5823250f40e581a7014a0622043c101125d00f601e80cd041a021a060c0f100b60334060411180b600ec05f80c1010e157401040858492063c10c406f80de0442010c0850041021e04380208117022c010420d841a0082093c127004100e601c8020807700ec01040cd819a008201ec03d0041016e02d8020840711fc32c41fb82d60b3a0f6d39b03f10786a56898a82df019c9ec40f381e61b8a070c35302dd030e07080c2815f02bc2ef408981ea02220efc0f50b89070642289a0837339dc0af4175827205d20bcc0f502f106a60b58a1c82cb07ec0b2419981e2400a0c4c16b0ced06160b5867282ef03c4250408580b60212043c05b010d058607a858c81af05ac06b415783320082030c0f500c1053609f871c829304e48224143827240fa097c12518cd04660b59266822f032c760411581660e5411f40c98192344c1178d04820b0f64058c34f0259020e03f80cb004e057c064808303be02c40a9922b035a1e640b08f0d0aae0732058c07f029e009c0e185d900ce201c0a180cb0192023c078952929c60412041c02701da03c405881150106053a08ac027022a009c05880ed014e262c28c807f004e019c403814308fe03c405890030b2e119c06580c902be00c412c839929b643e4304883c8163009c03f81c30bb2019c403814302be032c064808f02ca182c0588259020a536c23f8115835a0582082c25902ca182c0af8403029e073433f93a302c2149423f8739120502c603f80a7004e070c2f6836701c2055c02980b108be089c11e80e3803248d206fcbbd0172195a03fc02703c6009c03f81c3030a0784053806701e2070407681af09e20cbc06f83670bca1cd4328803681bf038c06f80290252009c9618731048627ba071d3b3004d037e1878027014e0614033813f02ee06bc07881c123be0164357807e8187007406f8236804f095401340af80c2038a044c57f0b060fec0614027804e032203ac1a9105d009e0138075216d009e08a802704ae01d603a80af01120454013c14f00aa057c2208165112a041401386cd27c6091a013c15f0882059444a81050b5a009c0f3822503ad009e0af81650b5a110444a810500aa00c40e68713022e05842cf8027245622643cd87930f2e12d4401881f0f1e116c08d928b0a1a0bb417f84dd03be08ac398842f07222d2c3b9894a804f052c03e8026822f))) (q (q (ReplayFast.packedGroup 6 0x31203fc017019a05fc0134061802e0334078859f0a1213f42ef8060808b1d6c0224061835e009c030807f01121d4c1448b58811329345ab807115a101fe3b482b10eba2b62030c017019a018403f88ef0e9e083203fcb270e9e2ca2030cb23147a01c455c4043814601843a2404186a604b201dc08b15e22b8c3b48af4804306ec083814e802f005c11480210082045a010c01700760084083807e8077013c010402f919e230200bc255002e00bc284830e805f03c4010807f002e00bc01d8f85018602240bb830f08ce140c05780f901f6005402380bf02520ee40f48043011a01a403740af804201fc04480af011a033c0c940af83764c0a01dcf8501e200ea00bc0f1002e3e1401d40178112005c436807d875e04ca00bc0210112029c078889101ce047409980c70206005c39a883900e201f44d9408d811a02ba017c353005d02f60dd866d1bfa413c70f40af88c227641588a00811b11843b4874f140500ee10e8f4b01190086093803b0041022e39b8af10e9e1d745704089811227c404589df0eba27aa045c0f1005e005c045408981e202bc04480bc815f27ac0dd8467015e277c3b7876913da0eb44f740af81e20414017808b86a226ac4ea89e100e2022a044c0f1015e02240c6408d811a06aa09fc5f90bea4a4209ec83b0189040e18d83270259034606880450ed61d7c5bd40e989d606ba068c04516761d4459c40c98bca070a05bc09302e102c62f981ed0bae1802049c8bf1e9605b203ec37300fe005c0178353074e0ebc4d489af135a26c40f8947c80f3041c06440778ec2291a027d0d30016342a017c11d0259005e08e80b08017005c689800b005e343422080130106119c68a8d1101e2177c2668d16802f002c68a80131a2200bc686847900aa1104018840301061a043058b991a0a005c687851912ca46240cf93e70f16204c4108d09082e10648a493010b5a13842ec82ff0c022c3c0f383b700f1005e0058d1500263444017846501e2020c6868441009e096429689a3205a189c29684651752029c2d084c10ac2057400b404f8c161104018840301261494a05819f0f16204c410845b082e16848499148801700bc686808300ee344c02782052166002c682404f80ee344c0178d0d0882020c6878d170d0a1c4c0278d0501924f0a027c013009d01de0178d0d0882004c30b8d1108f2015404181f7027234140c4950f0bb24392017c013010601dc233898d1a0a07c40e1817f1a2a0a3c2338d1101e201642ef8d170e721a0c0178b6516b217dc20a8b7480ef05fc68980131a22020c68a847f0d02182c0e185d900ee34149378873106a104203bcd15038617942f681af1a26004c68880671752020c053818f09d613c40df92811a1208cc23f84031a1e128c28c91f50126253c12c40179a12345468880f108ca177c68b8133124d004e7c280038b3e004c00181ad1a19000e7838441002e096400980831a2646f4682807d00063454005c2230015000e28f8083088246f46828055012600c4201847b27d64f9c3c588131a1201dc22d841700061062054c1e702364f5203ed3a31a1d005e0098ba90106029c07881c5042a040429981ad02f213a468684411e0e41ac6898009237a0f640f28d05038e181c30285c328663ac439e80e103dd004e009801700fa11049d180a880fb020c08381b70f2e1e3c03e40179e0e020c0db87970f323c343c7879b10f6041c00b807d816e41aa00bc0830882005c08381ad00fa034422490d11c3501f60a5807c8027020c0db87991e1a1e5c3c7879b10f6041c86982590392119c00983990a3e06b405b8441012e03460d6810700ba386a05bc00924d644fc25a85ad188e1bc40f2824b0add004e2338083020e4e8c0db8793103e15ac0098e211c3e00142d680d1015306b470940518882025c7098e1928e2386a021c065027e040a00dc313063a04b2007c3c10169002624d846508a20334065801b0106002405c800f0152014405b8ab7154a0ab456e8043042e29dc589814501d102de15882af155e2a74021821714b605140748ab481532afc1588b1c80a3119c00780cd0106014400d80090172119422880cb21a602a40f982b103e22b7459380b714ee15247048e1f1a1e18bc89f40b7954a085c58992c507960dcc1d98b0d0d6e1e0a054c46508ce032c8698ac3027a387c68981b51c19003e00d80cd0106002405c849b08ca119c22880cb01e22d1c5918ac115520cec15581f115ca02a45ab8155016e2a140b29209101a003c44f834316a9059610b8a16801f1b7405c8aa9101a20243f288b513ca0e045878b5905ca0d341d983e3027e003c09440b78a92388a054cae51552010c10b8a85028a03a458a4043842e0ee4962401b816e010c054801b03ce126c23380cd0196434c71681651a2638343ab81d707c6005c8e040b788ca119c0548731019a006c0ea8357016a13240374043a1a6032c066845308ce119424d801b017202dc02181e7032f033406590d301061a143408e111a2e06c411a81d682ab086423b40a9819a006c24d90d30196114c2338465017202dc02181e704d602a40aa8b4b0ee6020c7168681032d06c6717817f1c35065e09c8e2e83270d240d9806e82ab434c06580cd08ce079c00d826b08a6119424d80b9016e010c054808300a21da4716813d819a020c869862f0d02) (ReplayFast.packedGroup 6 0x3c41aa8349062e00a43ab849b0402260434a85f3035e067427681e900d100fe0dd8e1f1c12377c71085b5000900ee0d784dd020e02643c98833007638ac3c08e248077041c04c879310661e6c43d80010e1e1a14a388fcb048205ba014c1bb21a6000498b85fc804b00dc03781d303aa06ec1958323063e434c1948001004a09441d189d1262e413435f8a28804b06ec0008323063e434c19481f528264c5c05a8a2880370d3c063806f006d00060008103018e04cc012834f040e006c01b80c300dd000601f8017019a00ec01380290196434c078802503ce013c083808f1f9a1e4c3cb878f0002381c8438041073a010c55880928087434c00b80cd0196013c01381071f9a1e6c43d80f10bbe383c7839471012d01068698e070bf617e48358e0b26ee182409086490e5a025c3058e0e800300fc00b80cd0196013c01d8027020e3f343c988330f361f740478029014e03c4000802503ce004c0eb8e1503b601041ce83570bf2035c70c868301b204d415a8e1702d209ac09781ee8083005c06680cb009e009c083802503ce075c0098e150a323f343cb81db0f323c343c7879b10f6029c86980f11e9622fc2ef80a306460c5411c806f003a01341b8830509e650f47dd80970732017201fc1bb002e033401d80270196434c01281e7009e041c70981d71c1100ee01480f1004a019c01d839d02fe177c0cd8042807717e40e14029802e033486980250936002402585f9038600a4017c1bb1c2611047044029802e0334065802908a200040278053073100a600b80250936012c2fc81c308ce002422981e70376005c06680270196434c0278107012e3f340cb879b25e221ec135818900a23824a388e0e800306ec01281e7002e0004065802902ce41cc24d8467005e05ec0cb80bd152d00a60dd8001004a079c00b90d3019a032c0b39073005200bc10d825f009e020c08385f903ae0fac0e18dfa805f29ec541876714fd00a62cf81bb002e0004065907302ce033486980f1004a00bc01481b9017e0e742fd84fd0a0629e40d7817b004e08d40274029805203c405f81bb002e00040658167004a0e7401d85030a1206cc07c402f82b200a2000c017007e126c01f8001005e0112000c041007e00a40008045873a1bb401f8041073a140c27e84b3004a17e42fd86dd0052029c07888fb08be06448fc4001814e03c47a58001014604ac22a8239062a117c396801d002a178c18280a48053005c06680f1004a00a40518323062a01ba014c017019600941ce85fb039e2f2c014803a8083167c01fc1bb0082114c01f8215004a005c065808700960f7c2fc8139031101060dd803f042a005c06580ef010d00fe02280250096029c7a586df06ae17e40e4845108a600fc0d39358807f0c8c0ea81890e91009601280410096167c0128017093601041ce80f1017d009602c803f004a167c5324059804a00dc020801707b207ac02c849b00d60184036807700e2217203bc04115961d84564406d80ee2922035c041011a01ac3b6876715aa01c4528406b808202340448763159e01c4525406182322d1a02cc3d901e204cc02c8042807f00fc2338109026500fe0128133007e0166104801f022900fe01f8057810600da01fc03f0d0a1a0c715403f807e009401b804127c2037400b80f108a6015c038806d06a207ac2b983d3027900fe01b93e1018e010406e81c900ae07e4035807100d900de0668016804b005c05c80c100820094017805901ba092c1a883d7002e02e410381330036040c02b8061030600dc3f3803f0c0e03840748f76806f028401b80268143434c3428037012d018600b849b20d50166012802f00820164038805680b300bc1258351002e02e40368061054e009c2cf824b06a20f5c1038133030600de02c803680c328dc51c874d147500be00b80bb0b06126c45f402584960d440208025005e01c4030808d91861d9c3b18b5480c3092c1a8802f00e22d2c1258351005e01c45a4876104960d440178071168d00be0178a49148e1d84522402f805e29443b68a4c805f1d9c3b18a4a804b010401783d7004a092c1a88207026601840808f4b274d01862898589030501060308017014e0234050835303ca0104125857307a615bc2c790150c5a033a050c0d1015e082400f80b300c605b409c8623002e023406580a701e21b740c4823b0bea08441ac834d027e073c1d080a081a3018402283df015e023405381c908a2114c0bc8161029a13a436e86f10dda0cbc06a904d003e066a067c4fb0a02143a057c08d035a018400b80b901fe02bc86980f1008a010c3a283df08a6119c3508fb50163053405840af811a03dc00b80b9014e188c37881fa811b018400b80cb019a434c07880af0082033c311817101263d2c233800902ea411c03f817f01a20234342809681a307c46ee84411bb5033e057804100c21d2402240c3831e09240be40bf8126177a057c1250646018400b80cb21a606640e48453015e3d2c1f2901504a605b4823819d016102be0928315064605c4022813304960f4c975819d202a02c2022c04501a1018600b80af0c02126c07886f10b3e13f405b81af00c2031c09980410ae617cc1b19014815f005c24d90d301e217d40e186f10b3e02dc03080c702660104125857306c604bc0629015003e48cc058408d83962b1a045c239004a)) (q (ReplayFast.packedGroup 6 0x146423f93e703e2003409840178002434c7084011802a165c001859f002206ec0008e231c5214640788d17058638b423380b6802b06541f38015000219548698e11036211041878009255100560dd8001032a434c70880311c46000c71781991c5a1a04877800b019611a40c6400f8002310a001ce05000306ec00b80010e1e003c398801b012a006400180f121a60334233821b01060f040db83eb1eca1cbc7ab90e70f3237f435f8f0d0c0e17f479d81d90296005404080f88007003c00c801b012a005c86980cd0436020c001882a803306ec00d8017019a000400787310032020c011801f1bfe08c4010879b0fba03c423383c10e5e1afc7b2802d0c0e04dc0f388d90576145c34189a11c4d007e0dd801900421e6478687970f1e1e6c3e1801b002e0334000800f0e62020c07884670782439c7ab802d21a6025438785190b32155c79d81070a9a37e40a5801501f2376408d81f101ca105403d40198376008c70e81bb0002003c078873108ce0f0439786bf1eca235400c801f11f900660dd801900460004007813302fe3db40c58e20803306ec011800f000203c439884670782439c7b28017026603340af802702c6019c0e0801901d6056a011c1bb001e000478387308043006c00b80cd0106434c04a8050803f06ec000800f01e21cc423389a1009202da00dc0170086033200ac1bb029641cc023903a801f00545bf800e803300047b6819b1e6d00560dd8015001e000436384c90e55005600087210e4a005400785cb04c6096c30c86c3034223f428185090df100560768028801f00540b8800e802b003c09c800f00fe06ec000801f13a2029c02988650dfa1cac3658021075a0054007816b00360064000801708e203e4765808100ca0312010c00107620f640f580f88037206400cc3b9074a052200ac0a7001e000400c89a10c2e1c843929269002a12b4354801b0bc6062200dc00f0002006c00c89a1002a12b43929269014e1c8435480210c8e052c9a6866f034a16ac149802301c5008630b85e3030900560078019134249a400d80010c8e1c9430b83b5014e005401087e7035205040a580a7030d00864d0814b02d60004045934d0cde0c24a2b85aa802b052c00e801501f900660dd800100360ed40a580a7001e2744029818102e2008c00c8024803706ec053800f0002007c4e88053029205c41cf88650035007e00784670065006e0a594570301003e00b80cd00360004a46800f0e421c9400f8029004d007e00d801f005e00ec010948d001e0004390872515a6005c06590d3009e00fc39c8de51c1e443c01b403f802e032c02790d31c1601040148e14807700bc00780010e4a1c8400d948d0d06005c06590d3009e383c020803780523862017c0170036007ca46800f00021c843928029004e07c406590d30042013c6f28ddd1bc2376c08382510e721104573400f8376014c8698001262e006ca4680a7001e114c300943b016a1c0c017814d0be500be0dd8001287602d438186bf262e18044e885ed035e13ec27886f1005e0354110904d076a0ee4a2b402f80ce1bc4079400f8376005c00d90d300024c5c07889810d7e180c0ff800f13a2523406580a700421c3c0178083008a00b403c803f009617b401b823d007610942cc860902e63892025c1bb000227440864037835e13c406a402f8376434c000931701e22604267800f837603c400080170936003c30340218376434c000802f003652340109317035a014c18b85f30de2180a017c001021e191c00d948d0e42029c32080f501b614bc4bd4029814e00ba010c1bb0036000486980a700420e8c01486bf1e0e06b44e88053205202c2014c001004201f400f8036804306ec05390d3003e006c00080210046006402593170052013402986030032008c35881dd048a0cba029c1bb12820002026c1bb000202d435081ad0d621802025c02100021c8439280a71dfe119c08f4029837603dc000804b005202d2025c1bb21a6000498b80a70b3e06ec07a80f700c6031419480010ade02b44c084f50c061a5475740298a62077a010c1bb00520084000804b214202d2025d0d30002008400d943a805306ec010801b00021bfc05a8028806f167c3ab4029a1a650ec00040218c3a119c0538426803f000437e83df1c7240540dd86df00023db479b831d0336005400e86fd003e0ed41dc802113a2009643280fc80431c94233864307e21aa200fc0011e6e0c8c7b6819b0dbe0c9418e8315003e05f200dc00100363db479b819b06460c54037805a803700941ab83130636079c01b801b000200a43908725005e009c18d831300021c84392802f006e008402580170332165c06590d3009e1a0c0268051836e027c7e6404d80021c3c3cd87990fba3c3494f810704b224d415a404b9c32005c0658037009e434c01b8e0f008302aca11402183760c6c189801700021c84392802f0196434c01b80211ca2353c744910f1d2d00be064920d035d008634188e7008a00840dd8683002e032c86980410f361f7415a826b1c1200bc0ce80130cae01a2022c0170087032c02740418376534c8ae814b01be048a014c1e7005209ac02b8017019600dc0208e2b0d0a013c78b8de48083010400b80cb009e05446f14041802e032c86980010e1e182c0278107058e05ca014c1bb0002006c00b802506ae) (q (ReplayFast.packedGroup 5 0x9c005800d046a00140048001004e002c111824900be1a040194005800a002a001c001004e002c0068fa30f36200c43d8235005653cc001925302a6001c1ae8143003d003e099800d05fe0004013800b046a001402a800926ce040c0008027001600347d187970f1e1e6c3ee8235005a09340f3820b06fa0414011807304961a0408d803500be4b6c00e87d3007250142628036801b09340274001801e06b40f18429003200ac005804f002e00040478fa3080623fa005c0170076002c0068031001e006c783801908f206dc02087930f2e079c40f88170d4e083c089400d801e006c2338013002a06b40bf8199035e0064017859709ba00a4012898d001900960f8822d26563c4c012402988fe003c233826b033a05a412e898d0a2e00342bb885b2655004e010800f036e1e4c419879b0fba023c201801b035e06b426e8019020e04dc000820308fe004c014403b81a6006a000c001036100e60dd88dc806f029c8114007800e0e3a01ac0f1018900ce0038ade805f00040dd8ea4805700040dd8e228053001c15b4025800e0aca011c007057500860008e1a802b00040dd8e98801b06ec0008e52801345743cb88170f1e00b4220845b03ae4324054913e800b00040e6819504462dfc04285ad0386001474f4007801a001c004824f009d00260048016802709ac1204009800206ec003800f001a0f9c71180150012007c0008e2d03621b0c8878de68013000404a8013002a041c00c80211c5e000400a80950026041c0118009088206c2004d13f001218ac504402381e202da010c00122ba1e4c0479377036100660008e28802b0004083915d0f3621ec3c980950026100c0478373002a182c00292530b6616bc0a381bb000230746108e1d08fe068c29087f0802b00040dd8e230002041c8ae8793012a004c201802d011e03c46218e2d1c52119c09b91890c120e6c12881e1073204ea003c1570002434c70880011c5a001c01e80118002379a003c011006a100c0078107011e0304066805b014e03c42da8139000e0054109887310fa4fb43ce809d073206f46158110802b033405380f118760442003c1bb000e3882008c00d002203c406680a717520442008c0cd08d200e41c4400f80020732006c001039a00040ca8003002a004400b800d002638a40dd8001032a000c00a8011002e003402781b70f361f0c43d81070b2e003c0538e231c5e1464a6c802b1c5a1c3c1c1846701222f2c6f385ad02150036069824d001a006c00f81bb00020064711401f800238ba00dc0011c59006600084690196165ca6c88791e1a197412c80751c5100360dd80010806388c7178e2d1bce) (ReplayFast.packedGroup 1 0x32a005c0008021000a00040138003221e0042002c04f019611a410f801700060004013800b0042004404d801e8007000c17f800f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32189 : (runProg 6 (evenMask 217) (s32189,get4 s32189 0) p32189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h74 h80 h85 h104 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s32189 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u116 Z1025 116),(R Z4857 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z6302 u16 16) u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R Z7441 u16 16) u80 80),(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩⟩,⟨⟨Z184,Z3820,Z184,Z184⟩,⟨(R u85 Z1178 85),Z5145,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1973 37),(R Z6568 u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2863,Z7738,Z2863,Z2863⟩⟩,⟨⟨(R u27 Z518 27),Z4304,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1351,(R Z5546 u100 100),Z1351,Z1351⟩,⟨(R u108 Z2259 108),Z6923,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z772 u80 80),(R Z4660 u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1510,(R (R Z5894 u16 16) u80 80),Z1510,Z1510⟩,⟨Z2414,Z7109,Z2414,Z2414⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4888 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1760 u100 100),(R (R Z6327 u16 16) u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u101 Z2740 101),(R (R Z7477 u16 16) u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z294 u69 69),Z3861,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1203,(R Z5218 u120 120),Z1203,Z1203⟩,⟨(R (R u104 (R Z2060 u100 100) 104) u120 120),Z6720,(R (R u104 (R Z2060 u100 100) 104) u120 120),(R (R u104 (R Z2060 u100 100) 104) u120 120)⟩,⟨(R u121 Z2939 121),Z7835,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4400,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1385 91),(R Z5712 u100 100),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2287 37),Z6956,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3193⟩,⟨⟨Z898,Z4724,Z898,Z898⟩,⟨Z1534,(R Z6026 u128 128),Z1534,Z1534⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R Z7295 u16 16) u80 80),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3718,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1122 85),Z5011,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1822,(R (R (R Z6347 u16 16) u80 80) u128 128),Z1822,Z1822⟩,⟨Z2784,Z7522,Z2784,Z2784⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z4012 u8 8) u100 100),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1230,(R (R Z5378 u100 100) u120 120),Z1230,Z1230⟩,⟨(R u108 Z2144 108),(R (R Z6783 u16 16) u80 80),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z665 u69 69),(R Z4500 u120 120),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1402 27),Z5752,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2335,Z6999,Z2335,Z2335⟩,Z3257⟩,⟨⟨Z932,(R Z4766 u8 8),Z932,Z932⟩,⟨(R u27 Z1554 27),(R (R Z6110 u16 16) u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2570 116),Z7344,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3776,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1138,Z5095,Z1138,Z1138⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6400 u128 128),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2824,Z7647,Z2824,Z2824⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4176 u120 120),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5462,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2188,Z6829,Z2188,Z2188⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u74 Z715 74),(R Z4568 u100 100),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1470,Z5796,Z1470,Z1470⟩,⟨Z2377,(R (R Z7068 u16 16) u80 80),Z2377,Z2377⟩,Z3275⟩,⟨⟨(R u91 Z980 91),(R (R Z4803 u8 8) u100 100),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1596 91),(R Z6167 u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2619 u52 52),(R (R Z7406 u16 16) u80 80),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3614,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1029,(R (R (R Z4864 u8 8) u100 100) u120 120),Z1029,Z1029⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6306 u16 16) u80 80),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2700,(R (R Z7447 u16 16) u80 80),Z2700,Z2700⟩⟩,⟨⟨(R Z191 u100 100),Z3825,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1183,(R Z5156 u100 100),Z1183,Z1183⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6662,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u57 Z2916 57),Z7757,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4320,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1363 27),(R Z5550 u100 100),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2268 108),(R (R Z6935 u16 16) u80 80),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z830,Z4671,Z830,Z830⟩,⟨Z1519,Z5958,Z1519,Z1519⟩,⟨Z2427,Z7119,Z2427,Z2427⟩,Z3341⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3654,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1095,(R Z4893 u8 8),Z1095,Z1095⟩,⟨Z1765,(R (R Z6331 u16 16) u80 80),Z1765,Z1765⟩,⟨Z2753,(R (R (R Z7482 u16 16) u80 80) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R Z298 u69 69),Z3866,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1210,(R (R Z5273 u100 100) u120 120),Z1210,Z1210⟩,⟨(R u57 Z2067 57),Z6726,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4420,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1390 91),(R Z5716 u100 100),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),Z6973,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3204⟩,⟨⟨Z906,(R Z4735 u8 8),Z906,Z906⟩,⟨Z1538,(R (R Z6044 u16 16) u80 80),Z1538,Z1538⟩,⟨(R u121 Z2516 121),(R (R Z7301 u16 16) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3390⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3742,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1126 85),Z5040,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1885 37),Z6362,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2800 u120 120),Z7533,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z382,(R Z4040 u8 8),Z382,Z382⟩,⟨Z1238,Z5400,Z1238,Z1238⟩,⟨(R u74 Z2150 74),(R (R Z6790 u16 16) u80 80),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z670 u69 69),(R Z4516 u100 100),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1422 91),(R Z5771 u100 100),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,(R Z7008 u128 128),Z2345,Z2345⟩,(R Z3262 u128 128)⟩,⟨⟨(R u27 Z941 27),(R Z4777 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1564 27),Z6114,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2579 116),Z7359,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3784,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1147,(R Z5105 u100 100),Z1147,Z1147⟩,⟨(R u104 (R u101 Z1935 101) 104),Z6472,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2831,Z7658,Z2831,Z2831⟩⟩,⟨⟨(R u74 Z488 74),Z4212,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5474,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2197 108),Z6850,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R Z3074 u52 52)⟩,⟨⟨Z724,(R Z4580 u100 100),Z724,Z724⟩,⟨(R u85 Z1482 85),(R Z5847 u120 120),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2381,(R (R Z7073 u16 16) u80 80),Z2381,Z2381⟩,Z3279⟩,⟨⟨Z990,(R Z4807 u8 8),Z990,Z990⟩,⟨Z1615,(R (R Z6235 u16 16) u80 80),Z1615,Z1615⟩,⟨(R u116 Z2626 116),(R (R Z7423 u16 16) u80 80),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 Z1034 116),(R Z4869 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6310 u16 16) u80 80),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2712 37),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3835,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1188 85),Z5175,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1997 101),Z6678,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2930 121),(R Z7767 u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4348,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),(R Z5616 u100 100),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R (R Z6941 u16 16) u80 80),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,Z3166⟩,⟨⟨(R u65 Z866 65),Z4688,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1526,(R (R Z5971 u16 16) u80 80),Z1526,Z1526⟩,⟨Z2432,Z7132,Z2432,Z2432⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1109,(R Z4901 u8 8),Z1109,Z1109⟩,⟨Z1788,(R (R Z6339 u16 16) u80 80),Z1788,Z1788⟩,⟨Z2766,Z7501,Z2766,Z2766⟩⟩,⟨⟨(R Z324 u8 8),Z3875,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1219,Z5321,Z1219,Z1219⟩,⟨(R u121 Z2106 121),Z6742,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2950 57)⟩,⟨⟨Z621,Z4444,Z621,Z621⟩,⟨Z1394,Z5736,Z1394,Z1394⟩,⟨(R u101 Z2316 101),Z6980,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3208 u128 128)⟩,⟨⟨Z918,(R Z4749 u8 8),Z918,Z918⟩,⟨Z1542,Z6066,Z1542,Z1542⟩,⟨Z2548,(R (R (R Z7306 u16 16) u80 80) u128 128),Z2548,Z2548⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3747,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1130 85),Z5054,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1891 101),Z6378,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2804,Z7555,Z2804,Z2804⟩⟩,⟨⟨(R u104 Z392 104),(R Z4084 u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1249 u120 120),(R Z5413 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6796,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z681,Z4532,Z681,Z681⟩,⟨(R u91 Z1426 91),(R (R Z5779 u100 100) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2353 u38 38),(R Z7030 u128 128),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3267⟩,⟨⟨(R u27 Z954 27),(R Z4782 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1572 27),Z6134,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2583 116),(R Z7387 u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3538⟩⟩,⟨⟨⟨Z161,Z3803,Z161,Z161⟩,⟨Z1158,Z5125,Z1158,Z1158⟩,⟨(R u101 Z1939 101),Z6509,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2852,Z7680,Z2852,Z2852⟩⟩,⟨⟨(R u74 Z501 74),Z4256,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1329,(R Z5504 u120 120),Z1329,Z1329⟩,⟨(R u108 Z2205 108),(R Z6873 u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z761,(R Z4608 u120 120),Z761,Z761⟩,⟨Z1496,Z5851,Z1496,Z1496⟩,⟨Z2392,(R (R Z7080 u16 16) u80 80),Z2392,Z2392⟩,Z3283⟩,⟨⟨Z1001,(R Z4812 u8 8),Z1001,Z1001⟩,⟨(R Z1631 u16 16),Z6250,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2639,(R (R Z7429 u16 16) u80 80),Z2639,Z2639⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1073 85),(R Z4876 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1735 u38 38),(R (R Z6314 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2732 101),(R (R Z7459 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3854,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1194,Z5190,Z1194,Z1194⟩,⟨(R u104 Z2046 104),(R Z6710 u128 128),(R u104 Z2046 104),(R u104 Z2046 104)⟩,⟨(R u121 Z2934 121),(R Z7786 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z560,Z4368,Z560,Z560⟩,⟨(R u91 Z1381 91),Z5696,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2278 37),Z6947,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3175⟩,⟨⟨Z884,Z4708,Z884,Z884⟩,⟨Z1530,Z5985,Z1530,Z1530⟩,⟨Z2438,Z7160,Z2438,Z2438⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,Z4977,Z1113,Z1113⟩,⟨(R Z1813 u100 100),(R (R Z6343 u16 16) u80 80),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2776 u38 38),Z7509,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z334,Z3887,Z334,Z334⟩,⟨(R Z1226 u8 8),(R Z5369 u120 120),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2134,Z6776,Z2134,Z2134⟩,(R u57 Z2954 57)⟩,⟨⟨Z644,Z4464,Z644,Z644⟩,⟨(R u27 Z1398 27),(R Z5748 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2325,Z6992,Z2325,Z2325⟩,Z3219⟩,⟨⟨Z927,(R (R Z4758 u8 8) u100 100),Z927,Z927⟩,⟨Z1546,(R Z6098 u128 128),Z1546,Z1546⟩,⟨(R Z2564 u52 52),Z7315,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1134,Z5077,Z1134,Z1134⟩,⟨(R u101 Z1896 101),Z6390,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2808,Z7633,Z2808,Z2808⟩⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,⟨(R Z1253 u120 120),Z5417,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2160,Z6820,Z2160,Z2160⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u74 Z704 74),Z4548,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1430 91),(R (R Z5785 u100 100) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2369,Z7054,Z2369,Z2369⟩,Z3271⟩,⟨⟨(R u91 Z971 91),(R Z4797 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1586 91),Z6150,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,(R (R Z7400 u16 16) u80 80),Z2594,Z2594⟩,Z3546⟩⟩,⟨⟨⟨Z165,Z3814,Z165,Z165⟩,⟨(R Z1174 u21 21),Z5139,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1969 37),Z6552,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2856 u120 120),Z7695,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u74 Z508 74),Z4280,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u74 Z1345 74),(R Z5522 u100 100),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2250 108),Z6895,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z766,(R Z4636 u120 120),Z766,Z766⟩,⟨Z1504,(R Z5870 u120 120),Z1504,Z1504⟩,⟨Z2406,Z7085,Z2406,Z2406⟩,Z3317⟩,⟨⟨(R Z1014 u52 52),(R Z4843 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1654 u128 128),(R (R Z6294 u16 16) u80 80),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2682 116),(R (R Z7434 u16 16) u80 80),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3603,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1026,(R Z4858 u8 8),Z1026,Z1026⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6303 u16 16) u80 80),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R (R Z7442 u16 16) u80 80),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z188,Z3822,Z188,Z188⟩,⟨Z1180,Z5146,Z1180,Z1180⟩,⟨(R u37 Z1974 37),Z6577,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2868,Z7739,Z2868,Z2868⟩⟩,⟨⟨(R u27 Z522 27),Z4308,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u74 Z1352 74),(R (R Z5547 u100 100) u120 120),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2261 108),Z6927,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z773 u80 80),Z4664,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1513,Z5898,Z1513,Z1513⟩,⟨Z2418,Z7112,Z2418,Z2418⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4890 u8 8) u120 120),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1761 u100 100),(R (R Z6328 u16 16) u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z295 u69 69),Z3862,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1205,Z5220,Z1205,Z1205⟩,⟨(R (R u104 Z2061 104) u120 120),Z6721,(R (R u104 Z2061 104) u120 120),(R (R u104 Z2061 104) u120 120)⟩,⟨(R u121 Z2940 121),(R Z7841 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4408 u120 120),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1387 91),(R (R Z5713 u100 100) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2290 37),(R Z6958 u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3201⟩,⟨⟨Z901,Z4728,Z901,Z901⟩,⟨Z1535,(R (R Z6041 u16 16) u80 80),Z1535,Z1535⟩,⟨Z2488,(R (R Z7296 u16 16) u80 80),Z2488,Z2488⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3721,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1123 85),(R Z5020 u100 100),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z6348 u16 16) u80 80) u128 128),(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨Z2788,Z7525,Z2788,Z2788⟩⟩,⟨⟨(R Z350 u69 69),(R Z4016 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1232,(R Z5380 u100 100),Z1232,Z1232⟩,⟨(R u108 Z2145 108),(R (R Z6784 u16 16) u80 80),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z666 u69 69),Z4504,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1403 27),(R Z5760 u100 100),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2336,(R Z7000 u128 128),Z2336,Z2336⟩,(R Z3258 u128 128)⟩,⟨⟨Z933,(R Z4771 u8 8),Z933,Z933⟩,⟨(R u27 Z1558 27),(R (R Z6111 u16 16) u80 80),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2571 116),Z7353,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3780,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1139,(R Z5098 u120 120),Z1139,Z1139⟩,⟨(R u104 (R u101 Z1932 101) 104),Z6449,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨Z2827,Z7649,Z2827,Z2827⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4180,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5463,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2193 u44 44),Z6839,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 Z716 74),(R Z4572 u100 100),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u85 Z1475 85),Z5805,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2378,(R (R Z7070 u16 16) u80 80),Z2378,Z2378⟩,Z3276⟩,⟨⟨(R u91 Z982 91),(R Z4804 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1597 91),(R Z6168 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2621 116),(R (R Z7408 u16 16) u80 80),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3615,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 Z1030 116),(R (R Z4865 u8 8) u100 100),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6307 u16 16) u80 80),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2703 37),(R (R Z7448 u16 16) u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z192 u100 100),Z3828,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1184,Z5159,Z1184,Z1184⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6664,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2925 57),(R Z7758 u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4328,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1365 27),(R Z5568 u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R (R Z6936 u16 16) u80 80),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u1 Z833 1),Z4672,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1521,Z5965,Z1521,Z1521⟩,⟨Z2429,Z7122,Z2429,Z2429⟩,Z3351⟩⟩,⟨⟨⟨Z35,Z3658,Z35,Z35⟩,⟨Z1106,(R (R Z4898 u8 8) u120 120),Z1106,Z1106⟩,⟨Z1773,(R (R Z6332 u16 16) u80 80),Z1773,Z1773⟩,⟨Z2754,(R (R Z7486 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1212,(R Z5276 u100 100),Z1212,Z1212⟩,⟨(R u121 Z2093 121),Z6729,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u108 Z611 108),Z4428,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1391 91),Z5724,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2310 101),Z6976,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3205 u128 128)⟩,⟨⟨Z908,(R Z4736 u8 8),Z908,Z908⟩,⟨Z1539,Z6046,Z1539,Z1539⟩,⟨Z2537,(R (R Z7302 u16 16) u80 80),Z2537,Z2537⟩,Z3408⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3743,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1127 85),(R Z5051 u120 120),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6364,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2801 u120 120),Z7534,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4043 u8 8),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1239,Z5401,Z1239,Z1239⟩,⟨(R u74 Z2152 74),(R (R Z6791 u16 16) u80 80),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2979 121)⟩,⟨⟨Z671,Z4520,Z671,Z671⟩,⟨(R u91 Z1423 91),(R Z5772 u100 100),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,Z7022,Z2348,Z2348⟩,Z3263⟩,⟨⟨(R u27 Z945 27),(R Z4778 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1565 27),Z6125,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2580 116),Z7365,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3786,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R Z5111 u120 120),Z1148,Z1148⟩,⟨(R u101 Z1936 101),Z6494,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2832,Z7673,Z2832,Z2832⟩⟩,⟨⟨(R u74 Z491 74),Z4232,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5479,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2198 108),Z6854,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z739,(R Z4584 u100 100),Z739,Z739⟩,⟨Z1483,(R Z5848 u120 120),Z1483,Z1483⟩,⟨Z2382,(R (R Z7076 u16 16) u80 80),Z2382,Z2382⟩,Z3280⟩,⟨⟨Z992,(R (R Z4809 u8 8) u120 120),Z992,Z992⟩,⟨Z1621,(R (R Z6236 u16 16) u80 80),Z1621,Z1621⟩,⟨(R u116 Z2627 116),(R (R Z7424 u16 16) u80 80),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1035 116),(R Z4870 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1712,(R (R Z6311 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u37 Z2714 37),(R (R Z7455 u16 16) u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3839,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1189 85),Z5181,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1998 101),(R Z6688 u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2931 121),(R Z7768 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4356 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1378 91),(R Z5653 u100 100),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R (R Z6943 u16 16) u80 80),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3172⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4692,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1527,(R (R Z5972 u16 16) u80 80),Z1527,Z1527⟩,⟨Z2433,(R Z7136 u128 128),Z2433,Z2433⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1110,(R Z4902 u8 8),Z1110,Z1110⟩,⟨Z1789,(R (R Z6340 u16 16) u80 80),Z1789,Z1789⟩,⟨Z2768,Z7502,Z2768,Z2768⟩⟩,⟨⟨Z326,Z3876,Z326,Z326⟩,⟨(R Z1222 u8 8),(R Z5330 u100 100),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2112,(R (R Z6764 u16 16) u80 80),Z2112,Z2112⟩,(R u57 Z2951 57)⟩,⟨⟨Z640,Z4448,Z640,Z640⟩,⟨(R u27 Z1395 27),Z5737,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2317 101),(R Z6981 u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3209⟩,⟨⟨Z920,(R Z4750 u8 8),Z920,Z920⟩,⟨Z1543,Z6078,Z1543,Z1543⟩,⟨Z2558,Z7309,Z2558,Z2558⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3749,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1131 85),Z5062,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1892 101),Z6380,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2805 u120 120),(R Z7556 u128 128),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u104 Z395 104),(R Z4108 u120 120),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R Z1250 u120 120),(R Z5414 u120 120),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2157 108),Z6800,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z2998⟩,⟨⟨Z691,Z4536,Z691,Z691⟩,⟨(R u91 Z1427 91),(R Z5782 u100 100),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2354 u38 38),(R Z7035 u128 128),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3268⟩,⟨⟨(R u91 Z964 91),(R Z4783 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1580 91),Z6135,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2585,Z7389,Z2585,Z2585⟩,Z3540⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3810,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1167,Z5127,Z1167,Z1167⟩,⟨(R u101 Z1940 101),Z6526,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2853 u120 120),Z7688,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u74 Z504 74),Z4264,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1330 u10 10),(R Z5505 u120 120),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2211,Z6875,Z2211,Z2211⟩,Z3105⟩,⟨⟨Z763,Z4612,Z763,Z763⟩,⟨Z1500,Z5852,Z1500,Z1500⟩,⟨Z2401,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2401,Z2401⟩,Z3284⟩,⟨⟨Z1006,(R (R Z4816 u8 8) u100 100),Z1006,Z1006⟩,⟨Z1634,Z6282,Z1634,Z1634⟩,⟨Z2646,(R (R Z7431 u16 16) u80 80),Z2646,Z2646⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1079 85),(R Z4882 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1736,(R (R Z6316 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u101 Z2734 101),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3858,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1199,Z5192,Z1199,Z1199⟩,⟨(R u104 Z2052 104),(R (R Z6716 u16 16) u80 80),(R u104 Z2052 104),(R u104 Z2052 104)⟩,⟨(R u121 Z2935 121),Z7788,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z565,Z4380,Z565,Z565⟩,⟨(R u91 Z1382 91),(R Z5708 u100 100),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2281 37),Z6948,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3178⟩,⟨⟨Z890,(R Z4712 u120 120),Z890,Z890⟩,⟨Z1531,Z5990,Z1531,Z1531⟩,⟨(R u108 Z2462 108),(R Z7162 u128 128),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3378⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3708,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1114,Z4978,Z1114,Z1114⟩,⟨(R Z1814 u100 100),(R (R Z6344 u16 16) u80 80),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2777 u38 38),Z7512,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z335,Z3888,Z335,Z335⟩,⟨(R Z1227 u8 8),Z5371,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6779 u16 16) u80 80),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u57 Z2955 57)⟩,⟨⟨Z647,Z4468,Z647,Z647⟩,⟨(R u27 Z1399 27),(R Z5749 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2329,Z6995,Z2329,Z2329⟩,Z3234⟩,⟨⟨Z929,(R Z4759 u8 8),Z929,Z929⟩,⟨Z1547,(R Z6100 u128 128),Z1547,Z1547⟩,⟨(R Z2565 u52 52),Z7317,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3757,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1135,(R Z5078 u100 100),Z1135,Z1135⟩,⟨(R u101 Z1898 101),Z6392,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2810,Z7640,Z2810,Z2810⟩⟩,⟨⟨(R u1 Z417 1),Z4148,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1254,(R Z5421 u100 100),Z1254,Z1254⟩,⟨(R u74 Z2162 74),Z6823,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z705,Z4552,Z705,Z705⟩,⟨Z1446,(R Z5786 u100 100),Z1446,Z1446⟩,⟨Z2371,Z7058,Z2371,Z2371⟩,Z3272⟩,⟨⟨(R u91 Z973 91),(R Z4798 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1590 91),Z6158,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2610,(R (R Z7401 u16 16) u80 80),Z2610,Z2610⟩,Z3547⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3816,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1175 85),Z5141,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1970 37),Z6558,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2857 u120 120),(R Z7696 u128 128),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u74 Z509 74),Z4288,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u74 Z1347 74),(R Z5532 u100 100),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2252 108),(R Z6900 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z3117 57)⟩,⟨⟨Z768,Z4644,Z768,Z768⟩,⟨Z1505,(R Z5871 u120 120),Z1505,Z1505⟩,⟨Z2408,Z7086,Z2408,Z2408⟩,Z3319⟩,⟨⟨Z1018,(R Z4853 u8 8),Z1018,Z1018⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6295 u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2688 116),(R (R Z7435 u16 16) u80 80),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3604,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1027,(R (R Z4861 u8 8) u100 100),Z1027,Z1027⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6304 u16 16) u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R (R Z7443 u16 16) u80 80) u128 128),(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩⟩,⟨⟨(R Z189 u100 100),Z3823,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1181,(R (R Z5153 u100 100) u120 120),Z1181,Z1181⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6590,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2874,Z7754,Z2874,Z2874⟩⟩,⟨⟨(R u27 Z531 27),Z4312,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u74 Z1353 74),(R Z5548 u100 100),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u108 Z2262 108),(R (R Z6932 u16 16) u80 80),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z774 u80 80),Z4667,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1515,Z5910,Z1515,Z1515⟩,⟨Z2420,Z7113,Z2420,Z2420⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4891 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z1762 u100 100),(R (R Z6329 u16 16) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7480 u16 16) u80 80),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z296 u69 69),Z3863,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1206,(R Z5258 u100 100),Z1206,Z1206⟩,⟨(R (R u104 (R Z2062 u100 100) 104) u120 120),Z6722,(R (R u104 (R Z2062 u100 100) 104) u120 120),(R (R u104 (R Z2062 u100 100) 104) u120 120)⟩,⟨(R u121 Z2941 121),(R Z7842 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4412,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1388 91),(R Z5714 u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),Z6971,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3202⟩,⟨⟨Z904,Z4731,Z904,Z904⟩,⟨Z1536,(R (R Z6042 u16 16) u80 80),Z1536,Z1536⟩,⟨(R u57 Z2490 57),(R (R Z7297 u16 16) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1124 85),(R Z5038 u120 120),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z6353,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨Z2796,Z7526,Z2796,Z2796⟩⟩,⟨⟨(R Z352 u69 69),(R Z4028 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1233,(R Z5381 u100 100),Z1233,Z1233⟩,⟨(R u108 (R u74 Z2147 74) 108),(R (R Z6787 u16 16) u80 80),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z668 u69 69),Z4508,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1404 27),(R Z5767 u100 100),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,Z7003,Z2341,Z2341⟩,(R Z3259 u128 128)⟩,⟨⟨Z934,(R (R Z4774 u8 8) u100 100),Z934,Z934⟩,⟨(R u27 Z1559 27),(R (R Z6112 u16 16) u80 80),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2574,Z7356,Z2574,Z2574⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3782,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z5100,Z1140,Z1140⟩,⟨(R u104 (R u101 Z1933 101) 104),Z6454,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2829,Z7654,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z443 65),Z4184,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5469 u100 100) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2194 u44 44),Z6842,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3052⟩,⟨⟨Z717,(R (R Z4573 u100 100) u120 120),Z717,Z717⟩,⟨Z1476,(R Z5813 u120 120),Z1476,Z1476⟩,⟨Z2379,(R (R Z7071 u16 16) u80 80),Z2379,Z2379⟩,Z3277⟩,⟨⟨Z985,(R Z4805 u8 8),Z985,Z985⟩,⟨(R u91 Z1598 91),(R (R Z6233 u16 16) u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2623 116),(R (R Z7409 u16 16) u80 80),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 Z1031 116),(R (R Z4866 u8 8) u100 100),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6308 u16 16) u80 80),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2706 37),(R (R Z7450 u16 16) u80 80),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z193 u100 100),Z3830,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u85 Z1186 85),Z5172,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1995 101),Z6666,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2927 57),Z7760,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4332 u100 100),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1368 27),(R Z5598 u100 100),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z6937 u16 16) u80 80),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3155⟩,⟨⟨(R u65 Z859 65),(R Z4680 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1522,(R (R Z5969 u16 16) u80 80),Z1522,Z1522⟩,⟨Z2430,Z7128,Z2430,Z2430⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1107,(R (R Z4899 u8 8) u120 120),Z1107,Z1107⟩,⟨Z1786,(R (R Z6337 u16 16) u80 80),Z1786,Z1786⟩,⟨Z2760,(R (R (R Z7487 u16 16) u80 80) u128 128),Z2760,Z2760⟩⟩,⟨⟨(R Z322 u8 8),Z3873,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1214,Z5301,Z1214,Z1214⟩,⟨(R u121 Z2096 121),(R Z6730 u128 128),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2948 57)⟩,⟨⟨Z618,(R Z4432 u100 100),Z618,Z618⟩,⟨(R u91 Z1392 91),(R Z5734 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2311 101),Z6977,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3206 u128 128)⟩,⟨⟨Z909,(R Z4738 u8 8),Z909,Z909⟩,⟨Z1540,Z6062,Z1540,Z1540⟩,⟨Z2541,(R (R Z7304 u16 16) u80 80),Z2541,Z2541⟩,Z3432⟩⟩,⟨⟨⟨Z88,Z3745,Z88,Z88⟩,⟨(R u85 Z1128 85),(R Z5052 u120 120),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1889 101),Z6365,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2802 u120 120),Z7552,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4044 u8 8),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1241,Z5402,Z1241,Z1241⟩,⟨(R u108 Z2154 108),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z679,Z4524,Z679,Z679⟩,⟨(R u91 Z1424 91),(R Z5773 u100 100),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2350 u38 38),Z7024,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3265⟩,⟨⟨(R u27 Z947 27),(R (R Z4780 u8 8) u120 120),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u27 Z1570 27),Z6129,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2581 116),Z7367,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3512⟩⟩,⟨⟨⟨Z139,Z3789,Z139,Z139⟩,⟨Z1154,Z5115,Z1154,Z1154⟩,⟨(R u101 Z1937 101),Z6496,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2847,Z7675,Z2847,Z2847⟩⟩,⟨⟨(R u74 Z497 74),(R Z4240 u120 120),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1307,(R Z5490 u120 120),Z1307,Z1307⟩,⟨(R u108 Z2201 108),Z6869,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨Z742,(R Z4588 u100 100),Z742,Z742⟩,⟨(R u85 Z1487 85),(R Z5849 u120 120),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2388,(R (R Z7077 u16 16) u80 80),Z2388,Z2388⟩,Z3281⟩,⟨⟨Z995,(R Z4810 u8 8),Z995,Z995⟩,⟨Z1628,Z6237,Z1628,Z1628⟩,⟨(R u116 Z2630 116),(R (R Z7425 u16 16) u80 80),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1036,(R Z4874 u8 8),Z1036,Z1036⟩,⟨Z1726,(R (R Z6312 u16 16) u80 80),Z1726,Z1726⟩,⟨(R Z2722 u21 21),(R (R Z7456 u16 16) u80 80),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z247,Z3840,Z247,Z247⟩,⟨(R u85 Z1190 85),(R Z5187 u120 120),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1999 101),Z6702,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2932 121),Z7782,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4360,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),(R (R Z5668 u100 100) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R Z6944 u16 16) u80 80),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3173⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4696 u120 120),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1528,Z5973,Z1528,Z1528⟩,⟨Z2434,Z7140,Z2434,Z2434⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1111,(R Z4903 u8 8),Z1111,Z1111⟩,⟨Z1791,(R (R Z6341 u16 16) u80 80),Z1791,Z1791⟩,⟨Z2771,Z7503,Z2771,Z2771⟩⟩,⟨⟨Z331,Z3880,Z331,Z331⟩,⟨(R Z1224 u8 8),(R Z5353 u100 100),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2117,Z6767,Z2117,Z2117⟩,(R u57 Z2952 57)⟩,⟨⟨Z642,(R Z4456 u120 120),Z642,Z642⟩,⟨(R u27 Z1396 27),Z5742,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2320 101),Z6982,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3210 u128 128)⟩,⟨⟨Z922,(R Z4751 u8 8),Z922,Z922⟩,⟨Z1544,Z6080,Z1544,Z1544⟩,⟨Z2560,Z7310,Z2560,Z2560⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3750,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1132,Z5071,Z1132,Z1132⟩,⟨(R u101 Z1894 101),Z6382,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2806,Z7558,Z2806,Z2806⟩⟩,⟨⟨(R u104 Z398 104),Z4112,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R Z1251 u120 120),Z5415,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6803,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u74 Z702 74),(R Z4540 u120 120),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1428 91),(R (R Z5783 u100 100) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2358,(R Z7036 u128 128),Z2358,Z2358⟩,Z3269⟩,⟨⟨(R u91 Z967 91),(R Z4784 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1584 91),Z6145,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2586,(R Z7391 u128 128),Z2586,Z2586⟩,Z3543⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3811,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1168,Z5136,Z1168,Z1168⟩,⟨(R u101 Z1941 101),Z6534,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2854 u120 120),Z7691,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u74 Z506 74),Z4272,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R Z1331 u10 10),Z5508,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2214,(R Z6882 u128 128),Z2214,Z2214⟩,(R u57 Z3106 57)⟩,⟨⟨Z764,Z4616,Z764,Z764⟩,⟨Z1501,(R Z5859 u120 120),Z1501,Z1501⟩,⟨Z2403,Z7083,Z2403,Z2403⟩,Z3288⟩,⟨⟨(R Z1011 u52 52),(R Z4832 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1643,Z6284,Z1643,Z1643⟩,⟨(R u116 Z2675 116),(R (R Z7432 u16 16) u80 80),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1083 85),(R Z4883 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1737 u38 38),(R (R Z6325 u16 16) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7474 u16 16) u80 80),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z272 u38 38),Z3859,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1201,(R Z5198 u100 100),Z1201,Z1201⟩,⟨(R (R u104 (R Z2058 u100 100) 104) u120 120),Z6717,(R (R u104 (R Z2058 u100 100) 104) u120 120),(R (R u104 (R Z2058 u100 100) 104) u120 120)⟩,⟨(R u121 Z2936 121),(R Z7790 u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u44 44),(R Z4384 u100 100),(R (R (R Z588 u10 10) u16 16) u44 44),(R (R (R Z588 u10 10) u16 16) u44 44)⟩,⟨(R u91 Z1383 91),(R Z5710 u100 100),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2284 37),Z6949,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3181⟩,⟨⟨Z894,(R Z4716 u120 120),Z894,Z894⟩,⟨Z1532,Z5993,Z1532,Z1532⟩,⟨(R u104 Z2463 104),(R Z7166 u128 128),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1115,(R Z5008 u120 120),Z1115,Z1115⟩,⟨(R Z1815 u100 100),(R (R (R Z6345 u16 16) u80 80) u128 128),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2778 u38 38),Z7513,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z347 u69 69),Z3891,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1228,Z5372,Z1228,Z1228⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z6781 u16 16) u80 80),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u57 Z2956 57)⟩,⟨⟨Z656,Z4472,Z656,Z656⟩,⟨(R u27 Z1400 27),Z5750,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2330,Z6996,Z2330,Z2330⟩,Z3251⟩,⟨⟨Z930,(R Z4761 u8 8),Z930,Z930⟩,⟨Z1548,Z6105,Z1548,Z1548⟩,⟨(R Z2567 u52 52),Z7337,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1136,(R Z5084 u120 120),Z1136,Z1136⟩,⟨(R u101 Z1899 101),Z6394,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2811,Z7643,Z2811,Z2811⟩⟩,⟨⟨(R Z429 u10 10),Z4164,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5454 u100 100),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2170,Z6824,Z2170,Z2170⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z707,(R Z4560 u100 100),Z707,Z707⟩,⟨Z1447,(R Z5787 u100 100),Z1447,Z1447⟩,⟨Z2374,Z7059,Z2374,Z2374⟩,Z3273⟩,⟨⟨(R u91 Z977 91),(R Z4801 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1591 91),Z6162,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2616 u52 52),(R (R Z7402 u16 16) u80 80),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3550⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3817,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1176 85),Z5142,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1971 37),Z6560,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2858,Z7735,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z510 74),Z4292,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1348,(R Z5544 u100 100),Z1348,Z1348⟩,⟨(R u108 Z2255 108),(R (R Z6917 u16 16) u80 80),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z770,Z4648,Z770,Z770⟩,⟨Z1507,Z5872,Z1507,Z1507⟩,⟨Z2409,Z7089,Z2409,Z2409⟩,Z3321⟩,⟨⟨(R u116 Z1019 116),(R (R Z4855 u8 8) u120 120),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z6296 u16 16) u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R Z7438 u16 16) u80 80),(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 Z1028 116),(R (R Z4862 u8 8) u100 100),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6305 u16 16) u80 80),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R Z7444 u16 16) u80 80),(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩⟩,⟨⟨(R Z190 u100 100),Z3824,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1182,(R Z5155 u100 100),Z1182,Z1182⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6597 u128 128),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R (R Z2885 u40 40) u52 52),Z7756,(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩⟩,⟨⟨(R u91 Z541 91),Z4316,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1355,(R Z5549 u100 100),Z1355,Z1355⟩,⟨(R u108 Z2265 108),(R (R Z6934 u16 16) u80 80),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z775 u80 80),Z4668,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1516,Z5954,Z1516,Z1516⟩,⟨Z2424,Z7118,Z2424,Z2424⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3652,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4892 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1763,(R (R Z6330 u16 16) u80 80),Z1763,Z1763⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7481 u16 16) u80 80),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z297 u69 69),Z3864,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1208,Z5266,Z1208,Z1208⟩,⟨(R (R u104 (R Z2063 u100 100) 104) u120 120),Z6725,(R (R u104 (R Z2063 u100 100) 104) u120 120),(R (R u104 (R Z2063 u100 100) 104) u120 120)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4416,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1389 91),(R Z5715 u100 100),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2304 101),Z6972,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3203⟩,⟨⟨Z905,Z4732,Z905,Z905⟩,⟨Z1537,(R (R Z6043 u16 16) u80 80),Z1537,Z1537⟩,⟨(R u57 Z2499 57),(R (R Z7298 u16 16) u80 80),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3388⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3724,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 Z1125 85),Z5039,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1880 37),Z6357,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2797,Z7528,Z2797,Z2797⟩⟩,⟨⟨Z380,(R (R Z4036 u8 8) u120 120),Z380,Z380⟩,⟨Z1235,(R Z5399 u120 120),Z1235,Z1235⟩,⟨Z2148,(R (R Z6788 u16 16) u80 80),Z2148,Z2148⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z669 u69 69),Z4512,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1421 91),(R (R Z5770 u100 100) u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,Z7007,Z2342,Z2342⟩,(R Z3260 u128 128)⟩,⟨⟨Z935,(R Z4776 u8 8),Z935,Z935⟩,⟨(R u27 Z1560 27),Z6113,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2578 116),Z7357,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3783,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,Z5104,Z1141,Z1141⟩,⟨(R u104 (R u101 Z1934 101) 104),Z6457,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2830,Z7655,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z450 65),Z4188,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5472 u100 100),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2195 u44 44),Z6846,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R Z721 u80 80),(R (R Z4576 u100 100) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u85 Z1481 85),Z5841,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2380,(R (R Z7072 u16 16) u80 80),Z2380,Z2380⟩,Z3278⟩,⟨⟨Z989,(R Z4806 u8 8),Z989,Z989⟩,⟨Z1606,(R (R Z6234 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u116 Z2624 116),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1033 116),(R (R Z4867 u8 8) u100 100),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6309 u16 16) u80 80),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2708 37),(R (R Z7451 u16 16) u80 80),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3833,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1187 85),(R Z5174 u120 120),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1996 101),(R Z6670 u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2929 57),(R Z7762 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4336,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1372 27),(R (R Z5613 u100 100) u120 120),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2272 108),(R (R Z6940 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3158⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4684,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1524,(R (R Z5970 u16 16) u80 80),Z1524,Z1524⟩,⟨Z2431,Z7131,Z2431,Z2431⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R (R Z4900 u8 8) u120 120),Z1108,Z1108⟩,⟨Z1787,(R (R Z6338 u16 16) u80 80),Z1787,Z1787⟩,⟨Z2764,(R (R (R Z7488 u16 16) u80 80) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R Z323 u8 8),Z3874,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1216,(R Z5317 u100 100),Z1216,Z1216⟩,⟨(R u121 Z2102 121),(R (R Z6733 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2949 57)⟩,⟨⟨Z619,Z4436,Z619,Z619⟩,⟨(R u91 Z1393 91),Z5735,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),Z6979,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3207 u128 128)⟩,⟨⟨Z911,(R Z4748 u8 8),Z911,Z911⟩,⟨Z1541,Z6064,Z1541,Z1541⟩,⟨Z2547,(R (R Z7305 u16 16) u80 80),Z2547,Z2547⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3746,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1129 85),(R Z5053 u120 120),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1890 101),Z6377,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2803 u120 120),Z7554,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u104 Z389 104),Z4080,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1244,(R Z5412 u120 120),Z1244,Z1244⟩,⟨(R u108 Z2155 108),Z6795,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z680,Z4528,Z680,Z680⟩,⟨(R u91 Z1425 91),(R Z5778 u100 100),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2351 u38 38),Z7025,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3266⟩,⟨⟨(R u27 Z953 27),(R Z4781 u8 8),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u27 Z1571 27),Z6130,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2582 116),Z7385,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3528⟩⟩,⟨⟨⟨Z141,Z3792,Z141,Z141⟩,⟨Z1157,Z5116,Z1157,Z1157⟩,⟨(R u101 Z1938 101),Z6498,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2850,Z7676,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z499 74),Z4248,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1328 u10 10),Z5492,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u108 Z2203 108),Z6871,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u108 Z3094 108)⟩,⟨⟨Z744,Z4596,Z744,Z744⟩,⟨(R u85 Z1493 85),Z5850,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2389,(R (R Z7079 u16 16) u80 80),Z2389,Z2389⟩,Z3282⟩,⟨⟨Z1000,(R Z4811 u8 8),Z1000,Z1000⟩,⟨(R Z1629 u16 16),Z6249,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2632,(R (R Z7428 u16 16) u80 80),Z2632,Z2632⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1070 85),(R Z4875 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1734 u38 38),(R (R Z6313 u16 16) u80 80),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2729 101),(R (R Z7458 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3841,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1193,(R Z5188 u120 120),Z1193,Z1193⟩,⟨(R u101 Z2000 101),(R Z6706 u128 128),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2933 121),Z7785,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4364,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),(R Z5671 u100 100),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2276,(R (R (R Z6945 u16 16) u80 80) u128 128),Z2276,Z2276⟩,Z3174⟩,⟨⟨Z883,Z4704,Z883,Z883⟩,⟨Z1529,Z5974,Z1529,Z1529⟩,⟨Z2435,(R Z7144 u128 128),Z2435,Z2435⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,Z4976,Z1112,Z1112⟩,⟨(R Z1812 u100 100),(R (R Z6342 u16 16) u80 80),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2774 u38 38),Z7506,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z332,Z3881,Z332,Z332⟩,⟨(R Z1225 u8 8),(R Z5363 u100 100),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2122,Z6774,Z2122,Z2122⟩,(R u57 Z2953 57)⟩,⟨⟨Z643,Z4460,Z643,Z643⟩,⟨(R u27 Z1397 27),(R Z5747 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2322 101),Z6986,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3211⟩,⟨⟨Z924,(R Z4753 u8 8),Z924,Z924⟩,⟨Z1545,Z6082,Z1545,Z1545⟩,⟨(R Z2563 u52 52),Z7311,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3754,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1133,Z5074,Z1133,Z1133⟩,⟨(R u101 Z1895 101),Z6384,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2807,(R Z7560 u128 128),Z2807,Z2807⟩⟩,⟨⟨(R Z400 u80 80),Z4116,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1252 u120 120),Z5416,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6819,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u74 Z703 74),Z4544,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1429 91),(R (R Z5784 u100 100) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2367,(R (R Z7053 u16 16) u80 80),Z2367,Z2367⟩,Z3270⟩,⟨⟨(R u91 Z970 91),(R Z4796 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1585 91),Z6146,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2592,(R (R Z7399 u16 16) u80 80),Z2592,Z2592⟩,Z3545⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3813,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1170 u21 21),(R Z5138 u100 100),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1958,Z6550,Z1958,Z1958⟩,⟨(R Z2855 u120 120),Z7694,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4276 u100 100),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1344,(R Z5511 u100 100),Z1344,Z1344⟩,⟨Z2222,(R (R Z6886 u16 16) u80 80),Z2222,Z2222⟩,(R u57 Z3111 57)⟩,⟨⟨Z765,Z4620,Z765,Z765⟩,⟨Z1503,(R Z5869 u120 120),Z1503,Z1503⟩,⟨Z2404,Z7084,Z2404,Z2404⟩,Z3290⟩,⟨⟨(R Z1013 u52 52),(R (R Z4839 u8 8) u100 100),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1653 u80 80),(R (R Z6293 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u116 Z2677 116),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4887 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1759 u100 100),(R (R Z6326 u16 16) u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u101 Z2738 101),(R (R Z7476 u16 16) u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z287,Z3860,Z287,Z287⟩,⟨Z1202,Z5211,Z1202,Z1202⟩,⟨(R u104 (R Z2059 u100 100) 104),Z6719,(R u104 (R Z2059 u100 100) 104),(R u104 (R Z2059 u100 100) 104)⟩,⟨(R u121 Z2938 121),(R Z7796 u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4388,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1384 91),(R Z5711 u100 100),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2285 37),Z6953,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3192⟩,⟨⟨Z896,(R Z4720 u120 120),Z896,Z896⟩,⟨Z1533,Z6005,Z1533,Z1533⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R Z7293 u16 16) u80 80),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1117 u21 21),Z5010,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1817,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1817,Z1817⟩,⟨(R Z2779 u38 38),Z7519,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z348 u69 69),(R Z3992 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1229,(R Z5375 u100 100),Z1229,Z1229⟩,⟨(R (R Z2143 u10 10) u44 44),(R (R Z6782 u16 16) u80 80),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R u121 Z2973 121)⟩,⟨⟨Z660,Z4492,Z660,Z660⟩,⟨(R u27 Z1401 27),Z5751,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2332,Z6998,Z2332,Z2332⟩,Z3252⟩,⟨⟨Z931,(R Z4762 u8 8),Z931,Z931⟩,⟨Z1553,(R (R Z6109 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u116 Z2568 116),Z7343,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3775,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1137,Z5093,Z1137,Z1137⟩,⟨(R u101 Z1901 101),(R Z6398 u128 128),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2813,Z7646,Z2813,Z2813⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4168,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5460 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2181,Z6827,Z2181,Z2181⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u74 Z714 74),(R Z4564 u100 100),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1469 u21 21),(R Z5788 u100 100),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2376,Z7063,Z2376,Z2376⟩,Z3274⟩,⟨⟨(R u91 Z979 91),(R Z4802 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1592 91),(R Z6166 u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2618 u52 52),(R (R Z7405 u16 16) u80 80),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3551⟩⟩,⟨⟨⟨Z173,Z3818,Z173,Z173⟩,⟨(R u85 Z1177 85),(R Z5144 u120 120),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1972 37),(R Z6566 u128 128),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2861,Z7736,Z2861,Z2861⟩⟩,⟨⟨(R u74 Z511 74),(R Z4300 u120 120),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u74 Z1350 74),(R Z5545 u100 100),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2256 108),Z6922,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z771 u80 80),Z4652,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1508,Z5882,Z1508,Z1508⟩,⟨Z2411,Z7108,Z2411,Z2411⟩,Z3322⟩,⟨⟨(R u116 Z1022 116),(R Z4856 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z6301 u16 16) u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R u116 Z2695 116) u120 120),(R (R Z7439 u16 16) u80 80),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3594⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32189 ok32189)
