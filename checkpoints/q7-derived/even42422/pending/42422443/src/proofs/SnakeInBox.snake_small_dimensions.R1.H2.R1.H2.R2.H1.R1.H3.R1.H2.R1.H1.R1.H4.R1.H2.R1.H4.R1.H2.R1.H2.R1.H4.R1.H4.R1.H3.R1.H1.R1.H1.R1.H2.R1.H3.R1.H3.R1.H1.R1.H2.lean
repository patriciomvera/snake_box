import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s32800 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 8781713150650979549278) (lf 57349)) (node (lf 11342766243) (lf 1008913531397734458) (lf 11342766243) (lf 11342766243)) (node (lf 8412670172896167502018) (lf 8412616112101741101100) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497681061) (lf 7674512145478718750734) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 9740205152083657170950) (lf 3359063) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 855780697969049742) (lf 1117010364661170262) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832738501) (lf 8486529204579442917448) (lf 14832738501) (lf 14832738501)) (node (lf 9298226494919463764140) (lf 8117450179329202356244) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83418980840616371656237060) (lf 1035935126880305176) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8120705081) (lf 7822194192156302082076) (lf 8120705081) (lf 8120705081)) (node (lf 1761367) (lf 90169080578056) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 130853695766576) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506572230805) (lf 954870334661230632) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100905971885) (lf 9372080983420424912926) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103053766813) (lf 8781316788803793485836) (lf 139103053766813) (lf 139103053766813)) (node (lf 14093889002893577404478) (lf 114362363281476) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 1335435) (lf 3195173) (lf 1335435) (lf 1335435)) (node (lf 89462576903014139050622984) (lf 1008911878976176192) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8486466157489772093634) (lf 9298185928430976794668) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131407143297191) (lf 8191093037137563779086) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1171595) (lf 3490145) (lf 1171595) (lf 1171595)) (node (lf 11879702701) (lf 1117018061242564708) (lf 11879702701) (lf 11879702701)) (node (lf 14966989007) (lf 9150621011627589025888) (lf 14966989007) (lf 14966989007)) (node (lf 1144045712696983726) (lf 8781650059574266019860) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5838725143) (lf 864776899690758172) (lf 5838725143) (lf 5838725143)) (node (lf 11585104751533025091610) (lf 7084387479601361141788) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 15101255881) (lf 96766150443016) (lf 15101255881) (lf 15101255881)) (node (lf 2056315) (lf 122059079008326) (lf 2056315) (lf 2056315))) (node (node (lf 87421577519247) (lf 900827139401121836) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 7084360464600666636328) (lf 4228243487) (lf 4228243487)) (node (lf 105785658228184424664121374) (lf 120955675049996) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8658083965) (lf 140752253354076) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 1008916280780783688) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 7822320306140008218676) (lf 13490512069) (lf 13490512069)) (node (lf 991333) (lf 84672327663636) (lf 991333) (lf 991333))) (node (node (lf 13892837519) (lf 3473785) (lf 13892837519) (lf 13892837519)) (node (lf 11363716797751741415444) (lf 7379400274593406222360) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 15101206729) (lf 8117197971152999383048) (lf 15101206729) (lf 15101206729)) (node (lf 892977) (lf 129752707727386) (lf 892977) (lf 892977))) (node (node (lf 10268893321) (lf 1135014318951071772) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860085) (lf 9150539909450900865052) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117015867253227720) (lf 8117450172732132589576) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 70926889607261) (lf 140753327095916) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 15235080355) (lf 1026916381881040942) (lf 15235080355) (lf 15235080355)) (node (lf 96718788228421268288241712) (lf 8486403086197690269736) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70925010313297) (lf 120955675049996) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658034753) (lf 7674737355146901635140) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 1026937272601968724) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925325) (lf 9298167925027583557696) (lf 1925325) (lf 1925325)) (node (lf 16040943843) (lf 6493992585651732906004) (lf 16040943843) (lf 16040943843))) (node (node (lf 114361021612168) (lf 3539327) (lf 114361021612168) (lf 114361021612168)) (node (lf 516119) (lf 6420223628153316507676) (lf 516119) (lf 516119)) (node (lf 12544308438262509879316) (lf 81372987424776) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056419) (lf 1441840) (lf 2056419) (lf 2056419))) (node (node (lf 8043618172539944263818) (lf 1116999920575774750) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557187757) (lf 9372080982320913285148) (lf 106115557187757) (lf 106115557187757)) (node (lf 14967070875) (lf 8781713103371979554824) (lf 14967070875) (lf 14967070875)) (node (lf 141304224719037) (lf 8707854084876131860516) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125906229436579) (lf 1035926879670681652) (lf 125906229436579) (lf 125906229436579)) (node (lf 1153027620231119024) (lf 9150611973642008690728) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913040483) (lf 8781541968785162420236) (lf 6913040483) (lf 6913040483)) (node (lf 1157564759124213952) (lf 8117504250012521594950) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 286727) (lf 3162383) (lf 286727) (lf 286727)) (node (lf 11745419427) (lf 1116994971498381370) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172895966150788) (lf 9371846803936382615596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497435301) (lf 90169483231246) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10268778629) (lf 3539287) (lf 10268778629) (lf 10268778629)) (node (lf 1071961176664227982) (lf 1144031966183538774) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832738445) (lf 9150620998433449492552) (lf 14832738445) (lf 14832738445)) (node (lf 7449960495) (lf 7674737328758622568468) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516071190661) (lf 1135014318682636312) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526453) (lf 9150359765465805717532) (lf 12953526453) (lf 12953526453)) (node (lf 14430134471) (lf 107761266884616) (lf 14430134471) (lf 14430134471)) (node (lf 16980549861) (lf 122058407919676) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914386137229) (lf 1026927928699289640) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298023808194401697964) (lf 7895981175048344272936) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139103053717661) (lf 6936669403027247153164) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358887647) (lf 114362497499206) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597603) (lf 3457325) (lf 1597603) (lf 1597603)) (node (lf 101716705222821) (lf 1035935129564659776) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646665) (lf 9372080991117006307372) (lf 1646665) (lf 1646665)) (node (lf 130857387475110) (lf 108861181181966) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 1206988890263601156) (lf 3309933) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 106114751766697) (lf 1144039659006836836) (lf 106114751766697) (lf 106114751766697)) (node (lf 16040714439) (lf 9150621013826612281444) (lf 16040714439) (lf 16040714439)) (node (lf 9372022478413690945710) (lf 1261594) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429659287) (lf 954848892238331932) (lf 14429659287) (lf 14429659287)) (node (lf 104466222637210) (lf 9150422815860589019164) (lf 104466222637210) (lf 104466222637210)) (node (lf 14430052505) (lf 120955406614536) (lf 14430052505) (lf 14430052505)) (node (lf 8523833403) (lf 120960238452816) (lf 8523833403) (lf 8523833403))) (node (node (lf 122608365592731) (lf 1026915282369413164) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575599) (lf 7822257249148155150376) (lf 12953575599) (lf 12953575599)) (node (lf 140202699612319) (lf 140746884644876) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023808609) (lf 8191237171017337569328) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 33538124849165) (lf 1035937878545055816) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512009) (lf 9150485882748046737466) (lf 13490512009) (lf 13490512009)) (node (lf 8120999977) (lf 9445426601454356086804) (lf 8120999977) (lf 8120999977))) (node (node (lf 14026924173) (lf 3219847) (lf 14026924173) (lf 14026924173)) (node (lf 101716973625493) (lf 8265042148516679974936) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698586323) (lf 5460875831733246869512) (lf 14698586323) (lf 14698586323)) (node (lf 1056849) (lf 9445615755937240875034) (lf 1056849) (lf 1056849))) (node (node (lf 12416393353) (lf 810734803673841694) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977645) (lf 9371909845535072895004) (lf 35738221977645) (lf 35738221977645)) (node (lf 1117015867253129368) (lf 7674737322161552801800) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 114852675792889672658288700) (lf 107763145932836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 24741763391493) (lf 878304193998700596) (lf 24741763391493) (lf 24741763391493)) (node (lf 11806492703664571351088) (lf 8265096200508301541416) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1585337444088905808) (lf 7231916387398939181068) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 141304359002337) (lf 9445624786226239815748) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 13355786375) (lf 13355786375)) (node (lf 1062946280693858444) (lf 1117009265149542484) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925327) (lf 8265096218100487585864) (lf 1925327) (lf 1925327)) (node (lf 8389501029) (lf 8707601874500905631764) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403094675) (lf 810731505138958360) (lf 10403094675) (lf 10403094675)) (node (lf 1515671) (lf 7822176177757792567324) (lf 1515671) (lf 1515671)) (node (lf 14295916693) (lf 7305577260705321746440) (lf 14295916693) (lf 14295916693)) (node (lf 2007157) (lf 1704016) (lf 2007157) (lf 2007157))) (node (node (lf 15944730714125) (lf 1144021518340046878) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399665309) (lf 9150341752166807830558) (lf 103916399665309) (lf 103916399665309)) (node (lf 1810525) (lf 7231763265011608305676) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 107763951239216) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125905424130181) (lf 1135006071473012788) (lf 125905424130181) (lf 125905424130181)) (node (lf 1614019) (lf 9298275998224501112872) (lf 1614019) (lf 1614019)) (node (lf 15369789603) (lf 8781587004781436207116) (lf 15369789603) (lf 15369789603)) (node (lf 3318163) (lf 8707854103567829532742) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 1204357) (lf 1204357)) (node (lf 15503515783) (lf 1144016569262653498) (lf 15503515783) (lf 15503515783)) (node (lf 98530627489893313900199942) (lf 9298113870836938735660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062975421309026468) (lf 107761669537806) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 13490135177) (lf 3277149) (lf 13490135177) (lf 13490135177)) (node (lf 35737416622121) (lf 1117015862219309152) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376005711) (lf 8412724220483030745172) (lf 6376005711) (lf 6376005711)) (node (lf 7449731119) (lf 9445624759837960749076) (lf 7449731119) (lf 7449731119))) (node (node (lf 7822122132367603810436) (lf 756690508633669660) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526441) (lf 8264925057125391384604) (lf 12953526441) (lf 12953526441)) (node (lf 122609976631495) (lf 122054918258696) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547829) (lf 114362363281476) (lf 16443547829) (lf 16443547829))) (node (node (lf 846763051944411276) (lf 1134999474403246120) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9298023808193998979228) (lf 9150359772062875484200) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9298167940976811278492) (lf 9445426597056309575692) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 140203773386943) (lf 140750776959046) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 1409359877) (lf 1409359877)) (node (lf 6789194545579406164104) (lf 1135014321366990912) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436416071) (lf 9150539919346505515054) (lf 5436416071) (lf 5436416071)) (node (lf 6913040457) (lf 7674728318260832927758) (lf 6913040457) (lf 6913040457))) (node (node (lf 11611119757) (lf 3539315) (lf 11611119757) (lf 11611119757)) (node (lf 864788446912544936) (lf 1135033563021803622) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16040714383) (lf 5460866824533992112136) (lf 16040714383) (lf 16040714383)) (node (lf 7449976881) (lf 114359544709146) (lf 7449976881) (lf 7449976881))) (node (node (lf 14429708439) (lf 1026906486276390940) (lf 14429708439) (lf 14429708439)) (node (lf 137451705688218) (lf 7822320292945868685340) (lf 137451705688218) (lf 137451705688218)) (node (lf 15101239449) (lf 7674638242969750470664) (lf 15101239449) (lf 15101239449)) (node (lf 16980598971) (lf 122060555403356) (lf 16980598971) (lf 16980598971))) (node (node (lf 999886538786652302) (lf 1135001673426501676) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819325087) (lf 7379562412976084877352) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918371161194654) (lf 7305649320498383061004) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023611969) (lf 8781587024572645507120) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865974057410572) (lf 1135017070347386952) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027399305) (lf 8486511182484352008250) (lf 14027399305) (lf 14027399305)) (node (lf 598057) (lf 103364025614356) (lf 598057) (lf 598057))) (node (node (lf 11879424137) (lf 3441021) (lf 11879424137) (lf 11879424137)) (node (lf 134702322458773) (lf 6641539521041959993372) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569875) (lf 6936615357632695353352) (lf 14698569875) (lf 14698569875)) (node (lf 1007733) (lf 103365099356196) (lf 1007733) (lf 1007733))) (node (node (lf 85232590831888008332066826) (lf 954849991749959710) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723839311917) (lf 9298167905236374257692) (lf 68723839311917) (lf 68723839311917)) (node (lf 6241869851) (lf 8117504215927661133832) (lf 6241869851) (lf 6241869851)) (node (lf 141304224768237) (lf 7231916400593078714404) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88255274414894044227608610) (lf 900827139937992756) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557171377) (lf 9371900844932887904296) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321425) (lf 7305793435686459179020) (lf 15101321425) (lf 15101321425)) (node (lf 141304358772929) (lf 9445669822222513602628) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13355901063) (lf 3211601) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060943) (lf 1144030862913814612) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 9298113886230101524552) (lf 1925339) (lf 1925339)) (node (lf 13429788191944845590572) (lf 120956211920916) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14161240211) (lf 900803497686532120) (lf 14161240211) (lf 14161240211)) (node (lf 104465954029718) (lf 8486258964412544385052) (lf 104465954029718) (lf 104465954029718)) (node (lf 16443482325) (lf 8781316786604770230280) (lf 16443482325) (lf 16443482325)) (node (lf 8121131061) (lf 1949806) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129237069837) (lf 810740301231980584) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021021) (lf 9150359766565317345310) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725987057693) (lf 5682263784414951669772) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131228) (lf 130853695766576) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8412526040113757855906) (lf 864793392365174842) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 6862999537914772619308) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 8781641047976964751372) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 9445723872015111913552) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 954868683447631936) (lf 26940786647049) (lf 26940786647049)) (node (lf 127008023060679) (lf 8412724198492798189612) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 130851414065166) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 3211615) (lf 106507) (lf 106507)) (node (lf 3288703017) (lf 1144037459983581280) (lf 3288703017) (lf 3288703017)) (node (lf 5302181903) (lf 9372062998708729348180) (lf 5302181903) (lf 5302181903)) (node (lf 140203773452495) (lf 9445669795834234535956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7822230220957885309060) (lf 878297595318222876) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622825) (lf 7084360458003596869660) (lf 16711622825) (lf 16711622825)) (node (lf 15101255893) (lf 90169080578056) (lf 15101255893) (lf 15101255893)) (node (lf 17249018101) (lf 130855037943876) (lf 17249018101) (lf 17249018101))) (node (node (lf 8117414155484147122316) (lf 783720902490964012) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 7895990182247599030312) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701911) (lf 103363488743436) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153061708313116862) (lf 130855843250256) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 828759099802173576) (lf 954873085252239432) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 44535120437257) (lf 9298276001523035996206) (lf 44535120437257) (lf 44535120437257)) (node (lf 843817) (lf 9445615749340171108366) (lf 843817) (lf 843817))) (node (node (lf 9961593105863866925062) (lf 3375481) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 33538661720085) (lf 1144050654123114616) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448521) (lf 6493884492663606050824) (lf 14027448521) (lf 14027448521)) (node (lf 8657952849) (lf 8707601877799440515098) (lf 8657952849) (lf 8657952849))) (node (node (lf 1261038683667218452) (lf 1116978478823964700) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 35738222026781) (lf 9150485866255372320796) (lf 35738222026781) (lf 35738222026781)) (node (lf 16711950537) (lf 7231970428395444469768) (lf 16711950537) (lf 16711950537)) (node (lf 16846250171) (lf 129757271130206) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140077751713934) (lf 900827139535339566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 9371810772940340330536) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 103363488743436) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 8781650074967428808752) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1006706695) (lf 1006706695)) (node (lf 130304812916909) (lf 1144024269602144328) (lf 130304812916909) (lf 130304812916909)) (node (lf 12175328519692063621130) (lf 8265042170506912530496) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7449976939) (lf 122055723565076) (lf 7449976939) (lf 7449976939))) (node (node (lf 96766553849992) (lf 3383707) (lf 96766553849992) (lf 96766553849992)) (node (lf 1098979476296204436) (lf 9150296715071022415900) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 51132995510293) (lf 9445372551661757775880) (lf 51132995510293) (lf 51132995510293)) (node (lf 1666398940121808978) (lf 122056797306916) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 120407194820755) (lf 1008913529518686238) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570810909) (lf 9150620974244193681436) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846135515) (lf 8707854069482969071624) (lf 16846135515) (lf 16846135515)) (node (lf 139105067180221) (lf 8117450188125295378468) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88255274414894044227608580) (lf 1008905281906409524) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 869299194305118384) (lf 9150593959243499175976) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17248821469) (lf 8781532961585907662860) (lf 17248821469) (lf 17248821469)) (node (lf 141303956119745) (lf 9445723865418042146884) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 40134926082057) (lf 3375445) (lf 40134926082057) (lf 40134926082057)) (node (lf 131404458762415) (lf 1026938372113596502) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027432133) (lf 8486511190180933402696) (lf 14027432133) (lf 14027432133)) (node (lf 1135037413930598604) (lf 7231916391796985692180) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46731190542357) (lf 1008889888743620632) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639449) (lf 6641602571436743295004) (lf 3825639449) (lf 3825639449)) (node (lf 16443416725) (lf 6936669400828223897608) (lf 16443416725) (lf 16443416725)) (node (lf 7852564565) (lf 114361021104176) (lf 7852564565) (lf 7852564565))) (node (node (lf 51131384569877) (lf 878307491728326696) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557073053) (lf 9371846796239801221150) (lf 106115557073053) (lf 106115557073053)) (node (lf 12839492374438441861148) (lf 7231790286609372577804) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9335178535360133824700) (lf 122058407919676) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526040113757855876) (lf 954865384912748602) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940559313576148996) (lf 9150422824656682041388) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693605) (lf 9445732841830971326476) (lf 7315693605) (lf 7315693605)) (node (lf 3227913) (lf 9445732885811436437596) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3260685) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 1026922978950807610) (lf 11745435815) (lf 11745435815)) (node (lf 7822338331541218279556) (lf 8486403088396713525292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909316706469) (lf 8191020979543525720078) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9740205152083657170948) (lf 3408215) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1071953480082833550) (lf 1135024763170685014) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15906480325) (lf 9150611991234194735176) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413527748780) (lf 8191237155624174780436) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 99516071190675) (lf 1116976279800709144) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825541145) (lf 7895981168451274506268) (lf 3825541145) (lf 3825541145)) (node (lf 1540282755446358038) (lf 1114120) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 16712114405) (lf 107764756545596) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914386186381) (lf 963862688562855976) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905971869) (lf 6862963506918730334248) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103322218709) (lf 9445399575458545303564) (lf 139103322218709) (lf 139103322218709)) (node (lf 14093889002893577273406) (lf 120959433146436) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1597579) (lf 3227941) (lf 1597579) (lf 1597579)) (node (lf 97318121824421) (lf 1008913531800387648) (lf 97318121824421) (lf 97318121824421)) (node (lf 7896134315035445444742) (lf 9150620983040286703660) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130857387704518) (lf 9445471634152094990350) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 1269899) (lf 3514795) (lf 1269899) (lf 1269899)) (node (lf 106114751783081) (lf 1117018065000661092) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040730831) (lf 9298194964217533874272) (lf 16040730831) (lf 16040730831)) (node (lf 1076488969238724782) (lf 9445732846229017837588) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10268893331) (lf 878307490923020316) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559963) (lf 7379535384781250838556) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711950551) (lf 103363220307976) (lf 16711950551) (lf 16711950551)) (node (lf 8523849851) (lf 129755660517446) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606218076311) (lf 954870334929666092) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341871) (lf 7379508369780556333096) (lf 8523341871) (lf 8523341871)) (node (lf 123710025097375) (lf 122055186694156) (lf 123710025097375) (lf 123710025097375)) (node (lf 70927023841377) (lf 140752387571806) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9463472261) (lf 3473723) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416805) (lf 1026930675532202056) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 8265042163909842763828) (lf 110514274869385) (lf 110514274869385)) (node (lf 827465) (lf 6936669407425293664276) (lf 827465) (lf 827465))) (node (node (lf 7600842271574514024582) (lf 3506553) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11363716799950764670996) (lf 7379454317788934766616) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1008921229322191048) (lf 8190984947447971807240) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8657936465) (lf 8117414153830718210074) (lf 8657936465) (lf 8657936465))) (node (node (lf 101715094446217) (lf 1144000076588236828) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064438813) (lf 9298113862040845713436) (lf 33539064438813) (lf 33539064438813)) (node (lf 1008923978503880856) (lf 8191237149027105013768) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70926889492573) (lf 140753461313646) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 124255955353763) (lf 1116988374428614702) (lf 124255955353763) (lf 124255955353763)) (node (lf 11806492703664705601592) (lf 9150485872852442087464) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12987084341976450695248) (lf 122055186694156) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 70926620958785) (lf 8117459212916736180292) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884109) (lf 1026937276360065108) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679499) (lf 9371954901322555981888) (lf 1679499) (lf 1679499)) (node (lf 16846282987) (lf 7231862348601457147924) (lf 16846282987) (lf 16846282987))) (node (node (lf 114361021595784) (lf 878287699444989976) (lf 114361021595784) (lf 114361021595784)) (node (lf 1396149973103722518) (lf 6641584557038233780252) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 12544308438262509764628) (lf 6493920521460625080328) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056403) (lf 1540156) (lf 2056403) (lf 2056403))) (node (node (lf 8043618171440365453450) (lf 1135014319085289502) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187741) (lf 6346436652957855711262) (lf 106115557187741) (lf 106115557187741)) (node (lf 14698569883) (lf 9445804897225986129928) (lf 14698569883) (lf 14698569883)) (node (lf 141304224653533) (lf 9445723847825856102436) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99517413531813) (lf 1035935128759353396) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153027620096901296) (lf 9150620980841263448104) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7181475939) (lf 9445624755439914237964) (lf 7181475939) (lf 7181475939)) (node (lf 1157564758855778496) (lf 8191291226307494019142) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 286739) (lf 3211535) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 1116999922454822970) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 8265096202707324796972) (lf 1630279) (lf 1630279)) (node (lf 134705543946405) (lf 1163278) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 92919001325701) (lf 3178845) (lf 92919001325701) (lf 92919001325701)) (node (lf 1450033) (lf 1026943869671735392) (lf 1450033) (lf 1450033)) (node (lf 15906480269) (lf 9371981927318366765128) (lf 15906480269) (lf 15906480269)) (node (lf 8523735143) (lf 8117459186528457113620) (lf 8523735143) (lf 8523735143))) (node (node (lf 117110136316053) (lf 1143997877564981272) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622761) (lf 9297933718055750565916) (lf 12416622761) (lf 12416622761)) (node (lf 14967038151) (lf 108860778528776) (lf 14967038151) (lf 14967038151)) (node (lf 16980549845) (lf 129754989428796) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506572181645) (lf 1035935127954047016) (lf 121506572181645) (lf 121506572181645)) (node (lf 9298023808194401697948) (lf 8264916056523206393896) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9298167940976811344076) (lf 7231817308207136849932) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304358887615) (lf 120959567364166) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121808009) (lf 1116998270033264704) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120453701) (lf 9150485876150976970798) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071983720075411622) (lf 120955809267726) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1206988891270258698) (lf 3285391) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879686313) (lf 1144039662764933220) (lf 11879686313) (lf 11879686313)) (node (lf 13893165199) (lf 9298276032309361573990) (lf 13893165199) (lf 13893165199)) (node (lf 909421) (lf 103364428267546) (lf 909421) (lf 909421))) (node (node (lf 10671546515) (lf 954870333855924252) (lf 10671546515) (lf 10671546515)) (node (lf 137451705696443) (lf 9297996768450533867548) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711868569) (lf 122054918258696) (lf 16711868569) (lf 16711868569)) (node (lf 17114833147) (lf 122059750096976) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606218043535) (lf 1026927928967725100) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575583) (lf 8486340035802906968104) (lf 12953575583) (lf 12953575583)) (node (lf 140202699579551) (lf 90169349013516) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808577) (lf 8707746005082144538672) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 1117002668079775816) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399365) (lf 9371846811632964010042) (lf 14027399365) (lf 14027399365)) (node (lf 6778593321) (lf 90169885884436) (lf 6778593321) (lf 6778593321))) (node (node (lf 11879440521) (lf 3375485) (lf 11879440521) (lf 11879440521)) (node (lf 103915996881045) (lf 8486403077401597247512) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 5682236760618164142088) (lf 14295916691) (lf 14295916691)) (node (lf 1056817) (lf 8191345245313766752282) (lf 1056817) (lf 1056817))) (node (node (lf 828746454143238280) (lf 864777999202385950) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738221977629) (lf 8412724189696705167388) (lf 35738221977629) (lf 35738221977629)) (node (lf 1117015867118911640) (lf 8117459179931387346952) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 114852675792889672121417788) (lf 108862657576996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 55528357437477) (lf 864790093830291508) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115691421873) (lf 8486457129393218813992) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321437) (lf 8117360102938608271372) (lf 15101321437) (lf 15101321437)) (node (lf 141304359002305) (lf 8117504248913009967172) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10134610055) (lf 3195211) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877965025420) (lf 1117009268907638868) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695883) (lf 8412670170690432434248) (lf 1695883) (lf 1695883)) (node (lf 7315693613) (lf 96766955749396) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161191059) (lf 878300893584719896) (lf 14161191059) (lf 14161191059)) (node (lf 1564839) (lf 7895963154052764991516) (lf 1564839) (lf 1564839)) (node (lf 121510330785989) (lf 7674512142180183867400) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389599349) (lf 1802332) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025429) (lf 774711504212951080) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021045) (lf 7895981169550786134046) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718605909) (lf 8117206980551277395980) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527037) (lf 114361021104176) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125906229502117) (lf 1135014320561684532) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 9372062974519473537064) (lf 1630403) (lf 1630403)) (node (lf 15772475619) (lf 9445669791436188024844) (lf 15772475619) (lf 15772475619)) (node (lf 3416479) (lf 8781641079862801956934) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1144021520219095098) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 8265105209906579554348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099004218327990436) (lf 120955809267726) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 13490266249) (lf 3293533) (lf 13490266249) (lf 13490266249)) (node (lf 3288719401) (lf 1117015865977405536) (lf 3288719401) (lf 3288719401)) (node (lf 5436465167) (lf 9298185950421209350228) (lf 5436465167) (lf 5436465167)) (node (lf 61030076833839) (lf 8117504222524730900500) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7822230220957885309074) (lf 878294296783290396) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526425) (lf 9150368772665060474908) (lf 12953526425) (lf 12953526425)) (node (lf 118211661586583) (lf 129751499767816) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443416757) (lf 120959433146436) (lf 16443416757) (lf 16443416757))) (node (node (lf 990878240020267148) (lf 1135014319756378152) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592315) (lf 9297933724652820332584) (lf 4362592315) (lf 4362592315)) (node (lf 9298154428528259072156) (lf 90169349013516) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153061709118554334) (lf 120960238452816) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 2483101701) (lf 3506485) (lf 2483101701) (lf 2483101701)) (node (lf 828759099802173604) (lf 1144019867797536832) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 44535120453641) (lf 9298113871936450363438) (lf 44535120453641) (lf 44535120453641)) (node (lf 6913040425) (lf 8117450176030667472910) (lf 6913040425) (lf 6913040425))) (node (node (lf 7527046286980775231620) (lf 3195253) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482805) (lf 1144040762276560998) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 76974940848136) (lf 1712209) (lf 1712209)) (node (lf 1056879) (lf 120956614574106) (lf 1056879) (lf 1056879))) (node (node (lf 14429642887) (lf 1026927927893983260) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 8265042150715703230492) (lf 1548349) (lf 1548349)) (node (lf 16711852233) (lf 8117360100739585015816) (lf 16711852233) (lf 16711852233)) (node (lf 17114816747) (lf 129757136912476) (lf 17114816747) (lf 17114816747))) (node (node (lf 999903581552459926) (lf 1135014320024813612) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325179) (lf 8265006128515753967656) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918371161129118) (lf 8117306059743079727116) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8658067577) (lf 8191345257408394657840) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511141) (lf 1144024264971190283) (lf 103915728511141) (lf 103915728511141)) (node (lf 936859236700815496) (lf 9150620990736868098106) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8120770601) (lf 107762072190996) (lf 8120770601) (lf 8120770601))) (node (node (lf 14026907785) (lf 3506557) (lf 14026907785) (lf 14026907785)) (node (lf 846777897163456660) (lf 7084261378811794538524) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8043744303020015894674) (lf 7231763262812585050120) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958563) (lf 107763145932836) (lf 958563) (lf 958563))) (node (node (lf 85232590957989897477251082) (lf 963857191004717086) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723839311901) (lf 9371954881531346681884) (lf 68723839311901) (lf 68723839311901)) (node (lf 6376087579) (lf 8191291192222633558024) (lf 6376087579) (lf 6376087579)) (node (lf 141304224768221) (lf 8117360116132747804708) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88255274378863047984037892) (lf 954862086377865268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728441) (lf 8486466136592473571368) (lf 141300197728441) (lf 141300197728441)) (node (lf 17248821471) (lf 7674728317161321299980) (lf 17248821471) (lf 17248821471)) (node (lf 141304224751841) (lf 8191345268403510935620) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13356032135) (lf 3244369) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567662002214) (lf 1144030866671910996) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1794187) (lf 9371900862525073948744) (lf 1794187) (lf 1794187)) (node (lf 139104127639781) (lf 129752305074196) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 945840594210685075) (lf 900827138058944536) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1515577) (lf 9150341751067296202780) (lf 1515577) (lf 1515577)) (node (lf 14832803989) (lf 9445399573259522048008) (lf 14832803989) (lf 14832803989)) (node (lf 8389566565) (lf 2097280) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384569883) (lf 878300894658461736) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557138605) (lf 9371720695450234617886) (lf 106115557138605) (lf 106115557138605)) (node (lf 68725718556701) (lf 81373255860236) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131196) (lf 140749300564016) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8412490009117514285188) (lf 878307492936286266) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 7084360466799689891884) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 9445723834631716569100) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 8781650092559614853200) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 1335431) (lf 1335431)) (node (lf 3288670245) (lf 954870336271843392) (lf 3288670245) (lf 3288670245)) (node (lf 127007083520135) (lf 9298167914032467279916) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927751) (lf 140747018862606) (lf 7449927751) (lf 7449927751))) (node (node (lf 122891) (lf 3277151) (lf 122891) (lf 122891)) (node (lf 4362477613) (lf 1144037463741677664) (lf 4362477613) (lf 4362477613)) (node (lf 6375989263) (lf 9372081013107238862932) (lf 6375989263) (lf 6375989263)) (node (lf 140203773452463) (lf 8707854076080038838292) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 878300893853155356) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 7379508363183486566428) (lf 16711622809) (lf 16711622809)) (node (lf 14430150857) (lf 6936714436824497684488) (lf 14430150857) (lf 14430150857)) (node (lf 16712114361) (lf 140750642741316) (lf 16712114361) (lf 16712114361))) (node (node (lf 990895282651824268) (lf 878300894926897196) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4228341807) (lf 8264925063722461151272) (lf 4228341807) (lf 4228341807)) (node (lf 53332690001951) (lf 107761535320076) (lf 53332690001951) (lf 53332690001951)) (node (lf 1148555359906676926) (lf 140751448047696) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 4630618117) (lf 4630618117)) (node (lf 828759099802157192) (lf 963880280748900424) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 4899512329) (lf 9372080992216517935150) (lf 4899512329) (lf 4899512329)) (node (lf 8121016393) (lf 8117459183229922230286) (lf 8121016393) (lf 8121016393))) (node (node (lf 9961593105864873598986) (lf 3408249) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 64325524299797) (lf 1144050657881211000) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101206735) (lf 7231754255613330292744) (lf 15101206735) (lf 15101206735)) (node (lf 8657952817) (lf 96767358402586) (lf 8657952817) (lf 8657952817))) (node (node (lf 10330428896601853558792) (lf 1116978477548462108) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 9298059818845317169180) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101141145) (lf 8117414143935113560072) (lf 15101141145) (lf 15101141145)) (node (lf 16846119099) (lf 130856782774366) (lf 16846119099) (lf 16846119099))) (node (node (lf 1335331) (lf 954858787842981934) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 7822320299542938452008) (lf 1581121) (lf 1581121)) (node (lf 53332690051153) (lf 107761535320076) (lf 53332690051153) (lf 53332690051153)) (node (lf 8658067521) (lf 8781532987974186729532) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1543577607) (lf 3260741) (lf 1543577607) (lf 1543577607)) (node (lf 130304007577741) (lf 963886877818667092) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695949) (lf 8486403099391829803072) (lf 1695949) (lf 1695949)) (node (lf 16040960235) (lf 129752305074196) (lf 16040960235) (lf 16040960235))) (node (node (lf 114358739894408) (lf 3408255) (lf 114358739894408) (lf 114358739894408)) (node (lf 1098981675319459988) (lf 9297870667660967264284) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 64327672045589) (lf 5682263782215928414216) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056437) (lf 129753378816036) (lf 2056437) (lf 2056437))) (node (node (lf 120409073901723) (lf 1026907585788018718) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570745373) (lf 9298194926834138529820) (lf 68723570745373) (lf 68723570745373)) (node (lf 14832853147) (lf 8781641045777941495816) (lf 14832853147) (lf 14832853147)) (node (lf 139105067049149) (lf 8191237164420267802660) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 99517145063587) (lf 1008913530995081268) (lf 99517145063587) (lf 99517145063587)) (node (lf 9445602264933595545776) (lf 9298167911833444024360) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345474257) (lf 9445615748240659480588) (lf 141302345474257) (lf 141302345474257)) (node (lf 1157564759124410592) (lf 8781650085962545086532) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 9740061028098481635332) (lf 3391829) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403519221903) (lf 1026938375871692886) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832771277) (lf 9150593976835685220424) (lf 14832771277) (lf 14832771277)) (node (lf 1135037413930598572) (lf 8117414150532183326740) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46732801155093) (lf 1008913529116033048) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639541) (lf 6862963500321660567580) (lf 8120639541) (lf 8120639541)) (node (lf 121510330671253) (lf 7231817306008113594376) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852564533) (lf 120958090969136) (lf 7852564533) (lf 7852564533))) (node (node (lf 51131384569869) (lf 900812293779554344) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472877) (lf 9298113863140357341214) (lf 139101174472877) (lf 139101174472877)) (node (lf 12839492372788973043740) (lf 7305577262904345001996) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872510601273245884) (lf 129754989428796) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1368103) (lf 954870335869190202) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 9371783753541599313964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 9445804899425009385484) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 8781713149551467921500) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286725) (lf 3293453) (lf 286725) (lf 286725)) (node (lf 11342766215) (lf 1026927929907249210) (lf 11342766215) (lf 11342766215)) (node (lf 8412634141899923931268) (lf 9150485875051465343020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134706081079493) (lf 8781316789903305113614) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 10268778631) (lf 3424599) (lf 10268778631) (lf 10268778631)) (node (lf 1071961176731410574) (lf 1135024766928781398) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 13758931085) (lf 9298185943824139583560) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 8781532965983954173972) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 1116999920173121560) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639529) (lf 8264916049926136627228) (lf 8120639529) (lf 8120639529)) (node (lf 1540278906820018198) (lf 96766150443016) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16712114389) (lf 108864268189756) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506572230797) (lf 1008898684836642856) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905906333) (lf 7379472340983537303592) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709890928797) (lf 84671790792716) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304358985967) (lf 129755526299716) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1335443) (lf 3309861) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 1026926277485690944) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486430125394151096454) (lf 9298276000423524368428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857387704486) (lf 103363622961166) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1155085) (lf 3359079) (lf 1155085) (lf 1155085)) (node (lf 11879702697) (lf 1135032459752079460) (lf 11879702697) (lf 11879702697)) (node (lf 14027448463) (lf 9298276029010826690656) (lf 14027448463) (lf 14027448463)) (node (lf 1144045712696787118) (lf 9445804903823055896596) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10671562903) (lf 900805696709787676) (lf 10671562903) (lf 10671562903)) (node (lf 138001528627387) (lf 8264979100320919928860) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101255833) (lf 107761266884616) (lf 15101255833) (lf 15101255833)) (node (lf 8389615723) (lf 130855172161606) (lf 8389615723) (lf 8389615723))) (node (node (lf 105014032031887) (lf 1008900883859898412) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 8486313014205142695976) (lf 8523341855) (lf 8523341855)) (node (lf 140202833862815) (lf 129751768203276) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841345) (lf 130857722298476) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350157) (lf 1026930679290298440) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399367) (lf 8486403092794760036404) (lf 14027399367) (lf 14027399367)) (node (lf 827433) (lf 7231817312605183361044) (lf 827433) (lf 827433))) (node (node (lf 9597722761) (lf 3539321) (lf 9597722761) (lf 9597722761)) (node (lf 103916265447589) (lf 7379508360984463310872) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 8781280757807751200776) (lf 5839167571) (lf 5839167571)) (node (lf 8657936433) (lf 7674728324857902694426) (lf 8657936433) (lf 8657936433))) (node (node (lf 10268876937) (lf 1144021518205829148) (lf 10268876937) (lf 10268876937)) (node (lf 68723570860077) (lf 8265105201110486532124) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117015867253227672) (lf 8781532959386884407304) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889361469) (lf 96768029491236) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1351717) (lf 1116999921649516590) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705601584) (lf 9298059825442386935848) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1585337444088922204) (lf 129751768203276) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8657838145) (lf 8191246189211708604484) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10134560903) (lf 3227975) (lf 10134560903) (lf 10134560903)) (node (lf 846773498580074636) (lf 1035944471856726100) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695939) (lf 9298276011418640646208) (lf 1695939) (lf 1695939)) (node (lf 1941613) (lf 7305649324896429572116) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 756688309610414104) (lf 1812111379) (lf 1812111379)) (node (lf 1564857) (lf 6862945485923151052828) (lf 1564857) (lf 1564857)) (node (lf 14832804051) (lf 6936642379230459625480) (lf 14832804051) (lf 14832804051)) (node (lf 1859795) (lf 1605700) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539877081226) (lf 1144001176099864606) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472891) (lf 7379454321087469649950) (lf 139101174472891) (lf 139101174472891)) (node (lf 16846119067) (lf 78074720927756) (lf 16846119067) (lf 16846119067)) (node (lf 141304224653501) (lf 9445732855025110859812) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125905692598437) (lf 1116991672963498036) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 9298194933431208296488) (lf 565315) (lf 565315)) (node (lf 15504023779) (lf 8117504218126684389388) (lf 15504023779) (lf 15504023779)) (node (lf 1157563659344150720) (lf 8707800060372300988486) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 1135009370007896122) (lf 11745419399) (lf 11745419399)) (node (lf 56630687899719) (lf 8412670155297269645356) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820260036) (lf 96766553096206) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 110511187370117) (lf 3195229) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941189365801) (lf 1026943873429831776) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695823) (lf 9298276015816687157320) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 8191246162823429537812) (lf 7449927727) (lf 7449927727))) (node (node (lf 117110136348821) (lf 1144021517937393688) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622745) (lf 9371720694350722990108) (lf 12416622745) (lf 12416622745)) (node (lf 14967038103) (lf 114358336749576) (lf 14967038103) (lf 14967038103)) (node (lf 16980549813) (lf 130854501072956) (lf 16980549813) (lf 16980549813))) (node (node (lf 121508719730837) (lf 1116985075893731368) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808194401632412) (lf 8412490009113151242280) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8265136760400524181660) (lf 8117261023746805940236) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 140204578824415) (lf 122059079008326) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 1116999922857476160) (lf 101716168319113) (lf 101716168319113)) (node (lf 4899528773) (lf 9371846805035894243374) (lf 4899528773) (lf 4899528773)) (node (lf 843877) (lf 8117360104038119899150) (lf 843877) (lf 843877))) (node (node (lf 9887652997285959254020) (lf 3482023) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953460909) (lf 1117019160754192486) (lf 12953460909) (lf 12953460909)) (node (lf 16040845519) (lf 9372081023002843512934) (lf 16040845519) (lf 16040845519)) (node (lf 8657952877) (lf 107762474844186) (lf 8657952877) (lf 8657952877))) (node (node (lf 14429642899) (lf 1008892087766876188) (lf 14429642899) (lf 14429642899)) (node (lf 1126004373065261210) (lf 8265006121918684200988) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 15101239497) (lf 130851011411976) (lf 15101239497) (lf 15101239497)) (node (lf 16980599019) (lf 129756331606096) (lf 16980599019) (lf 16980599019))) (node (node (lf 122608365592719) (lf 1116987274916986924) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114341567) (lf 9150422822457658785832) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918371161194702) (lf 6493992581253686394892) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8658083937) (lf 8117459201921619902512) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723149) (lf 1117002671837872200) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912455598217) (lf 9150539925943575281722) (lf 114912455598217) (lf 114912455598217)) (node (lf 991305) (lf 1212436) (lf 991305) (lf 991305))) (node (node (lf 14026924169) (lf 3391869) (lf 14026924169) (lf 14026924169)) (node (lf 134702859460773) (lf 9371846792941266337816) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698602707) (lf 78074452492296) (lf 14698602707) (lf 14698602707)) (node (lf 663601) (lf 1343524) (lf 663601) (lf 663601))) (node (node (lf 1269787) (lf 900806796221415454) (lf 1269787) (lf 1269787)) (node (lf 68723839311925) (lf 8486511165991677591580) (lf 68723839311925) (lf 68723839311925)) (node (lf 1794139) (lf 8781541966586139164680) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 120957285662756) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 55528894308389) (lf 878307492533633076) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197744829) (lf 9150539916047970631720) (lf 141300197744829) (lf 141300197744829)) (node (lf 123710025212113) (lf 7231970430594467725324) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358969569) (lf 8191291225207982391364) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 11208351879) (lf 3342667) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763625100) (lf 1135023663659057236) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794243) (lf 8486457146985404858440) (lf 1794243) (lf 1794243)) (node (lf 8389500973) (lf 107762072190996) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403111059) (lf 864774700667502616) (lf 10403111059) (lf 10403111059)) (node (lf 1564823) (lf 8264898035527627112476) (lf 1564823) (lf 1564823)) (node (lf 121510330785941) (lf 8117233999950018412552) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131109) (lf 1818718) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129237069845) (lf 878296496611885096) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399599773) (lf 8264916051025648255006) (lf 103916399599773) (lf 103916399599773)) (node (lf 68725987057749) (lf 8190993956846249820172) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664395965) (lf 120958090969136) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125906229436549) (lf 1144013270727770164) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 9372080988917983051816) (lf 1728707) (lf 1728707)) (node (lf 15504007331) (lf 8191345237617185357836) (lf 15504007331) (lf 15504007331)) (node (lf 3449251) (lf 8191345275000580702288) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 900825487919087680) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 8412679162496524402732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074083391570215076) (lf 122055320911886) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 110512261243017) (lf 3342685) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362477615) (lf 1135030260728823904) (lf 4362477615) (lf 4362477615)) (node (lf 6375989319) (lf 9150621005030519259220) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291503) (lf 8191291198819703324692) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230218758660702340) (lf 774704907143184412) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711688377) (lf 9297942725255005323292) (lf 16711688377) (lf 16711688377)) (node (lf 122609976533143) (lf 130851011411976) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 122058944790596) (lf 2039929) (lf 2039929))) (node (node (lf 990895282651873428) (lf 1144006673658003496) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 9371720700947792756776) (lf 4362592303) (lf 4362592303)) (node (lf 9298167940976408625308) (lf 1146892) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153061709118554302) (lf 122059750096976) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 4630585349) (lf 3522869) (lf 4630585349) (lf 4630585349)) (node (lf 792726454291169416) (lf 1144021520621748288) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 4899528713) (lf 9298167915131978907694) (lf 4899528713) (lf 4899528713)) (node (lf 991335) (lf 8191237152325639897102) (lf 991335) (lf 991335))) (node (node (lf 1171471) (lf 3309941) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 1135043454868357240) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510223433) (lf 6051162634893771505672) (lf 6510223433) (lf 6510223433)) (node (lf 909393) (lf 129752707727386) (lf 909393) (lf 909393))) (node (node (lf 7895918115861830975622) (lf 1035935127148740636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026805) (lf 8412616103305648078876) (lf 35738222026805) (lf 35738222026805)) (node (lf 14295834777) (lf 8191147077034557440008) (lf 14295834777) (lf 14295834777)) (node (lf 17114816731) (lf 130856648556636) (lf 17114816731) (lf 17114816731))) (node (node (lf 999903581552459918) (lf 1144008872681259052) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 8486367057400671240232) (lf 12819226783) (lf 12819226783)) (node (lf 9371954918370892693662) (lf 8707601870102859120652) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889590881) (lf 8707854091473201627184) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 1144024265844047944) (lf 97318390243469) (lf 97318390243469)) (node (lf 745551) (lf 9298276008120105762874) (lf 745551) (lf 745551)) (node (lf 13282196221107966115880) (lf 108861583835156) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 14027202701) (lf 3539325) (lf 14027202701) (lf 14027202701)) (node (lf 1098981675520925860) (lf 7895918118056491204636) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1744981) (lf 8117206978352254140424) (lf 1744981) (lf 1744981)) (node (lf 958547) (lf 108862657576996) (lf 958547) (lf 958547))) (node (node (lf 102815008792731) (lf 963877533244899358) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661785629) (lf 9150611967044938924060) (lf 33538661785629) (lf 33538661785629)) (node (lf 14967087323) (lf 9445669789237164769288) (lf 14967087323) (lf 14967087323)) (node (lf 141304224768189) (lf 8191147092427720228900) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 88255274414891845003001860) (lf 954870335466537012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197728433) (lf 9150548923247225389096) (lf 141300197728433) (lf 141300197728433)) (node (lf 141302345490641) (lf 8117450174931155845132) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224751809) (lf 8707854102468317904964) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 7305658333200028598407) (lf 3260753) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318524477583) (lf 1008923973604081750) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925259) (lf 9371909869724328706120) (lf 1925259) (lf 1925259)) (node (lf 139104127590605) (lf 130851816718356) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220629) (lf 954870333587488792) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 9297915703657241051164) (lf 4362543157) (lf 4362543157)) (node (lf 16443416773) (lf 84671522357256) (lf 16443416773) (lf 16443416773)) (node (lf 8389566549) (lf 107763951239216) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537050976269) (lf 878304193193394216) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557138589) (lf 9297942726354516951070) (lf 106115557138589) (lf 106115557138589)) (node (lf 12839492374438441861204) (lf 6493920523659648335884) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345000124) (lf 107764756545596) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8412526037914533249156) (lf 900822189384204346) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940565910847266882) (lf 7084387488397454164012) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 6778806341) (lf 8707863078881247084556) (lf 6778806341) (lf 6778806341)) (node (lf 3178761) (lf 8707863122861712195676) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3162395) (lf 1597575) (lf 1597575)) (node (lf 2751766537) (lf 963875882702389312) (lf 2751766537) (lf 2751766537)) (node (lf 127008023109831) (lf 9371954890327439704108) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208364209366475784230) (lf 6936714440123032567822) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 221195) (lf 3318163) (lf 221195) (lf 221195)) (node (lf 4362477609) (lf 1035953267949748324) (lf 4362477609) (lf 4362477609)) (node (lf 7449731087) (lf 9150621006130030886998) (lf 7449731087) (lf 7449731087)) (node (lf 140203773255855) (lf 8781641052375011262484) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 2080579607) (lf 837755301926486044) (lf 2080579607) (lf 2080579607)) (node (lf 9150449853405299277976) (lf 8264952078723155656732) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711868629) (lf 7231862342004387381256) (lf 16711868629) (lf 16711868629)) (node (lf 17249018041) (lf 114362497499206) (lf 17249018041) (lf 17249018041))) (node (node (lf 1302559) (lf 878304193461829676) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 9150368779262130241576) (lf 4228341791) (lf 4228341791)) (node (lf 69825498701855) (lf 108861046964236) (lf 69825498701855) (lf 69825498701855)) (node (lf 2105473) (lf 122060555403356) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 1008916274136809483) (lf 1417261) (lf 1417261)) (node (lf 5436416009) (lf 7084387492795500675124) (lf 5436416009) (lf 5436416009)) (node (lf 8121016361) (lf 8117504219226196017166) (lf 8121016361) (lf 8121016361))) (node (node (lf 13892706439) (lf 3424633) (lf 13892706439) (lf 13892706439)) (node (lf 11363716799950966136868) (lf 1144052853146370172) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027432137) (lf 7305541231908302716936) (lf 14027432137) (lf 14027432137)) (node (lf 1056877) (lf 103364428267546) (lf 1056877) (lf 1056877))) (node (node (lf 1261038683667218440) (lf 1116999920441557020) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 33539064504365) (lf 9371846795140289593372) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711950489) (lf 7305793433487435923464) (lf 16711950489) (lf 16711950489)) (node (lf 9372081034554964132026) (lf 140752387571806) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 11208532131) (lf 954870335063883822) (lf 11208532131) (lf 11208532131)) (node (lf 70922862567473) (lf 8265042157312772997160) (lf 70922862567473) (lf 70922862567473)) (node (lf 70925010329693) (lf 108861046964236) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889394241) (lf 8781541995173441486908) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (node (lf 103915460010125) (lf 1008922874092453972) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679555) (lf 9371846814931498893376) (lf 1679555) (lf 1679555)) (node (lf 15906726115) (lf 130851816718356) (lf 15906726115) (lf 15906726115))) (node (node (lf 936845489046913160) (lf 3441023) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 516153) (lf 9371657643955939688476) (lf 516153) (lf 516153)) (node (lf 64327135043605) (lf 81372987424776) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007267) (lf 130852890460196) (lf 2007267) (lf 2007267))) (node (node (lf 6862900449933387776138) (lf 1035914785042776094) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 95509714830349899516968988) (lf 9298275991627431346204) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 14967070931) (lf 9445723832432693313544) (lf 14967070931) (lf 14967070931)) (node (lf 141304224719085) (lf 9445615761434799013924) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125905424130211) (lf 1026919680415924276) (lf 125905424130211) (lf 125905424130211)) (node (lf 1153027620231151800) (lf 9371954888128416448552) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821457) (lf 8117459182130410602508) (lf 17248821457) (lf 17248821457)) (node (lf 1157564759124410560) (lf 9445732872617296904260) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 9740205143286557491204) (lf 3424597) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403384938639) (lf 1035945571368353878) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906513101) (lf 9298167929425630068808) (lf 15906513101) (lf 15906513101)) (node (lf 1067481769849749676) (lf 7305793440084505690132) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46732801187861) (lf 1026904287253135384) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543145) (lf 7084324429206577840156) (lf 4362543145) (lf 4362543145)) (node (lf 134705007206549) (lf 8191047997842755108872) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852433461) (lf 122057602613296) (lf 7852433461) (lf 7852433461))) (node (node (lf 86322065875085) (lf 900827139132686376) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472861) (lf 9150620975343705309214) (lf 139101174472861) (lf 139101174472861)) (node (lf 12839492374438441811996) (lf 7674512144379207122956) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2089087) (lf 140750105870396) (lf 2089087) (lf 2089087))) (node (node (lf 3154452519) (lf 963872584167505978) (lf 3154452519) (lf 3154452519)) (node (lf 11953940565910645915652) (lf 7822320301741961707564) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 59930162274341) (lf 81373390077966) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178765) (lf 9445795936206219739228) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155655) (lf 3326221) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 1035935129162006586) (lf 15503532199) (lf 15503532199)) (node (lf 8412670170696942895236) (lf 9298059827641410191404) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134706081079461) (lf 6051225688587089690638) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 92919001325703) (lf 3490135) (lf 92919001325703) (lf 92919001325703)) (node (lf 8781505959783715618958) (lf 1144031962425442390) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906611405) (lf 9371972920119112007752) (lf 15906611405) (lf 15906611405)) (node (lf 8523735147) (lf 9445615752638705991700) (lf 8523735147) (lf 8523735147))) (node (node (lf 99516339658901) (lf 1134990678310223896) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639513) (lf 8412490002516081475612) (lf 8120639513) (lf 8120639513)) (node (lf 14967038163) (lf 103363220307976) (lf 14967038163) (lf 14967038163)) (node (lf 16712114357) (lf 120958896275516) (lf 16712114357) (lf 16712114357))) (node (node (lf 121508719730843) (lf 1026913083346157608) (lf 121508719730843) (lf 121508719730843)) (node (lf 7084401006900703232156) (lf 7822194198753371848744) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 139103322218653) (lf 84671790792716) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304358985951) (lf 130855037943876) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1597587) (lf 3457321) (lf 1597587) (lf 1597587)) (node (lf 97318121824393) (lf 1026927930309902400) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466157489704943750) (lf 9372062976718496792620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127008761233574) (lf 107761669537806) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1206980094170578948) (lf 3309929) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12953460911) (lf 1135032463510175844) (lf 12953460911) (lf 12953460911)) (node (lf 14966972615) (lf 9372063005305799114848) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712428351662) (lf 90170288537626) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10268893319) (lf 900827138327379996) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393243) (lf 8486340029205837201436) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711868617) (lf 108860778528776) (lf 16711868617) (lf 16711868617)) (node (lf 8389615675) (lf 140750776959046) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218076303) (lf 1008913530458210348) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575611) (lf 7379535391378320605224) (lf 12953575611) (lf 12953575611)) (node (lf 140202699612375) (lf 130851279847436) (lf 140202699612375) (lf 140202699612375)) (node (lf 8658083961) (lf 8117450194722365145136) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 11074084997) (lf 3309885) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416781) (lf 1035937874786959432) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614601) (lf 9371846808334429126708) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121000009) (lf 8117261028144852451348) (lf 8121000009) (lf 8121000009))) (node (node (lf 11879440525) (lf 3187075) (lf 11879440525) (lf 11879440525)) (node (lf 103916265447573) (lf 9150395792063801491480) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 9445363544462503018504) (lf 14430150867) (lf 14430150867)) (node (lf 7315529777) (lf 8117450182627737239578) (lf 7315529777) (lf 7315529777))) (node (node (lf 12416393365) (lf 756691608145297438) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860061) (lf 9150548916650155622428) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117010369560772760) (lf 9445615746041636225032) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 114852675792889672658419772) (lf 103365099356196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 29140078370853) (lf 1135014320159031342) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806492703664705568816) (lf 9371846801737359360040) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1585337444088922192) (lf 140746884644876) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304359002361) (lf 8781541999571487998020) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11208302727) (lf 3342663) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877965025444) (lf 1035944475614822484) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794255) (lf 9372062987713613070400) (lf 1794255) (lf 1794255)) (node (lf 68726792478821) (lf 8117306064141126238228) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10134659219) (lf 774702708119928856) (lf 10134659219) (lf 10134659219)) (node (lf 1515687) (lf 7379454319987958022172) (lf 1515687) (lf 1515687)) (node (lf 14295916741) (lf 7231790284410349322248) (lf 14295916741) (lf 14295916741)) (node (lf 137455329886418) (lf 1622086) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 1286173) (lf 1144001175226966046) (lf 1286173) (lf 1286173)) (node (lf 103916399665325) (lf 8486258965512056012830) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224371956933029675162) (lf 78074720927756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224522429) (lf 103365904662576) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 125906229469349) (lf 1116999922052169780) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 9371981909726180720680) (lf 581699) (lf 581699)) (node (lf 15772459235) (lf 8191291194421656813580) (lf 15772459235) (lf 15772459235)) (node (lf 3252619) (lf 8191345269503022563398) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3326223) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 1135014320964337722) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768226848834) (lf 9150539918246993887276) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1099008066820260004) (lf 103363622961166) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 11342651529) (lf 3244381) (lf 11342651529) (lf 11342651529)) (node (lf 3288719405) (lf 1035951072684589152) (lf 3288719405) (lf 3288719405)) (node (lf 5436465223) (lf 9372081006510169096264) (lf 5436465223) (lf 5436465223)) (node (lf 8523735087) (lf 8781541973183208931348) (lf 8523735087) (lf 8523735087))) (node (node (lf 6641530511650192507012) (lf 878288799225069596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711622837) (lf 7379481341585722294300) (lf 16711622837) (lf 16711622837)) (node (lf 14430036119) (lf 120955406614536) (lf 14430036119) (lf 14430036119)) (node (lf 16443547861) (lf 108864805060676) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719730829) (lf 1116999921246863400) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298010295745849426076) (lf 8486276985408123666472) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9298167940976811344028) (lf 8191048000041778364428) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 140204578824383) (lf 130855172161606) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 872488965) (lf 3391797) (lf 872488965) (lf 872488965)) (node (lf 101716705222793) (lf 1135012668542779456) (lf 101716705222793) (lf 101716705222793)) (node (lf 40136939708425) (lf 8265096203806836424750) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121016421) (lf 8117414147233648443406) (lf 8121016421) (lf 8121016421))) (node (node (lf 11610988677) (lf 3359091) (lf 11610988677) (lf 11610988677)) (node (lf 12953460905) (lf 1117019164512288870) (lf 12953460905) (lf 12953460905)) (node (lf 14966972559) (lf 9372081032898448162936) (lf 14966972559) (lf 14966972559)) (node (lf 7449976913) (lf 108861986488346) (lf 7449976913) (lf 7449976913))) (node (node (lf 10671546503) (lf 1008913529384468508) (lf 10671546503) (lf 10671546503)) (node (lf 137451571470490) (lf 9150449837458353291292) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711950549) (lf 7231916385199915925512) (lf 16711950549) (lf 16711950549)) (node (lf 16980599003) (lf 140751448047696) (lf 16980599003) (lf 16980599003))) (node (node (lf 855771350710796430) (lf 1116999921515298860) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325103) (lf 9297996775047603634216) (lf 12819325103) (lf 12819325103)) (node (lf 8265145767599913156766) (lf 7231862344203410636812) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8658083905) (lf 8117504237917893689392) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865974057410596) (lf 1135017066589290568) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 13490495625) (lf 9298113878533520130106) (lf 13490495625) (lf 13490495625)) (node (lf 991273) (lf 96766955749396) (lf 991273) (lf 991273))) (node (node (lf 14027202703) (lf 3416479) (lf 14027202703) (lf 14027202703)) (node (lf 134702859460757) (lf 6198817663272125448220) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 78074452492296) (lf 14430134419) (lf 14430134419)) (node (lf 8657707057) (lf 96768029491236) (lf 8657707057) (lf 8657707057))) (node (node (lf 32437673631771) (lf 900827138461597726) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221912093) (lf 9150593952646429409308) (lf 35738221912093) (lf 35738221912093)) (node (lf 6376104027) (lf 9445624753240890982408) (lf 6376104027) (lf 6376104027)) (node (lf 114852675792886373586534460) (lf 129753378816036) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 55528894341157) (lf 900818890849321012) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744817) (lf 9298113868637915480104) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490653) (lf 8117414146134136815628) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358969537) (lf 8781587035567761784900) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13355835527) (lf 3178833) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 1135023667417153620) (lf 1433647) (lf 1433647)) (node (lf 1925315) (lf 9150539933640156676168) (lf 1925315) (lf 1925315)) (node (lf 68726792429613) (lf 114359142055956) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161207443) (lf 878307490654584856) (lf 14161207443) (lf 14161207443)) (node (lf 1368215) (lf 8412471988117571960860) (lf 1368215) (lf 1368215)) (node (lf 14832804037) (lf 8191020976244990836744) (lf 14832804037) (lf 14832804037)) (node (lf 8121131093) (lf 1933420) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537051025421) (lf 783718703467708456) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021037) (lf 8412490003615593103390) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555767837) (lf 9445372553860781031436) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104127525053) (lf 129754184122416) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6641602578041397330052) (lf 1144021519816441908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1859779) (lf 9150368781461153497132) (lf 1859779) (lf 1859779)) (node (lf 15772442787) (lf 8707854071681992327180) (lf 15772442787) (lf 15772442787)) (node (lf 3514795) (lf 8781641085360360095824) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3408153) (lf 1138823) (lf 1138823)) (node (lf 2751782921) (lf 900827140743299136) (lf 2751782921) (lf 2751782921)) (node (lf 127007486189767) (lf 9371909854331165917228) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099008066820014244) (lf 129751902421006) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7379454317793297612932) (lf 3162463) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35737416605737) (lf 1135030264486920288) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731143) (lf 9298276022413756923988) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 8781587009179482718228) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230220957683957892) (lf 878296495806578716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416524441) (lf 6862999529118679597084) (lf 12416524441) (lf 12416524441)) (node (lf 999917328870719638) (lf 140746616209416) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1693423836756607032) (lf 129755526299716) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 990895282651873420) (lf 1144021519011135528) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 7822203205952626606120) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 96766418878476) (lf 1826911) (lf 1826911)) (node (lf 1153061709118423230) (lf 129756331606096) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 828755251310133384) (lf 954873081494143048) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436416069) (lf 9298194936729743179822) (lf 5436416069) (lf 5436416069)) (node (lf 843849) (lf 8781532962685419290638) (lf 843849) (lf 843849))) (node (node (lf 9961593097067773902854) (lf 3252619) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 64325255864341) (lf 1135043458626453624) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513262256791076936) (lf 76974940848136) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 909361) (lf 7231862351899992031258) (lf 909361) (lf 909361))) (node (node (lf 1253401) (lf 1116978477548142603) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 8486403079600620503068) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711852185) (lf 8707655911099364409352) (lf 16711852185) (lf 16711852185)) (node (lf 17114816699) (lf 140752253354076) (lf 17114816699) (lf 17114816699))) (node (node (lf 999903581552427150) (lf 1144021519279570988) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325167) (lf 9298023796645367906344) (lf 17114325167) (lf 17114325167)) (node (lf 9371950412022486253726) (lf 96766418878476) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889590849) (lf 8781641067768174051376) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 1144024264971190339) (lf 130304007577765) (lf 130304007577765)) (node (lf 876635) (lf 7822320312737077985344) (lf 876635) (lf 876635)) (node (lf 1925227) (lf 120956211920916) (lf 1925227) (lf 1925227))) (node (node (lf 14027202697) (lf 3359103) (lf 14027202697) (lf 14027202697)) (node (lf 1098981675520925844) (lf 8264852999531353325596) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 64327672045637) (lf 8781289765007005958152) (lf 64327672045637) (lf 64327672045637)) (node (lf 1007699) (lf 120957285662756) (lf 1007699) (lf 1007699))) (node (node (lf 102815008776339) (lf 1008893187278503966) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570810925) (lf 9298185919634883772444) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832853203) (lf 8191345235418162102280) (lf 14832853203) (lf 14832853203)) (node (lf 139105067180253) (lf 8707655926492527198244) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88255274414894044026257412) (lf 963869285632622644) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197695665) (lf 8486511172588747358248) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305041) (lf 8191237151226128269324) (lf 15101305041) (lf 15101305041)) (node (lf 141304224555201) (lf 8781641078763290329156) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (node (lf 131403519221927) (lf 1008923977362178134) (lf 131403519221927) (lf 131403519221927)) (node (lf 8634058124478226382986) (lf 8412724213885960978504) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104127590573) (lf 140747421515796) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29139004497941) (lf 963853892469833752) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639465) (lf 9371702679952213475356) (lf 3825639465) (lf 3825639465)) (node (lf 14295802005) (lf 6493947543058389352456) (lf 14295802005) (lf 14295802005)) (node (lf 8389566517) (lf 108863462883376) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237020685) (lf 864783496760524840) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472885) (lf 8412616104405159706654) (lf 139101174472885) (lf 139101174472885)) (node (lf 12839366271999406669852) (lf 6936642381429482881036) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513899808129212) (lf 114361826410556) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8412526040113556504708) (lf 900827140340645946) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953868501719538221060) (lf 8412553061706957799468) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315693637) (lf 8781650055176219508748) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 8781650099156684619868) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204363) (lf 3195163) (lf 1204363) (lf 1204363)) (node (lf 3288670217) (lf 963877535526600768) (lf 3288670217) (lf 3288670217)) (node (lf 127008023044231) (lf 9150611975841031946284) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407143526599) (lf 7231862345302922264590) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155211) (lf 3375457) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 1035953271707844708) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448519) (lf 9298185957018279116896) (lf 14027448519) (lf 14027448519)) (node (lf 1144045712696983758) (lf 9445723839029763080212) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5838675991) (lf 878304192388087836) (lf 5838675991) (lf 5838675991)) (node (lf 1414197357364871227) (lf 9297969746852769595420) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14430150809) (lf 8117306057544056471560) (lf 14430150809) (lf 14430150809)) (node (lf 140754200461496) (lf 120959567364166) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 52228882915343) (lf 878307491996762156) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 9297942731852075089960) (lf 8523341883) (lf 8523341883)) (node (lf 69825364418591) (lf 114358605185036) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841401) (lf 129757136912476) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350181) (lf 1008916277022687304) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455614661) (lf 9297996781644673400884) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912811049) (lf 8781641049076476379150) (lf 6912811049) (lf 6912811049))) (node (node (lf 11745353871) (lf 3449251) (lf 11745353871) (lf 11745353871)) (node (lf 11363716799950966136852) (lf 1144052856904466556) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 15101206733) (lf 7674476113383164837896) (lf 15101206733) (lf 15101206733)) (node (lf 893009) (lf 108861986488346) (lf 893009) (lf 893009))) (node (node (lf 10268893333) (lf 1134992877333479452) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504349) (lf 8412670146501176623132) (lf 33539064504349) (lf 33539064504349)) (node (lf 16711753881) (lf 7674728314962298044424) (lf 16711753881) (lf 16711753881)) (node (lf 2072701) (lf 130857722298476) (lf 2072701) (lf 2072701))) (node (node (lf 15235063971) (lf 963865987097739310) (lf 15235063971) (lf 15235063971)) (node (lf 11806208975238779568176) (lf 8412616109902717845544) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 70925010329681) (lf 114358605185036) (lf 70925010329681) (lf 70925010329681)) (node (lf 8658034785) (lf 8781641074365243818044) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 4764803079) (lf 4764803079)) (node (lf 130304812884133) (lf 1008922877850550356) (lf 130304812884133) (lf 130304812884133)) (node (lf 1794253) (lf 9150593972437638709312) (lf 1794253) (lf 1794253)) (node (lf 16846266603) (lf 140747421515796) (lf 16846266603) (lf 16846266603))) (node (node (lf 114361021612172) (lf 3473791) (lf 114361021612172) (lf 114361021612172)) (node (lf 466967) (lf 6346436651858344083484) (lf 466967) (lf 466967)) (node (lf 12544308438262509879364) (lf 6051198663690790535176) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007251) (lf 140748495257636) (lf 2007251) (lf 2007251))) (node (node (lf 8043492070650799079562) (lf 1116979578335592478) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557187765) (lf 9372062967922403770396) (lf 106115557187765) (lf 106115557187765)) (node (lf 16846151899) (lf 9445732839631948070920) (lf 16846151899) (lf 16846151899)) (node (lf 141304224719069) (lf 8707755005684329529380) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99517413499043) (lf 1026927929504596020) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153027620231151792) (lf 8486529186987256873000) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564942032) (lf 8191246158425383026700) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9482770506747171569856) (lf 9445804930211334963268) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 9740205152082650513412) (lf 3490133) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131404458745999) (lf 1035945575126450262) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432077) (lf 9371954905720602493000) (lf 14027432077) (lf 14027432077)) (node (lf 1135037413930401964) (lf 7674728321559367811092) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 83418980840616371454885892) (lf 1035911486507892760) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543129) (lf 7379472334386467536924) (lf 4362543129) (lf 4362543129)) (node (lf 9003002017000365523092) (lf 9445426594857286320136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434676557187076642734132) (lf 129754184122416) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 103914386186389) (lf 954855489308098600) (lf 103914386186389) (lf 103914386186389)) (node (lf 103915996946589) (lf 9298194927933650157598) (lf 103915996946589) (lf 103915996946589)) (node (lf 139103322218715) (lf 8117234002149041668108) (lf 139103322218715) (lf 139103322218715)) (node (lf 70927023726687) (lf 108864805060676) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6912548903) (lf 1008908580441292858) (lf 6912548903) (lf 6912548903)) (node (lf 125908377247941) (lf 8265042159511796252716) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497681093) (lf 7305577264003856629774) (lf 130307497681093) (lf 130307497681093)) (node (lf 3195149) (lf 9445804943405474496604) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p32800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f440a87f3106e0b8c1cc8393072e29c44fc89510b4a23de39b87968c2f07fc0fe8a65137618a434d87af14e106e608f850108d6005c011842305d20b9417b80a301421bf407d90a5142a185c84f81b9129a0e5c478c2f7043a085c81882c091d31fcc41b82e28c2f047c17482e50146028409d8cc919b620543f988812036165c0cf81b912990a164c6846b08c6008c00f8017001e0a1438f831b061e185c29785230a7204542018a5b13ae23dc2118a3b012e206e07d90a48c2f0a1438f83150c2e149c40d4617850a1c7c30b831b062a263400b800f012e23a428e881a91d31c7c187831b05d20b9423180a30142008c00f800f022a150c20188e913b2297447c8a3f01f6047403c8ce711e2255a474c71f0636150c187831505d20b9405180a112ba272c47487b1023a27b483c894892bb003c23180230806007c38f830f0636045418a82e905ca028c05087c5143223b450a80fb023a01e44ae894a91e323c40dc48a591b222924aec1b919ce23c628590a291cf29b43de8a18850b26343818707050a275c4ee85270c96273a142c0210e0e003c38181f50e0a1c044c6847308c6007c00b88e70a4e148c29580970b16045414288f111ff29843258a3691e323c40e688fd154a290c07d856d00f233b2478c8ff11fa192c47848ff81f6399c66f856d00f2293a473c701131a2a0c47387b914e9239e3818a79039a1c1452d80210e0e003c0fa801f002e14f429c811511ee025c51d80fb00f2337a30bc3150c2e1474297881b943a1f1453a461790360c5430b8a5b1432148c3e28a5c90370c3c18a89cb13ae148c3e289d88c2f0c5417382e5131a0284473881b143a257430b81fd137e0a2434d87af150d206e4c683150a4e206c3288a149037003c00b831b0a4e025c291898d11ce27d407d801f061e045417482e705ca11ac05180a10046206c3708627114e06e43e28a3f211e255a473c8e7003e003c187831b022a0ba417280a3014242740dc88fe90370b9405183310a4627d407d86fd05e627f440d87af1531206e3d88a1102720cd440d82bf0fde20ca4fec2e5001e005c18d8527012e148c187871b131a00843cb85070dce17940fa87c5050927d618d831511da23dc29187c511f1239e0ff88e70c2e27d44aec2e5014627f419887370e622a1c3d28a8291ff005c00788ff14fa257407d8527012e291c847c079211d427600f800f061e0c6c08a84630046005c84e88ff14fa03ec293850b012e100c52390a580f2339c851c42d19d142760ff88e70c2e27d417482e508e611ac05180a113fa0cc439b81af0b6d27d617280a30a4e148c31f8a3f13ea1ec4198873714a9239e18a8a1d0a4e18fc50a46178dfa0c6c38d831505e6118c011800f07260cd417188370fe620b415f82bd01f607140e381cd11ee239c47e85270a46100c83986770c2d263684e898ca05f04e4171902f1029428640c88bf109d427600b800f213a261429e8539012e427c8508977062a1c7c36d870120ba26443d08994a1431eec3d78991132a1c04395871f05ca1e5a84fc0a1013e174406d509d8f8a1ee44bb8991062a426e380871ea1330eb43958ebda0a21e5a4dac0a3128625944da8ebd1421425e1be81969d7b053c1a18ebca12b1cac37350938142027c06d505188e611ac05180a10046008400b800f0b5e41440d750918e220b62842c8ed210a1eec1589089120d423e05180a1199233bc0cf8cda850b118c0078023080a23e452e8a8b13b228fc1f981cd050942360d785aea117422c3e287b9145d422e51087bb15294226395877104b21dd2843ca2b0f8a2a42842c8ed0f761ebc483890b0e560edc3cb50839ae642060b88e56a0ff1034747507d82da362a83dc7ef103541e62d581b8a0ef1cdc3735075813e008400781f503e60e04135507391f2241c3de88eca0e3051404b4db79e8a3dbc1258db6a0df09347b3506d87361c9c18f506b8142027c06f506991b2220268ec72b0f290a1603c8d1c85070a0c1758284a0cf06f410948139156204a3bdc55b02bd1dde3bd86db0eed0cbe398832e97430c0417d8ba0a0cb1c2c3bc5063872a41861e382e3205e212a308c20b0bda18921f1c6110dba185a1efc3e305ca0f7a82fc70f0c1941763e8905b875a1e5a82cc3170471415e1eb83cf05e1229e28584228fd31fa44534859916e2162808c04f202110961f58424a0ab2ae454887b11455414e46f882b915a20aa11dc2070c5108d611a82e70475414609281230b5e11cc015504f841e41362f28624a06f10d481b504b87ca17dc01a83f88fcf02a440087e710b20fe2824c30907b9411e401904591562242821c033043a01fa820c65b08ed209644e8824a07f1574373503d8cb619f281dc271017140e62b08476a04700e481180a9813202a281bc05f00fd02e604d80b8a06b010410d85fb03a540ce18983e090c3231c430503185c620b4817c8d9106d40b603080b8a0571ff4814c8c71011409e463881ca04b207c464880aa047074c810c801104722dc41142e185be0b841e1501f8ada1bd43a448a19146228280ec393066e0c7a80dc4c50a05406610382f0a02f0ecc39b832ca02b12c4061501383ba07a40155011890a1012807c69b201b083c315500b8c5a19145f15009840e1892803c5170252152a802c0b10335400e17a833507812b1e17a82ff158d) (ReplayFast.packedGroup 6 0x141421684de8e8327c41bc81b913fe0dc64c681b9050a279440c89f105ee162453486fd0e820ccc1be8371070a28ac50489ad0726071c14b82bd105e1fac42683be8e8306e440c89f10b0e2a4414289e50146027c0c8832f028e28243a0833514560f741d687ad15711d060dc80a313e2263414289e51032027c0c880f50b1229a437e856905ee0afc41987ef10fe13842628a810a521d024f8c819050a27e44f84a118a6a1d024fcc01f001e13cc08b41b5875606ba0d8c1b105da06d24f8c1b91272206414289e51c9a11ac051809f0046005c07e80f714d2240c277851f0a6a108c52589f102d236742168d9a93e33ab42168eae903306e4051809f103227a60c9893913c320dc4ecc9d902ee273e0b68d84906f028c04f89e8903306e44c6874101ea20644c681b9050a279417b80a3013e007c00785350a36240c0878a81032e047c199883706fa2ad437b88f191e20afa41bc52d210d20664c681b9050a279417b80a3013e007c0078a69103220dc55a89cf022a045c29d819706fa421a4e7c0a3013e064c49c80fd13e2278241bc9e514d21bf4051809f003e003c41b8193032e03d408a83330a7614a415f8a91150220cc2b684c50fde21fc27049cb885a10ec693483794d2279400f800f1272045c07e857313c120664c681b90e810da672181711cf50a1650881b913f224e44e58a4b050a2634051809f0322273c199837f06d20dd429d8521135a2824515890315020a5c17e8393023e0efc425884f0fe61fb441b881905c6085c09e4a11837227e449c89cb14960a14534898d0142027c07a810712060c0c5088569031a28bc29085d70b0e2a0455a84c5023e1bd4270887b146f1fac40b813b00ee036a517d087152211cc235830907ba0eb41d58ab90b66257c2ce8eec942306e44fc8a1112712876386872b0ee92846051809f032e0e0c1ba89ff956a1eec51549fd91120efc428c7f110a127e60dc89cb14960a14534898d08e6118c051809f003e003c0b389f90222051429d8a910b1a15bc7598da102de343c783821d05963b5a4fcc1670372272c525828514d211cc23189f90b1a14ec48180f91c9927e60dc89cb14960a1453489f113b12786051809f13c127c6051809f0ade2a4429d890301f227a68418e4093c3420c72349d98146027c6d08e5713af05a475949cf88e6118c051809f032606441c1858a939719444c649078bae163247fc5e50c1923e6850813c91cf22fc40c481b874e0ca2142c285131a06e429687418ca2292a142c1b915221c4c3dc87ad210e2ad455c830906ee1cac16b84f30ee906e60dc8285131a1d042fa89d910361c7c18a87c51395206e38087b913d11d062fa850108d6008c00b85390846273c31f89e10c2e192c4ee46178e0626fc173871e8beb1c1c187871e83730a14280898d08d6118c011801f002e003c15981b90e3e1c0c38284090bea14f429c8115012e108c47f864511fa206c52145f580420acc00781b90e3e1c0c0fa87050e021ba44c682850bea185c3dc8a6c8c2f263414281b90e3e1ba438187010e0a0084159800f03ea17d430b86db0e821ee4552474188c611cc2c585010c961d0429f8a4f0f4629541d68ebc8e83073417b82b3003e003c08a87410f72241a3a0c11f01f60b04733882d0b7a1fcc4eb45f588c611cc2c58023001e102417b82b3003e29745458a95098a07343258a3f0a7e045447c80fb0582399c731882d0e8217d4457461785ee185c4738a5d15162a540e6834d057a20bc3f588170c9628fc29f9073023e242e07d813891cf185c17b87bd11ce2a940e6890b20e614fc3258a4e9217047c07d82c111e327d409c461788c611cc2c58023001e1024159801f143228845128a2f039a15b47ac83f3142a14fc08a907301f6399a0dcc98d05660a14280847308d6028c050801f001e0b9417483150e360c6c0dc85390a66045430b890b1432288447686fd01f6047c4fe89f111e228cc4fc8a19144211cc231858b145e15b473848f1873e23c24fec0a306621cc439b8a2f0f4628ca485c5010046007c23984d305d20b94485811f0f8a297437e80fb14221b844fe89ff0e6241dc54a87a5153127f637e89fc9423028c19889ff13fb0e4c47848af8fe622bc36c49d79102406a4ddd0691029242e239846b014602844854617850a14040118473037214cc29c831b062a0ba4172898d05ee11ac05180a1002e26ec21389d70c2e242e83988f90f62242c4fcc72b211a1e5a30bc2e705ca0bdc051811f13fa297430b88e70f6204f453888150e561fcc198883713f20e4c17149fd823e028c26286fd01f604ec40a88170fe61fac440882f10f6406c15f84e106660cd42de832913fd275e50c8a2111da131437e80fb023e04ec40a88170fe61fac440887b203616f427049bb837214cc29c831b0e360c54173898d05ee0acc14289bb13ae28644768a250dfa03ec08f81cd02760b044fac951102d275e3e28645151526ee010800f137e179422086130c1a07bc33b908a83730c544c681b90a5e19444dd49bf8bca189a4ddca150f8a28fa0dcc2850a02005c007831b012e1c6c18a898d0566028404f801f022a150c0dc88ed213e036c06c85d70f5e4214485495d909a2546467882e9293175c06d41b9801e118c01184030a0211ac00b842305ce0b9417b811f037228dc50c80790c2e)) (q (ReplayFast.packedGroup 6 0x251e0dc858706221f0c4f8847508d6118c0518023003e005c007897f128e1c341bb8a1111da0cbc16a811103c614ec292867d08460f7c1ee877304460eac3708627136a1e9c4d2494793e2250c05180a1003e003c08b894b0b9606c44af87a7128e28da4afc0a3014206c453489e512be03f4532494b803e003c4f881170fde250e4a18938920716dc2ef48ed8e120c441bb81e705a9161e48187c3037225fc51587a71466161c38486411449161e395897f1456161c17283170f2e172c4f0864d129614b450a458792fe28ac2c3864d1429161e296853b0b0e172c4a589e08b0f14b4011801f08e61484269853b0e5611d4231879712f60bac37385e513a6161c47649038f8606e42398023003e1f044ca872b105e25fc5048393136214b429d852114d2240c54084d305fe047c26289e90f2e25ec17583b9076e257c4e18977052a1b74386862713ca102c19a89fd0a0927a6051809f0b96252c4f4497792fe240c534872b08ea118c00f800f0f2e25ec17282eb0dce17944e98587127204444bb49d38e561dd44e98770936325fc4d282071361274e33e825f211208ca4d8c9a514961cac2358023003e005c0078a4712be26c445384231292146429285090c3e29a448186e70e1a279408a80fb14c926c64df8643154126965258637155925ee395847508d625ea478c0f711e126563d787c1037225fc55c47c383721f0c4bf87ec8f8706e418889a50e121c7c3e1837d13a627b44d8899493db1c241bb837d08ea11ac0508023003e005c007872b075a1e5c68e89d90d46081c2f289bf114e142c22090990c1a043c3b787ee93b3080c151828093a724b43df8938934b1f0c0dc837b001e0ddc01081f7062226941578232934b11d423582eb0406081c3518d1d1362426c4cacab90f5a2a424c8c50b0b5d263618b808f0295261627286e693071b8c3ba47c383721f0c4bfc319213525ee3cb894912e30edc35147ed931a421a3e1c1b90f862a443d687ed15711f0e0dc89b10f821efc3e18a2091cb0bac17282388f531ea482a47ed8f86421a3f5c3190e3d1f0e18883ad055e0f6a0dcc1b90f7e293c3f588e5037226143e189a5213214a43298a3e8f8706e43f587ec8f531ea43e1494793da03f4538487b82f2363241bc021001e206416c837303e520d649687b5127d1fbe4ec88368fd723940dc80a3013e1fbc3f581930b0e2642417c3b314751fae05180a1106a06c4292853b0a6203d408381450fd61bbc37889d28fd7265400784630046100c327897f12f6260c4b88947098a048441787eb1106141421a842d1a1120be051809f105e21ec15f84e1066615a40cb48358146027c2e58193028a427a3f8c7f11069265618282fb12e11fbe472853b03721fbc4a6c99512211fbe0dc87ef1505252639587928fdf293c53e88e50a7606e405180a1129220dc50885cb03621fbc532865312991fbe41b85d70ad21494298897f130625c437784c505f6138443f87ef20d60ab4419896b06aa0afa4a4ca4f003e003c4728531022e0c4c386837705aa0f741d583ad07be206c0a281b90142027c4a4877704ae1e9c4da4cdf919e21ea53ec8e519be29f44884e438b26276266fc8e50a7606e44ca8a7d8a62003c23180230a76100c292846b002e108c05180a1013e27642eb85cb036229f40b48d651b3a366c6d18d9f033e10ac4a64a7d81463aa24ecc0f50146027c4ec4a3794ca259250cc8810275250e3d3894293e3161c4f84a1186ee23024ffc70d05ad239666f88e493e3028c04f9096932b194c49248e591ca06e43d389948fe71fcc41f831e9297028c04f801f001e044408a8383032d23b600f800f0222028c05081b1124228644768977129523964f881b9003e003c527872b11ca172c2c38583148e41740888a7d0f82248450c88ed12ef03e453248e58372293c051809f0f82337c4728977075a28dc4ff83dd032e0c245084a3791ca007c007837d06ee28da66fc64f03712786051809f032627844904a838c9e1f044bb4a7d8f82252a532c0a3014237f472c819f1c81296e14580de949f06e44c8c7b30c9e2642523c0a3014216940d84a3b81461cdc1984a37821e28423e1ca330f862a62517c84f117b22fc45e49f193e206e2508c91112e203dc41b49f18f7e27c24ffc01f001e1cac3ba870b0e1a04524fcc7090ee927c6327898493631efc4d2c7a7153126363df87ec91831c3440c4881a0f6230a3d4c7a90f56288240dc0a31035209e41388ad1181206618482d68fdb1f045104741829e3aa2337cecd1dde092c6ca437192a222ea142c9a50f6a26c20dcc0a3013e0084007898d03720a144f282f7103215a44f883710e822a4444084f30b1213bc0c88ab506661bdc3de8a2b06f20d8c4d681ef1412071c39382bd10621fb4468874d0cca19bc1f18aa09103240c4f2847308c6028c04f8021003e003c53481150b1603ec0c88385135a07bc0e38e4a8e83240c4f280a30142027c00f800f0bae172c2c3858503622ad4534811512be1bdc07d8191023a0ccc15f8a37105d0dc640c89f108e6118c05180a1013e0dc43a0819109e605144a4858a8e8320641b881b9050a279455a86f7131a0bdc239846306661d044d681c7057a20b441987f30fde220443f89f91422162a4fcc569014602842e585310a7614940d88a6914962a044af84c50242) (ReplayFast.packedGroup 6 0x201c05351058ffa029a881c86110a944062878134a1ff17ec21d83f8a1fb072c1fc50fb90c61ffc05350f98e161dd287bc7890b5943d6072816d02a10cb639d832c825f04ac097802aa1e740a405b50f181ca0542877c70f09fd199e333857aa07312b481c50ed8a161082875d0d707f143a602c903aa1cf11c434f50e58c86191403f50e383fa09ca20ac501082943862a7886ca1bf06f401548e1908a2382305c177006e02b222bc4570af1180e301860b0dcd420626c83fca0e71794307500389aa15da756c61b08252766074815e936300bc05344fb8902014c27d8408932b016405b48cf848e40c2466c4a90845232602c80b8918f12ac03780c2917f16cc45bc73707660caa45ac271205908be0cf809d000e02da113c227045e0bc2459c09913291f9e01d87e6916300dc4d8408387ca020a41bc309106d019e1f28066915b12c475648a7895a427204ec09d13b1228e0b49080913b129c45343f787ca0fda1fdc3e507f50ff61f283fc87eb0f941fa43f987ca0fe220ac3e70829054e04e8152881f0f9c207441387ce104a0a8c09d02a102ee04d80ba816f026c05b441187ce104243ec3932005029e04c80a68157026405540ad813202b2429c4ad20e521164298844907322fc41c4849917e21f2407c849101d21a6464886888b3232422c482191922082443c8a3110d21fe451887e905322b44144897919e2332420c8cf10811bfe44e86fe908f22744234865916e219241dc8c7107521ae46388968dff22d437f486991661bfa36cc8b10db111664358458907721a422c42e390760b8a41cc83905c5437605180a1036140b624c809b2059436e024840495730fa455c45b5813e16d2548c3a315212e861828ba082c3028c0b0415d814605720b1c0a302c505960518164a09710ec825442787d6109a210c3eb084140560509014818702840614ac786022b1a0afc0a302bd134e1f684d28167027c059440387d2100a211c3eb084517c61f785f088030fa4200440987d21022203c3e9080d10161f484049ccf0fa473341b98f3a06e2808c3e9202122ae26a858c913722ac44d49b1813205a407289b1015943663108212a1af215c3fb50d5895211da758c5591d61421e240908684eb09d483350d3809212041f484ef089e100a868c05103e5019e01d824b0bfa1f9a032c06500ce0bc23fdc8490ff5433e1f4848109de015420141f980be3af20f8c1f9002607c2866c3090626043a865c1a105e13ac62ab86e69b3f367c0b78eb0907b0b8c429883c903f232440f50c99e5205cc75850c787d211e42014eab9b323c1c0b88eaaa18b087c00050c38fee1ffe46487fea183079411a50bf87da11da85ec5d1098542ee1f48055080942e601790b2a0a3028c8284891912222ac42d4ecb8aaa16326c7cecb1bda05cc6c74ecb82de05ec76550b78e6a1e5a196c3b10659361685b817b02e6361285bcda102de3aca85ac4f30b1542ce10f9036a163012c0be80e9022d42be09283b5035d42b600d81f2810700ec2fb87e681031e3437340018106000404050ab87721e5a408c8b71021207640e88c710a9221645f8884a10b1e2484250a98cc6198437350a7801a006c13581f2a14b0fa4024844f0809428e0518476a143009c23b509f8dba1b843bc509d8f121a9284cc7310655425e1f786e6a11f1144693508d86260f62845c5bd0af10f6e18883daa1130b2408a48079092201a843c4ef0b192236464888ca10b174c2d9507980c6038a839c5550f12173c2d95055896603823bdc0a301d21dea828c0e90ac2057a818c02f01513af6017807e8ec304441ba81148eab1d543b086e69d771c742a44ead8f1609fc352445590ee225425b84550aed265601d89949cf7007c008848b0165399e029848109f6100a454c89d115116d624280b28b6316d423385b09c8b11a423885ae91ef0ecc47b4d8d86de1cc43b94ab98092113c2034aad863208e2548c7230f421a3c3c04a83820e2a0618682d694cb028c5194a4f949e299404f8a7094fb01f4404c809118e1fd2538cd9702e23bea532ca6502ce11cc23184f30b25299604f8d97149e05a47274a4f81463aea436c86d08b1292e42b8870948f00ec51fc0a9147712dc51bc807109221da519c3b1065128ae1d683da8ff322dc3fc4835906a24e2510c281041e1a7a50ac0a1013e27c64f880de8b071e742c14a0992ba0afa4fec09f0142024406c450d814602841d58131035d06d623980a308d602842d985ad0a1a06d24f8c463013e11ac05084c308a203624f6c47308d641441d685ac93d314942db49e5829e0c8246cc84b11af236446b49e192ba0f024ecc553033e05424e9c2ed07c1270e4bd80a8936b202c42bc8c910ad26c60a889a5a04e1ff24cac0a707ee25ee403884910bd25de43288b71019252e44b88c710dd1fce3f9884a928f01dc09e4831917e20c24a1c0fb057d20fe46c883e91db0ed414047c383ce0e1a3b8c1711c890dae051836b065d161e10386268b071f0c0dc847508d6118c0508023003e005c007858713e2251c297870b0a62160c296851908461dc44a5877711da043c4a1495f87522762476c31111da0b540f1867c928727c44a185830fdd252e4f88943003e003c1bb810f0fdd1dc639583ad0eea1dc44ec8d1d06f619f43518207137d251e0dc85870622251c1d682af07c1))) (q (q (ReplayFast.packedGroup 6 0x2e2932cd3d24ca34fa946c7670b1d08be8139029093608ba945c09304694a2621b9178a50f01640308cbca50b435c81b5179807645e2941c12d00554a0630f8426a4ff1c4c16c527d8e4648a43a4927b912e236a93cc599203549de46b889ea0c70a440fe9062a4cb10ec21a8fc09a7b10dc218843d1a7931de63b8645177949869329260a4eb1bdc1ac82bf0e9e49ce3f888d4a4e320fc465526f8c9e18e4644526d8c6e19343288be2938700ec4e183f6a4d7016403f526980e21092933c051021d443e01a910e8fcf0f943f3516da2da0276812809ca3c301448f08110a4cb1934328864317c1498e2018614a4c34984322864f190549865e18641177d497e3fe80a8a4bb145c20c854aa4b7128c26150f380b243cc3fe5259833a16ba92bc1710aa2054292ac177248e494e8238576a4a3143c80c524f90021ffc42c887107ee12dc26a85b90b1d165603084128b1f163c22f85948823018420850f58aa243d2926c8910af5492e1fb9249912215da0a1c143058f0b1c0875247806e05dc053524580be1042921c171248300ec053466787ca00ec26c8177014e1ff4400880310762164822866707f91a0e22480970a56108a33dc67b08c21a0a91fc20f0c4948f61018232a477047c17c8139102a205c83489510a061b5415f52398ac20582104c02b04120bc2396c72d0e5e11da8cac0530882465291bc0bf036d48d61d18780a467003400d81f6a46310ac25b522f8e520c82916c6f50ae61d22915c37507b948a63918780a44f1bd417f834d128548963d283990785488e1cb83c2a44311e486d51ff87062a0a3d5c6ef0f5647fc38b521f8e1a2a0a517c11d121518be5178bc3178218bc5df4a2f945e192431e8c80945f32243198c828f6f1edc1808717145e0f0a90ec65b0cfd486e3958796a43311f4261508b8a9e422a8f1c09b033e154c8f180b6a42f155490ac4ad08ed484e75887570b15484601c824b0151483e12a80b2a41b0ee43cd51f18bb247c2905c6570e7e19fa904c4d322bd481e72285ad07721e52902c65b0cf1472e8e589d8a40711c433e52018ab616328ffca2f078147f62e790f68317012c0c580b2a3f71394278915ea3f321dc25b50f7895a43da8fbd0f30fe94576341867d0e5a45728fac24b1ef547ce0ce85b290ef1fec43b51e9a3d2104a8f6c48f23d947c63b1858aa3d742640b25161891e00bc8b091eaa3df219443951eb80be1fdc43191eaa3db017c05387fd100221843fc91eb882618e40fc51e98c6640da8f3c561036d479632d86a4a3c7203c4365051834e41428e9c71123a5478607382f0a3bf0fe442e885f104a1fec0e9800900fd47763fd807ea3b7440c1fc51d98bca1b9a8ebc55f0aba47128eac061093202da8d1c50f084522be45791a2a3a707ac16a51bf89ee46fa8e8c163230a057a8e7c06907d6112444e503b893a40ea8e6c86b1115472e1d88162a23b00fc88e51c9912e1d1a8e3c5650ac647162ff86050dcd470e3fa88611d59470627791bf8882100a8dec20b0bda070a8ddc4431ccd46e62e5858aa36f17cc81151ab833a27620a4c04907d2120c86d84030bfe44348d5910a828305240a082f0a36b459405651b3875e0caa8d8c3f3144d46be13e827f05e113b6276915ea35b15542e5858c835b06ac0d682f0a357159423b51a9830203a40b151a788ee058c39c832aa34b1fdc3ff89b0a347232c3a351a190022164825519f83c200aa000c21d000146760de82f0a33717642c55089828e4222035c06b00da0bc28c0c4832301432e02a845f0aca158c3018408834b06948655199a2be11da66fc4c50a06138466f8882a32f014c8cac48309ee100a8c9c147027e0bc28b9c3eb22e541c60229070a323011c04b822b01bd463e03982f0a31b03a402284f3028a04428c5c50709a5462605b902b014d461e243876909fa164a81cc65b014640e28c2c3b12131460e8a286e6a3031824896517f843a40da8bec05900f945ee01d85f722f345940534977882625dc05b51778b7a15d28bac48b04c2013405951738cb643528b8c97b2101204e4098802a2df090405448b1833e22c28b1d163205945b624d819f017545ae0ed802a892f043c3898110881f125c30d840ea2d300ec12085fb22cf02a48b2c97b07f1458e40591618ffe02a28afc65f22bb1974373515b821e044438982d4a2b303940b4809ca2af1d8c33f5155882609bc30c86a2a2a73ac4373865f08ed45463238af2a29f17cc1fc514d88b222628a5c3e9090611da8a4c50909a5451e21d9138a283120c8a051278936449a8a2c0eb09a5450e01281f2a283182485d50d1a1a20b5a89fc413023325dc816411382320044089513da062430c75e513b8012408a89cc02f043a43fc86b8ebca263121c3038601226144de2b186e6a26b121c33c90bf8ed21d5c75890bf0dcd44ce30c8412a2633ac42c8858d0eae2612897c3af213144ae89590b8a1e305a4878512d8cb6095c33e512ba18640c2894c17709b222ca893c19f016d4496815902ca247121c890c7630cf1447e2fd83f8a23b13641fb511b8e7e19e288cc7fd0159445e02a860908114456885840087670ecc39b879aa2271f1c3ba4ead892e3ab2888c45b08d219f2411c823100202b2874c49d21d1443e10f843b00fe435c1fb510d8cbe1974885c4e709ea1b9a884c85f220f) (ReplayFast.packedGroup 6 0x28446c4291955209a451283990d2a1e7404f80a105220d4416f85dd06ce1e7c46cca5b07810d9e18082ff154214f447e435186a223644d442df8d2a09a439f87df1516289455487230f3a0d9c16f82ff11fa14dc2958a6114f2407c93c906911950d9e1b38269144a489455443678d2a09a439f87df15162aa4512839910960d9c46b8a61267614742cc8a7891b30ccc1a6931513b90d9e5548269144a0e6439186950f3a212c42688d7112e4cec80f859d06660cec4ad8a6514050d4e46c87828523261c1a9893104d2289414882fd15520e6439f86950f3a0d9c19988de86a709a4512829105fa2aa41cc86950f3a0d4c46fc3c10f3f212c46b8a9086cf11cc23180a3013e065c0c885d9216909a61b3826913810d9e1d482a7058711d423580a114420a0a134caa90e461cfc34a879d08ea118c04f846b04de0e8c35286790d1e2a4446d88df12a2210444b882b0f3e3e94770828f13520d9c8fa826b06f209a450189dd066624c40e286f70e920c840b682c29f4b0aa44d4866d1f491e7e4c3829321c51aa604782388d2b11d4007801708d6007c0508ef30372160c552932d15521e943cf87a3144a2a84545895f062217d429e85390a5e148c4e089dd0e3e23f45218a61022a29e421186dd01f6161c54e86a90d2a41fa996cef303724cb418883ad07c23bcc0dc82af265b3bcc2c18aa50f762892993d311140523e608e82ff11f2488a1b3c82f15524ccc552809f04d609a4199836106ce071451289dd07320bd437b932d05790ebe1d78280a3eb027c1569326949f26a49a191f486ff027c13481c506fe0e043e389dd15420bd49a5437f838a2a94527837f13ba0bd437b82bc949f0eec4988a4f07160a740f18986a6a31bdc15f533f8e520e4c050933f0f02270434282a105054d3e051809f032e24c419c8eaaa69b212c46b933f0f0227043428282a6971bc415e534986124d1e38682d4a3eb008400781f71d993d1e7a391f51b714d1608381909c8711cc23180a3013e03d40c882d712621c343898e42a6874d0c1258eeea687027c6ca50af8146028485753418de24b2299fc68f0f5e1ca491a533d813e32da988c0a326214cee3d287230f054ce61d786a4a66f10ec8bc50f3a1e626c299ac0fb24a94cce051836f065d4cc646b8780a65f2364911532d92a221341e15021912e22ea0ebd02103ad1ede37587b6850b0dcc1bb82848a1b028c05081b108e611ac28687d70f9616b23b3c7670b214cae23984630146027c0c88197021a162a36ac7290f05140e36a8502a34b00bc02c91a500fd4ca6185871103ce0b62993c37304d54c962f99178a6471ca42ce8782a64319148bc531f861e0b5a98ec30f0e0e0b524d6c49922a90a1614289aca63711d4231931984ae19fa98bc7970d3d4c5623a8463013e0c2c0f1826d05aa1c443868678952b1c4c086881894bb24a454a857314b94c4e3b2867e80f71fe403d5311875e0ca249fc76f0cfd24a6494856f0ae229b2494c9290ada24fa4a9c5990b3a254a515c3150f9e28aa987c7030fd54c361bc83dea6170614059516f807245ba984c50f0c420bc24cac49b13290976026825ca60f1b9c85483ef242d097612e80b2a60b0c5c118530385de08c2169c30d05a543b625390eca603018475652b9919207f402c80b7005e01f408e83a125714bfe237802aa3ef47dc03e52fd8636426a856c00d215945fe019917ea5f7127c22392f980d2109297bc5e50c45470e02f8435238640da97ac7ff248d4bce16581eea0a305fc82852f1844a06f40f752ef8c0e1804373520388be480a41ec39d10794bb6258806f0c3e10928f4c03510e221bc439885710c21fe48f483f8a143028c2b2832721414b9624c92e4a17711e485d515580c240a4430915501714bae0f981f1037e0b3437352e980760fda973c479087e1002972c8612052018420880b70a024962971c47b0bae130a89cc43b00b244e2970c05f08254b7e12380a89157059c45552dd87ee22442ba52db88f210fc20151078af2441c44a52d98dca1b7496c847909fd4b6637286dd0bca101427f52d781e2134a96ac47d0baa130a44ec3eb08822272969c06f25a30fac44e52cf87a20ac2966c7650cf5494e92980aaa3e3121c8f8490b85f2242a965c1212035138e2b686f509c54b2617d8716a56700bc959518f80e2463a963c485080548060c29200a58b0c5c961c98d25830bbc11c52bf845e1ff295ec49f0942145a95dc1751e150f6e15783daa5730c0c81752b782de08ba95ac04f08114ace02c849323f347e403e52b188a205142a552af80be10bc03e52ad8bf645e2955c02500260452954c4c509c14a9e1d5929ea54b21d425b52a3875606cc17483dc947728ec05350d587d64352950c06f0956108a66fc12119bd4a7e18983dca14342840b1529d8882100294dc439096d4a661b882c0a52f0ab41ef52959002216487fc04121fd49be24c8410987b124c25b4995833e26525f9c24901592fc6377871695fb12240c780b2869f0d3c1aa834318792be65f8833f15f20cd457e433f97e20ce419f8bf2978749bc5e1863517813b0612b921c9b0f01648fb807e97eb361c1268ec097e32bec5f8834b17e94a4e2cd8cdea4ff00d48759292824f042c93f4123824e048c0155293887200d403e5291807602a2947c493017129f6249805914fa)) (q (ReplayFast.packedGroup 6 0x2ca43278ae4a37f04c417851b9871205541c8518d8eca486a8c5c72b0f961dd28b8c42d07f145863848612a25f0fe4525ca4b126144a616581f0871b126c8f1434f92920e32134c6fd04d10cfe1a7833ea22f10e493f468380d21a0a458c5531161438e01791ec945f0be45174411893210420dac6f3036929760b38a5ca0df091c8374bc3a4da2f0a0a1c0450285437e21a9160a1bb0c2491550d1863248f285ac3b5246d425e1f29128a10300fc840507f85f64d2a838c04725e1165624c85948dab0e7c36a506589424b52831c4a9250140761cf922ea01315748c54fa580a646fa0c5c48903152a561ba8a949d5b0ddc9a44eab809e4b1a721c4852569049e18681269b0b1c348ff4ac588d219fa49fc487127d2aa686881f0954b10b47564aa18302463254ec125036d252e4a585a0858f051c1634a8b8e2218324b8c9710d3d29e62f2900894cb11248384a6180a24bca52dc03b22e2491a455d2e911564902459c3e5116516d602785b48ef706043bd4a4f8886436a521c44d244128962ac91c49443123c21992e0940715548dc49f18a9e49524eec895100e491a4e0c4a125c5105630c84150b5d26a60a08096930f127c211495b820600aa498c4910b7612da47ec247010523a61f6909691bf10ec10f86fb2095237607e8ac483a700240e948d980de2272462c02f2172430c96f48498b4a1e5a41bc54f0af520be2bb8491208a4a923f9c483222d1f26024844308051ede24091c0865b1224900415b82b60cb2208c42f08211eae02784ef258d1e7e0b0816501d2066a3ccc49b016d1c4e02580b28df7477442f46a7886a3ab21b7c36f225d1a8625384ad0c451a5e1cf8729063e23843c046958d4e11a4350460f891602ca204c0e902b90ffe1f5807321bd0f1e30984830c1d0eee1ff860d090e13fa1c6c79911ee0eb41c6437f8d2e1a7423b436b8e4e1d221b3c6f30e4e19a43a343518df60afa180c0a3013e0bce6c28eaa8523166c965426981fa15bc95442378e26042c54042078e26042c41b41b586ae073c15e413d81461a543ce813d154a06d4199832f140608dc4d48337067a0d0c51289dd12621f541038a95243e2a8446e8a6111fa22f41838bf0846f06d4199813d154a1a543ce8237144a1f54550820711ba22f43278987262a4d044ee4207814604f455281b506660cbc1038a02846f04f455281b50666028c1978a03066a277419c8931243e23f417f9315130e08dc554839f0d2a1e7414e83c71096235c99f4237814604f455281b506660cbc50186950f3a1f2c3e38a2515420cdc1c9833505220c044d489dd118a4c544288987053a0f1a0dac13d154a1a543ce81b5144a08dc1798aa9105e1f1c5018aa104d20c04427884b117a20fc38b86d10de227741c0901d13510bce34a813d154a08dc3b282f314064ccc1b58a4e85e71ca40da8a25073208dc3f98268846f04f4552869505e608dc55487c9142908de17981b5144a028c09e8aa5065e280c1c986950f3a02843948351269a08da1a8c2f3036a2894051813d154a0cbc5018695013e0a6c4d4826b0ec64d3a179c1b5144a028c09e8aa5065e280c1c9828b046e213c42588bd107e0a4455482df8e520c7a148c13d154a1a543ce847508c61f1c3958aa106021c5c37486f10dde193c4ee8a61130e0c2c16b931509e619f483241b5827a2a9434a87d70f962a2c55482910a1a06d44ad859d1e110a4634a813d154a1f5c04f80a107aa27c2134c393027a2a9434a879d04d20f0c17a89dd07020a6c4d442698d2a1e741c983c4846f028c09e8aa5065e280c34a879d07260f0416f830105fe2a841a888fc840f04f455286950f3a1f5c3e5850d15162aa44ad839f264504f634a879d04d204f451287cf0fa22a8454586eb052208dc46888bd10921c5c96482f3060e0c1431a864d13ba23f44c38a9d1486081c04a85350a5241645308a7907aa390c2b692a885231cfc1348695027a28943e8882f14060ccc1a0834713ba4cac498423784d21a5409e8a250f9e2a8437587d1151620bc50187270f3a028c04f87490e8e15a42b8866d126226a41bc8196827b09a44178a030e4e1cfc34a879d08ea118c19d839306ce2a2c1dd89c1081223f417f83c30f6e213c425884d154220c4473883f112e1c74148901d203e19e44d48a6106fe14741298a79023e418c474813d130e07ec03b823688130d9c134882f14060e4c19d84090f6e2a82204ca8b0e7e11cc231800f002e11ac29b852b0a7e1024530858b0846290c261856d096a3f2c2168fe087770d9c54582690d2a0eec4178a0307260cec393879d08c6005c235879f11fa0bfc1e1884f109a239c44b901f14c214742998a790846290c261811f096a04f421a8f1c8f3f2a2c39f847308c611ac29b852b215e29842c58a7912b616bc2b6859b1e610eee1b383bb0e7e1f9434a436784d220bc501839306761a543ce87cd06ce0b7c550884f0dd622f438b4291951609a44178a0307260cec39386950f3a118c23583c3109a225c80f8a610a660a421a8ca8b08c611ac29f82919486130c25a8f7684d309a4512829113820d44199833b264d0d46134873f0d2a1f8414889c1155209a451283990e461a543ce80a10ba60d9c86e895b05be212c46b878126761a142cf828314f20a2c28c852314c21eac55042df8d2a0d9c2ee879d013e) (q (ReplayFast.packedGroup 6 0x5340c953ff84c6183a9fec111061a045a9c0d38108494fee21c8082844701bc255822304524fea9a6c0e9064e4d329fdc1ad27bd4fe62f58624a7ef10ec04153f5a3264aaa9f9c6b51dd14fc642b8ce4847708ec97b861103e54fbe0748196a7db1cc43ba53eb8852465a9f4c4670b25440e88186a6a6eb0c349ba520788d2172c2839206a7cf1cfc2be53e58bb21d8c243926d23f619e20c3c487030d4f8e2f9926c944b155c51253e18ec619ea353c05f0d4d4f7e15280c2a7bb03a49a653db806608748e1504b80be2a94881904aa7b305bc5f9c03917e5455e234845b22ad3dd64cd81cd13553d267ba82491e91398e7318d79007a36ba731c039006e398a0ebc1750572075c0564fe5886e10b47f253d790aa4d4a64ecbd30c9e32728b0c3ef08ba11bc33f91610cf94f3e2dd8da2a2b719fc33d865d0c253b0e0b48ec29c8f04948ad49838dbe260a1b4c36902de05ec72353cb8076215c9e751ad890e46b29d7c801275e19e20c3c76f030d3abe75781691ca94a3659b8635167133e69e58e1299cb0b2c9464cdb99b633e40b48ce4a7ab202c40688570ff243941fc528d80a24a320d4c4450ac2264496881a9231d479e8f38162a7a7476c98052bba576396a455c47b258e17343fe885511554f463648f7ca3ef04dc24e91f6a6b308a411182f09e173c2c0bd8f32a51b0fe41fb85f309aa4d624c3c4f32519241e23d855b09e6241a223c069088e261a9e7c3f90be619ea918c48f24614f36104820d05e1348e69182491a314f0e243867b25e24f0c2c853b982e208ba9d1c49f27714b1e25085cd274540be1818059119202dc0fe902e9abb4b1c6ab85bf1ab9461e7be85bf1e11460e24391870b261d5c8c1515d84b219ec3b5915ca79705ec7075047807605ec823908b8e8a422a0d1c1a305e14f2612c92cca78f09dc35153c588e2164a4c8c5d1093e2642817c11d074240ba9e1c16726493b2e2e68ecaa78305c475453bf9e6605c475a53bd859629840128145021d4eee0418eeea76f2f743d78bb2a76708ac532c06914c94dc630c9370a2f70eb43525155893212b48aa427784ee45ea9d6c17f13b1020e04180d7276d46160ce91d4a2f709e4178476da05a1a342ca475b893e4eea041cd03276e033c041424d84963b32041c083049a4eb47058ee32096217c3fd80591d7a0854041823d22f6059c33283f12766393484b81691dd63aa423d80a30ab6175c0c3858d0eda1d6c27286ab11d21b9c7788661094611da3bdc77b1c82461499f53bb888a4b8a9dcc44509854ede35f8ee8a76b06b413ac06f0446188413a53b380a20b2c8948a61004a06fc82f8116a7631ad477853af90b2453a9d6c0671d994eae092814aa753218492251ff8ace11da4bdc25323fd182e305897b2101355621d8d54a74f094c15853a58e222a028fbc05923ed4e8e2aa92e4a253094c89451678be6459a9d0c4a90fca1f8438e878b2613463c211930908494e7e8c792d0a73b14cc3f2539ba44205929ccc5650dcd4e5e13c878b0d2942ae1f590d50d4a485c2ac90aa828f051c27c854a930b13c44c252c98076162c2c884d502ce4b220c3c55b030e1642999c2cb26654cfe0c0933ea72b05a40534aad84062ab29c9c18d0b1d4a360c6928ca2e300ec2fb9170a72313cc2c74365874e0d9484c41f9885e07e2844c05121114e3e10f91c2a71b091c9c5c5f7085a1f9a9c4c3ef037e00aa9c3c7090c2949de3c192770b894e164308a20a7070c2417853818a52109a7a7c2411e9d4dfe0b48e5aa50b00d4825821f25094df627c82d102294dee88e889126f3154426c816d0aed4dde16481129f5b3eb430d8fb6a6bf4d7c4985375846e0b5c386858ea6e71b1c774536989d24da29b8c26f0d294c1e3a9875f260d1b1e3638ee0a6df2154825536d8b1614743ed536b8c42109a363c6c71ddd4da60759008907b20f444453678fee215c87f53658b7634429b1c06f26c3142c213535f90e2215c9a9535da23a34a29adc78d0e794d6608b9357804a07da9aac0f30dca18329a9c041223d4d3e116822505e14d360bf8162a6970494178532382564c8a9a4c37126811f7e2d587dea68700940f740ff84fe231a005c00b01fd4c2e244930aa67f156c2c9533b81d205f4088533381d205fc933532d8ab605828fac56123e94cae21b842d1f114c9e1d583d8a6470ec40ab81b29a9310b421d8d48a35305f42044eb3887632fa720c55b2351228e4518e4102ee3aca720c8a31c81467e0f6919ea28700448a1531584520b240f852f3833647d40cb5047a08e02b2978c45f08e219fa96ad2d502f605dc72852d59e0e05d472b52cb9e1a05ec79a524989b2492488e4cdb82de05d466d52c9815a25ec1fb4cfd8aa2153c67e481da23a207487a52c78b7617046af52b58b7e3e72952cd170b82343a940c5a50b56151293fc5bb0b823cf293cc259127d454e2439152a4db121c33c84710b152b1622d8ac4a47b3bcc2df8eeca3d3017c8f4509d895e09ec32d909ca46f10ec6a951ff845247fa917c12b024a499a753ced702e23a9a81ac5bf096d208e01d8241104640d2915c76f08fa061c2ad85d70b2146ae0bf91aaa44b03a40bf80510596045a910c565226d487e22f84710d01480625780c2a3ff0b140f851f581d205928f6c71105a9478e36d86e10c2547764398930a383) (ReplayFast.packedGroup 6 0x32025a4c29f177e18dc5ef429f8c5a19143218bc082af0a7c40d830d074e0cac17883d915ae276419481570db60b5c08483ff26b21ce437088b7233a081410984650d4a188a5a2c5d30fb50a7e18683a706560bc436d82d707b24d6439c86e12132467440d829f041a2aa410283e908ba2b7633f860c95af51e454149d9a8f60e9c56b89d906512b5e233846d23312b5656a8ad7168a167c5a94ad78b3a166c5a44ad595ae2b542cc8adca8fb01b4102547b861a0e9c16b94798db60caaa3bcb05161615b458053238a52109428b5303874e46740db932307b201b4065802b00a2052a4add19f23d90816084895a840308141004287840602fc1434317862e26340479302a57300d424d91a5212e029c40087f90ffa40a495c547582ee438a1e3c3c7080551ce3318476a4b3169c34f519988be466205bc09b205220ec05b854d24b143de24c926f28ae140423890f69157155445554718c7240da8b2c03522ca40c289fc061093244faa37c49310aa2164814886110e64754937859b096d51b6247843128ae4f42185c1e306150806100802aa8d708448cf54698e661e4a8e4c4d924a941062de92549a67028425890409a3f1d8c2c741d991ee0ee40d881b7216e04ac0b141d1a39222ea002c1d9000a074210dc21b1ea6087c68f421b8436087469954678bd2070a8ffc6e50dc2159a8fcc3f123f12e0636d86e10c292dd65ba868f170117be01481c30dca1b842f791fea8cb16940d954638c722f829b3c3eb26cd514e32786350c822f7a8fcd1f91db617ec78b504b9e423ce479d8f15209634429b3c49f08ed47e62fb85f91da547d62068d4c8e270624389519986520cac0748565234d456617582e5046143ee0cf8d86a0c3016446fc03511bd40961f491d7233122fe2b091f5275a22fa61fc02f21f6165260ec65b095a452a60bc6a50d3e083c3134c13a396469a5b9d159204a26525b6c17714752cae02f91f8963f11c44d64b1b8942130a560c4a525c5237656080f911b92b0656080fb16352c5ea2980a68ccf02642a7849b0ccd13c62788a0284ff09fc80a47138916098c3894a99a85205c495f4a87a6ce49aa53ac27d03492666393874724e20c82185c30b268d1d2e3a586d10e9d07fe17e81ff20c125be1d581b687931f1c4a443c587920b741e2435592de0cf41ab8355165525be4b78b1706b630fa4b7c34506862c7a4b2c4a50985255e23384690e79254e4a98a9914ea167c4ab495392a62a1c2cd896492d725ac14c828f12dd25ae4b5829313312dae5b58c1316da167c60e4b6b982e2dac2cc8b72982f166c2ce8c16a80701242218069012d346e10f821b1a3506162458184a4470d04a0142ff85fe488aa19c241286545861f49160828f1c6c0a3537d80a24df26a4c4371a915136300944ca8970324a2551cb81d2472a160c6fd05810b7e1cf82de994f122c65350b5824a42d28d3c0a3234d51863998476a19f112c867545f88764eeaa2ec43b212d516e3fe9240a4b7177492d516d80b2443a811c0e502da45b203dc219005e45bc8118801001201ea871c43321c551660ce815ea8af01843c484ad227f1a9434f826f0c3244fa873c78921ee12b487353a98b364ea2969c44525a5515611e924ea8a71ff4400886110b2165431683f8a8a350ac7be489187f222442bc544f8c722882a26c1bf285f187ca17544b818e4dca87ec0350ff2216487e926aa3f3123c21991f8a893098433e428192e20a02a23c69f12e242daa22c5192541510e2289440a24b09c489254418bba486227bc42f1359014e02984f6a87f20344328aa48f57112c3d550c5887643128f4c42f23d13d3e1238f4ea87b1a7c14151098482091c7b0460b8bee182a143c3b5050d0ff601d910907f936be7c285f91b5d50ee2fb85fb1b6913de22584f6a7f301649cac07f205e45f227bc4f7218d4d3603993f8a1e315949a649a5806e43c44d29394830b061412d804f016550e62848566a86f13bc9f286050bfe3ac48f85435895a1a8aa18c26315f905260518148a40300ec1f280990aa248029b6c80b10c61db2900c83b0ffa50a2826c00d00e6413420245078b9e155487b87890a0e4c1c9b64f098aba157c23884ad0f12487433e869f0eba4762653c26318cf1d9490e418d8b9a15543b7818d0b2122a646a87468ce300bc05645ed80c6480222bc20b0bda189a055c0ab100a200c454904508ae19c2590c19d0a0216c42cd8f0885830be407d82c096332b143524af988fa19fa19fcaf9067e2c8458b833716312c861a4833d16412c76a188b1c98c7318c6338c5f0f5e329aa19c2491ecd319e3d687c518cd318e3e087bf0f4e318a6c4c051059607da6bbcdcf1aee05b46c45431867a0d54592542f8cba17c2a16d0d726a550ae2438763243950a60b880a6a10b12b48425427899e04b4079520f809a483a3b3c5d90ecd1e6602c8798a84b0eb41d3873ca84701bc255842482a3207c0a8542189262322a0fc2570c25507632d8487242d506e0659372a833016405c880d0ff2505e21e9042a82b16ec4f85413816a037aa08c79b0fb541e683c9014a49f00ec8bc80a902ce493aa07c4f71d55503621593baa817013c3db54098152200442c843726a5501e2439172a80b09ec258865b0d4528ee01b8a3aa8071bdc1b554018dee1c9c427884b106220fc15f832101ea))))) (q (q (q (ReplayFast.packedGroup 6 0x78c29d926084cf19941334e4188b64fa26bbc16719520eac0ab8d770812390475acee3193f3aa40b78d9499273ccc7bd81731d693246648856f0ae2324a648cc910ae6327a721ce4323a616d2720d04b1c82209c180816707be4dcc8ba931d0fb5412e0b38e41013e35dc084830107be209c06980c908fe02cc9d180750fb64c7429f81df098611941024e41813e059c6bb8301046e0c349a391751c82062c43d81df040a0214a2580e10eb601d2720c167061a4d1c8ba83011aee042472081e3209539066bb816706020c349a39175213e027c0848e41209702cc23f93729d874984856809101860382720c30107be1f5418693471aee0c348e9926103be04245a4862708363d1a6bbc16726ea3bac77181791c992f265e4857317b535c622d845f0b6532a6186830107b13286180830d07520f6264ec30d05a60b5410286dd0385314e186820500560b4c023814a98a3109c2294bf5875606ca106c3a9041a4e0a5f0c30d02062f825f1c34516092eae48c81fd12252df603984a926d52d9e3d987f288d71ecc2354b23837a07ca43dc45d08da16321b4c87b16460da40bb8ec2964721ec6bb4b21a7e6369a56bc461278928163ec858e8fe72d743d38b6088d72d743df8b5086872cc459d856d16650c06180830d0e0e0b5c0a2853d0a7e0d0c23584630986424a1a1ca05061a0c0438382d7021217d482b81bd079e4d6415681f302ae14fc295853d15061f543e782370b1e040c0a283430bca462c40d841787d218321a1c2a7055a4d648338695231e01b46c78bbf082e03541a18ca3097a18f63288be2882f16c406d91750b6a2d9c20b8ad5097a18466a48d3d1f9912f659d8b23068a2bfa20bd0c9097a105c62844bda19234f420b86391779105e82585bb0d6a3cd2180c30d055e0c0416b814b0e22024493043018fe60a9c15682af140a055c11b8103020e0b4425e8b21012218448f38343082e0c0422944178b6a18f4179434381aa033c6b88bbf05e50c0608484bd055e041c11b8a05055a0a9c3f982d1164218448f3830102062d24306938900ae427c0f080910a5214ec20b8157026e11141ff8ad72332209c82b83ab235216c41a1863516ce3144864927f1aba445c7894b679ef61afc7bb461185a2040c0848b6711fe07cc0de84570c22209c6414b678122040c08483e90882014c22b909303e632a40154b21820e042411b926124122f0c2f2860d07d2100c40d845b08c2209c3528624897b28141688107020604243f982ad055e055c11b8e4103162c8425e92611cce23fa25ec23702ae281415787f30212040c08382d11c820ab40c58b210a76163c25e858d08e611b4397881b20ae1dca25ec4bd09024662590c2ad1786479c29d858f0a522c842c69087097a4662590c72f0aaa1dcc1e787cb03662c841a1cb670c722eb45c88bd516d20d0c5ec4b67993a2df46118c5306863282590c64f0c6a32745d58bd716ce2e3c0a78bf516411fce50282af055a0c3490781090fe6121c9818601020e0b4411b8eb10b1a14948c15303969207cc81e8610a41f0b5c50887110cf51fce1578a0502ae08dc0848103020e0b443f992612412462c5e15209860225328c5ca050c02041c15681090c1e040c1538157241226fc8c5881b08da058a904d20907fe18924a6c94d12714826310865b0952209c352518b854e0ab411d89bf0cb60bac108929f114e06cc80a814501b6128ca2047f3855a183c3f982a70a52466425c84bd019e11146c7840923160bcc8f391e50475479e8f3864f0c6a2bc28f3caf30c722d628c5d18b233b19fc97892089b1f0eac6c7519981220a9c849845301b60ffc4639057254d328e2d88ad51ef13146651834718a118f686581628c7718f431d865315e118f6573863d166d2c9e591863b164d240e86384031cce116c22f8902a017134c39e86e6904f0eb49c14221860a088441387169e8f040c9c4820507d6189a756c3a9041e4e0a6c7cbbf035d35c61d5840905e532a62f2881b0836189a644cb3915e618fc5ac4417855e105a1a1c3431641320e25486a508e245248544bc18c5a190c3208c88882f28145e08c830be60c3415682a7012242b45a48b530296041c102881b08ae18449c18445082e0eac1d680c30d4a036c230920e96a717cc3208b52990717cc930487b990621ec6b881731afd21ee0b5887a990705d41b44be397c62b9457a834515bd2f8e2d88d8f16d60d6c1a18bae8c632b9c3248b388c5f18c43174be185ae1b7c0794bc18be628140078021055a07ca502c237061a0b4c8f6931d1d5a041c502846308e604f42c982af17812f7e0838bc1860224e43248910940b0c3416a86dd05a64c748f68a05055e2f02318cbdf0c62192c3238be297bf2f7c31d863f17c12f7e5ef86531951320664086370c9a32a2640cc830c6a32025e0cb490c4e0fac930841b237a0812502c30d05a6041c08181091d5a4c748f68157140a080440d8b48977f479c0ae481b8416206a502c2af08de117433c82ad01662d4c3208a0513562a9c1a28f4696a7263c3228aa282af0c341d3815728f20b525a4d4532016518c6544ad7861a0fac8c7820493b315cc2b88a5e903708441024157874e206c186929f07b22b5c4ec815b213222dc1788157003a019403693030ba61f6c29585ad08b6128490780da853f0a7c5a486390ca2) (ReplayFast.packedGroup 6 0x94081853d0a4a14ec2ec85cb0846089c502816101e61b7c37282d91e5607ca502c3ab12de032c1f042278ab6155c0794087902614940098813010e0eb449c830d0fa20f845778227104e0dcc0448b231409021e009893910260c340438707059a2a0a577c013059a0c3440989390e0e2a0e29d85d915060f2c113926095070f84175823324c1021e009837706ea204c298893915ae0dcc1af830d13ca021c502c14505b127a67a78db68df3118c4f440878dc20fbc372804725d61be404389e988e6164a4f2ceb1201524e60098813061a14ec0a5853d059617649308939079640641334939a2b20f82409c01306ea0ddc186858f0216052c009837506ee163c0938373008e204c494c2251645204e009837506ee163c093804702160dcc28f84e50a6e14d4494846708e611b42ad80f3010e204a494c01306ea0ddc2c7810b0a6a14dc272851f024e0dcc1af85911252058c4c691429253118c22d804700260dcc07986f9102742b49c48783884618ba37cc45d08c6021e023808722d5191e93d87828c7b037c04280c2897b10b49bd43a5a84e03cc2658540873b27a42ef434781c61c4c0a54301997208746d642d585aa05c40b68d8285ab37cc0b48e9e820305dc923881302010a7e009837706e619ea11bc4cb09fd077e0b09426837f2d5c59f856d1695004e186830100260bac1ec415788c6117410040bd8e4616741d29276812b0e744f2408b868e0daa009c30102ae08dc1868827194232a41d5801305aa2f840ef934501161c1c98e85f50a560b5c3ec87d50a7e0514651858f047202f48e9863d012902f611c829f0c9217ac0df8aa904d619e423e80e28117004c16a8be103be4d14180808b0179025657384bd161e2bfc1468f6681170c3411990590116021c04a81e703b6190c37c8647127a24e401546f9926604f40154643924a249c01540bd85aa077c9a28be10026328411b830d017a1c4432191ec817b498405e8827060214ec3ed83de817b0b540ef934517c2004c6508827060208dc186870d268e28440848643140a479c93080bd08b6118c23086a50c4a18a420d9388817b08dc6508ca900260b545f081df268a1c34186934714220c0437c8643140a49848f383ab104e24a40a285290c920f7c2d886e507de1b842f581bf0ec6159c05e8bdf027902f60848f4708ee106c05e8074940b051482c4929846e328400982d517c2077c9a2870d061a4d1c50883010c86042441391e720ea192485393888c87209c0f391e7137e1794321487b9ae22c6a37cc7d707bd1aa6494892c8c232ca45ae83451611170e37786f516b90b4e46b86d483bf209c180861103be361454183df0e0e17643ed41df8c220c0411b83df03be1f5450241df8c22004c16a8be109120c041ef82d30316077c11b85d90b1e0c2c35441df8c2212242b4809f002632a41d58ca1104e0c0411b830d0b724dd42c7858d10f6062c9a3855723a60c2c94b81df22ea1e743ea82050df202142e186ed95de190457945c38dda170c4618ad98c8a2d52461c30517e1170e46188a10b86512c82a46ed8c9e2d02354cb4f0c9e2bb2308c6110e1a3614186934722ea1ddc3ea909f06021aa437646f98b2e2b5428b8145118e038423f93a28ddb0b545f080131942209c11b91e70c93189c321cc830c491846180861107bd18c65928be316a118466298109061a08dc16a8ca9210e390c00983ab104e0c040ab911720b218c4383931d0a7e14f429591750b62328c56a86430c92474c47f80b3097a116c23f84210c21192657786511669190e7ce8643068518c607a8237193a17cc84986310a7614a46408ad50c922d0456c8b5d168e1be466f46498dda19245748acf15ea337c5754c9d861a08dc7218c9d05a245d48a8863b11fe322684986308c7718ec64451518a761f6a66fc56d19bd327611b830d23da424c59f8b5715de18c410d853b1939445e0a28c52a127424c3259150a1272d543298aee98a70c3416b814b0e0e1c440488eb485a70c340a582d70e221c1c36e82d3009a027c4c680b303be02440428c5307d618ba843c10703290b5665483ab0602055c11b82d508c211c40b081651b0a2a0c08383df0e220b4c8cd898d200a450a795c58704cd0b56413830105aa361454183df0e0e3cac3ed504b8b763be2795c2d5020e2a0c38887070a763ad64c692608c5f189c31746318c622cd26bbcf311e563c5421b83428d530c343544c9d8ada32065a78b4b0c922bb25e0c09102950b56650815719520eac0b0846702ba0064186840905ae1c4438386dd1422209c18086a507be1f6c29d852505a9004e65483ab1942209c1808157061a059c6bb83df0fb2004c204815d02c20b5c292801908ce11c436e87110a761a9416ac4230c56099e5e08c808027059c5f08eb5013e099c237846105aa02cc006801318a50b566bb830104ce11bc1868eb5013e32a48e9904b193a0f7c3ec853b010a45649304267861a0c046508d7707be1f5c75a87d919520eac13382d523a63b0c2ec8c929d87122c33c42d597c20b54245867e84cf0c046508d7707be3ad45f087d919520eac332826705ab0c340b3809f05aa0134a2580b308ba11fc070808f010a256c22d8ec285ab027c18682d305aa042436e80b30386117423f944b040a021407042678602099c825c30d23a60c046bb83df0fb2)) (q (ReplayFast.packedGroup 6 0x127c34142438b1e090c2c7829f1afe35ec2168342853f163c14f8d970b1e0b644b58a83051a35948168d9c85b337746b588b51be10a7e2f9880b101a215c43290811bba35ac6f880611549090e2f98243053e05dc775429f9cba37f472a8061287e22d47354243a4821ff4400902910b2090c8408e4f1bfa395445a8e5c8487384c77d8f35116a3c7a103c3f10026019c1869091265214fc29b853d0a56052c04289fd06ea0ddc2c7837306be037c5ab92a10c022b1497885f5079a1f3c9c185ad040e02fc0b0810115aa35da103d0670c4606fe32d8b18827b2f7c6cd412783da0fa420190cb233e17d423080f10f9e1cf430141019146273c6d040898e6a40fa043cfd31d0605dc6eb406780ce14dc033810b024e004c1b9830d010e0f2c0a59383008e24a2043c0670216049c043829f00260dcc186898d0a3e052c2988089164604f40808dc1104e3ccc77d824727060eac2d88b4a820304f4009837300ce042c4c68127061a052c0448b23215a081c8a19389012214c428f84d5010e0dd41af81370202363c950862e8203209c1ba835f056605742d881bf0202228c56a8e58837f209c2d88375139e2b546e1413d80260dcc033810b131a049c186814b01122c8c856820722864e24048851f06ea02cc22d878280cf004c033813d07aa0abc5f7413d837e004c1b9837505b204242fc80b3027a0b2c081806706ee0c341218343080e192c5414407811e055c118434397ee0d0a121c01305b20dcc1ba81090bf202cc22f847f08b6019c1658087061a1ed41f087d9048608d49304243828a0b620dfc5f900260dcc1ba82d9021202cc23f845b027a019c2038377061a06fc12181450a4a17f436147b587560eb41e6839c8d87352493245fda542108c07083cb231d16de22f845b07560eb42db45f9827a019c16c801305960dd41bb8bc90bf206fc29e92608bf30b6408480130596019c20387b5053e36bc14f87b500260b64165943a84872cd46358573190904f6043829f1e660b640a287b5010e0a7c09e944b1b4104f63da80871b8217e400982d905960424033808706e60dd4059847f01c20f5409e82431e9904f609e80870bfa10ec6a845fd886e04f2121cb25180104f62fc806705b2042420380130596040c3da8087053e0dcc1ba830d1baa3f54059845d08fe3f2c0a2813d07aa1b0c7ec413d9a823d6409e8fa7048608645c68201046117e603382d90212101c00982cb010e0a7c2fe85f91fa917f679985fd1dad273e4e78d7297f736dc1218daa97ef2fdc2b9856f18f92fde638857118d12fc60698d948bf317e47ac42d9861a052c044898d00ce004c1b98bef079a2fc438382d927052fc64c6806724c12fbe2fa926097c740841b54be1873e191a5e0c08b245a1c8c5fd47b580ce1ed45e08eb497bf3c4c0bb8e529783004c1658bc11793023c15782349783019c3da926096af038ca0d80de820300dc0804b558e4e0254938808a8f6b004c4fe80130f6a0c340a582cb00ce14ac29e80a5010e0a7c1b9837506ee03640718b4907560eb42d889e912d62d2e5b58f3096930284081870700260d7c1bb830d07c24e0c3e7806d12ca117422f846116a927f61ea85f485b32c8c16c47b58e0e004c1b9830d028a0b64023808f16460a169c183cd0be9023623384692015019e29f801300ce02341e583d50a5214ec043829f06e60d7c1bb8333061a0244157814b01ea0b2c4fe938316961ed45a482851ec52d26199837706be0dcc29d852901ea1ed42fc853b1ffa0a161428b4916a6206a5a5c013061a052c1e58087055e4e0c16583d5053e3d345928ffd03722d2400982cb010e0a7c1b9837515d237bc059845d10352c961258dc11f4203543618f9293fb0abc009837706ea06fc1b9896b1506072c186814b05963b32033c53b053e004c1b9837506ee0c340338091011a052c1658b2512d627f41188299150527f629d81bf12d602442948f4f13fa038c225823528762a0c10f8cba964b004c186809102960b2c07a808d00ce14a429d8087053e0dcc1ba835f06ee0ccc5a589fd164a1ed411a821b0c822e424fec9fd012216d4059845b08ba11fc40d80e100da31425aad00b038208125a5c37306ea209c9c183ab079a2d2c59280b308fe512c0704b4b8b622dac7fa86c51ff12d1e253845295732ae461a856f18652ae62b98571185d1ed66108c0d17ee307c60c8c150e4e1bbc95487b50e9221fc46946c797de3ab46114067811a004c1bb853b010e0a7c1b98375061a1b1c55c806700ee052c0818f6d12d606fc0e58a830462055c0598db6957314ec7a98f5712d619ac0df46c780260c341658bc080cf14ec55c86c700cd02361868109011a052a55cc53b168e2ae40488d2e95732ae435f8d36968f2d1c2258ab91a612d1e7d58fa70bf206fa033c4290bf606fc7da8faf00ce372c59fc47f01652ba67a6824b1f3d06fe64881be92d751dc574896b18352ba62b9857118152a0e59f8a830ae215b45744b3f979e2f6c2b78af4964b44246f782431b652bbe9ee90f1226d2a0e5e48aec92d715bc60842c39dc20b0c4b5493980260b3c081810906e60d7c1bb8ead2706082c37288130e7a23a440d896b1dc1204e23a92fe8dcb11cc236802a8b97004c165881b27060f2c6db408780260dcc49c88130a620ddc1ba8e4106be0c3404380110032) (ReplayFast.packedGroup 6 0x53e182853b0e2e1bbc375865318e104f6186801306ea0dcc04683cd027a2c24327814f15bd04f616f830d00260ccc1bb835f06ea0234298879d079a1f4409e85f916ba2d8418f88b908b62bd40a7d0190a76053a18fc729073e20fc46b831f0f022c543458ead16b517e6393866d0e8e170c3758b4085bf0c34009833306be0dd404683cd027a234446588bd107e0b7c10a845b0e4e193c18f862f1625116e009879d0a6202341ba837716ba230c5a142df9196235c186801306ee0d7c1ba808d0f3a0f343e8813d05be2bd45b09019073e1ca43c0868b16b50b7e465883f061a004c199835f06ea02341e687d1027a0b7c46588d7061a004c1af8375011a1e741e687d1027a406429d814f16b22d7c1cf868b2451053e326928c827b2ca43278ae5203214ec5934127811a004c1ba835f024e053c8e0814f024e04f43e8801307aa0dd41bb85f91082236c3258ead0bb2116c57b8af515222b82325c14f024e0234009837523cd18be75691e68bf3053c093813d0fa2004c1ea83750666176422d82df85be2bda18fc39b063d053e0a7813d00260f542ec845b85323bea1e3c01306ee0ccc1cf8729012a407436a8781029a165c5fa8b751d5a1a2c5bf429f8e5220fc46b8095203a1b5414f8b7a869f193c626414f824e1f443ce8531011a004c1af83770666053c5e68bd117522f3c1cf86eb24fa1a2c3478bcb1d5a2e5a093c13d00260f54033837306ea0c340f393290212040c2ec808f0462055c0598126829f004c046835f06ee0ccc0a742d9a03a1b5414fc14d0b2e2fd20a7c7d10f3a14ec2e9829f041a05340a78bf516d219345b2429f974e19345d6420d841a2fac3268bc6841b4074394884511aa48b45f4864d178904f63e880130f3a14c4046806706e60dd41af8377066604f4994853b0bb208341468101029a0a7c5c38b9317060b645ca429f853e0d1e3278c0e85b30b0c938901c853f04040a682d905860a7c3278bf885b330943298c0685871bd45e0429f919620fc327901d184d0a3658482858c9e2b7a106c30d027a174c00983730fa20f341ea806726520b0c84881ed02961c441ba835f22ea16d405980c5010a117422f896f233e05849aa413d8026019c1b98375059617f409e4207878e184a09ec01307aa05142ee80e2811b14f404641279b823db41208f4c811b004c093810906e60dd40a2834700260ddc093810b040e04f452e837300ce1c4408182cb0a56101c04685e9040a01b4142408d861a049c16c824300260ddc08582070c5e04f455c837506e625ac29581450596040c08480670a7e1c441af808d053e4e0c11883ab15060a341a1820d243236da1a1c7130b6a185214fc2d900260ddc1ba8127021614fc09e834305d60a7a16cc0670a7e14ac950801306ee081c093810b027a29741b9871102060b2c203810906be0f2c9c1806d05b2031c0678205018207045778bf526d21b9c2af85ad0f1a4f04590413d80260ddc1b980670e22049c0858103059614ac20383750b1e0d7c1a783ab1b1e04f49c180a100da030410281c115de2fd49b486e70abe16b43c693f31e690d3e009837300ce049c0858103059614ac0a28375021214fc325845b069e4864307820c869f004c1ba837300ce14fc093810905960ddc085858f0a56040c317864b08b6117c2d784611f3a1c4483986a30bf2191c5b587cf069d17e60338013024e0b2c1ba83730bf1192e1bb871106e6467420183e28c8f2ba46e0462f840e004c1bb837300ce1c44093810b02060b2c295840706ea163c084853f061a0ea4104846313da29748578f31233a100c4a98b810f9e1e5a103c01300ce049c08581030a560514084853f040e0ddc165871106e618bc0298647233a0f8a323c47d07c518be1ba82cb06e608342fec7130bf316d41f1420d81b6038c95082d884130ea41068208880f0fa41f7845d233a18521a3c9fd01c22cfc06c429f8a7e14ac9508127028a042c009837306ea2d2414f42d98e220dcc1bb83d507960a9c1578617270601b4061821308b62b140e09262840f004c1bb835f06ea019c388853f024e042c295814502060dcc1d58d8f27060284950806d027a02fc060820706860a7c1ea82af0c2e084c01481c115de2fd49b486e70abe16b4399878d08ee0d1c9f982d91f32120c25a843316a2358c3a18d60868f0d1c25a8f1c868f2c445a6868d1f1d0b669f98f99086610ac6a2429f81c616d4361420780260dd409383770216163c09e8f2900260d7c1ba81270206363c1b983770216163c0a2853f0a564a8409e8f8b061a081c7cf89fd068d081e10384331a51081e59d866d15fd04f6009835f06ea049c0818d8f075614ac085853f019e2d22093c06700260dcc1ba830d21224ca40f6814b010a27f4121812722ea16d405980c508b611842fa8711079a4e0c47f943d20cd049e186801300ce4244994853f0a6e14f4295814b010a27f41218a1506ea0ddc2c7837306be0ccc10385f50f3a049c14f813d06861944541429f96022c145858b0315f62c34391901f0b322f8209ec13d15da2bdc5728af515d60e7c393866d0e961664323413d85323e9c8a086511f6a19b459d41278202049c09e4243875a1f3c1f0420780ce4ca4186909103da052c103829f002614fc29b853d019a27f41b9837506ee090c25184c308c21a94756869e853f))) (q (q (ReplayFast.packedGroup 6 0x7ec04f80b301a20244042845d08be0f842a0919f0756077a0fdc30d002608c416581c50412049c04680670e220dd41af8377029e0244042854103f60eac1d683cb05860944a1384cf247205842b28221257a4764991425183da078438882508587163c35488351f41093e093808d00260b2c0488541010a019c0f681e10e220dd41af8377142a088443d824f04a3467c40986e50279093e2a09427099e0584803845f2745088604280df0c7a231c2f684650a2e133c8cf41fb80ee0dd41f093830516035c0fd8221169e2bb43298b3284430dd41bb822116ba2ce425a87b91f3508861ba83770b1e093c3df822115063e82118c067061a05148484157a7060194109413d8e7a23a2093c067024e079c5e4412784a2193c298801306e60dd41bb813d051a0c340338305212204f4009837306ee4bc429d8375024e14940f6814b0586055c046835f020205845e18231140a3ab48e781bf25ed04f61828157069e04f416cceeb041b05dc726413d861a004c1ba8373024e0c142928067212207b40a582c302ae0d3c080814d0a76094409e8531011a1c441af837706660e741188a050ac2058c07882d90bca1b9c39e90a9073e08345d48573175d083618f8bcf17da1e9c106431f8dd615cc33687b3063d0e7e6f88df30d5a37ba1cec53b00ce1c44009837506be05842b1856523b20b621a7c30d060a019c0a5871121a61834033853b011a17945e143058a760c121a3c5e904090c1600982cb0212049c29880670e220c341a383e107560eb416c85e5060a18542928902860b019c186812700260ddc1b987110a620b2c1a383e107520b642f283ad07560bac0818109060a06fca33867f233a18ac20f8812868f004c1af837502060a2c1bb837300ce1c4429882cb079614941a78d8f01424e0c2038346869f042409e853100260dcc1ba834f07d216d4201846305b2120c2e5434f80260b2c033871106e60ddc1f1915b060b004c1b9837725e22b141ba80670a620b2c182812708c6117423e839d104e0d1e40d82d8860b2b5c733893f07c50b7e32393c11b29094603383c70bca055c09e81270a621c44009837306ea0d7c1bb830d04a20f849c182df212214940a581ed01ae0b0c06583050202177c5df80f1239e158491c86e704621cf485492f6860b2b5c869893f11fd0b7e108820b00ce1794046871100260dcc1ba83770212040c165881306860a7c40d84630df22ad4534867f0ae6191a14fc3e908ba19fc30a42518a76019c1e385e504a2055c00983ab075a0f2c093853100ce1c44009837306ea0ddc186852505be042408182cb028a240c14f8615097e467216fc525024e14c4033871100260dcc1ba835f06ee0c34848814b03c207b4161808505be0c14080816101e24e62182ce4125c618f216fc15d10262794080429f87c2038c292818b053e02ca16cc08d17850b0e06880d315fa02cc1f0829f8b6e177a146cad7127d09461868127029d055e046801306ea18bc009837502ae2b84128853b161d09460098375011a194c5894157827a049c298808d00260dd41af8377061a055a127c5c30dd62d0a0abc15707c20eb41478f7303932d9c3f987a116bd055e29d83330516055c5ae8af50ca62cea0abc66d02ae2d0449d893716522bcc2e18727073641b40fe8843108a20ac41488d504e6093c128874d0d221a240e4856b107644120abc7b30c9e2b9483692710bf104f6046801306e60dd409e828c829f0ea415383e0827b14c4046801306e60a7c186801306660d7c1b9808d0a62049c0a7813d0dea055c11882c30f66193c5c18b5516c50b0e37a808d00260dcc1af833317f21c9c5b88095108a235404586bd0e9908c61d685a5140a1e5c5fa90f10295055e37a808d00260dcc1af833302ae2fe461387a1073e49f4347868b0d8d055e3d982c3119620fc46b864f172a2e0c39182d9012a2d8a0a7c08d00260dcc1bb8b930c9e309209ec573053d049e1188127027a053c2b987d100260f543ce8531011a0dcc1af8333053e19b416f830502ae0d3c5d44157863e1bac64c8157203a32544208ead11b62a44618431f93320e7c64c864f17a10c160b8816d1b2e3bfc3898e4e85bf0a641478bd117522e5c75686970d162f2a14fc347170d08c600983d500ce079c11a820980ce05149944157873e1a2c80e88e12451053e00983cd0a62019c1bb815714da29bc0a78bcf2652042408182012705053e009833306ee14c43ce813d02ae0d7c62787d119360a7c45c808d029e325a0abc013011a0d7c1bb815718aa08243278bae8413004c1bb835f02ae283c50683d500ce0c340f393290212040c100823082af1f4400983cd07aa055c1049382846305141184209811a004c1bb8caf00ce0824994864f17d908260098377157a2afc1b98c29061a0424081881b040208246568bed0d2a30ec34682991ee1055e09e81270fa2004c1e683d50f3a019c1b9837506660e7c39482df11720c143c088db108240740b8831f27060f1c99482030212040c34a81570166369a1e3c08d0a762f0a18fc13d024e05b42b487d100260f341ea80670e220dcc1ba830d0bca40649c182111272424484191750b6a1832182c08d00260ddc347868b060a230c61c8ead19550c16033801306ee0c341828c3717ca079c101808f04610c167569019173d0b7e41f88d7078d) (ReplayFast.packedGroup 6 0x1fbe0bb89d682d305a4754407b848201ea3dac2e905ca06da3c1c0fd057d1d9e339867508ed0a363b7828c8e93475c60e47338ac64bba392c46f08ba098c391c6d90cfd1c7e29e80968df31d443ae88e88ddf14e450b46d98eb21dac47446d78a9e1d0c8bb46d588721b1e01a91de800310f400046ad809605f4354c64701c11a5e33f867d0e7e17cc448469180761dbc49f8679047a459a344c25705611a0e5ff8c4306923162329c4790801178e37987250bc61b62325c88d08b2482c2bc464784b6183a31ec56102bd18be01a805f289e01fa310c5bb0a9e20ba2fed0450bf321d449845c3895a215458f85c2812b1c9c04a45ed817e03622f4c37907b9172e04e899482a326540cf855301ca054440545c38856215442c92e510e616e4918446b848e11ac77745b78942157423b456b845e222a292c4cd25dd11ae23584cb8d6e3bc2235c46b0be6090476686091dca1b34774847d0c0e0914771823d0cb6128c49f867f1dd61d6497788e90a4a296c8bc8e4d00a20b2c2654525885a10ec7738d030a12111a265c0eb02ce05c408b8ea90992428a235c245047a3b8c33d87651de611ac3678ee888d719ec3b28ef3079a1aec778445b8896450220fcd171e363cdca2e8e5e880f10e402c90fd101a4a3a1d2c03b07490f3623e903c879700d4875926a878f01cc3108424874b26b492f439f8be6448a1cec05924d6202481d43598cb649e2041c42d010507e6a2781f8868f24c47764343843a3b6a18fc7590dcd02f62b687a301790b7e07b813911024d0216cc35901fa0562161c7c724350b0618a871e85070eb485b424f876a4d2a125c6f7069a0af211bc2c113ea242a118c6d10dae1382102c707263d07ee05f81b082ab0554519413382664a0a091c1230025077e08383750e0e2a020b0c2a9261904ee08f84c501f614144dd813a82b31bd415f88330fe221fc46a84e10dae1d220abc111022a0b2c0cb4127a83e19e2085c42f25c1042632c849d10d902ae12587430155040e25090bc8183153c2dd9106811b00bc05490c303f10216137928e80db181481240678b823c42009c30d00260ddc1ba837300ce1c44042814b059601b42fe80e300a6184c1f185e715f2038a036c01300da0f54779406d80da0abc00983cb0182049c046837506ee06e40fd830527823baa036c013010a0c340a582cb0212019c1b9837502ae004c1e58085055e0ddc1ba837300ce1c440468127061a052c084810b02060b2c0ac81df037207ec153830512d64e0c06082df25e22b140b080db00da030c5fa936922be452c33f845d040a17a430941fba7060214186814b0206019c388801306ea0d7c9ee8aef177e11b42f4947c83bf0f540ab8dc682c311f456292190a5246720acc01301820214186814b02120b2c033837506e637040abc5b50c1e0f8a060c085024e004c1ba8377061a163c085814a810b049c046806700260dcc1ba835f06ee055c1ea815904620b2c0f3808502c2030423184731dc21d9c3f78911053224520b0c1e705961e743888333004e11742368767069e058c080831f125624f44a0891f1226170c461856d17c503060338231010a07840f6802b0122004c0ab83cd061a0ddc1af837506e6019c046812707aa056411882cb03da07840f38711074a03c406086e1073a058405f91af247250420b0c0df0506496c3ed845f0f12077a060c3a501e20f341ea86e70aca058406080df03f606dc4ab90650b5a183428f90c681831b9c2b28161017e03040a683330fb61ccc85083bb0f3a088411b864f0b1e2a0c16c8dc0846f093c3288b9117d22eb45e682371739093e6378c051856323462482378cda1bd41cd899884430884579865116710886327864d15cd082677e904b1df507ee07886e70aca1e1c0efc1b702c10566033871100260dcc1ba830d013e010c059808508ba0564848834706850566009837306ea010c059845d010a2bf42da809f00ce1c44165919f046e004c165837306ea010c059835f010a019c04f845d233e117c04880c502ae0f34093808d06ee1504a138161036e16ac3ed4157824e0234033871100260dcc1ba835f061a08c416581ed012202140ab809f0166034422e845f07c2467c1d5822102c2509c2a041579b2a093c065801307960d7c118830d029e077c165806703c20824093837506ee05640ab85e503f6163c277913120bd07ee0f0815702022efc078839f073a06dc3c691cf25ed056612780cb00260f2c1af8231061a053c04281df0596019c0f08209024e0dd41bb81fb035e363c0db815901e20e74161873d0a3e2b5c16c41fb83c207ec1cf810101e613942c7439f81e205842b2839d8e2247640ab424f810a0c340a781df002608c4165812700ce1c441ba835f06ee0f841d583ad03f6093c110c4cb044203ca0fdc1ed03c2057412886e50202118c2c841df861a004c11882cb03be14d428f806703da07841048127011a1c441ba8377010a07ec372834f233e0dd44a6434f87da0fa422e859109fd0c7e497892d233d07ee1af8373029e07b40f082cb0e220dd41bb84cb01e608841f080cb03f605840db91cf02ae179437382c30f1a08ea182c30508d62d3a182c7bf0f722d72161c9570b5907ee265855b03f508861d5932d02c207ee27f85650c05077e186801304620b2c03381ed024e02341b9837506be)) (q (ReplayFast.packedGroup 6 0x3ddc08d80fd178d046e15786cd1ecd025608d8c47012a041404587d5191e1e7418a82ad046e0f645e382eb074e312c11986f7038a079415e8c870fe223541b3411b820a022c98e811b18120ab40f18237178d046e045931d0fb204143ea8c8f047a19b47bd867b158a079c90c8bc71eee03f611b86b5054e06fc786409581161f5408280fd159a0be41818c47178e4c740f381e3190e19ec604866b1ef5022e3ec8c7f0faa323c3ce810501fa2b341ea808b188e0dd41b9835f167a302462585710cda1c9c3a588d11196234c473883f114202548368b79185a17142cb80bf023606c416e814d0641046e2e285c90b2e12cc4b780e10236251a045c0fd159a0be4045410586660c540e687d5191e0414623834106ae312c60483a7055a0f62082c1cd0faa323c1998315263a04141ec83a718960d140aa4105855e07345e382a7185a0ccc98e82050faa323c0908a5914aa09bc3228639190e322c15685e518120d6c59e8a95020a51ac3244155981207ac0f18c870c8a2f1a08ec375103103f629e8c7f01fa311c0ef8013167a04940948b790b6231d42cd8537027e31cc508856f0b1e3cc207ec53d18fe03f40b08bc705ee04743ea808b191e1bdc3ce82f70a5614dc63a8c73098a15b4270815905b221e41a08b3d20d2312c1488154823b04740b08bc705ee03f429e8c7f062a14dc1ee852b18e60ccc63a86fd057e20cc43f826925522cf42b6837d191d04760b08bc705ee14f463f83a907560e9c6168b79189607f429b852b023a31cc63a883d052105860b081cd82420b020b0c0fd062a058404782af11ca0f620b0c7d5191e073437b879d0a7a31fc295853718ea31cc262856d09c221fc469874f244619b40b08c4a81fb14dc09080fd042f1f5416040fd81ea0c5464780fd05ee2f1c04782af258503f663980fd167a03d410b82b9038a08c418b8bc7046e071c1bc8c08846f0a4c7b34231855e0ab45e381c71811085e29e8c7f0f7231cc2b686fd04620af43f888d5046e488c625866d074e0d8c10b8c08846f1d2c93982bc84630ccc1ab83411812312c1d38217855a42320e6c33306ae0d046048c4b05520e9c84641b58ada1d2a0b0c361181104863838c470e0a31cc3808c8f0e321c6c0b0812118ba085c199834118960e9c1ee41218e0e311c0b08acd05f21c1463980fb0e321c0c6438701191e04841a69227105a20cc3f8906910fe08dc2918c7f0ada1ef40ac41618e321c1c623870518e61c04647853d0a5631fc63a81cd16f20a44444885102c2317417a8397069a24dc1e141618e0a31cc3838c47039a2de43808c8f0e3214f463f856d0a5631d4374811d252603f459e8291110621044a888870b3616c43818c87054630b41d08231036a0b8c60481fd02c22f1a118c2b504623de20e6c7190e361c0c6438707188e1c146398701191e1ba412781cd18ba0eac95383e10666092c17b8910849706d43c18c090bd22cf20e6c70518e6093c0928701191e1c1c6238703190e0bd41a6824b06a2073407a898d178d093e092852b18ea13143808c8f0a7a31fc2b6871b0e06321c3838c470dd220b441987f1107e21fc46a826909be2cf41d88297185a235c1278c8b0c662f1a1d8c7190e0e311c3808c8f07560ec462e8c4b126e488a14bc7190e06321c3838c470e02323c14b8c5d069a24dc2fb874a852f4a9c199823186c622a210bc707188e1c0c6438c8f0dea2b3407d82f9057e20b441987f120d241ec43f88d5042e08dc2918c7f0ada138c11885f70e9908de56686f509aa294c52b8c750a86131408f901b0a0a4aa42dc85e3092a153c8a685a0842f1c1c5178c46824317d462382f9023a06741cb812118e61c14297851d0fd631fc63a85b1178e166c11b8c8f069a1ef417f88f9109e085c41c423785f208dc91d8f7901ee2cf41c28c09038e0a5c1df884f1062221428182bc846f0ccc1a58335167a312c2c493ec824317d462382f90dfa08dc485881712a2250c9138349066a323c6048c4b0e0225fc6c68bc70cee0734643411d823a0484566852b18e90a8e1d4831505821c0c49c8bc705460f8249cc645190d24de18d853d213631fc3de8c8e8ae715cc16c415582aa2de2185c381061522a68368c4a85270c541ec83a9052630b2422c31105520f62045c3d50f3a0ccc3ec87d518fe323c37b808b181219b44228939185a2cf41b18c4b0e4e1d1c4688831057a07140e390d1178d022e37b833306f20d8459e8c4b0ae2022c468883126a21e0c07b8936908b1bdc199866d12722cf41b18c4b20da1c9c42288a8927315c493a80f701fa24de566853718e50e561ca83c092530c241b983d892230abc5e349078aaa1642481d349057d23fe38282c091b70be446d406b80d6030a475c0fd01f223aa478ce5302d2366a470c6db0581236e37888f091af083c17848c38d3e083c35248bd977a18e463c48b980720924054489f8906100a448c4570c4e0fbc015488d8302241a272c763090e095c9f2867f25e2181c8af84e523e12206250849f1f8912f67af8e691d7212f47b042d385a6227a43dc87b13d2371243dc9e917f521b602490c6906b200442c91708bf316ec2a7849104f612c42fc85a1033a030c02b841323de24c22fcc89b0bf1093e101824e905f00ec96f48298892187c97c481b885e4eea409ca25243d1fce96f902b2075) (q (ReplayFast.packedGroup 6 0x215443080db254212bc6a98ff30d4e3f8a15eca5b1bcd0aee4b293a30206128c84b8ddf1bee4c046b6428f850619cc33a87090c12052c26a808903da07a4026802d038a19dc39f85f30a9e0a3c1718bc3117a1c5429b82170b7a093c15d908106a6217437f80f7158618e456542bb8e7e0aec6cd81770af50aee39f8893112a1bfc40382bb248e37343b28dda851f153c26a873f051e16f415e87651eee05e41a98dd313ba15ea1a9d24d21010af67e88deb210205dc926428f977a310c63f864f18f614dc10b8ac918b21a0c07b87af1eee1a5c3b28fd0850719d402887090c1204640a584ff0dc6131c04481ed008e07a40268601038a19dc14182e307621b0c14892a1247e0adc15e86510c9a2e2c5ec8bdd051e2e6a15ec6510c9a0af45f582170462037215ec59917aa2e245cc828f842e1a3c14782311f610ade91b8fcc85072f0c14183c9042e0af436886510c6e0d6c5d28bb517ce2f4c15b87c505360e642cc83530781052e08c808903da01440f4804d038a19d433b870902960b8c1d982830786136c1e482bd0ade0eda1e4c6510c6e2f5a1e1c6510c6e2f2a15ec6510c6e0d6c5d28bb517ce0bd43e2829b05790ece45e826909b615bc1db824f849e18e46018c451916316c14c82f70765093e5c28ba31762093c5e382f507671f141a482bd8732278415e426998da18e45dd414b811207b402381e9009a003430486770e7e17cc13484d92102216c82283c3177631a4639814b0c721eb463683c90c2e1d943ea83b31eed0f2602685f307924bbc3a88a5b1bd50f0e26c86c308764b4465f8d5302ee20da134c11900a2011c0f4804d005a003430487091ba605dc1db82690d864b447e683c925de1d441e143c9801a004428484d308ce108a1e1c54f1ba61cfc7e883bf8b7a441a1dbc3b7042e066c11043b78eca0df4160822084d318240238d3f009a374c00a800f0ce619d41348f770eca1d6497783b70a864bf42a042698c12011c69f811903da01440268015001e004433986750cee1a0c13492ef0ea2019c7e842698666374c1db84d30ac6066413443b78a02133428484771f82123492292f510c50ece5fe8c410692315a1d8c015001e180433986750d4211dc39683518aba4bba181c24b08450ad62af92ee82972eec3278c6e823319d415a835103d204645e1875700a2011c00a800f0c0219cc3848eb108ee26142a585410252107431382e702950b8e261849f09464bda0efc985201104661a88303056a1d5c3b181ed008e07a40268015005a003c00886010c1219cc33a86770e1217cc84d82e7063644c475892ef130a150c23b90090a12189c3b1909b05ce0b043b781df0946046414183b11efa0b8c359842d1f790ec6328835b8c6e2ed41a48ba48507194431b8b8e82331d8c160909b05ce077c251831b0a86140408c84a3091a036415882831e1d04663b1909b0636150c2808167058245e408c826f0562036208ccda70d6635bc6f18cc7023210420efc1670d86077c1ad83a19f020d9e8bc8dbe86b70d6c1b385bf062e375a1b3cddb1a8e438c7e4435ba2f21b246d443518bae0c0c023804d01b50c860b488dd16610c0e00a800f0ce619d418184770c021c2475843038eae18044c284b109564bdc30482b51582011c36184af08ce1d5c3b181e9009a004433a8bc321364bbc17384d30a4616340ef816706060c846f586b51bf50c8619086c91bcd0c8635985bf1bd10c0e5608047264a0c5c1818d471f92438c7e843179f9a350c8718fc486071acc2df8fce85c73df43598fba848b3df41228f72856b011c00a800f0c02182433986750e120ad40df8eb108ed0ad638486750ce6003c00a804d008e180475884770972036a141c26f0506218c4338857101e0fe415a88c905b3351c3598d44856b38e43598e368507103c922926f19ad09a6197833e837f12942558452811309a4214872b03da014402381e9009a0054007800d0c02182433986750cee1c242f992ef011206fc14b84670ac60ad485b828312e20bac1dc83b704fe26fc0f4867705620b62170c04d0c12376c3658dc885bb01346f986cb1b950b66023804d088a037215ac7650ec61f2c0cc9017067e3c0c151c36922f236e214bc47721aa128c22941bf8e560144026801105522524906879b07661d943b1939b037e06641b491e6811302242db8b4708ed09a6134872b03d2180433986750e120a5c97742698e56180433986750e120a8c3c8878904d10a8e339867503d2180438482a317860aa63e3909b05ca3472151c015001e1a840448476852f1cac14b83c912921e6c0df8bc2852f01440268015001e0a4414b87650ec61f1c5e1869908ee158c0cc836904410a5e395826905d60b94313909b17850a4e175862712e10a46007800d0952108c266917284d3486c00a800f0f2a022490a424f970a0a6c5d8424b8e5e149211bc74909061012118d3a70d121de20f1c6270c5217ac3c884ad0d49077e63b89bf1179073630982570c1906fe175878b0c4900c601884d90876492a0dac72b0e021f1c3b941618b1243e20acc7b90369055618380f70de2240a090ce5302ea366a082d2d5020a35cc0bc8da082371c0c3064105a5aa366207ec0f706960afc419895120f621341708138812b28241e2408b82420b0408287d50fb2323c0458095181219b47bd8ac52432) (ReplayFast.packedGroup 6 0xec45e1852f2011083e02681e900a2046404380c1041e011c00a800f0022180430486750e121dd439687310762129c25085a327361b0c1b48199166e18e457340c183d2021c08c8051009a0304107c7650fa6083a134c16706d2158c8e8420f8336041411040c180a2011c13480c10576083c21d842d052233a2107c051008e18246738435052239f2060c0c104d202240238673041e10ec216829105c6353c3598d4c841f03041348089008e1824339829105c6083c21a82d8841f0b8c7e486b31f8d0306134820f010e16e408c8051008e013401686090e7e17cc15b8283029610ec0608d50850732fc21d8dd284d3083c04385b90232013401686090e7e0a0c19082691ba637946f384d90a9e4b72134c675002a003c04384bb0e5a19cc23b81e9023202240f68051009a180414892ef05c6188c2b1819304d10c860448051008e013401686090ce617cc6be8d7919620fe414888551af60b8c43083178d4e360215dc20f06b50a0e10780870b720464028802d0c121cfc141814b03d2021c2dc8119011207b4028804d002a00b400786010c1219cc33a873f05220b8c3118bc30a5e14f425d84770e5a2f7c2a692ef220e158c74081930641052e7e58e7f02963f32141c20f010e046404481ed008e07a401686730be60fe48bc885502ce218415d831704d218641d9828306060b8c2468d5125c23f821d9c20f0232180431182911f2509a65e1852f0a7a237413443178232022402880470ce63a4c67682911d161a9c74e82e389460c0a15dc5f314b600b41fc885f0ff6215443090290ce6083c0448051008e0b8c1418cdd0606128c15d4303918626fc34f42e380a2011c18182e30d6633ca171c20f0d660b8a181c0511cb90b8e0288e991d4a0a443538e90841f021c08c82e30cee07a4043804d008e12cc3eb87d31786083c15880e2841f180491f820f050626fa171c4b30bbd0a3e7ee828f1d0d0af62db84a10e5a4bba148c00f001a19cc33a9367093e0c0a0a5c54f02ee441a060c17709b2153c1a9409989b2153c2dd92dc810f0264023860901820a0c69e81f902960144026802d0e7e17cc043829107f22164439893119de296c66140878132030414181f9029604640f68051008e07a4026802d0c1219d433b843d057a021c6eb8d791ba2153c2dd849112620f9c5958a3d188621c407b864a810f10f425980870b76124449888bd16da21bc30c93851cf9021e0438316857b10f40fc8051005a17cc1fc885510be216443087fb10e624c412782bd14b60a0c74642bd83f201341418dde849f10f431741f9811219cc1d882bc818302640a58051009a00b400686090e7e17cc127843d0d6a03041fc885510be216443087fb10e624c40fc8df725a218bc6f041f9887a24c452d81f91d424b4474740c19bb23a14a3a81771f8e03049688fda852332ec6738d43051f05dc060424f8132052c0288047009a18242f986b5198a351452d8cf08297026408c8051008e013430485f30296093c21e86c90d6a3a747eb8df11ffe45e43b281751f7d093e35a8d5a8297026408c808903da014402381e9009a00b400886010c12071433986770e1217cc0a5861907620a0c69e86271186119c2588f8307f2215442f902910c2201c1478a211bba3a2c7f38e3b13621e640b3945902d1052e39f8bc30d3e1a5438a8217091a12b425484b104de34f445e824f029637546a08e811f8638cc53e90e3119203dc07c88691015052e1fc885510be40a443087fb02960a3e66a8d4b28de355a0a5c62f119238ea04cc1190112011c01686090ce617cc04c814b051e1a7c34a848d095212c4251826f0d8638f47e58d5107f226d4464428f8296026408c8047005a182433a85f30c320b8c7e58d51076210ec1fc8fed10aa21841418fe1092a4b82141c00f0ce619d414890d50e5e4bba0a5c099023202240f68051008e07a40168609038a19d433b814b27463e4a0a5c7090be64bdc5e1821702963f2c6a08fd71f86259408186a70c3610d47198fd310ce322c45e880f0b3a1e620a5c14b050635447f78fe10d860a3a141c9650986040c246828319aa352c6ad842d27a50a0e21d88bd049e13741fd826910aa13fc263902910c20a0c7f38e3b076e1e62141c6a7248a38fc7fb859b0f31052e7408e9319da130c9d184a308760fe474591031d3902660448051008e0134304867502960a0c2a783b31cfe35e467384c327460b8c2518099091a39f474283e7086a1a9c30d886319161a1c22c43b382960a0c08c808903da014402381e9005a18240e286750cee1c242f9835b12ca130c9d182e309462f0c10b83b3085a10ec67443b387f222f4127885509ae40a4430826909fe131c1db83b319d233249808cf087671e641d943b78b36167463a43b39bfe1a9c702435b80a239ba15dc48d09624fe4700428381120144023802d001a182433986750be60a0c15d8ceb1d2a10ec1fc92d10762215474488610d4e3a5c15ec4ad0d3d0aee26193a30206128c7468cef1d4210b4147d10307f10a0e73f81031d05052e08c8051008e013400a800f0c1219cc33a8709029613fc26484c708ee0a0c14782bb06b6259408184a31102021c6eb8d431c6a0af47ed435b9f9a374c69f84a7095e12b40bb8fc11c623f3c15ec61b187d0aee2f9908110aa218415d835b095a0af21adc5f32102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72e1f783e9005200541f1860d059a07ba0e3cf75038e072c4ef450594623bcc1f583c90c2e1ee45148a23081a148c50f4503916e282a271c46f08ba0fbc1f4867f0cf2097c25d43bd9e060ef477a44e193261ecc4c744df87de0fac54f8587131113765578641153d136e39588e889af15b449744c787d20fac049845289771c0c30944b981a2114a255d30f03dd12364e287b3138d049e237845d07de0fa4474872b024e19fa240ca4d08b3193c4be406780ce3c4a20fc46f08da0c54a1283dc883b104454987b3152d10463dc87bf156d103e52087b914a10f261e18a310f6628b21e1c7c10f762ada1dfc7c115250ede3c683028767297c2608a38876324bc2608926873b425c79b435b87de0fa41ce898b0c8a193c54f835b155d0e761f783e90c6a18e4316898f06b626221c2c6350c72263a1adc70303990c863289320862f27341a089f285c746c450d42e19312193c55142dd85ba267c19e89cc85bb0cdc19a899a85b30a644cf42d7a34a30fc3199178857b10ac01d8b16856f11bc22e82590e450a8e10f839c852f1c24306428f8076059c237845d047a0e149d780ac850712bc050855f28e501b6241806c84d3087421d8a868497047c1838a190e2d08c617489d2841f05d45f941f9890213bc94e41bf8146156ca0341998cb6128c352415b88fa4c6208cc64b10e10306034809988924642044c78f23c9021e17382d720e100b60268051023202643b2819b013200b43ea86730232021c00780150cea030425c84770eca022402881e9009a18040fc8369041d00b62f986770ce6182408c8087085200b400780150cea030425c847701321d940f68051009a07e40cc832f067e0a8c6e640c181321d443b280870232014402381e9009a180438480c10a721f5c082819b01c6036c11891e68183021c023804d002a003c30486730cea030423b81bf01b50306060804701321d44028804d08ce092c97784c901c60a5c06d40c1856e021c30485f30cee0464214802d01321d443b2808903da014402680110fc614cc29392ef09a607e41b48199065e030419f82a2829713648b640c19ba6375c6ea8dcd0b762c74582402d805a011c04380990eca0464044805103d201343008673020a066c07182690232013402880990eca066c0078673002a19d43048047010e0a0c0df8477018207b400686770296030c0ad828e8297021c026802d008e038c2608099023201443b2819b020a003c33980150cea182414181bf08ee1d4404481ed0cee02fc8d9833f0496328a016c00f0ce6005433a8609008e021c14181bf08ee15340a580990ea21d9408c805103d20134016800d0c021c2439f80cf08a60414977824b220e132421385b9052e08c6118827b247d0a5e3ea83cf054e0f5c2a293ab00d50a0e06080990ea21d9408c81ed00a2011c0f4804d0c1219dc384819b01b20a0c11891b3051f0cfc7814283810e013402380db0232014404c87650336041404481e90c0219cc134c7d5041f083c8f3414b823218247c180c1810e10a42f99179023202643a8876500a20134008826925dd026608c8675002a003c04c8087097217cc3398429029611dc060917900a201340fc81008297026404384b9002a003c339867508ee07e404c8675001e19cc00a84770a9a052c060828f02320144023802d0c121cfc14182971a820efc6a142978c12014408c80c1050619d400a800f0ce611dc2a6809902960a3c016873f0d960a5c7e98e811d8e3e9c5b980cf1c650a5e88385bd1e29030604c828f0ce6182408c814b013201440268015001e19d40608d791bae375415e8477052e07e483e42bd89461acc6ec4297808e18240268cbb00a235e43398099002a003c33a847703f2362c17080e5019e172c6b440c182320264060808900a2013416c829704960af46f682dd019e04040c981b115a90af60438429005a17cc15e42978296021c2148119008e013400a802d001e182433986750be60a5c15e82e285b307e416c42e38d6637c216cc099010e003c33980150cea12e423b42bda3b60264060808900a2011c02686730cea0af465893a305c60c5c6bd42bd8296021c214804d005a1cfc26c8da30a9e16f496e414b809a052c6e3428f802a003c33986750579052e04c80c1023202240288047005a182433986750be6052c7d08a5b1ced052e7438fd91a8e05dc05387fd274621841718fc90d4e3f7a04cc11900a2013401686090e7e0adc04c814b1fa23f641478dda82970adc304804d02320144016873f0d923f346e98fcb0b7a052a0fcc72f0e65026615b808708520464028804d005a1cfc0fc80990d92379c6f28d7d0a9e16f426c92dc8577124481a40999bf237ac6c180991be507e604384290be600b408c83f910be201c15b8609008e01440fc82bb1e52491c74c85bd1d290aee21483f910b221cc15d8a5b0d9224c475142bba56a107a15bc609008e021c229800d094e142c1d8842683f3021c21485f300a245e415b81771cde021c21485f3005a0fe442c887300a21ad436489311cea07e475142b7810e10a42f9802d02320fe442c88731e521ad425b86c909223ffc0fc8ff885231b247b942838fde0a0a107c445041d0a0e3b88e80841f0b8c31140c1810e130408c85df010e011c00686090762174422984a726c1021e107875903d2021c060801125de) (ReplayFast.packedGroup 6 0x5561998029002a0074013892906f227440aa86428ee70abc237845d011e4234071937304c619fa3b8c7730ee225f23b9ca5101161d3c3ed811d0cd61dcc5244779866a0cdc4e8830b13411d3e3a787790f3729341f783eb0c6a161c52447798e9e0c643bc8a510f071f4c84d47798e9e0474524873f0cd61dce3168a448e9f25f422c8a4d0e9e294404587cd0ee31bfc31c8a488e9f116452687d31de6180452c87af042e285a1f9ca6b149a0fcc55146db87de0fac38486db0e290d261a4899c8d5f1cac3809112878b3ddc35783c48e9b0cd443e8f770d5f3dec42586af26611cce5098337136d17b61cc839314250efe1df8a230f7e28b22e2c5ed0b8a288a397c3ef07da1d5438d86e68e470054013892b02220da238fc015004e433238dc46d004e1cc43a9816305e51c5e3d687a715251c561f783ed070a0b3437f870921291c163d387bf15351bfe1f783eb0dd6188a359c5970b321acc53f458983d6162237ac46f08ba19e48e9867e8de300ec8da46b98de21ae2377c3790ddd0ade15b89128ddf11bc22e867f03950e161c2898b0c9e2aba0e3c1c7070a262a375c46f002a008c00e8465004e0fac46188910d3d1b6e2c384dc8b130fbc1f48588869b0e4c4cc424b91de27345168a1f0496286a18bc8b7069a0c5a26ec4dd0c5a18d455146d185d24b02125c0fb04951ae617d929926811ace1f683eb0262145a34cc46d004e4c9c0b2469587de0fa437486eb0de61834551468387860fb41f581310a2e174c3ef43c38786022c51845eb811617ac55f46738c5a17dc2fd890114ce278c07d8e688cd711bc22e83ef07d212ec38181e515b914de3358537136519ae336866b154d194636d87948c97166c544434d869a0cec4e4464987260cec1e046298c722a7a25dc3ef07d212ea0e3c64f038d0ade327893c83af155c15b403d807a075a30ac3ad0ce517b62dc86148bd300d495745b78dfa1e0a2bdc3ed0b6d150615385ec8a3b0964989450588fa4e8a270c03b07f112f6254882884870c5412144ab89464862246c47b1d951136025933a850f0a9414342178e02085a20fc44d10d90f1e25483c681171cfc045441186825002207c43d27a9103625490aa87771264a2b42f788be3c2215bc6e3240d075e12481d68293113c0a441cf8e1e0eea0a7c08b078628c41538ef301162a5c208846f08ca0fac3518617154e04743228992823b0fbc1f5858681173bcc045811d083904ee0b18100823b3bcc3d9813b1de617ac045811d075a053c1f082e70622071e1f783eb070a189c557414f85163bcc04582b7091a17ac08e814f027611bc22e84c1055a0abc28e867f131e19b40e381fd0666073c505839b20da210c7cb882b0d7209ca15bc13b054e022c09d8ef30bd604741d683e107d60fbc8078aaf06220e120a7c08b027617ac779811d075a053c52682b707c20c4432884e0856f022c0a7813b056e0abc4c742b78116053c3288a4c839f0eb439b833106c60b820e3c8b71ef60d14505414f8f663bca08ec7b31575022e08e852f02760c542f585a30116107c1ee83ad11d21c0c29c86408117047429c808a8187071c4c48973039e25b2045c11d0a5e04ec2f585a307d6030c324808b0c8229cc4f7930f0c2e148c29e899715662a2448682f70819030e08e85b902760c542d18ef307d60eb412182b7018614940c1818f031202c406a90dd01a212ac2bd86bd097a35242fd8a44818704ec08e80c305821b6c2e8905c818704ec08e831504860abc207813b062a047400e8465029e036c06188e10c5d103e00a801d0e3d047609d88ff1de61414207813b062a17ac3258243075a0f7415b846d08ba00a42c585e90af6094c9878a6109561c0c23683ef07da009c83b811d02c6149408085408bd3168c77987b90c52297a282c53f0a663bcc28285f50f72276a282c2b302760c5477985eb0c96090c1d683dd056e11b422e8015004e162c08a87b914be23ec07d850513b21d0c49785e90d0612ac2bd8e69039e2a32282c6bd1d3504ee1e18ef302761ee4511413b8d2a0f0c34c89cd0dde0f0c2918a1f0a5e286c2d183f3144e4c3c28289790a7a0bdc477807902751a860cf8ea88d3317d434ac3c91de51a261f483ed0e0a13fa341c7b9134d192e3dc8a9a8bd73bcc2f5864a86130c241d3835f07b919ce237846d074e04f2325c7a70f422ada2f5c77d1de617ac325852f0ce6192434189eb0d0f168c1f585230a7214f45428a5112120fcc17c8aa7261e185c4c9840d1561192629786488d071e84779440d80f2103409d46738f4229ba325c7a10f5a2a5a324c46f08da0054013853d0e0e23a439e83a706be437408882048bd70f0c77987a114610f0e1e1864907d617ac9878617132618e455845eb8c92168c7798aa70bd614e452883f30a5e29ba324c7bb1de5190652c8aab07e629ca319c3e907d61b0a1e1c3c31de518be1dc88488c530fcc546461b91d6275407b88f48c2b17143d68a348c031c0426d45eb8f761f1454b42e188da009c0b182e102bd178e1f783e9151517261f783e9023517163e287af153512ae0148015095607da1dfc7c5077d168e1f48ee48b131c4430a457b87de0fa43818614882f0fbc20b45418f7224ba1bbc37720910ea61d4917a8a6f19a44d5452588ba005415680b28a3b1ecc4d742e18b4a23da166cb5305c1)) (q (ReplayFast.packedGroup 6 0xfcc139834b263a0a2c058826c86931cc41cd428b85ba030c7684213842609cc1be82af0515084e139837d04260a2e1ef86f926e5084e1e4839904263bcc10b829484270dac1f483eb09720f5c1e7846507320a9c1e4846d0052007414585b30b5a46fc37f821285170fac1b583e906921f5423782a706ca11941cc86a504e611b41f7802707d60a2c0b2896f05de0f12145c37d032e1d4c1d1427387920e64236802706f61e741b7828707260a2c29282af054e0f548e8836504e61c6c17983a38ebe23a2139c94512322eac48f868f074609ca1e2c62b07090e4e208937286df0dec208846d07de0fb4013839b0eaa1cc43a981630726324c35f836e87270f141c9837b07361cc439083ed07de1d543ea879d08220e644a28923123e17b49b9828b04aa1d3498e891a878b0e4c1cd87310e420fb41bd83ef0eaa1f54380879d08220e645ab872f05160aac4a28923123e244c2f6874d12361624322893287270e6c398872107da0dec1f787550faa1c043ce84110732117400a80b316ae1cbc1458945122e248c48f85ed066e0f121bdc3c907320dac236845d002a009c77982950b8a1c041bd88e90a6614fc059858d02220e4c4a287ad125d10461e4839908221be422ccef3042e1712208c3c907320a5437c8ef287e70fbc1f6875487930dac1f483eb08a60dac04985390e290f061f483eb08a50e6e38088e886f70dec94b43498196114a16ec2dd13e60d244e4434b87de0fa49c343398696246c19c89c886970d2c19a891e87330dac263860102b20b321cbc891038d0e56518829d13250b8e08d82e30f5e19021c9c46f08ba119408090a102090dbe8648f7686d7046c1f5932a869f060c9ff415586c205521a0c9e714d62adc2b9893c862f263c4c989731302244c5d0857285b30a7416c42ff92260a7449142fd8bc60fa4014801507310bd61f483eb0bba1b0a04ac09502361bfc3268637155d0b861cd8ab6853709c401d9162852b1c5c3828aba850f0efc3f18ef283f707ec54d864b12d107ee0fd89590b3225520fdc59d0b3e29da0f2c95f0d4905561b180b2812b046c04a81550c9a0fca0aac1fb012a11bc22e81550cf21194261937302aa107477987e508ca1174261809508de19e408d83eb055a07920fdc15502360b840fd809508de11740aa86790236005400e83eb0bba14c4143809705560792143c633023507ee04a815508de117433c85dd26e5079629b8fe482ab0d3c0aa409582b2046c23683ef07d20fb414382b306820dbc1e183c9062e0ccc04a834f145a2adc53582f50e1e41dc505838907160e4c05885310b0a24142e9841109fe0bfc1ca93dd12c207ec4e2409582360d041b780950c9a28b204ac28702360d041b7831705fa0f240f2864d05ea1bf41998095120a0a54427884d1062225c15f85b709b224f41b5874b14160db41cd4295872a0f044e2839712c2169485a409585ea1bf407d809483cb046c143834106de0c5c17e83c905160a5414e829b0c9a26bc4e2898f04060794240890508b225749134481811e4c1222cc4d50666241417f89610d06151a1cac29507290c5e08d828706820dbc1e183171462116419a88b7141d0c5e1b783c305660c5c22cc4370bba3dda1cdc66d135d0e660f783e286df1f44170c08b05f908c63e8808b075a0ab49868361046225041708a0f0e8251944b1434182360bf408d83410c9a2a4a1a0c46508ba130c143811b096a0d3c1b78f770682140a1b7c4b5083a3bcc3f2846d08ba0dbc1bc8591127a15c4794436f88de117433f89af0cda3cb20fec46d03f90d3e326811a850f046c143864d13cd0a1e1f783e90e220a1c0f5861285fb193455b42878e2211bc22e83ef07d22b720fec70f069d056638484da82ab136c385870907e5046e0aa8a170e9e290423784650f8a3bcc08d87e114b20e640ac829d052a0a6c4be89b91342047422c836f06161a7c4fb89d1050e1ca43bc82f5129e4cbc3c041598e9e29040aa8a170f8a3bcc08d87e10fc61c0452c839908ca117426183ef07da1be43aa86e70e421cc44fb8159148a0f143bc851682b31c0420b411b82aa1d3c5208a170f8a3bcc237845d07de00a400a83ed003a009c0fe8a510fca0e6c08d86650cf219ac381897d20ee1b9c17e89f70e420cec324884d112e1d1c0ac874b0dee28e42b4857113a21a240868642823705543a78a41142e1f1477981fd0fca0fbc1f4811b148a120428bc64512f9120608e862d14910e6e0fe81550e9e290450b87c51de61f94232845d098611bc145829d12fa19ac33c937283fb055450b874f14821f1477987c70db6136a0aac74f02aa07f41cd83ad0f9640cc26d870b0e02152a1cdc15514b21d3c52087ad1de61f541cd848088b30fbc1f586850d164034524439b8f5a3bcc3ea879a83fb05543a78a4105160a9c15789b912fa07f41b289f70736116452c87ad0d1e09ce394923520a609ca22cc7cb09b63bcc38087bf14990556528808b0ee21f3c5268155055e11620aac54914a2022c3b887cf075a05541ec82e70622071c1f783ed07d60ba417385170f1218aa0aaca5101161dc43e78a4d08ba0eb43ce846f0ee623cc0aa867f134219b4777477394a2022c3b887cf08ca1d3c22e84c3075a1dca2a4ca5101161dc43e784650e9e117426183ad0a921dce3b984808a93294404587cf0a91) (ReplayFast.packedGroup 6 0xa61f483ef20be01e400983c308ca00a4a2085dd273900a603c801307860dac296939c802700a4061811f036a004c01480c3027601e405e808b023e1f6c1d683eb027a0ab41bc884507b20b9c4df81c6827b11bc22e83ef07d219fc82f413b802600a4061853500f20fbc1f48015004e04ec38781fd021e1c7c09e86f520bd04f623783ef06e60b2c14f413b8052030c0da811f8a66004a05ec029002601e405e8ab70a66030e22e8465018502f603c81d100f2047409e40b3860e0b7a014c0130a5e14b404a401d8c36238c07d891a802702f40098023023e007415782ad05fa06d2011c3ad062a1f3c1ee401d802602f41d680150046007401383eb14560f641738311072d004e08f80bd075a01e4236845d002a009c199814f02b20c4c059808b0f3a1f3c3e883d5012a162c048813f0026045c1bc83630312072c014887b046a086c4b6402988de00a400a846503de0bc408e81ff03e902ce03c8a6f029e03d408f80bd002a009c05989eb022e080c1bc8189027626cc3ce87cf07aa2adc43d81c50d7102ce0a78159023e01e4236845d002a041c1b9835f0bc60b2c2c980b312824f745538537277e50ea0a7c0bd075a01e4236845d002a009c0a787d10462022c537820313d60c2486e81630b2602cc080894084071f4404580790d0e01e404a8ab70982131c0e8c64f1325053e199811f017a01e4237846d08ba11942c5813b0f3a1f3c1ea83d3012a053c1bc836306ea072c0e88ab703ea193c4c9811d04e607fe10186a283a30dd41b1837907aa1f3c3ce846d08ba162c199869503a207fc4f382e11d3606d407d86ef120a024c96241ff8f3a11b422e858b066607fc4cd866d1f3d07fe1f493411176254444b907f0e9607141f1853683a329ac4ea89fb17c64d020e5c1cb0d2a07fc53589a313aa27ec33693410e4e07420ffc56d09b22a4c4ed934105f60dc49a841cb80f229bc55b89eb09b2193c35c8993038a4a2a0a7c079029e07fc53789410ade2a5a0a7c0bd023e04ec3e7809508520f5403c846d08ba162c0a781b508ba0fa42f983e322f209746f786c11b95053e0a780bd023e04ec3e7809500f211b422e858b08de0fa4232802704260f8c12e810102c6057c1b081cb023a024c2a086a2842702f409d87cf0369053e05e811f02760f543e7807908da11742c5814f03ea07fe4ec84d7125507d60aa8fb50d6e3fea0aac6c10d563eda0a7c3ef07d6188c55b813d8c6a2ac209dc3ad00f23bcc20e82430582053c328411f80f2047c237845d055a19fa08fc0bd075a01e4237845d0486025409d811f0cfe090c1d680150046007401383eb04c60f641738396827711bc2638093062208d457c825f07b1047e05e8243075a01e4237846d08ba19e433f811f0b1624a423683ef002a009c1f583850c4e0b9c1ec86ef06c2045c09d82b6823f1f4411883de817b01e42f580bd0fb2025426084c70dfe0e1205ec45d08ca02f4061c4c306d502f61f483eb017a030c0488452818701e405e80c30fb617aa061c0790bd61c6421480790782024c08f80c3062a11bc236861507b2138c5ab813d08ba00540aa40c380f211bc22e8029002a0ab4068867f0185047e237846d0e0e23a439e835f023e081205ec07908da17ac23787db017a14fc22887190dfe138c20b81f506be04f20fac07909c617ac1ea846f08da00a400a81f5046a07dc47483610e7907d60ac8029002a07d433981fb8c5226220acc015004e1d8205ec0790bd61f6c29f807908da11742c584290bd61f6c18a80bd023e066c0ca80d50d320e9c1ec411f862a00a400a8027022a1c1c37a931d082e18541ec82af055a2aa205ec0790bd61f6c18a846f005200540138111040a02f41d583d9055e0ab406a8af9018717240fb80c3277614dc6da40bd804e0054088811f017a24aa08fc31508da11742c585eb020a03541ec87190c2902f648783b1128a02f44a0407980f2056408f81b587de0fac26e85870599047e1f783e9052d01e610b8601042611bc00a801d08ca0fac08f8ef30b8a130429e852f0a46046c1718617261e1a7c04b81b50f5e25e44778a1f145201e434591f4836b265c31f8ab2823f0fcc1a4870102b2084c259845d08ca06d4143826d0f3a1f4c26184170a4e14fc37f828903f628d45098a89156624342f683350e66047c4f7830b132e0a740ff41fb8dd61bfc0fd8a8d0c5a2a3a0fdc46d08ca16b414a81fb0b320a2c3168a7a852b0a543458a0705a6171a14acfb90d824002144cf7b0d823d9a143c28721360564109845d0fa61194261842927761c0420b839b0ea603540da834908da149c37f86eb0b5a0a249798295156618b45554295852a37dc3558df4852b0a2c3458da685171acc54742898e021cbc499862d12690a1e38e826d82b206d477985c502b21ddc2eb821282b3084c237846507d6056426080950e021f4c1a48ef30a5e136c36c828705ce0b94187831506320b8c30b86770d3e09b416e8f670562033c1444287842605642608783012909b616c89970f5e25e20acc26d0c021be4779826d077e0eb40ac86d907b60b32136c6f904d909ce04982af047109b677984590529084e1cc83c9042609b42e28ef284db1be41e4839904260a1c1b583c10e0209cc13684170dfe024c00a802903e602c41ad8b5684db0f241cc8213050e0d241b583c10126))) (q (q (ReplayFast.packedGroup 6 0x442c8049369042f03c40ca4211823200cc0e28ee7086608440c4cf1723f206241fc4211813e046401981c503f63b9c247843304b6122c10b921d207a196c38486130bca501411d824300fe12dc49885c10422092e019826884873844a16917e847700cc78982691c25085e08c8ee7042e086c118d3db006609a478c421ba7b6386210bc0c703f5084678a83bb1e3501fe009805f086621bc43989ad038e1fe423384ad06fe1cac03f82150421084e438886f10ae40a443083f91e321db4708421185621f2c82d41198d7e0462105c86f10e621843fc94711441046608c8ecd03f64ec48c08eee84071f2c90d41fd8b762db20e3c05f20522184947937114410466772811903f6071c0fe93fb1ddd07f635f8da4838f04640fd8ee703fa1ad40e384330406121c108820b2259084624784331b4e1b248f48f43253604ee2dc813a8407017c21982030422084c31c862d1d7a435c270421380be10cc510886310ce215c3fd90e509c1084632d848f0866368436491e91b524a6c9e7909d07763592101c257091e10cc79a8da721c61b248f4947502e224c40b392cb1e8639747548f3b07aa1d9416580e9237218f20fecee703f604646c990df0d6a1b2411e8edd1dbe50ac0fe41eb82f63c0a035c1ad00d504660fd8ee7023208447728489013e017c1098255009a4c2c0638ea90d7e00d470b86b50d92103c1018f41224e07aa109c6bf1db5084608c82110d7e3c5a108cee703f6046410886b50405084635f803500be123c2198f330d9247a42078f4112623ce40638e1723aa0eec0ce84712109080e35f8f3e8233027c0fd8ee704b6046410182110d6a1b2478c942b1e350846009848f0d6a1b248f4929b04225074a15923c842313947a1420384b61ad43648edd28563b7a08cc48b03f6096c773848f08660f9c03b84b303fa01348ba80c702ce114c35a86c904063c4c7088f191e36026c32d83bb1e2a153c49885bb0231080e7738433006a080c105c5f307f2215442f88610ff6093a101cee7091e47a494d85b900be00d42078433207a480c33d91111e6a08ec70c893104ce475479d82a923e507f624784331dae3b4c35a86c923d23b7476f89310cb63b641dd909d1c1107ee3668ee083eb15548fe41eb8a0e3ce20e6c23d0399074610e86d4839b50ac7b941cb92623bf20e3c02f006a366a0dad3db1e69062686b917e82b321dc49841558dbe159a0a7c0cb27e6345209ec381268d002e408800a82771d8c24393c3047a4b249278471073d049e0cf849b02e2462208fc46b2521047622392fb1486107c53c851f2805046e3da8e47036d03f6243877b0ede4cfa061c0130416084401540bd802642dca308796812b1354329408b88f2112c92d407994e23aa2013c49f08f210fc211904d0841007622292a0802b045c29a810e8027168c03c80130786009c00a80930039005603c80130786005408d82f501850056013807900260f0c23784650852047404587e5078214cc2938095017a047c00a86a30ada03f200ac01500f22a9c3168ab0823f0054531862d14cd03f607e807900260f0c013808b0fca14cc236845d2336085423780150cf20fac7fd8feb1ab617dc29b928509be0aac7d640fd804e01e400983c301161f9405e8429023a0f042998527012a11b422e919b002a03f4093856d023e14dc1558154824f299c34689bc81fb01e407e411f80f2004c1e1802701161f94299846d08ba466c10a846f002a19e41f58fe91ab200d48e140fd95621a344e340bd854a2ab204ac3ef002601e41e187e107da1f9438c9077002a1e745468a23152e2a3c1d98a7714021bcc33485e1098a1c9c19d88ae8117009c26084c68053123c91891ef0825009e00a8027023600a429c82cc805301e400983c3002a0fbc1f587e50fc21c6401486230f0a23a2014c1fb0c5a19144c5402780f2004c1e18429003b0dac2ee80c2802b01e400983c30f3a11bc236845d07de0fa400a802707d6007425d861307c60254374870f0e221f948b084c10a7614842638453022a466c03b824b158e022c05e851d005102f6802813a811701e400983c30fba22dc04a807900260f0c3f2853b0f3a14841f483eb0982114c03b824b158e131c1b683170c9e0adc4f380fd120900a6009807907861e7404a87e50a4214ec1f483eb0982114c03b824b08da11748cd8027002a0454263916108521994014826506660e2c0c9828f029a365c03c801307861e741ca829d069a25d2014c07900260f0c3ce80b10e4a0ce418b829d1ecd007605e808b085201e400983c3005211b422e919b0be60fbc1f4801507da009c1f587e50fba14ec2ee8521098e114c03b811f03d6045409e860d20ee049c12f8261200a007209ec027002a07ac08a807900260f0c3ce86e90c0e092c563813b016240141298b56827701e400983c30f3a0c5c3278340823f11bc22e867f05f902f6045811f098e14e429f807900260f0c38e8719082e10a4014846d08ba466c2f9846f07de0fa400a83ed004e1f84271867f20ee474c0e682610179047e04585390a7e01e400983c30e32105c214802908da11748cd85f308de0fbc00a83ed004e056c57c87e10cd6138c13081eb20ee02f608a819b003b009c00a8115002611b40b1872306d2007417f91791ae9022e03c801307860fbc1f48465012a0dac38c94410c19) (ReplayFast.packedGroup 6 0xbd60bc8f7a85c71fd42f442e18cc226120e2c1c512610276030809c85bf215488e42dda6ee478216cc40b00510b4e02586a8855312b415442cd8abe01fa15ec3b923c90ade34d87dc8553157c331807e853f196c890429d8cba090a14bc555095e01fa14ac76909e1053e07491cb029d085e256823b042b12b481f807e83f71134858830d268d062621b911e80533b9c01486bf1ddd00a60c48029089e434c10a81fb1b2a4ec406580490906196c8cb889f21b6135438784e70bfe0a542188e4d1dd6491c0bb87fd22aa085a14ace131bfa1b9ca0a8e15095a0eda147c2590eb24872141c23b0acd004e00982828517004c3b3412f802604ba144c0132799048e00981228267004c099420180260802143c01312b509b60098d3284cf004c81c425d8026507212ac013233d090e00991528477004c39642118026485a0a7c013234d0446009901280ff004c23b402b802600aa014c6bf04aa07ec014940d1e2d00a60fd8255005201fc0888d090196384435a8f190cb649e42188f130cb60184247814f096e21c443787ff205226b492391d508ce12b4729819d275a3c540dad1271d51053e78984b300ce16ec13641118856095401481110ede08ea088c255085607ec014814f01960964108865b036a0444121825d0d92099c9e487650be62b1427089ad10a9099e1ce8e5e84bb384c84b8dfc848708ac2158259225217cc8bc816704b904462158ed70222425c72541b58cb610ac12c935310aa21643648873246206d41098765158a26b47054213a4fe3cda0dac42b0b86382a088c045007610ac70482bd02ce3a9c364814501d23b7c08881b509aa3b64a3783f68423095421581fb0052053c065803b0486059c1338287042217ec9a986b50426215479a8e19126240a40b88f3b23aa3aa42b091aa850f0964115825c84cf10ac35a8f35212e397212ec0452779084635a8edc829f00ec215825900fe053c32d92791a1e425c66e825d199a084415e935302ce3394680425d8856196c93c8d0f212e337401d940504f612c430c86a50efa17e4688909d20a24a947549231146e50a2129c25f243908ee247823b047a270c523924f09aa16e49f1423ba79621c491885b92785048607792ee80533b94090825503f650340c4823b04ae00a4a1586c91de500a632d80cb04a633e4014817b1dd500a6030842b1e0e51b47bc85bb28de00a431684e084a7032c15e8e0a84770624065824304761ad478681751cb908ee00981890196090c11d848702ce095c35a86c91e1a3d0c0b7876322ae3aa497880e91825090e15e86b51c3108ee35a92ca829f01fc35a8d148277480c8e84121842a01fc11d813b029e366c6848ed31e2e3c0c0908e631ca6032c5f98e110ffa1ffc8148861205a09bc218848f00c246249b68a3b0b2a49bc78c859b0c32196ca1a8f14829f04ec11d821500fe36540a782891a023b4472580cb02ea09720a7c07f029d04ee127823b091e0854259842b04ce04ec121825328364aec15e8e1684a70a1c129427384ca19f2129d2d508564ab209dcecf1db6392c2359097148e094c09d8ed684cf1b346cb423b9dca099c11d807f04aa09cc144d40d050f10ac9a9885f100e22e494886b51e1a08f4364945084e7340476880cb1c120af40b78aa11d51099e11d821500fe099c6cd8d091da63c5c7818f13019600e4124817b1c222fcc3ff843110e212cc789848f147e4db449880671e3209b678a81b51e35099e11d807f04aa053e133807f04da053c689426d8856032c35a85fb26a645e442f8cf92596201ca3785c311723de20a7c42b091e01fc2598d071a1e09240bd8a47057a16ec9528ccd1a2242740a742679a023b4476b80cb02f6097615e8e0884ab08546ca42539d9e1b3c76f423b842a08ea127c6cd1de908ee6ca8ee11dca08ec7664243842a01fc6828d091a0232cc11dc42b22d108c68229378843749341fa409d813a449a10bceed0862188210ac1fb01a20622108c42b0b8651bc688420ba1a63bd20e2c22f10dd06d632d83ba8317153c2dd8578831301fc681418580fe0314681411989a24bba03fc6bf00fe04640e28ee7030a369433790de830b01dc25980db276204640fd8ee700be501430c8a2110ce1feca0b407f80fe06247778013009e027c08c81fb1dce096c0c28647018e062c7548167036a4ec4a0e942b041603942e586c91e79082e3648e5e836b086ca1586c91c35062603f81190066071477384330312004c244809f023200cc0fd8ee704b6082c118921d207a196ca0e942b0eae17cc0da86c91e35082e0fd825b091204640e293b1243a40f43b486130bca501470541c782d605420dac43307f20f2c42a8215038e26b434e905b056101fe08c81fb1dce123c219821100fe3ccc8bf93db0fea1fe479f886110e61b245109245096e24c47a086190a0216e48738f3880ff013c242809f0066123c219825b0c8e031c0da921d207a196c105823b00fe12dc8bf87f510c2071c4d692450e56119c2568501238a49fc27384d3194e03ac10b423b886645fc3a487f923ba3852105c65b207a4874019848f0866384c8bf821d0e9201fc3fa8d871e624ea425b41b584b6031c0278647090a086c9ed81b50066123c219917f043a1b243fa8d8704163d0c430819d096e24c492285b91e7614042d88e450f0e19f428e85ff238a)) (q (ReplayFast.packedGroup 6 0xe41058f15213a069c1d187fd1002409c3fc8ebd0d92001c92b8ec88417087421e803921fe17ec8a3885d10be45e4004805b104a1fa43fd817b03aa195446d8000810b02146e0420989060e4c2b29114838709ec18588c6810b0214014800b02d6038c254865b04f6031435286c91b461e246d4408582d6070c042803304d2359a042cd6900c6375c02c843d20861b243fa8ddb2052021417e41c382d600a4104843d0416070c6b6420b843a00cc249805924d61b243fa9029017209bc10581c31bf1082e17e8dc2841305ac21e816b126221cc3fc8033043a072e9358d6683872274220800d002e08da0b5c00b196d056612c92ce818b153c2dd849104f6012421e8057126240541d9886e80c70164024d417087a0562005cee90092002c36680cb1e89012600580c50052473c0e581c3007205ac0e581c3001600a40248063019612c432d844925f223341e3850f1d523bf421b935310be2164403887327b20aec7b38f730eca22b417881b307a61c7415b9078839700a48e786cd0396002c065820b1df5072e0e180290092002c36685690072032c75483a3049e01e410485511006120c3e490452005070e00586cd0196365a0b5c3f322dd012600583e90962196c014842b239e032c1278049008210dc0c4885f10b2201c439811f03963bea024c4331b41010e0e1814880173ba4005804301a21b347064043882e0cd40df800b013e0974021804901a23aa4a1886cd086e3b3c77e8f6726a6215442c8291045e21cc3b1816702d630f472785b927210d1e22488cc866b012420b865b0016122c04f90d5066a473c21b83f101a206c41cd86cd1d9e3bf42fd86a108922dda19ac0490016122c06882670d9a10dc77d8ecf26be3bf2024c04921a63b92024c4170092002a079cca7052101268e7804901a2093c32d848b013e435402184a900d2110c46683c7281e143c1c040498cb6122c04f90d51dca471c527400b882e01240df8335001603cc183c03b1c123aa40c4885f100e45bc9ec8e0d06b2383a079c3351ac9002e19a800b060e3842005c0f3066a105c02481bf090e38447048ea91c1e1f2452791bb007205bc26a85f3001637f219ac417239e365419a8417009206fc75484870cb610dc34883391db23b440b792bf24810ce621b803b092617ec1fd942b0ec6515219ac335082e01240df80f306723aa436690d31e2a3bd41ac8f0302de4afc9ec43399d523b6476986a10aa646ec4d28e4a81e70ce4024c417239e01240798e091c2638540208430866b473c20b4049882e473c0798e27060e01220a4c0450511012620b844909520f1c2418fa50292041402480210bdd03ce20b91cf0926105c0798335068e3b5c02084370d9a062477d88590d9221cc79b84b707aa1d942dc844927410d1e19a8417095201a41a38d931db210dc01d90971262392c43880450ffe11241d192f9237a0a221a3c335008210dc0c4885910e60d1a19ac0f31dca0c1e19a80de81e7105c254865b01e63b5c6c98ed91da216ec0bd84471da610dc1839240888f153c24187c908561354754856b0aed03ce0798ee30082113c2238da0889f0104219844787e622e2219c0411b4610c621b8a4b031103ce20b84a90cb603cc179842b1e263c0c0bd8d9a81e7105c254844925f246f4772804980d2112446685090a1e12a424180490f923e940a4851901e600ac22184a90cb610ac0cb8925096a24b2215c4830726293a20ec51f1199105e16c83ed80523e2219ac483066a0fb414791c4882b196c86a84a9073619e43a883998732159c2668b7c86a713641a943fb87f65022209c54f239110460b892bf2485103e5be82f087f709249e842918d9a0a421f9c80110b206221f7c2d91b790fb6024844f09ce227a19dc48706750bde2de854f249108ce14f942b0be608f4378420f8cb612b417b807e807b478c1b887970605002e15c820f007a002c4004201840208ca1f5c67b240647aa1f4c4870ab609b21efc4d50be60fea1edc27b034e12b42b091e5116e1e7a1e7c09d045e000c88c43c98f7e2cba1e2c09f01b90f0e40489948783098c49f43bf8be60a7a1dbc5f322350ece435830a842b0aa410a43b18b7a37aa185c4b1033a02fc18585a081f303e497443a3a8523aa21cfc0a5016a036a1cec48320790e6e8f1839485b30b6477443998ace17bc268802a872f02d406c4395a3fe159c36f86128373160c0dc90c1243904f609e867886ff03ac07485668513028c074802a85030a0435141559d8608ec0aa8774827f04fc144837f05e10e4e05191c700fd0e2e68d8f66870b014408a93ef05b90e062f7802b09a203ca1bfc0c30d450c0610f8300802709b4009835086f74da49774375806a1bec1fc437389b2086a1b8c2eb137e25c21b7c48b0cb645d490e8751194e19f4977856303290db626c910e86d7491c6704369890e196ca1584b1288e09b21b2c65f13090d86192873c86b705a451d41df83be1b9a1a6c4fd09d90d2e32d869e8693097c966429f890e0a7a1a0c7f521650b3632f82cc867709742c18a028673434c6dd43358906429218bc23d04920c5a199c5f309c10c662ec8d1e862f196ca1592791ef90c56869943719b10c3e20a86a2861b0924712430b8efa4792139c65b04e50c2682293e70cf10c1e51b893085ff05ec84542fd8cb6229a17dc8250009) (q (ReplayFast.packedGroup 6 0x83c06386470b6a39ec00683950e1212a491085e520c625c484c8bbf0262057209cc001013e122c8b984a90cb6096c978823b0cfa1c243ba820f018e1cfc09c816b0ace13241cd818988823aaa0b5c65b072648842f286a304de05ac249941882d738cc71a843d0bfa062a09cc09f0952196c245825b22e64bc411d867d0e121dd410783f1072a122c32d825b0cfa17cc019843907f22154814809f095245cc978823b0e121dd410780c70a9a48842f286a304de03dca108e2a81ef00cc21c83f910b6411439f821b0316135426c81fb04d2380a05cc4a904f6017446391e50772486a054d22122e5016e5ed87a517b900e622084830952196c0518393229619e42028401001a1c2c21280078c3e4882000cee9005200046d58001001634640008007001600e402d80dd090e09b42ab85590152471404240a9890e196c10540858d9a3d4202dc00b000e000401c80dd087a028412e84a9090e196c34881f90be6138442f8807252208f433f83690c3e42fa01cc4a9090e196c1ac803900b608f4a15921d207a1da43ab8f49015217fc8e280b91d6213ac00f800f040e134c20c8971262d016e254865b00b640c43fe87ff205221c404280a901ee508413786a30c3e02e400787b681ef10f471082bb286e388a042c03900b606fc70f8eb72842265413781d51eb500e602d8359087a06fc25484870cb60fc401c823d243a40f43b485f30c2613848bc85e510aa1a8c814826f2842381c0b78e1c8073016c1ac843d037e40c404288010ffe381c70e885910e205bc27082330be6388c09c82bb1c410006005800105b200e469340b98952121c32d9173226a181475840a986b2196c12e85550272075400f86050bfe4c440e54039800205ac18580b9000e06fc000800b06b2016c07b84371a4610a401c80a90ffa077c7338ccf19b608bc67a40f786b2002c21b81cd1a5502e600580b901ba02e401c8007037e0004005835901ee0734691818909220d640df80a9147e1ff42df81df04120c54117919519b50826a1b8cfe83bf334c67d92b71a71073632d825d0aaa04e40ea801f2622349430285ff0397077c3ab935a8313350c36494371abd03de1ac8039067206246658cd110be201c9ec40b9800e06fc000848700160284136805b04ba15642ab80b901ee12443668d2f238a0a7c27d8f7319c616fc1ad40f7800e002c02d8001037e121c07b865b039617ec8bc816f0d223d9a0e5c4870cb609043f385f30d2207e207bc6cd19ed02e63668d34800300041f7843d039a03dc05c8007000212440df8033043a0824a1b8237057621cc3fc81ca846f35bc87d8d90841335a487d8d8a839b002c003805b01c503de000820901720004003800b00b60c0487f885910e60aec2fd86cd039a1b5205cc43d01ee0004003821d1ace124c02c803324d61fd481480b904de07546e14209843a17ec1e58d6681ef000400380a104ba370a000c029000e002c07b80dd000e03dc16c843d090e09b400086cd041208f4a19876f10263da2104c21d04120efc148420b8cf21dbc0fcc48704e50006342800081ef016c21e81bf01ee0d6410e81f900b2082c89e41f9843a0c3410486c90be60a7c0fc8e3884171b2418b4209a27644f20eac25d003e12a432d848723ca1a8c3c6861f052a077a09cc25d0042007c32d84870cf21da43ab942f03bd03de1ac8339060d016e254865b090e0284a02827b04da187c4638557048642fc89a840d0e0619fc15685d90fc9001e005800700b63462059c54f0b7610dc004405b800e3d34003805b1b550026254827b118e47940ce877d0011016e02d800705b23d2a02dc30b00b6001c00580db095209ec46391e5033a1df421e80b30b76153c00440b38d923b6484e805d09063d7202dc30b0872425c017800700b63b6424885bb0a9e24c44378873205221ac3fc81c31c124acc817926a80b7001c005805b01b5021602c843922ca191489e405ba13a1b2476f40078016001c02d8d2880bb12a4105405b80b602d4104405b8016038c34282d9010a08dc000821d087a001c0148e2b0b2e12a432d80a104f6231c8f283b91f06120c05e851d1e0e4654220824925aa066c57f82ab15cd0026248894b096d000610e843d007243fc2fd914710ba217c36391790012016c02e88250fd21fec12486c903aa000417c80f7016604e432a8815102e22944a8861d0da60afa11bc085000e196c11b8059087a087489c9417227a1b243fa82492052508413782b705fa3cda15bc2b71fa63fe47bc84830a3908de00382370617002c07142b78d9a3eca11bc6c91f3a38ac84e8f36841709ec13688c70b524792003c0070413002c06d40c58d9238e2003c0850052002c00380c501c6153c2dd84910072070c44c889b08621ffc43a9247126234249f58cdc818b001c36680c51dc1001e04280290016001c0718d1104f6231c25491e5014200e432d909d0b52069c2d5914b07464a84400842910b24d4c3648d46800f00a4042800b000e170407180a10952196c13d940523ca231c30c861f0416082484e85a922963c6a104c0a10952196c79e8f1508821e148a592a1041250e2003c0850052002c071821d087a028401c84a90cb609ec8f288c70772001c241914b0a9a16a485b851d1ef205ec1249107227a1cfc00491b70cf1001e13d88c7033a501430c821d087a) (ReplayFast.packedGroup 6 0x16e19f82af0f96008c020c355050a1842004c27b118e12a48f283b9036604c495084291ef23c1c2dd854f001100e613d88c7095247941dc800104ea095c05080390f1a01ac1bd9314807301441dc8257036604bc91781e103b619ec10182b0801b0004254827b23ca22dc46383b904ea095c0659181034e06940d0822905620f5c94f8023104e177c90d81f10be60034020805101d2043c1c2803902ce13546ae8d2b0922016c66092891a81016e2a781c3239a15da020c105033600a410986308073000413a84a904f6231c0d2825704520ac41eb91e507724a7c0d08827034e0144074810f070a059c26a8039008210f4000827504f6231c0d2822904ae0ac41eb918100b622cc7c1405b8d9237ca020c43d0c4100e67ce927f007210f422a4039900e26c46d1400d84f6231c25491e50772069c90d8275019646047bc8f7d230e00a40068d39016634ea006c491087a12dc51b800c805304140cd8304801b0144074810f070a059c26a86211362373a005c0671fa1000677480291d9a1b34000800d001600e46908001001a502c000800d00720a44000800d00720a7ca1585f3027100e604f848b22e612a412e865b04b64874a1590bf0c3e511a006c0290072002c68080c70072000402d800b087a038404f848b22e615341318713207a487402081cb00c617cc39f800d27fe059c06240c78002031c079805a81ef1dac340405b85b200e402d8f4a810b1cec195405b80720214000805b0d9a3d12042c0850072002c68c40858002021407b85b509520e74245865b072646540ca40f780723d3401c8001010a096c21e80f70d9a3d9c7aa8e6102f2188426a818881ef4654042c0391dae000401c8185013e122c8b9854d01ee02140c585bb0d9a05520c5c6cd1ea905567b381551cc103de07b8001001600e421e82d30d5a382476c8167038a3aa207bc0010072027c24591730a9a03dc7698ed11db2392c2dd815582f200c207bc001013e122c8b9804b01ee05520c2c43d013e122c8b9854d04b6062c81e921d02ce17cc1cd873f02d6031676b8ed306e6392a01cc0390051018e245865b013e12b403f8263243a1dac10b861f24b2418a01cc00b000200e403181cd018a0614131848b0cb6027c256807f0a9a329c063921d0e7e1dac10b861f0d461a7c13785a7084e108400680570852191c0b38d0f254a15e4445888f20522164947935319a5031601c8063018a073600082630397122c32d809f095a01fc2ae806d2079031600080630072002c062818581c2000401c80630916196c04f84ad00fe1574154826326c6187c373876b0cfd0316245865b013e12b403f855d0552329c13180c7207a48742f9876b0dce187c351869f04de169c831842100ae10a410e941706ea1fd4814928f0189018e01480010072329c1488041813e122c8b984a9194e098c32d828f207a4874a23876b0c3e184c91086e7009e13240e5841b1d5500e601c804105b2002c69340418002002c020806301c2016e245865b013e12b403f82a904b6016a031c04100720b647c58e2900c63e32020c001030a00e602080390d9a002c68241bf916e4ce419540f782fa03da02dc20f0381012602d8bb2807301240df88d9037e0734000809f091645cc01c806f009e072c25487350cb6230c2f783810266074622092a0839b46540df41cb89520e620dfc041000200e40df809f091645cc1cd8155015e480a0dfc1bf0521070633e89f925e106fe000809f091612a432d87890696187c10a875d1d861c0c5a2415580de027c24591730952196c1cd841502a905ae025817d0c1d03de03784a901ee488497690630a52146c22640f78aca15841bf804b092e1b948de9380807300e4024c0410016038201cc0410002122c32d80f70be600e402487090cfe04e611e81d1049d0126000806f0016010404f848b22e612a432d80f7046a17cc01c804902ce158491085e525da418c4b886a30d3e146c29485210a1e02f4293844d235e0b6c18e87cb0cfe08f40e8821d15063c4a07bc001008200e4024865b013e122c8b98ec3037e196c0008ec302ce027c2459173008204e2024c4a90cb6000404f848b22e615942b080410a9a002c024867d25e217cc384873f13f208d491085e512e21a8c34f826f0d5e1f2c0e0816b01ee07442038e2f047e38b20e0c06f25da09f4831851b0a52143c0fd82f105b60c72024c65b0002027c24591730ac20104005823d009207042f990c10cee072c30f92210e221c3c85881d10162087457186cd1ece0ae473c41cb8952027c4b8869f050202f41738b7d078e148429383d90fc9070602480010cb6027c245917300823b0c0dfc1c1037e48820e0c4a90c3e17c40e082808093000404f848b22e6010432d80b1009219dc09cc139037f1d741484139895215943ba9221115a187c2f890990d46009405f815c8093000404f848b22e608f432d80411d8617cc0e880490d9a3e9a024c43d0ac217cc0e88033027224c44388821043a074c02441398d9a3ea2020c001001604e40c5809f0952196c245825b22e64bc411d867d0e121dd41078041072a027c24591730952196c12d92f1047619f43848775041e159c26481888083059c245867d0a9a0e4c69280411a1e4d9421b8696827300040c581670271062e04f84a90cb6122c12d917325e208ec33e87090eea))))) (q (q (q (ReplayFast.packedGroup 6 0x4e6a033c3c709520004004825f00c6122c01c83d1009900e68c791a305e1002e004800108be097ca26800b0ed61d6433a8d89004a1b9c284801b89d2134a005c48b01c6120c00d84290002002412f867b0be600e40b3846305960144245805b00320ffc076919314c2013495583d509aa019c0358367001501ae364821280cf01ac1d0401b8012000412f848b0cf6038c1e380010952122c231825f00b600640768a610036108c02683d100520bc40949100809b01049d340398002002412f82cb00ce0e3c231845f009a0144a2684a90cb619ec01c860711860ffc075907680cf002400082cb04be12a433a8066807312a432d800900020b2c12f83910072021c06240398012000412f82cb07220e3c1d3801907a200e40d88134809b0b2c028933301d205fc9d692252396005428f802925421ed2004c009000201348ba848b013e45cc130865b01220dbc0ca856503810246000848b013e0984097921d095201a48b9823b00464bbc0f080f1099a0244466412f84c2122c81e41259d2a3fb41a98fcc809b000409286070012122c8ba944d025e0384049819509160004009806f013e45cc02682610952196c33f80ff04760dfc0aa83ff0dca09549fa412f80020494303800922ea122c04f944d09523b0411d80930dce27e40ca80eb025e0b2412a813b231d04be000809f009a181c24584a91d8208eca2686e701d60ffc8b984c904c20454097811100c6464a097c4a9009a098400d807103de4d64152878b23c90496004848b0002098481e411984263cba047c4490845008e0348047005604648b940098046000404780090cb6037c05080ff024a0f1c079c14101e50496224802281e701a40238097119a0774099934e81e3011c0c440c58022014408b801524ce0f1c82c81ef00361072006c0f1001902a600080510952196c303944d0cea0a2c10b823b06fe055408a401180224d0a043c8e50622021a049c0a3015100a61e38028811f024c062802300d20244466852b011e066c0828c88812703cc004802301be01a404988cd09524be4000822d0cb603fc928410d899a13242a241078f7e1f1463240f38002008c023806901e503fe25480c101fd03ce224809681cf039c65287c118c1039e3dd87b90f66317a065c0f31aaa3f42063c4f90225031601180690012196c25480c701820312063c001004601a40638225045a024c466850f05e1031e5328022810f1b440438238818b09fc06f40c187720ed435240998a5a108a043d01903fd008e00480e2801b37ac7f88e9914b63f42004c00104ae513402d800d032e066c05180e900a20ffc004810d020e0b441649221231e0a1c33d83eb025e46fc8a286e70ea217d42ef85448013000400681970146066c074805b010e03b4532800d0336065c043800902ce036c0518001289a12a4303922100a2095c074805b01da0a2c2f983ff1eee460413d83db118e0ac40d281a120ae0c4c1c284d5004610a41d040238be6008c78885f307fa3aca011c5df018e008c8bc800a810f000400681970146066c02880e907fe016c12b931503e20fac11581a501b5008e6f283b11bcd003602d800d0045016e254827902f20af4463400d801a0414000805b00d2032c04c800100b608ac10280e680b7000412b80870cf6181c0f3881900b5021e4ff8a110452016e158804184f6036a011c00d00123ddc00082570082181c01180870282016a059d22102bd016e00080cb0181008e006810500123ddc00082570952036c13d8023118e479445b833f0166016c1ee40b385d20f5c0d990b70112058a020c00104ae12a433d80c503e20cbc157833e801b12a400682eb05ca09e40bc88c7034a00e2006c00100123ddc254865b04ae513400c8041016600341648d9f0652463c12a931b123a245419b892106ee1f2c28688c3026902ce000805104ae00640878015078e464a020c00104ae006402880091eee44b4059931508c6367c01c918f030a0ffc01581af024a010416e922f0a66076c073418981d613a408a415589d24bba09dc27923ca1e2c50e40e78dda193c56c406780a24d5c09d40098002039c3038067095200240bc825701b6021c0a080c081334e9404c40e780ce002400082570cf6055485681f10e1a2a0404c80da8033014400c802501ce4d640f782c905e209dc86c418580a20ffc09a41798002095c03181558456036a09ac2f1231e143c8c98134827701449339233022e147c00a8422818b095c05980c5011104e629692d0825f03a412b931503460faa078c0f122f23f747ec8e87092207f2079c43d086e351a078cdf91bb637cc6638035225d03b6114918f0221031e6218bff06ae31f2044c2570022009407680f103de07dc977822926b209dc04440c584ae19ec05989ff0452450a059c13b0cf5019e00093b300cd018e13c806280d701ac2488621096e21c442b83f51e2501ae6d191791e29019e00480da80c747941d682b0808312a40148279057900a68df918f1199003607480a305a20b2491091cb23a2463c12a867a80130034179819700720024011c001095209ec8f288b7118e0ee413a825704461e3484e81ab0b4a0ac494f8023104e4a0487c802900823df2004c00d0002095c0cb803905e612a413d91e5116e231c1dc806f014206cc174812b0012018c19f805b2545018e12a89ff0cf5) (ReplayFast.packedGroup 6 0x1afc259810780023bba07dc56100fd03de2ad8181029d03ce2e781f510a61e2428a8511035e4c1c1d587e081e3016c92040ef82f64ae2076c76327c2176433f92f10b16179c1b240e382ce0bcc67288a281c3014414440dd8bfe1814277848324264712065c6a10f31031e0b98ea8818b120c30280c480cf0cac39c8066818b457c1c940a981524eb205fc80f230902e616780c6816701a41a3401ba69e006a054d1cb153a4cca04cd0231d51024e3aa93a08123201407d82fa811f17644c340898be64cda042c6c91dd101e6a3487930e6a01fa035c3c1031e098c8fd828c80271d140094067810a0ca4031c0a300fd0176233944680b7029403c404d890e0a52023c5dd0a0901062799392807301440ab402d890e1a42015c43505ad008617581e2803f026c084401382f6441a007c4e92289002e36e86e10ee90026245944880030b64773800b20d6196c00084a9289a002424390bf21aa15642ab92ef0cf1002e0048487000244b40008607090e5134254865b1d821d5c85f8eb125de261400f9148801312a4004800f001601a4047800104be5134284802a801f0004005800f0012097c63384a90cb6004c010822b045a0ea41f040218cb612a400983a90041008e78a86a11c210086000800b008e006e0348449078e26a2009c0010012097c007800b003608ac0f381dd00260084835802280431d64192838880270004112822d0952004a00dc0010012003ca26800b0c0e024c000825f008e12a4034844914ca0f1c46680970a12509c0a092ef00c61d643c7832520d609441c44013889200e2007c0010016002400780690cea117c254865b08920f1c01c88cd0a124bbc3c78360801f002c00082e505ce118c22480f280170024005800f0026008432d800104be1a043ac876b289a1b9c2ae801a805719ec3b5831e8027003c00580130043122c00780e28027000400980e08033157415a40118f72041a007c00b00120004a2684a90cb600840078011051e44b497786070a22157410a801f002e0102008c00100160084007800904be513422f80110cf625ec3b587590dce14445be805b231e0bc409c80ef09a5004623180010016008400486750022016c254800104be013405981e700320e4404481928043027c245917305520d44896400f8016003c02e80da801f0004004800b08be12a412f944d001e19ec4bd876b0eb21b9c2888b7d0b5e06b406d400f80020024005800f00230f4415380db276a231a007c00100b6117c23184a9009a02cc0f481dd26b204ac09985ae801b12a4984400b80160034000800904be003c8ba837d2439003e071800d0002002412f800b18ce12a432d828f00cd0036000800904be002c63385df001a0004004825f0016319c008800f05223cba00dc65b21aa09b41e240118002002412f944d0cb6028c8b985630aca488497780f6801f0034000800904be002c633865b00221a043b5875900d6003c8b98567099a2df4086905903e20e0c8ba80e2801f003c01087a903e6239490d4011801a0004004825f0016319c254865b0be61824008873f0eb200b40dc92ef22e61344266854d07fe038403780ff022209548c683310d4a0e1c00d91930151006e0b3825f017e006c9db80910d9e0a64015409185223be2015cb6b02490046005800104a60022006c0010012097c0058c670bbe00040058ec10e7e002412f8c6701724604006809f22ea45cc0b3854d0022032c08c8f2f1e6e15e48228875187a386a008c0010cb6002c8968009051e4bbc006809f22e61324266854d1d8245d40b38713289a181c049825f18ce02e48c080110952318c90d82ed00c6263408640118e7e17cc84d930f063605642a1826f0852004400dc01b024a16f4794401ba4fe4ad2008c6c9013204947948011006a1a5a008ce7f1d8a408c718400d80025134254865b001644b430380931d820024147825f18ce0044006816700361a9413c833101220e1c165802a81230004048912c8037097c90d88f70f86018a006c001001644b42f98009051e4bbc12f8c6723020314065800d01d6000402d804d01664d642398513003503160088001001644b40048091851e4bbc3f6917309a202ca043c091010d02ce000805b01da0132008c001001644b4004825f18ce4c3c026400b8012002c3b2848b0cb6004490d80ff00b6037204ccd3f1aa6354417b8cea81231f141e44087969e1f0459640418132134a008c041002101ae2fa87eb03e1010632d84a90d4a122c020402b85aa36440b48e488023122c071400b8016117c23180010012097ca2684a90cb619ec3038011058a07840f6806b06be0ea4091918f00560244059808707c102ce25483d50582177c82d86e3039e1514096925d278d024632d88c30e7a0484178406b891601ac07140878f0a1e2c977918f005603bc267840e80d70004004825f0cf600440f3848b0099004624580e30002002412f867b0952196c005848b08c60044114805b01da4d648c7808901de04ac0c992ef27be0e3c1c8873703c90046000800904be19ec254865b0016120c245801121de1b8c02683d500cf416c15386a480230004004825f002212a4031867b0c0e17cc32d800b0906122ca268067085201341e883d50582177c043806b01660404182800c810f021c5be934b0a89021e254813108324f1a035c19306c6)) (q (ReplayFast.packedGroup 6 0x3c841098f1e83c306042dc8eeb08764dea0e3c0350002128c32d842f135a1fd442a911d21663bea0e1cea91b4604042e54031807a00fc02c80d10002070c018810503c211140e341e18cb6000423e84a3014601fc02c9441041e136488781e103c507763658f36838f3c7c1b68ef6820b0354000403181a200fc01e81c30cb6000423e84a3014601fc2b185650a9a36846ce84452746081c2dc81b9020a00c20e1c65b000211f425180a300fe00d421789ad0fea2154935911d1b42078410e8ed680d70004251865b044500f601f803500ee034432d8001094611f40e5875b1d52071c035803d03ba3c8201ec1c30002128c97184290eb6196c05a913f135a215401e41c780ee02d46d180d9038e49e46cc420b874a26b411e88550666062201fc03f1c99082622892e28357153c0adc4d9212e49542dc84290301018e05289c1085200b44598191035500fe068800108fa00fc2e8810327461144685800108fa040c228842903aa215488e8d0f0002196c0f888ab267900fe068800108fa128c32d803f041601d40ad8181288216e403180d70412083e79b86cb1df5018e000847d0946196c031420b807e03440908001041610a422890971a1d082e090800108fa196c0c085b91dd6082626c8a5b248e05dc2f983091005018e68791c90a9a018c67e4121800211f4251865b25c6072c2148169135a516a01fc0d1000200fc0ad84a32882048410380d31a0a1b2c68b420781a2000425194411b521b2c6cb415b88a21114685412182420002057c0d7196501d63ad908f25c5002e00084a30cb6002c0ad817d033500fe068865b0002128c01f8075015e06020f0c261034d01d603a80d0815f10a422889ad10aa4d7203ac0010b7200fc23e84a30cb602bc04f80d300fe15340f08074815f0004251865b015e078621689ac815f21541048da080eb21544458d2909b242041db8574807f102c01f80010946196c05a92e3085211444d6913f10aa32cc0e1803d807a0c641ef829e807b196c000847d0946027c03f85590f2e00f402e82ed05d6062422b822700ea02bc37241d5895a083c103847104150346772821b1ce60754114821b01a20784112843b212e3cca112c75b087622ac79141e183aa08a410d80d1006a369423f80d5044a10ec0f080d51dfe3c8c963834083ab086c7398229043603440ea8da500ee02d4108c43b277603620eac0d503aa07860f084d922da3bfa0f0c07703c1075623f84a30bae10ec77f821103aa3aa2114c21b021107ce256842f03e5086e0688077016a086c05293f701b108962e893a2844713dc171421b824a03446ca80d5042f41847704215885e07dc16f4213833e2072108c1cb065a198c17040d181a2340a107c5d109464b942148206841710a44d640d19dca049410580d11dce3bbc06b938d1dc1081e2e884a30206117c230820681070fb49dd80831fc9082e5f88124841310b488e420780c21264814886123aa40b40ce826f061d03467728207040203447778ee11c9a091c305875b1dd5081e10080d1040b0294a094201824a2fc468140d1824a035c692820501a2049406b8ce101ae08046894205824a035c101c4a9088a4b8c69442018bee296a068c0d10243035c06a8cb681a30484068811083ff1b843958c1683fb0004251847d0cb600f618183710179002e00084a30cb6056c01e818904b2002a0fdc0010946196c34f89712319002e0058c170526486a0fcc09f091208420fbc49907ce026c41d8657135907d63a1910683e74b9423884f683e311ec10841ef84b206820f6c46b225507a677d88c51e3d02fe25187890baa02fa0f3c3cf1d51079679186c51e4d078e1258ece83c33bec68790611e6505660ac8ed683bf028c0d3828a83bb39540e38f0483ab087c02c803511be49ac1e18f3883a74dfc72d81511e71073e95b91188383138411e81c0839b3bdc7908e5508d622c20e5c0a30ab601fa0c6c47d0319071638485e50c25070e32d800108fa128c04f807f0b0202c40d041bf850601fa0bec30306e2486a0adc001094611f432d815b007a19e207ec55b014601fc1a680fc8237196c000847d0146128c03f856502f203a40be81bf023507062f981888177126c814886b01761684137877d0315046e8d480c1023506e632d800108fa147412c915d00ba068438491d882cb196c00084a302e6290a04bc79108c2128c25f80c11ae101960328201012d045e08b93fd268d03ce47683af02c9008625681f510a604c40d780c1004211d423080f2817f0eec87b847110ce02fc2d941ad8d62344a07dc4a101f506ae26a848c81ef3b8c052817b193e03dc77541a78ac6159497792028347180c85d406d88f212842bd806c81c7029407140a982fe02a202ec47100b905060a08ec08343050490e419b828244b20ccc14122e5063e2b192d6831706640004189879a00020c2c14104d90606255800082f30504133417389060e4a0afc9490f261cd42c541599e2644e4687415788be130a0aacf170d623bd2094c6a10251050623e8000827700d421d82a282730bbc3129268826b1734483410982123cb2099c1091e5d04be0848f6a825b04247c9412b82123e02094c1091f2904960848ee8824704247cc41218212343208cc4a70aaa01fa088c1091b7d03b624380ec821b050c100402184f200849cb4109a762) (q (ReplayFast.packedGroup 6 0x3d240b386711a8d002e035802101820024025800108fa01ac03a8d09005e128c32d800b2882147421489ad0ffa3e0c0f580a68043002403a804b0cb60004251847d014a006405a80fd00424b8c0118429012e186435182a103120684076817c80eb020c035804b0002128c00480a5003202d403a936901b200fc68591391da901d6041804b001201ac0528019016a01d406c804b001201ac00084a308fa196c00594410a3a10a46858f1f1e4203bc78240758002128c23e80fd25c601d421480312052032c7c6408380960414004406b8096002400c80831e1e000422881810b7211f408184a301ae082400c8145008a510c32d8009021a3c4c2358f151e36153c04380a300c601fc1de8f0300ba1d140354087810e079a086c00101ae3bd2041c00108a211f408184a301ae0824a21865b0106041478f811f0ffa11ac7938f21208e4ee478280631d51041632d8001094610b410540839dee02d4216913f135a23dc3fe924102ce016c0ec840880973b94041804b01830024057c0a5072d012e00c800901060304057804b1e46012c3608ef680973bbc025906f2715012e0a280b500960194082404b83aa1ff4025882f24224ccc7a2406588a2128c0a28045014603a400a817f001e050c0168064820b20d402540f182fe4ccc08640c18106002405280b5015e128c01040af8106081400440838012020c77289cb2775020e00480d7010604aa04bc49900c225da043d3c11e25012e01d92df01e100b619180c102b900260048ee4802b03a4028817f05964ccc91280a9002a14c40ab4009803202d402584ad26d200b432d800102f211f42e88071098610a42288087142a03641668009012e00d40f1821f24d61fd40f98ee6812f000423e84ad0ba2130c22880b5085205e40388d01012e342a004d2ef0011021e016800108fa012c2e884ad0986114421480b502f201c400c936901aa4a1c01f81210f121e340578da901d60414068819705e60ab404385330a7e17d40894105806a00fc00080d508fa196c12c915d034217cc2c183f900fe215442f854d03ee1fec8218db081d713cc19d40af800211f42e884ad098611442148cbd196a025e0ea93d6807f196c0a081ff026900b601f8d95021e00b4092403f807e0354092403f809602d401f811101d602bc038c5d1088a4e8c968809708be01c40d7899081d7012c088803f00320204057cda5015e3672040c5610ba24da42568445010102be0ea936e8103142c0d490ed0b5a051c30f80808097006405a8201006a046c00084a302620414057804b25c610a4776849b0d42361c10f8ee08097196c000847d0946027c03f8713009647fc08b800904c206840df80eb09d2260c26690890bba011c60b8371058604fc2a241178cb6000423e84a3013e01fc389804b0736062476181bf01d613a405881168263080403b80b501b204c4100811b006a01646d1849b0d4206d421d8d871016087442b8d93229e066a09ad2ef033504c61008077016a036408d865b000211f425180a300fe080401e824b1b25048600084a30cb6062c34f82a1031207140d0411b8402365409280d5021f085c77740f987ca4382007c17f08e24eb48e581b7153a04c405c800f215102be389804b02d6098408d406b8002196c23e80e90aca02bc0688167047a15e4449884706ba0acc08a84f902c201ac91040d1831227e40d040af8aca03a424b92210eea01ae2f2867880c7051402280010946510c32d847d014603a40bf933300fe0b1c24b810f00ba48842f2813d031100fe0578124805b034c68140218412036200ccee501a200fc0168021003100c63fe8855038240c200cc019014a00042e8847d020610a49d1817900ee196c05a80d9227200c40809179005617cc0cd8e648063018c4558eae803300042e8847d2746196c25180311af6027c125807f1cca006400440318cb6000401a847d020610a42e8803109460754035913f10aa04dc6b9809f00fe169c1fb83f909aa17cc2a281890cf2098c357403183f235ca010c0d1005a00fc010817902d2490432d800109461ff427b847d0ba2040c9d18429212e018c78f402181a200b401f80010ba211f49d180770946196c05a802101b228540fc807f0a9a00c407c814b1e3d03e600085d1006a07cc1a040318002128c77b82151df5008600085d108fa4e8c0bc84a301aa00846d08ea91b3a154410a40218002035423e81790cb602d40f892790042064409a85831b5100b601f80f9014a01dc05a80d9005a00fc07c80a501a20004251843b006209640c481a10be607ec8bc81c503be0402018c43b25aa0c848d2402d807e03e4052803100ee034432d8001094611f405a81cb25c6175c21480d9005a064489c8e4b2262066a07cc031007e034400080f90242011c72786cb1cbd048621d8e550cb600042518035135a1fd4935821f1c9d03e601880d1020a35ca01ec257034d00c601f803101a200f40528077016a036403b800108fa03e49d180470b7204840b48ea924822dcc40182311e61048632d8001094611f4051807f0a9a01740ad861f24420564303819a81f303e479081ab1e3d03e600084a30cb610bc4d6806b10aa039607c802a807b0164000847d0946196c0e5875b024205a492087fd205206d47904031806200f401f80d100023aa407281c3020a071c0f08429088a) (ReplayFast.packedGroup 6 0xfe01b81250042127c52d86b71e6a082468a4037a2723b940928021004e00dc7548b730077142c77640379de21aac0108125004e3bbc24f843f2432146428480c525cd00860108030805b000c792402180423b9c353886310ae00dc21a88670ff645f401d93db005a049401f8ee50086433c77540438d563b6a01fcee5007e116c76b403fa19e3b3201dc43501c900b601092470ffa21843538ee68043340c0168021024a290c000c0011de100860168021024a290c773803b1dc900f623d858a805b3b9c00180211de217cc001802d007e00f401d8125006e03d40528f131dea175c45a846b10161ffc05688f102ea061c781403f94b6491c78c91251de900f6016803102aa00ee770846b053500b6869802c8063000c778402d800600b492387fd20523bc445a8ee0805b3cd435b8efa8053112c4e0402181ae049200dd0ed25a24d3408c4019a8be3e12007c42f115500363538f7e8017000c09140099a5a000e0008003024a001e23c844b0205000e000812500a6002c001820d0019000e776800b0002049402980090036003c00d8001024a014c00580071d52002400c80030399006e00580b5014a001c06c80090002049400580070116014c20f816509aa153c00d8f412082396a00dc01b1cbe1b14727401b8a9e49542de8ef28013001c00580b5000202940048eea8033107c23c80b3002714649d1400780160004092808b00a6112c23c84a301ae130c2dc800d000e3aa42a8800f1cb23cf468880370026441c7bc873f0e8607bc0e9400f9d52126c350822f21e61ff41b540079dda002c0068125000211e422584a3098616e406b808b00a6153c00c800f005e029c40190450aee135432980071ddd003e2518cdd001e025492a40198a9e000423c84a3098616e406b8019005e441c3a18ef28033337468b803703e9003609280010896128c9718eea80170004092808b00a6112c0058167001a36543d5804f1d56139c00c8ea91dd6031c0b68e5f1c9e394436293ff1cb500660009011009e128c77580c50032006c17a8e5a80370d3c77740199de61b14770400b801a36547768001024a014c00c80d31d52022c0058d1702a2397a005c001024a014c00c8ea908961eac069801b0d42008444580b503623aac27384d508f2128c2de86d70afa1d14014802d08b6002c11a838b032a2b3a016c1511cb500a6689800b1a0d0086814902721ea265466e401b9e62395c0a88d0e80330004092844b1d56139c808808b0946006477e8f3d018a1b1479c4019824a00040458ef30002049404587ab1dd6034c04f84a30b7a1af400c81831dde196c8a580b10aca034200cc44b1d56139c808804f0f56027c25185b5018a128c00784f509ce014c2258479215201fc2b2922103460d0c86092d915da14bc31d400f800e344a006c12501aa3652005c09f0cb6098c0df81a08013434c06c40078cb605ca000cee50016002405280b501b202d400c800900020034014803b0eb6001c007801b07461ff481480cb28be3aa40b8824b0042095c76c40218112062200dc43b277600c481480cb1e61003e00c8001001a02d4014800b1a2200240058001001a1d6c0038d0f08223aa2003c0190002003405a800900521114051803f0042001ca2f8199007a048402380a3033215940c0862f11ee10240b3843b2571001e05180b500521114a2f8181033216e42a6803d008e00ec05a80071ef2004c1258f64800f03a405183c7095205fc007802d0036464c05e807f0172001c34f40218012028c000800d0eb600840058f33033200f40ac403f81460064000800d016a00240148021088a00ec00582031a26344402381810332153c68b85b90aca158c00981b91a0d00a604080708043002c05a8009014a0364004800b27ee340a00dc46108be03a4254817f275a00b43da8028801b002405280b501b6002e7728001239e002401d800b020e035c006802100360e8c3fe8ea927723bf479c8047008500863ad8106803711248e78efb1d523cc4799811f0aa61a840c087fd0b7202ea006c00100320024005810701ae02cc2878a6508920f1c2548069028a011405a80e9154205240dd800d004200fca21925b1e16117c23088231db6006c3c580f30d4900fe00480010032002c00691cf007e010e3658f3c807f0024000801914ca002c07480a3001a051408380d7004200fc08f8803208a2a8425e80a5008606642b2922101a24df413240439e163dec8458f40807f041c55084a9007e510c799403f801a2a840ee402181d2028c02280f0801b2a84051810701ae00ec22491cf1dfe011c0cc818100c63dcc2a685b91ece004c77d400b8d82002c00c80090002008405a80a501be199405985090952112425e803f0bba496c230804300b617dc1fe84d525621c6438e860d001a0ea4049819720de09ac5834043804202d405280df00d229940a28045239e03a403281491ece3bec0bd85f707fa1354958811503b64c7201fc00b0d7a3dca010c0b5014a1d6c06f400b8cca000422483c7097a01a400c8a65239e002411582ab07c617dc02180d7016a06c4094824d16dd000e0b88061024e000c04e400180ea3dfc030807500d6012c00084a308fa00240528019016a002c9b481790ba22c6c0ea84290ffa1fd406c80bf007e0084684802f20860e8c7ac4021800213cc0c691ad01d6)))) (q (q (ReplayFast.packedGroup 6 0x4c225847907e2129497184c30b7217740028055218e135401f80450036007c4f88efc803707b40f240058002112c2528479098616e4971801300a6010c2f9801b08d6001472d8f331e723b6c0bb92470a9e086403d809124a500160008479003611ac22584a5098617742dc92e300a6010c2f988cf100a20943628fa31e6e397c76f854f043201ec99a80048037000401d844b094a11e426185dd0b724b8c00980430be60fc400f8f731d9e3bfc77d81770155004e01d844b08f201dc052804308b6004c0158103000200c423c84a508965104021801b03fa4bdc02992e30986009c06284e7031e148c5e1402783260404573863715e1006e00080430c0a1294225805328460744284801b018a457c0c98101004e06042918220809700ec7704045807607a479940438002112c3298479094a130c29792610076112c85d8a43046900ae015803b8076049201fc0010a5a5112008c01101cd00be01781eb015900ee06780008027182411a4003800200c423d80030cba12bc1668555002500de00080cd1a0500ce0648d9480630284000402d819a0002009c0130ec600362eb800c8057087410f8ece8053049400092d31dcd004e026847b0942155403f80130539002600487bd0f622fb2013c5ff209e04e431288c705d605cc0d9402588fa008e4b2800080434f0c11e9291259220042388859066619e200dc5d709de03749734019804a06f484482f0802f1294000401580020324092400b81920002004cbb90f462eda001c0a1052d00067058001001204943d58ee5001600c4001813b1a0500260048eea8027075c2bd400f8cbe1d5c33f400d930a00f2004c0090d5600c2004c00900173b8409280d50001002600480310016049409d80451ddd002e018827100060494000847f013e002c6808edb21d204ec4068ed310ca013c029844b080a100c27386a71c96443476a806d093e031404c8ed8801700c40048033024a4e3c7778ee7008e1aec77940099a06000e00080d3024900066ca81250036014c7728001001a006c9b4800b005e04942e8800908fa1284001843b002649040b3800f0146158407d88bf029e457c0ce91f70171003e005802f00260e8c0928001001a1744004847d2746002c773800f1dd5004e001849d00161ff4814843b005e016440087f900fa0054009902e802b0494000800d001610ec8d2816700b23af43fb885725d213542468003093a1ffc818823d005e361c0ce91470036174425088bf0746038c7a64009802e042400b80011a2602d400080a504220024000800d002e00a47c2400980060054004802f00b21fcc77740098012009a00bc6ab0005005600a8003000206b200ac0010012000c3558d368013000400a80090026005c7c1945f1a51005e0298e70802b04b4004c00900170004681400980120424a2f800b00a600247c2400b803200260178001001a049425085d10036014c00483a30ffa3b94001865900b21274000800d07ca480440d80b70a163afa004c001001a158407480530ba21284001849d0d0a22fc0ce90f302ce05ec0b18ee51dc60c9c40d800b1dcd000e00180088017111496880730942142c2e889910b5a0ee43ca939f23263aea004c00100120054011800a802b0054000800d0016111400b8f3f28be41847804015802600dc72e8021005a00bc02c8499085e206c8a3802b02ce3b74965825727e2005201bcf0103da00b2010c00b00020034007802c8003049406b802100021adc77040279ede1aac010800187e20002010c013040a00840298e6b0d6e009a010c0131cda00841024027814a02d406f800300473e1c001801300a639d2010c0531dc9007e72780531de90036057839f0036014c7728d03001a517a00cc0131ce500361cf800d00a6006a00ac02f00b2004c3fb880b272900361cf8ee5001a340c02c80b50032006c00a91471d9900660098e4d1dda3b94006839f1a0600c424e809b111a00643fe8803100e40a4430904511923b8c77582ff01f23bcc349804702163b9a00cc0e908fa00bc81880a7047a059c00c867f23a2119c07b401988d211c40a7400d801a3aa200ac0a908ce0052006c019073e340c02c80311dda26542a9880b101e1ffc42b800d07ca40c4920801f071a08f40b786571ef611f433e85f308761382006cd031dda26544068865005e2a641cf802100a600c4006875b1e25008600c814d1a06004c05a81b11cb205340528191002639444ca880b103e154c0cf802f02de073c0a98345067a0cdc56d8ad111822b4a00ccd0300321ff481489951dd9006600c801b8026393200cc39f003211ec2eb80af00621a1402984f3011e01040af876f016a05340d88d0300b200c400d8f151e36008c78b877f0cb2259c1c6401ba8be340a00ccd03005e50a4775401788fa040a009c0030042049400980170076009a00bc03f002602bc0928021088a127c7728eed0ba24b4400b801b2432006200dc44527ee17dc6888a5b1a1e11ec00d40198032344a009c037004204940218ecd1dca11e4013805500264b6a022c45b1dc9010e09280210eb6010c01f81250042111424f8045243216e42098eea808b4eec21d8d0f0cce344a021c0af007f049406b84cb1dc100de0108125007e00dc08e8d02807f3b9401b81250bf6010c68a80d7007e3c02021c6b7006e049468180d71dc1) (ReplayFast.packedGroup 4 0x44cc02e40198076010c7c8808d1e35004e3b180850265001e3b1857f009a175c00981230d7604ca000c6c10d6e1b2c00b85d10bba3d0c7a08f370016196c23e8da9006e11ac0349169212e270c8b28f271dbe397c26a85f3000e0074287800100b2006407040278bba3bca00fc6b70d96005c0358445008600a46ca916908d6047c034804500a6270c8b288011e4a3c9c76a847d00a213542f987f9240a196c0268349004e019c0318ebd00561d741bf813700ae00e401f9089003d016632d8189240a097c4c18058805300a46ca40458096047c40087f908760112014c04b023e20043fc80490051014e025846b138601a478f84d91ca9011647e80491e4500ce23e804b0d823bba00fd39b008a00cc029801e80d711446814021890e0082034c1ed00950196895804a80c7431402540618086470a02dc043206d012685c804a803f007c3514043843e012a00dc01b000a004a001c0430005002610f8009009100c601881fc80b300c40df4055806201e2000c0ff0001007600e800080a700c4061403b80760912027cac1000101360c28000808b29d400040438062097201fc031271100ce0d28000805b00ec986402b806208ea013c8ad0001007e2588000803700ec7b44013807604ba003c06f00010016000802d1a0600cc00380010076)) (q (ReplayFast.packedGroup 3 0x643ce875b0006002401892048013001c00a81252456175c3b78041000a013c214802111e2121c00180190f3a005c02a8009002207241bc92f10cfe003c32e800c801304942eb80070ede013c00180190f3a121c00b8055003a006c299858f007a49b4978930f005a002200dc029003500660928005000e1dbc2438ef31dca176c00c80228053007409280070ede175c21d8020803b00dc0924007800e175c0924007800e0494002800b004a10a46ca80211dc900662148020800f001c009c6cb0095001e0038013004a10a400180370eb6002c00287631f4600646ed8de3006a016c24a805f00c21fd46fd8861009a) (q (ReplayFast.packedGroup 2 0x140098ef2800b000c00e800500163654235800f00223c4c01788010ff2001402380491e1d0046012800b000610a400f400f800a3b940058d95008a00cc9d1400da52a047a004c0051dc9000e00180050249000e772801500063bbc00e804b1b2a468408f4007802a3652001c0151b2a0494003876f090e) (ReplayFast.packedGroup 1 0x4940038009006e00042148445009611ac8b285f3000a00340098065008a3c9c1a48ed48003012c01b8033000610ec0008022800b012c0928013004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32800 : (runProg 6 (evenMask 217) (s32800,get4 s32800 0) p32800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h56 h72 h80 h85 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6297 u16 16) u21 21) u80 80) u85 85)
  have u89 := (R (R (R (R Z6298 u16 16) u21 21) u80 80) u85 85)
  have u59 := (R (R (R (R Z6299 u16 16) u21 21) u80 80) u85 85)
  have u123 := (R (R (R (R Z6300 u16 16) u21 21) u80 80) u85 85)
  have good : Claims4 f s32800 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,Z7846,(R u1 Z3 1)⟩,⟨(R u91 Z964 91),Z4488,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1759,Z5467,Z1759,Z1759⟩,⟨Z2574,Z7045,Z2574,Z2574⟩⟩,⟨⟨(R Z166 u8 8),Z3716,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1195 u85 85),Z4638,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1936 101),Z5774,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2804,Z7251,Z2804,Z2804⟩⟩,⟨⟨Z485,Z4104,Z485,Z485⟩,⟨(R u27 Z1401 27),Z5093,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2170,(R (R Z6779 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u121 Z2973 121),(R (R Z7432 u16 16) u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z704,Z4280,Z704,Z704⟩,⟨Z1544,Z5312,Z1544,Z1544⟩,⟨Z2365,Z6915,Z2365,Z2365⟩,⟨(R Z3233 u59 59),(R (R Z7589 u21 21) u85 85),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1010,Z4526,Z1010,Z1010⟩,⟨Z1812,Z5497,Z1812,Z1812⟩,⟨Z2639,Z7090,Z2639,Z2639⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3762,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u72 Z1230 72),Z4682,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u101 Z1986 101),Z5844,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2854 u120 120),Z7285,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4146,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1470 u25 25),Z5127,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u108 Z2254 108),(R (R Z6806 u21 21) u85 85),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3105,(R (R Z7456 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z761,Z4332,Z761,Z761⟩,⟨(R u27 Z1570 27),Z5341,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2406,(R (R Z6940 u16 16) u80 80),Z2406,Z2406⟩,⟨(R u56 Z3266 56),(R (R Z7622 u21 21) u85 85),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1107,Z4564,Z1107,Z1107⟩,⟨(R u108 Z1846 108),Z5608,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 (R u52 Z2658 52) 56),(R (R Z7173 u16 16) u80 80),(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨(R u72 Z335 72),Z3862,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1331 u25 25),Z4911,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u72 Z2055 72),Z6725,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u56 (R u52 Z2872 52) 56),(R (R Z7329 u21 21) u85 85),(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨(R u108 Z600 108),Z4184,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1507,Z5162,Z1507,Z1507⟩,⟨(R u108 Z2270 108),Z6842,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3161,(R (R Z7487 u16 16) u80 80),Z3161,Z3161⟩⟩,⟨⟨(R u65 Z872 65),Z4398,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1628,Z5377,Z1628,Z1628⟩,⟨Z2449,(R (R Z6965 u21 21) u85 85),Z2449,Z2449⟩,⟨(R u56 Z3282 56),Z7733,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,Z4598,Z1140,Z1140⟩,⟨(R u101 Z1892 101),Z5736,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2738 101),Z7203,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3886,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u27 Z1372 27),Z5074,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2140 u44 44),(R (R Z6751 u21 21) u85 85),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2939 121),(R (R (R (R Z7411 u16 16) u21 21) u80 80) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z668,Z4244,Z668,Z668⟩,⟨Z1528,Z5192,Z1528,Z1528⟩,⟨(R u101 Z2317 101),Z6881,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3197,Z7554,Z3197,Z3197⟩⟩,⟨⟨Z918,Z4450,Z918,Z918⟩,⟨(R Z1657 u80 80),Z5405,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2490 57),Z7007,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3314 u120 120),Z7770,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3382,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z973 91),Z4502,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1763,Z5472,Z1763,Z1763⟩,⟨Z2586,(R (R Z7068 u16 16) u80 80),Z2586,Z2586⟩⟩,⟨⟨(R u72 Z178 72),Z3724,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1200 u85 85),Z4648,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1940 101),Z5780,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2810 56),Z7257,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z499,Z4116,Z499,Z499⟩,⟨(R u91 Z1421 91),Z5099,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2198 108),(R (R Z6783 u16 16) u80 80),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2977 121),(R (R Z7439 u16 16) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z714,Z4292,Z714,Z714⟩,⟨Z1548,Z5319,Z1548,Z1548⟩,⟨Z2374,Z6921,Z2374,Z2374⟩,⟨Z3245,(R (R Z7597 u21 21) u85 85),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3531,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1026,Z4536,Z1026,Z1026⟩,⟨Z1818,Z5508,Z1818,Z1818⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z7098 u21 21) u85 85),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3816,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1238,Z4690,Z1238,Z1238⟩,⟨(R u101 Z1996 101),Z5854,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2858,(R (R (R (R Z7294 u16 16) u21 21) u80 80) u85 85),Z2858,Z2858⟩⟩,⟨⟨(R u91 Z548 91),Z4154,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5135,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u108 Z2258 108),(R (R Z6812 u21 21) u85 85),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3118 57),(R (R Z7462 u16 16) u80 80),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z766,Z4346,Z766,Z766⟩,⟨(R u91 Z1584 91),Z5354,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2424,(R (R Z6945 u16 16) u80 80),Z2424,Z2424⟩,⟨Z3270,Z7647,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1112,Z4572,Z1112,Z1112⟩,⟨(R u108 Z1853 108),Z5669,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2662 52),Z7187,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u72 Z383 72),Z3868,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1347,Z5014,Z1347,Z1347⟩,⟨(R u121 Z2096 121),Z6731,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 (R u52 Z2876 52) 56),Z7361,(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨(R u108 Z611 108),Z4202,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1511,Z5171,Z1511,Z1511⟩,⟨(R u108 Z2274 108),Z6848,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3181,(R (R Z7491 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z895,Z4424,Z895,Z895⟩,⟨(R Z1632 u16 16),Z5383,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6972,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3293,Z7740,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1144 u85 85),Z4610,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1896 101),Z5754,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2764 56),Z7212,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4070,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1381 91),Z5079,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2147 108),Z6755,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2946,(R (R (R (R Z7415 u16 16) u21 21) u80 80) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z676,Z4252,Z676,Z676⟩,⟨Z1532,Z5205,Z1532,Z1532⟩,⟨Z2329,Z6891,Z2329,Z2329⟩,⟨Z3201,(R (R Z7568 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z925,Z4462,Z925,Z925⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5415,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2523 121),Z7014,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3326,Z7784,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z982 91),Z4510,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1787,Z5479,Z1787,Z1787⟩,⟨(R Z2590 u116 116),(R (R Z7072 u16 16) u80 80),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u72 Z185 72),Z3746,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1206,Z4662,Z1206,Z1206⟩,⟨(R u37 Z1960 37),Z5796,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2816 56),Z7264,(R u56 Z2816 56),(R u56 Z2816 56)⟩⟩,⟨⟨Z507,Z4126,Z507,Z507⟩,⟨(R u91 Z1425 91),Z5108,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2207,(R (R Z6788 u16 16) u80 80),Z2207,Z2207⟩,⟨(R u121 Z2981 121),(R (R Z7445 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4306,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1552,Z5324,Z1552,Z1552⟩,⟨Z2379,Z6931,Z2379,Z2379⟩,⟨Z3257,(R (R Z7604 u21 21) u85 85),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1036,Z4548,Z1036,Z1036⟩,⟨(R u52 Z1824 52),Z5556,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2650 52),Z7129,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u72 Z287 72),Z3841,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1249 u120 120),Z4704,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2000 101),Z6714,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 Z2863 56),(R (R Z7299 u16 16) u80 80),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u91 Z557 91),Z4166,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5148,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u108 Z2262 108),Z6821,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3138 121),(R (R Z7474 u16 16) u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4362,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1591 91),Z5363,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2431,Z6950,Z2431,Z2431⟩,⟨Z3274,Z7665,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1119 u21 21),Z4584,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u108 Z1862 108),Z5688,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u56 (R u52 Z2666 52) 56),(R (R Z7191 u16 16) u80 80),(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨(R u72 Z391 72),Z3876,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1353,Z5060,Z1353,Z1353⟩,⟨(R u121 Z2109 121),Z6737,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2915 57),(R (R Z7400 u16 16) u80 80),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z640,Z4218,Z640,Z640⟩,⟨Z1515,Z5176,Z1515,Z1515⟩,⟨(R u37 Z2285 37),Z6857,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3186,Z7502,Z3186,Z3186⟩⟩,⟨⟨Z905,Z4432,Z905,Z905⟩,⟨Z1643,Z5389,Z1643,Z1643⟩,⟨(R u108 Z2466 108),Z6992,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3300,Z7747,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3690,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1158,Z4618,Z1158,Z1158⟩,⟨(R u101 Z1901 101),Z5759,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2778 u38 38),(R (R Z7221 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z4082,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5083,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2155 108),Z6762,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2950 57),(R (R (R (R Z7421 u16 16) u21 21) u80 80) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z680,Z4262,Z680,Z680⟩,⟨Z1536,Z5219,Z1536,Z1536⟩,⟨Z2345,Z6901,Z2345,Z2345⟩,⟨Z3205,(R (R Z7576 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨Z931,Z4470,Z931,Z931⟩,⟨Z1712,Z5431,Z1712,Z1712⟩,⟨Z2537,Z7025,Z2537,Z2537⟩,⟨Z3339,Z7807,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,Z4518,Z1001,Z1001⟩,⟨Z1799,Z5488,Z1799,Z1799⟩,⟨Z2594,(R (R Z7080 u16 16) u80 80),Z2594,Z2594⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3752,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u56 Z1214 56),Z4670,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z1971 37),Z5815,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2849,Z7271,Z2849,Z2849⟩⟩,⟨⟨Z511,Z4136,Z511,Z511⟩,⟨(R u91 Z1429 91),Z5116,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2250 108),(R (R Z6793 u21 21) u85 85),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u108 Z3090 108),(R (R Z7451 u16 16) u80 80),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z722,Z4314,Z722,Z722⟩,⟨(R u27 Z1560 27),Z5332,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2388,(R (R Z6935 u16 16) u80 80),Z2388,Z2388⟩,⟨(R Z3262 u123 123),(R (R Z7610 u21 21) u85 85),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1040 u116 116),Z4556,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1831,Z5584,Z1831,Z1831⟩,⟨(R u56 (R u52 Z2654 52) 56),Z7136,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3858,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1324,Z4726,Z1324,Z1324⟩,⟨(R u72 Z2044 72),Z6719,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u56 Z2867 56),Z7317,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4178,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1503,Z5154,Z1503,Z1503⟩,⟨(R u108 Z2266 108),Z6829,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3149 121),(R (R Z7480 u16 16) u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z776,Z4384,Z776,Z776⟩,⟨(R u91 Z1598 91),Z5372,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2435,(R (R Z6960 u21 21) u85 85),Z2435,Z2435⟩,⟨(R u56 Z3278 56),Z7680,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1136,Z4588,Z1136,Z1136⟩,⟨(R (R u37 Z1888 37) u38 38),Z5710,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2703 37),(R (R Z7197 u16 16) u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3881,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R Z1357 u89 89),Z5070,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2135,Z6747,Z2135,Z2135⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7406 u16 16) u80 80),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z657,Z4228,Z657,Z657⟩,⟨Z1519,Z5184,Z1519,Z1519⟩,⟨(R u101 Z2310 101),Z6871,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3193,Z7525,Z3193,Z3193⟩⟩,⟨⟨Z909,Z4442,Z909,Z909⟩,⟨(R Z1653 u80 80),Z5400,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u108 Z2473 108),Z6999,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3309,Z7758,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z161,Z3707,Z161,Z161⟩,⟨Z1183,Z4626,Z1183,Z1183⟩,⟨(R u101 Z1932 101),Z5769,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R Z2800 u120 120),Z7228,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z472,Z4094,Z472,Z472⟩,⟨(R u27 Z1397 27),Z5089,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2159 108),Z6768,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2954 57),(R (R Z7426 u16 16) u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z690,Z4272,Z690,Z690⟩,⟨Z1540,Z5276,Z1540,Z1540⟩,⟨(R Z2353 u38 38),Z6907,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3209,(R (R Z7583 u21 21) u85 85),Z3209,Z3209⟩⟩,⟨⟨Z935,Z4478,Z935,Z935⟩,⟨(R Z1735 u38 38),Z5451,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2554 52),Z7030,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3353,Z7836,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3376,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z967 91),Z4490,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1760,Z5468,Z1760,Z1760⟩,⟨Z2577,Z7048,Z2577,Z2577⟩⟩,⟨⟨(R Z167 u8 8),Z3718,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1197 u85 85),Z4642,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1937 101),Z5776,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2805 u120 120),Z7252,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z488,Z4110,Z488,Z488⟩,⟨(R u27 Z1402 27),Z5094,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R (R (R Z6780 u16 16) u21 21) u80 80) u85 85),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z2974 121),(R (R Z7434 u16 16) u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z705,Z4282,Z705,Z705⟩,⟨Z1545,Z5315,Z1545,Z1545⟩,⟨Z2367,Z6916,Z2367,Z2367⟩,⟨(R Z3234 u59 59),(R (R Z7591 u21 21) u85 85),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1016,Z4528,Z1016,Z1016⟩,⟨Z1813,Z5500,Z1813,Z1813⟩,⟨(R (R Z2641 u116 116) u123 123),Z7094,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3763,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1232,Z4684,Z1232,Z1232⟩,⟨(R u101 Z1987 101),Z5845,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2855 u120 120),Z7286,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4148,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1476,Z5128,Z1476,Z1476⟩,⟨(R u108 Z2255 108),(R (R Z6807 u21 21) u85 85),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3106 57),(R (R Z7458 u16 16) u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z763,Z4336,Z763,Z763⟩,⟨(R u27 Z1571 27),Z5342,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2417,(R (R Z6941 u16 16) u80 80),Z2417,Z2417⟩,⟨Z3267,(R (R Z7626 u21 21) u85 85),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3594,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,Z4566,Z1108,Z1108⟩,⟨Z1848,Z5610,Z1848,Z1848⟩,⟨(R u56 (R u52 Z2659 52) 56),Z7177,(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩⟩,⟨⟨Z352,Z3863,Z352,Z352⟩,⟨(R Z1332 u25 25),Z4942,(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨(R Z2058 u120 120),Z6726,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u56 Z2873 56),Z7347,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z605,Z4186,Z605,Z605⟩,⟨Z1508,Z5163,Z1508,Z1508⟩,⟨(R u108 Z2271 108),Z6843,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3172,(R (R Z7488 u16 16) u80 80),Z3172,Z3172⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4410,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1629 u16 16),Z5379,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2456 u44 44),(R (R Z6966 u21 21) u85 85),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3283,Z7735,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,Z4600,Z1141,Z1141⟩,⟨(R u101 Z1893 101),Z5737,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2740 101),Z7205,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4052,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5075,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2143 u44 44),Z6752,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2940 121),(R (R (R (R Z7412 u16 16) u21 21) u80 80) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z669,Z4248,Z669,Z669⟩,⟨Z1529,Z5193,Z1529,Z1529⟩,⟨(R u101 Z2320 101),Z6883,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3198,Z7556,Z3198,Z3198⟩⟩,⟨⟨Z920,Z4452,Z920,Z920⟩,⟨(R Z1658 u80 80),Z5409,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2493 57),Z7008,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R Z3315 u120 120),Z7771,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3384,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),Z4504,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1765,Z5474,Z1765,Z1765⟩,⟨Z2587,(R (R (R (R Z7069 u16 16) u21 21) u80 80) u85 85),Z2587,Z2587⟩⟩,⟨⟨Z181,Z3742,Z181,Z181⟩,⟨Z1201,Z4650,Z1201,Z1201⟩,⟨(R u101 Z1941 101),Z5782,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2811 56),Z7259,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z501,Z4118,Z501,Z501⟩,⟨(R u91 Z1422 91),Z5100,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2201 108),(R (R Z6784 u16 16) u80 80),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2978 121),(R (R Z7441 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z715,Z4296,Z715,Z715⟩,⟨Z1549,Z5320,Z1549,Z1549⟩,⟨Z2376,Z6922,Z2376,Z2376⟩,⟨Z3246,(R (R Z7599 u21 21) u85 85),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1027,Z4542,Z1027,Z1027⟩,⟨Z1819,Z5548,Z1819,Z1819⟩,⟨(R Z2646 u123 123),(R (R Z7101 u21 21) u85 85),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3823,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u72 Z1239 72),Z4692,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u101 Z1997 101),Z5866,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 (R u52 Z2860 52) 56),(R (R Z7296 u16 16) u80 80),(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨(R u91 Z550 91),Z4156,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5136,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u108 Z2259 108),(R (R Z6813 u21 21) u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3132 121),(R (R Z7463 u16 16) u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z768,Z4348,Z768,Z768⟩,⟨(R u91 Z1585 91),Z5358,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2427,(R (R Z6946 u21 21) u85 85),Z2427,Z2427⟩,⟨Z3271,Z7649,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z4578,Z1114,Z1114⟩,⟨(R u108 Z1855 108),Z5671,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 Z2663 52),(R (R Z7188 u16 16) u80 80),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u72 Z385 72),Z3873,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1350,Z5016,Z1350,Z1350⟩,⟨(R u121 Z2100 121),Z6732,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 (R u52 Z2877 52) 56),Z7383,(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨(R Z612 u80 80),Z4210,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1512,Z5172,Z1512,Z1512⟩,⟨(R u108 Z2275 108),Z6850,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3182,(R (R Z7492 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z896,Z4426,Z896,Z896⟩,⟨Z1634,Z5385,Z1634,Z1634⟩,⟨(R u108 Z2462 108),Z6976,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3294,Z7742,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3663,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1145 u85 85),Z4612,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1897 101),Z5755,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2766 56),(R (R Z7215 u21 21) u85 85),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4072,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1387 91),Z5080,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2148,Z6756,Z2148,Z2148⟩,⟨(R u57 Z2947 57),(R (R (R (R Z7417 u16 16) u21 21) u80 80) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z677,Z4254,Z677,Z677⟩,⟨Z1533,Z5214,Z1533,Z1533⟩,⟨Z2335,Z6895,Z2335,Z2335⟩,⟨Z3202,(R (R Z7570 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨Z927,Z4464,Z927,Z927⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5416,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2525 121),Z7015,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3331,Z7785,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,Z4512,Z985,Z985⟩,⟨Z1788,Z5481,Z1788,Z1788⟩,⟨(R Z2591 u116 116),(R (R Z7076 u16 16) u80 80),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u72 Z186 72),Z3747,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u56 Z1208 56),Z4664,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z1962 37),Z5805,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2819,Z7266,Z2819,Z2819⟩⟩,⟨⟨Z508,Z4128,Z508,Z508⟩,⟨(R u91 Z1426 91),Z5112,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2211,(R (R Z6790 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u121 Z2982 121),(R (R Z7447 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z719 u80 80),Z4308,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u27 Z1554 27),Z5325,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2380,(R (R Z6932 u16 16) u80 80),Z2380,Z2380⟩,⟨(R Z3258 u123 123),(R (R Z7606 u21 21) u85 85),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1037 u116 116),Z4550,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1825,Z5557,Z1825,Z1825⟩,⟨(R u52 Z2651 52),Z7131,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z298,Z3843,Z298,Z298⟩,⟨Z1307,Z4708,Z1307,Z1307⟩,⟨Z2011,(R (R Z6716 u16 16) u80 80),Z2011,Z2011⟩,⟨(R u56 (R u52 Z2864 52) 56),(R (R Z7301 u16 16) u80 80),(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨(R u91 Z558 91),Z4168,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1500,Z5150,Z1500,Z1500⟩,⟨(R u108 Z2263 108),Z6823,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3142 121),(R (R Z7476 u16 16) u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4364,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1592 91),Z5366,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2432,Z6953,Z2432,Z2432⟩,⟨(R u56 Z3275 56),Z7673,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1132,Z4585,Z1132,Z1132⟩,⟨(R Z1867 u116 116),Z5699,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 Z2667 52),(R (R Z7192 u16 16) u80 80),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u72 Z392 72),Z3878,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1354 u89 89),Z5062,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2112,Z6738,Z2112,Z2112⟩,⟨(R u57 Z2916 57),(R (R Z7401 u16 16) u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z642,Z4222,Z642,Z642⟩,⟨Z1516,Z5177,Z1516,Z1516⟩,⟨(R u37 Z2291 37),Z6858,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3187,Z7506,Z3187,Z3187⟩⟩,⟨⟨Z906,Z4434,Z906,Z906⟩,⟨Z1645,Z5392,Z1645,Z1645⟩,⟨(R u108 Z2467 108),Z6993,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3302,Z7754,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3691,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1170 u21 21),Z4620,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1902 101),Z5760,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2784,(R (R Z7224 u21 21) u85 85),Z2784,Z2784⟩⟩,⟨⟨(R Z455 u89 89),Z4084,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1394,Z5085,Z1394,Z1394⟩,⟨(R u108 Z2156 108),Z6763,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2951 57),(R (R (R (R Z7422 u16 16) u21 21) u80 80) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z681,Z4264,Z681,Z681⟩,⟨Z1537,Z5221,Z1537,Z1537⟩,⟨Z2348,(R (R Z6902 u16 16) u80 80),Z2348,Z2348⟩,⟨Z3206,(R (R Z7577 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z932,Z4472,Z932,Z932⟩,⟨Z1726,Z5432,Z1726,Z1726⟩,⟨Z2541,Z7026,Z2541,Z2541⟩,⟨Z3341,Z7810,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z1002 52),Z4520,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1801,Z5492,Z1801,Z1801⟩,⟨(R u52 Z2600 52),(R (R Z7081 u16 16) u80 80),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3754,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u56 Z1216 56),Z4672,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u37 Z1973 37),Z5816,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2850,Z7280,Z2850,Z2850⟩⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,⟨(R u91 Z1430 91),Z5117,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2251 108),Z6795,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u108 Z3094 108),(R (R Z7452 u16 16) u80 80),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z723 u80 80),Z4320,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u27 Z1564 27),Z5333,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2389,(R (R Z6936 u16 16) u80 80),Z2389,Z2389⟩,⟨(R Z3263 u123 123),(R (R Z7611 u21 21) u85 85),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1041 u116 116),Z4558,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u52 Z1834 52),Z5586,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2655 52),Z7139,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R Z324 u8 8),Z3859,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1326,Z4728,Z1326,Z1326⟩,⟨(R u72 Z2046 72),Z6721,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u56 Z2868 56),(R (R Z7320 u21 21) u85 85),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R Z589 u44 44),Z4179,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1504,Z5155,Z1504,Z1504⟩,⟨(R u108 Z2267 108),Z6833,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3150 121),(R (R Z7481 u16 16) u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z830,Z4386,Z830,Z830⟩,⟨Z1606,Z5373,Z1606,Z1606⟩,⟨Z2437,(R (R Z6961 u21 21) u85 85),Z2437,Z2437⟩,⟨(R u56 Z3279 56),Z7695,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1137,Z4590,Z1137,Z1137⟩,⟨(R u101 Z1889 101),Z5712,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2729 101),(R (R Z7199 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3882,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R Z1358 u89 89),Z5071,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2136,Z6748,Z2136,Z2136⟩,⟨(R u121 Z2931 121),(R (R Z7408 u16 16) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z660,Z4230,Z660,Z660⟩,⟨Z1520,Z5185,Z1520,Z1520⟩,⟨(R u101 Z2311 101),Z6872,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3194,Z7526,Z3194,Z3194⟩⟩,⟨⟨Z911,Z4444,Z911,Z911⟩,⟨Z1654,Z5401,Z1654,Z1654⟩,⟨Z2475,Z7000,Z2475,Z2475⟩,⟨(R Z3311 u120 120),Z7761,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3708,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1184,Z4628,Z1184,Z1184⟩,⟨(R u101 Z1933 101),Z5771,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2801 u120 120),Z7242,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z475,Z4096,Z475,Z475⟩,⟨(R u27 Z1398 27),Z5090,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2161,Z6769,Z2161,Z2161⟩,⟨(R u57 Z2955 57),(R (R Z7428 u16 16) u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z691,Z4274,Z691,Z691⟩,⟨Z1541,Z5283,Z1541,Z1541⟩,⟨(R Z2354 u38 38),Z6908,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3210,(R (R Z7585 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨Z936,Z4480,Z936,Z936⟩,⟨Z1736,Z5453,Z1736,Z1736⟩,⟨(R u52 Z2557 52),Z7036,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3359,Z7840,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3378,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z970 91),Z4492,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1761,Z5470,Z1761,Z1761⟩,⟨Z2584,Z7051,Z2584,Z2584⟩⟩,⟨⟨(R u72 Z172 72),Z3719,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1198 u85 85),Z4644,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1938 101),Z5777,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2806,Z7255,Z2806,Z2806⟩⟩,⟨⟨Z491,Z4112,Z491,Z491⟩,⟨(R u27 Z1403 27),Z5095,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z6781 u16 16) u80 80),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u121 Z2975 121),(R (R Z7435 u16 16) u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z706,Z4286,Z706,Z706⟩,⟨Z1546,Z5317,Z1546,Z1546⟩,⟨Z2368,(R (R Z6917 u16 16) u80 80),Z2368,Z2368⟩,⟨Z3239,(R (R Z7594 u21 21) u85 85),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,Z4530,Z1018,Z1018⟩,⟨Z1814,Z5506,Z1814,Z1814⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R Z7096 u21 21) u85 85),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨Z247,Z3784,Z247,Z247⟩,⟨(R u72 Z1233 72),Z4686,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u101 Z1988 101),Z5850,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2856 u120 120),Z7292,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4150,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1477,Z5131,Z1477,Z1477⟩,⟨(R u108 Z2256 108),(R (R Z6808 u21 21) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3110 57),(R (R Z7459 u16 16) u80 80),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z764,Z4342,Z764,Z764⟩,⟨(R u27 Z1572 27),Z5347,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2418,(R (R Z6943 u16 16) u80 80),Z2418,Z2418⟩,⟨Z3268,(R (R Z7630 u21 21) u85 85),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1109,Z4568,Z1109,Z1109⟩,⟨(R u108 Z1849 108),Z5612,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u56 (R u52 Z2660 52) 56),Z7178,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨(R u72 Z380 72),Z3864,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1344,Z4981,Z1344,Z1344⟩,⟨(R u57 Z2067 57),Z6729,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2874 56),Z7354,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u108 Z606 108),Z4188,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1509,Z5165,Z1509,Z1509⟩,⟨(R u108 Z2272 108),Z6846,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3174,(R (R Z7489 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨Z883,Z4412,Z883,Z883⟩,⟨(R Z1630 u16 16),Z5380,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6968 u21 21) u85 85),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨(R u56 Z3284 56),Z7736,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1142 u85 85),Z4602,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1894 101),Z5750,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2753,Z7206,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z411 1),Z4058,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1379 91),Z5076,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2144 108),Z6753,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2942 121),(R (R (R (R Z7413 u16 16) u21 21) u80 80) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z670,Z4250,Z670,Z670⟩,⟨Z1530,Z5198,Z1530,Z1530⟩,⟨(R u101 Z2322 101),(R (R Z6886 u16 16) u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3199,Z7560,Z3199,Z3199⟩⟩,⟨⟨Z922,Z4458,Z922,Z922⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5410,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2516 121),Z7010,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3316 u120 120),Z7773,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),Z4506,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1773,Z5475,Z1773,Z1773⟩,⟨(R Z2588 u116 116),(R (R Z7070 u16 16) u80 80),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z182,Z3743,Z182,Z182⟩,⟨Z1202,Z4652,Z1202,Z1202⟩,⟨Z1958,Z5786,Z1958,Z1958⟩,⟨(R u56 Z2813 56),Z7260,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z504,Z4120,Z504,Z504⟩,⟨(R u91 Z1423 91),Z5101,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2203 108),(R (R Z6785 u16 16) u80 80),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2979 121),(R (R Z7442 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z716,Z4302,Z716,Z716⟩,⟨Z1550,Z5321,Z1550,Z1550⟩,⟨Z2377,Z6926,Z2377,Z2377⟩,⟨Z3251,(R (R Z7600 u21 21) u85 85),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z35,Z35⟩,⟨Z1029,Z4544,Z1029,Z1029⟩,⟨(R u52 Z1821 52),Z5550,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u56 (R u52 Z2648 52) 56),Z7112,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩⟩,⟨⟨(R Z272 u38 38),Z3830,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u72 Z1241 72),Z4698,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u101 Z1998 101),Z5868,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2861 56),(R (R Z7297 u16 16) u80 80),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u91 Z554 91),Z4162,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1496 u89 89),Z5141,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u108 Z2260 108),(R (R Z6816 u21 21) u85 85),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3136 121),(R (R Z7465 u16 16) u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z770,Z4358,Z770,Z770⟩,⟨(R u91 Z1586 91),Z5360,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2429,Z6947,Z2429,Z2429⟩,⟨(R u56 Z3272 56),Z7654,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,Z4580,Z1115,Z1115⟩,⟨Z1857,Z5677,Z1857,Z1857⟩,⟨(R u56 (R u52 Z2664 52) 56),(R (R (R (R Z7189 u16 16) u21 21) u80 80) u85 85),(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨(R u72 Z386 72),Z3874,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1351,Z5020,Z1351,Z1351⟩,⟨(R u121 Z2102 121),(R (R Z6733 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 (R u52 Z2878 52) 56),(R (R (R (R Z7398 u16 16) u21 21) u80 80) u85 85),(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨Z618,Z4214,Z618,Z618⟩,⟨Z1513,Z5173,Z1513,Z1513⟩,⟨Z2276,Z6854,Z2276,Z2276⟩,⟨Z3183,(R (R Z7495 u21 21) u85 85),Z3183,Z3183⟩⟩,⟨⟨Z898,Z4428,Z898,Z898⟩,⟨Z1636,Z5387,Z1636,Z1636⟩,⟨Z2463,Z6982,Z2463,Z2463⟩,⟨Z3296,Z7743,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1146 u85 85),Z4614,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1898 101),Z5756,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2768 56),(R (R Z7217 u21 21) u85 85),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u65 Z443 65),Z4078,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1388 91),Z5081,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2150,Z6758,Z2150,Z2150⟩,⟨(R u57 Z2948 57),(R (R (R (R Z7418 u16 16) u21 21) u80 80) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z678,Z4256,Z678,Z678⟩,⟨Z1534,Z5215,Z1534,Z1534⟩,⟨Z2341,Z6896,Z2341,Z2341⟩,⟨Z3203,(R (R Z7572 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨Z929,Z4466,Z929,Z929⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5417,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2529 121),Z7022,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3333,Z7803,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z4514,Z989,Z989⟩,⟨Z1791,Z5482,Z1791,Z1791⟩,⟨Z2592,(R (R Z7077 u16 16) u80 80),Z2592,Z2592⟩⟩,⟨⟨Z187,Z3749,Z187,Z187⟩,⟨(R u56 Z1210 56),Z4666,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u37 Z1969 37),Z5808,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2824,Z7267,Z2824,Z2824⟩⟩,⟨⟨Z509,Z4130,Z509,Z509⟩,⟨(R u91 Z1427 91),Z5113,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2214,(R (R Z6791 u16 16) u80 80),Z2214,Z2214⟩,⟨Z3052,(R (R Z7448 u16 16) u80 80),Z3052,Z3052⟩⟩,⟨⟨(R Z720 u80 80),Z4310,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u27 Z1558 27),Z5326,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2381,(R (R (R (R Z6933 u16 16) u21 21) u80 80) u85 85),Z2381,Z2381⟩,⟨(R Z3259 u123 123),(R (R Z7607 u21 21) u85 85),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3570,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1038 u116 116),Z4552,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u52 Z1828 52),Z5570,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u56 (R u52 Z2652 52) 56),Z7132,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨Z300,Z3848,Z300,Z300⟩,⟨Z1319,Z4722,Z1319,Z1319⟩,⟨(R u56 Z2028 56),Z6717,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u56 (R u52 Z2865 52) 56),(R (R Z7304 u16 16) u80 80),(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨Z560,Z4172,Z560,Z560⟩,⟨Z1501,Z5151,Z1501,Z1501⟩,⟨(R u108 Z2264 108),Z6824,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3143 121),(R (R Z7477 u16 16) u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4366,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1596 91),Z5368,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2433,Z6956,Z2433,Z2433⟩,⟨Z3276,Z7675,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1133,Z4586,Z1133,Z1133⟩,⟨(R u37 Z1879 37),Z5705,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u52 Z2671 52),(R (R Z7193 u16 16) u80 80),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u72 Z395 72),Z3879,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R Z1355 u89 89),Z5065,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2117,Z6742,Z2117,Z2117⟩,⟨(R u57 Z2917 57),(R (R Z7402 u16 16) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z647,Z4224,Z647,Z647⟩,⟨Z1517,Z5180,Z1517,Z1517⟩,⟨(R u101 Z2304 101),Z6862,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3188,Z7507,Z3188,Z3188⟩⟩,⟨⟨Z907,Z4436,Z907,Z907⟩,⟨Z1647,Z5394,Z1647,Z1647⟩,⟨Z2469,Z6995,Z2469,Z2469⟩,⟨Z3303,Z7756,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z139,Z3692,Z139,Z139⟩,⟨Z1180,Z4622,Z1180,Z1180⟩,⟨(R u101 Z1903 101),Z5767,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2796,(R (R Z7225 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨Z459,Z4088,Z459,Z459⟩,⟨(R u27 Z1395 27),Z5086,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2157 108),(R (R Z6766 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2952 57),(R (R Z7424 u16 16) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z688,Z4268,Z688,Z688⟩,⟨Z1538,Z5233,Z1538,Z1538⟩,⟨(R Z2350 u38 38),Z6905,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3207,(R (R Z7578 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨Z933,Z4474,Z933,Z933⟩,⟨(R Z1733 u38 38),Z5443,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2544 52),Z7028,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3351,Z7834,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3441,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 Z1005 52),Z4522,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1808,Z5493,Z1808,Z1808⟩,⟨(R Z2620 u59 59),Z7084,(R Z2620 u59 59),(R Z2620 u59 59)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3756,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u56 Z1219 56),Z4674,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z1974 37),Z5829,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2852,Z7281,Z2852,Z2852⟩⟩,⟨⟨(R u27 Z518 27),Z4142,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1446,Z5120,Z1446,Z1446⟩,⟨(R u108 Z2252 108),Z6796,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u108 Z3097 108),(R (R Z7453 u16 16) u80 80),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z724,Z4324,Z724,Z724⟩,⟨(R u27 Z1565 27),Z5337,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2392,(R (R Z6937 u16 16) u80 80),Z2392,Z2392⟩,⟨Z3264,(R (R Z7618 u21 21) u85 85),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z4561,Z1095,Z1095⟩,⟨(R u52 Z1837 52),Z5587,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2656 52),Z7146,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u72 Z333 72),Z3860,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1329 u25 25),Z4730,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u72 Z2050 72),Z6722,(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨(R u56 (R u52 Z2870 52) 56),(R (R Z7321 u21 21) u85 85),(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4180,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1505,Z5156,Z1505,Z1505⟩,⟨(R u108 Z2268 108),Z6839,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3155,(R (R Z7482 u16 16) u80 80),Z3155,Z3155⟩⟩,⟨⟨(R u65 Z859 65),Z4388,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1621,Z5375,Z1621,Z1621⟩,⟨Z2438,(R (R Z6962 u21 21) u85 85),Z2438,Z2438⟩,⟨Z3280,Z7703,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1138,Z4594,Z1138,Z1138⟩,⟨(R u101 Z1890 101),Z5716,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2732 101),(R (R Z7200 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u72 Z402 72),Z3883,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u27 Z1363 27),Z5072,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2137,(R (R Z6749 u16 16) u80 80),Z2137,Z2137⟩,⟨(R u121 Z2932 121),(R (R Z7409 u16 16) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z665,Z4234,Z665,Z665⟩,⟨Z1526,Z5190,Z1526,Z1526⟩,⟨(R u101 Z2313 101),Z6873,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3195,Z7530,Z3195,Z3195⟩⟩,⟨⟨Z913,Z4446,Z913,Z913⟩,⟨(R Z1655 u80 80),Z5402,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2478 108),Z7003,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R Z3312 u120 120),Z7762,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3710,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1193,Z4630,Z1193,Z1193⟩,⟨(R u101 Z1934 101),Z5772,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2802 u120 120),Z7248,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z478,Z4098,Z478,Z478⟩,⟨(R u27 Z1399 27),Z5091,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2162,Z6774,Z2162,Z2162⟩,⟨(R u57 Z2956 57),(R (R Z7429 u16 16) u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z702,Z4276,Z702,Z702⟩,⟨Z1542,Z5304,Z1542,Z1542⟩,⟨(R Z2355 u38 38),Z6909,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3211,(R (R Z7587 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R u27 Z941 27),Z4482,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1737 u38 38),Z5464,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2560,(R (R Z7038 u16 16) u80 80),Z2560,Z2560⟩,⟨Z3372,Z7841,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z971 91),Z4496,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1762,Z5471,Z1762,Z1762⟩,⟨Z2585,Z7054,Z2585,Z2585⟩⟩,⟨⟨Z175,Z3722,Z175,Z175⟩,⟨Z1199,Z4646,Z1199,Z1199⟩,⟨(R u101 Z1939 101),Z5778,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2808 56),Z7256,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z497,Z4114,Z497,Z497⟩,⟨(R u27 Z1404 27),Z5096,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2197 108),(R (R Z6782 u16 16) u80 80),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2976 121),(R (R Z7438 u16 16) u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z707,Z4290,Z707,Z707⟩,⟨Z1547,Z5318,Z1547,Z1547⟩,⟨Z2371,(R (R Z6919 u21 21) u85 85),Z2371,Z2371⟩,⟨Z3240,(R (R Z7595 u21 21) u85 85),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3512,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1021,Z4532,Z1021,Z1021⟩,⟨Z1817,Z5507,Z1817,Z1817⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R Z7097 u21 21) u85 85),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3799,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u72 Z1235 72),Z4688,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u101 Z1995 101),Z5851,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2857 u120 120),(R (R Z7293 u16 16) u80 80),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4152,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1483,Z5133,Z1483,Z1483⟩,⟨(R u108 Z2257 108),(R (R Z6809 u21 21) u85 85),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3112 57),(R (R Z7460 u16 16) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z765,Z4344,Z765,Z765⟩,⟨(R u91 Z1580 91),Z5353,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2420,(R (R Z6944 u16 16) u80 80),Z2420,Z2420⟩,⟨(R u56 Z3269 56),Z7646,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3603,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1111,Z4570,Z1111,Z1111⟩,⟨Z1851,Z5616,Z1851,Z1851⟩,⟨(R u52 Z2661 52),Z7182,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u72 Z382 72),Z3866,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1345,Z4988,Z1345,Z1345⟩,⟨(R u121 Z2093 121),Z6730,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2875 56),Z7356,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u108 Z607 108),Z4190,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1510,Z5169,Z1510,Z1510⟩,⟨(R u108 Z2273 108),Z6847,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3180,(R (R Z7490 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z894,Z4416,Z894,Z894⟩,⟨(R Z1631 u16 16),Z5381,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6970 u21 21) u85 85),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3291,Z7739,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1143 u85 85),Z4604,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1895 101),Z5751,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2758,Z7209,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z434 65),Z4062,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1380 91),Z5078,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2145 108),Z6754,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R (R (R Z7414 u16 16) u21 21) u80 80) u85 85),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z671,Z4251,Z671,Z671⟩,⟨Z1531,Z5203,Z1531,Z1531⟩,⟨Z2325,(R (R Z6888 u21 21) u85 85),Z2325,Z2325⟩,⟨Z3200,(R (R Z7567 u21 21) u85 85),Z3200,Z3200⟩⟩,⟨⟨Z924,Z4460,Z924,Z924⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5411,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2519 121),Z7011,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3322,Z7782,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3390,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z980 91),Z4508,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1786,Z5478,Z1786,Z1786⟩,⟨(R Z2589 u116 116),(R (R Z7071 u16 16) u80 80),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u72 Z184 72),Z3745,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u56 Z1205 56),Z4656,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u37 Z1959 37),Z5788,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2815 56),Z7263,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z506,Z4124,Z506,Z506⟩,⟨(R u91 Z1424 91),Z5105,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2205 108),(R (R Z6787 u16 16) u80 80),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2980 121),(R (R Z7444 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z717,Z4304,Z717,Z717⟩,⟨Z1551,Z5322,Z1551,Z1551⟩,⟨Z2378,Z6927,Z2378,Z2378⟩,⟨Z3252,(R (R Z7603 u21 21) u85 85),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z4546,Z1032,Z1032⟩,⟨Z1822,Z5552,Z1822,Z1822⟩,⟨(R u52 Z2649 52),Z7122,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u72 Z285 72),Z3833,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u72 Z1244 72),Z4700,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u101 Z1999 101),Z5872,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 Z2862 56),(R (R Z7298 u16 16) u80 80),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u91 Z555 91),Z4164,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5145,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u108 Z2261 108),Z6819,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3137 121),(R (R Z7467 u16 16) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4360,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1590 91),Z5361,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2430,Z6949,Z2430,Z2430⟩,⟨(R u56 Z3273 56),Z7661,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1117 u21 21),Z4582,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u108 Z1859 108),Z5678,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 (R u52 Z2665 52) 56),(R (R Z7190 u16 16) u80 80),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨(R u72 Z389 72),Z3875,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1352,Z5057,Z1352,Z1352⟩,⟨(R u121 Z2106 121),(R (R Z6735 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2879 56),(R (R Z7399 u16 16) u80 80),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z621,Z4216,Z621,Z621⟩,⟨Z1514,Z5175,Z1514,Z1514⟩,⟨(R u37 Z2278 37),Z6855,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3184,(R (R Z7498 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z901,Z4430,Z901,Z901⟩,⟨Z1641,Z5388,Z1641,Z1641⟩,⟨Z2464,Z6986,Z2464,Z2464⟩,⟨Z3297,Z7746,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3689,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,Z4616,Z1148,Z1148⟩,⟨(R u101 Z1899 101),Z5758,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2771,(R (R Z7219 u21 21) u85 85),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z447 65),Z4080,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1390 91),Z5082,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2154 108),Z6759,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2949 57),(R (R (R (R Z7420 u16 16) u21 21) u80 80) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z679,Z4258,Z679,Z679⟩,⟨Z1535,Z5216,Z1535,Z1535⟩,⟨Z2342,Z6900,Z2342,Z2342⟩,⟨Z3204,(R (R Z7575 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨Z930,Z4468,Z930,Z930⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5428,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2532 121),Z7024,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3337,Z7806,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3433,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 Z999 52),Z4516,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1797,Z5487,Z1797,Z1797⟩,⟨(R Z2593 u116 116),(R (R Z7079 u16 16) u80 80),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z191,Z3750,Z191,Z191⟩,⟨Z1212,Z4668,Z1212,Z1212⟩,⟨(R u37 Z1970 37),Z5814,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2847,Z7270,Z2847,Z2847⟩⟩,⟨⟨Z510,Z4132,Z510,Z510⟩,⟨(R u91 Z1428 91),Z5115,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2222 u123 123),(R (R Z6792 u16 16) u80 80),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z7450 u16 16) u80 80),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨(R Z721 u80 80),Z4312,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1559 27),Z5331,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2382,(R (R Z6934 u16 16) u80 80),Z2382,Z2382⟩,⟨(R Z3260 u123 123),(R (R Z7609 u21 21) u85 85),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1039 u116 116),Z4554,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u52 Z1830 52),Z5579,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u56 (R u52 Z2653 52) 56),Z7135,(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩⟩,⟨⟨(R Z322 u8 8),Z3854,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1323,Z4724,Z1323,Z1323⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6718 u21 21) u85 85),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u56 (R u52 Z2866 52) 56),Z7310,(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨Z565,Z4177,Z565,Z565⟩,⟨Z1502,Z5152,Z1502,Z1502⟩,⟨(R u108 Z2265 108),Z6826,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3144 121),(R (R Z7478 u16 16) u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4368,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1597 91),Z5371,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2434,(R (R Z6959 u21 21) u85 85),Z2434,Z2434⟩,⟨Z3277,Z7676,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨Z1134,Z4587,Z1134,Z1134⟩,⟨(R u37 Z1885 37),Z5708,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2700,(R (R Z7196 u16 16) u80 80),Z2700,Z2700⟩⟩,⟨⟨(R u72 Z398 72),Z3880,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R Z1356 u89 89),Z5066,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2134,Z6746,Z2134,Z2134⟩,⟨(R u57 Z2924 57),(R (R Z7405 u16 16) u80 80),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z656,Z4226,Z656,Z656⟩,⟨Z1518,Z5181,Z1518,Z1518⟩,⟨(R u101 Z2307 101),Z6869,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3192,Z7509,Z3192,Z3192⟩⟩,⟨⟨Z908,Z4438,Z908,Z908⟩,⟨Z1650,Z5398,Z1650,Z1650⟩,⟨(R u108 Z2472 108),Z6996,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3306,Z7757,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,⟨Z1181,Z4624,Z1181,Z1181⟩,⟨(R u101 Z1904 101),Z5768,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2797,(R (R Z7226 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z471,Z4090,Z471,Z471⟩,⟨(R u27 Z1396 27),Z5087,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2158 108),Z6767,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2953 57),(R (R Z7425 u16 16) u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z689,Z4270,Z689,Z689⟩,⟨Z1539,Z5271,Z1539,Z1539⟩,⟨(R Z2351 u38 38),Z6906,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3208,(R (R Z7580 u21 21) u85 85),Z3208,Z3208⟩⟩,⟨⟨Z934,Z4476,Z934,Z934⟩,⟨(R Z1734 u38 38),Z5448,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2553 52),Z7029,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3352,Z7835,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3443,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 Z1008 52),Z4524,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1811,Z5496,Z1811,Z1811⟩,⟨Z2632,Z7085,Z2632,Z2632⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3758,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1229,Z4676,Z1229,Z1229⟩,⟨(R u101 Z1985 101),Z5841,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2853 u120 120),Z7282,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z4144,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1469 u21 21) u25 25),Z5125,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u108 Z2253 108),Z6800,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7455 u16 16) u80 80),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z739,Z4328,Z739,Z739⟩,⟨(R u27 Z1566 27),Z5338,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2401,(R (R Z6938 u16 16) u80 80),Z2401,Z2401⟩,⟨Z3265,(R (R Z7620 u21 21) u85 85),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1106,Z4562,Z1106,Z1106⟩,⟨Z1845,Z5596,Z1845,Z1845⟩,⟨(R u52 Z2657 52),Z7161,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u72 Z334 72),Z3861,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1330 u25 25),Z4732,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u72 Z2052 72),Z6723,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u56 (R u52 Z2871 52) 56),(R (R Z7323 u21 21) u85 85),(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨(R u108 Z595 108),Z4182,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1506,Z5159,Z1506,Z1506⟩,⟨(R u108 Z2269 108),Z6840,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3158,(R (R Z7486 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z866 65),Z4390,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1627 u16 16),Z5376,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2443,(R (R Z6963 u21 21) u85 85),Z2443,Z2443⟩,⟨(R u56 Z3281 56),Z7721,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1139,Z4596,Z1139,Z1139⟩,⟨(R u101 Z1891 101),Z5735,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2734 101),(R (R Z7201 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3884,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u27 Z1365 27),Z5073,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2138 u44 44),Z6750,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2933 121),(R (R Z7410 u16 16) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z666,Z4242,Z666,Z666⟩,⟨Z1527,Z5191,Z1527,Z1527⟩,⟨(R u101 Z2316 101),Z6877,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3196,Z7536,Z3196,Z3196⟩⟩,⟨⟨Z914,Z4448,Z914,Z914⟩,⟨(R Z1656 u80 80),Z5403,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2485 u80 80),Z7004,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3313,Z7768,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3713,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1194,Z4632,Z1194,Z1194⟩,⟨(R u101 Z1935 101),Z5773,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R Z2803 u120 120),Z7249,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z484,Z4102,Z484,Z484⟩,⟨(R u27 Z1400 27),Z5092,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2168,Z6778,Z2168,Z2168⟩,⟨Z2972,(R (R Z7431 u16 16) u80 80),Z2972,Z2972⟩⟩,⟨⟨Z703,Z4278,Z703,Z703⟩,⟨Z1543,Z5305,Z1543,Z1543⟩,⟨Z2358,Z6911,Z2358,Z2358⟩,⟨Z3219,(R (R Z7588 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨(R u27 Z945 27),Z4486,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1755,Z5466,Z1755,Z1755⟩,⟨Z2573,Z7044,Z2573,Z2573⟩,⟨Z3373,Z7842,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32800 ok32800)
