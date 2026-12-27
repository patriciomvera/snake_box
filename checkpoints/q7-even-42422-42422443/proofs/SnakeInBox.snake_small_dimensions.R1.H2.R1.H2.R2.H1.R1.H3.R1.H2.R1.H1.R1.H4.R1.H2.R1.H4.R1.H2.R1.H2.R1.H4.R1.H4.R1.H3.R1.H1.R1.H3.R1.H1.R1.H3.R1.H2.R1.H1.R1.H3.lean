import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s30970 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 1044925282094219300) (lf 57349)) (node (lf 1368103) (lf 8412426952121298173980) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401697948) (lf 1112519959374577678) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13577380161132188991536) (lf 8560027917512914272268) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 11342651529) (lf 878307491728326696) (lf 103362683666492) (lf 11342651529)) (node (lf 59926403964941) (lf 6641602578033813061672) (lf 59926403964941) (lf 59926403964941)) (node (lf 128657491771530) (lf 1112492473865175088) (lf 128657491771530) (lf 128657491771530)) (node (lf 8255135803) (lf 6936669404126758780942) (lf 8255135803) (lf 8255135803))) (node (node (lf 7822230220957885309074) (lf 107215269527616) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 91882494649641645491191848) (lf 954868681635692608) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12913288357382309134366) (lf 5682236760618164142088) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3162383) (lf 6493947549655459119124) (lf 3162383) (lf 3162383))) (node (node (lf 12684861595) (lf 711652311524687896) (lf 12684861595) (lf 12684861595)) (node (lf 8120639529) (lf 98415418212360) (lf 8120639529) (lf 8120639529)) (node (lf 16712016101) (lf 846751503045066760) (lf 16712016101) (lf 16712016101)) (node (lf 3211591) (lf 846761396367867930) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 1026927927625547800) (lf 1071960072789655594) (lf 1204363)) (node (lf 22542605918217) (lf 774704905331245084) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325179) (lf 792718200235491354) (lf 17114325179) (lf 17114325179)) (node (lf 1859795) (lf 792710506539778060) (lf 1859795) (lf 1859795))) (node (node (lf 94568470126730) (lf 963877534184423468) (lf 129750962896984) (lf 94568470126730)) (node (lf 130304007577741) (lf 8412670153098246389800) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 98418102894640) (lf 1744981) (lf 1744981)) (node (lf 68727329366077) (lf 8781388847497343172622) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642887) (lf 117657073221718) (lf 14429642887) (lf 14429642887)) (node (lf 1482931) (lf 963886876006727764) (lf 1482931) (lf 1482931)) (node (lf 7315693605) (lf 6936642379230459625480) (lf 7315693605) (lf 7315693605)) (node (lf 3326235) (lf 846758097832984596) (lf 3326235) (lf 3326235))) (node (node (lf 104464276209814) (lf 7822194189957278826520) (lf 104464276209814) (lf 104464276209814)) (node (lf 138001394393243) (lf 806229005090111500) (lf 138001394393243) (lf 138001394393243)) (node (lf 1941613) (lf 1071931485487611912) (lf 1941613) (lf 1941613)) (node (lf 3490139) (lf 846761400931418138) (lf 3490139) (lf 3490139)))) (node (node (node (lf 303109) (lf 878307490923020316) (lf 846773492874969136) (lf 303109)) (node (lf 128104984289447) (lf 9150449837458353291292) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115624272048) (lf 1112516662316040228) (lf 106115624272048) (lf 106115624272048)) (node (lf 16712114389) (lf 8781541968785162420236) (lf 16712114389) (lf 16712114389))) (node (node (lf 3288440841) (lf 1035935128356700206) (lf 3288440841) (lf 3288440841)) (node (lf 61027123585067) (lf 9371756731943835041836) (lf 61027123585067) (lf 61027123585067)) (node (lf 135254360342678) (lf 1071965570347876403) (lf 135254360342678) (lf 135254360342678)) (node (lf 140204511772910) (lf 8707655914397899292686) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1269787) (lf 126456924340326) (lf 1269787) (lf 1269787)) (node (lf 134702322458773) (lf 1144039658134306916) (lf 134702322458773) (lf 134702322458773)) (node (lf 61029942616163) (lf 8707556831907562078216) (lf 61029942616163) (lf 61029942616163)) (node (lf 3244331) (lf 846758099712180244) (lf 3244331) (lf 3244331))) (node (node (lf 15235063971) (lf 7896071238244798824472) (lf 15235063971) (lf 15235063971)) (node (lf 35738221977645) (lf 76973800669196) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307833233580) (lf 639588119208902668) (lf 130307833233580) (lf 130307833233580)) (node (lf 3211625) (lf 90165859401764) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208302727) (lf 837756401438113822) (lf 1044931877553291312) (lf 11208302727)) (node (lf 32438747504683) (lf 7822194193255813709854) (lf 32438747504683) (lf 32438747504683)) (node (lf 1035945575395639430) (lf 6308651050) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528306077785) (lf 1071933685718958092) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 46732801155093) (lf 1026922978950807610) (lf 46732801155093) (lf 46732801155093)) (node (lf 1071961176731410574) (lf 864786793483468846) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1794203) (lf 135805524770924) (lf 1794203) (lf 1794203)) (node (lf 3227907) (lf 78071634526222) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 5829873772398985314328) (lf 1286173) (lf 1286173)) (node (lf 1466535) (lf 1112467182413004808) (lf 1466535) (lf 1466535)) (node (lf 66527500755045) (lf 74772696612872) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391803) (lf 81372451160084) (lf 3391803) (lf 3391803))) (node (node (lf 99517413499043) (lf 8486529178191163850776) (lf 99517413499043) (lf 99517413499043)) (node (lf 139101174472891) (lf 78068748468238) (lf 139101174472891) (lf 139101174472891)) (node (lf 140203773452463) (lf 666609719254876172) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539313) (lf 8781496945983028166692) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 286727) (lf 3309953) (lf 846773490995822634) (lf 286727)) (node (lf 6912598055) (lf 6862945485923151052828) (lf 6912598055) (lf 6912598055)) (node (lf 1564735) (lf 1112479277846396948) (lf 1564735) (lf 1564735)) (node (lf 2023669) (lf 792710503452721164) (lf 2023669) (lf 2023669))) (node (node (lf 221195) (lf 1035935127954047016) (lf 1044938476233752636) (lf 221195)) (node (lf 33538393350157) (lf 6641611585233067819048) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989319) (lf 98418102566960) (lf 6375989319) (lf 6375989319)) (node (lf 16980598971) (lf 8559982882616152113166) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 1135014321366990912) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 9150548936441364922432) (lf 106114751766697) (lf 106114751766697)) (node (lf 15772459235) (lf 6936615357632695353352) (lf 15772459235) (lf 15772459235)) (node (lf 3178773) (lf 693635715065659412) (lf 3178773) (lf 3178773))) (node (node (lf 846763051944411276) (lf 7084306412609045069848) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711622837) (lf 1044933528968298504) (lf 16711622837) (lf 16711622837)) (node (lf 1117020816129425576) (lf 846751505326768136) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3342663) (lf 7305703371390492999706) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 1116976279800709144) (lf 6308954154) (lf 1597587)) (node (lf 57727112224777) (lf 7822203199355556839452) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581121) (lf 1112516661644951578) (lf 1581121) (lf 1581121)) (node (lf 2007157) (lf 792710508821479436) (lf 2007157) (lf 2007157))) (node (node (lf 81605370723245044522893318) (lf 107213927350316) (lf 129750962896990) (lf 81605370723245044522893318)) (node (lf 130304812884109) (lf 8486529186987256873000) (lf 130304812884109) (lf 130304812884109)) (node (lf 7852433429) (lf 1044938474622779443) (lf 7852433429) (lf 7852433429)) (node (lf 16980598973) (lf 891790796242894862) (lf 16980598973) (lf 16980598973))) (node (node (lf 1677893641) (lf 1135024766928781398) (lf 1677893641) (lf 1677893641)) (node (lf 1482805) (lf 9372081013107238862932) (lf 1482805) (lf 1482805)) (node (lf 130307497681061) (lf 8559955857719852957704) (lf 130307497681061) (lf 130307497681061)) (node (lf 3277089) (lf 1044916484390076436) (lf 3277089) (lf 3277089))) (node (node (lf 253981) (lf 9297933715856727310360) (lf 253981) (lf 253981)) (node (lf 1126004372998078618) (lf 98415686270988) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68726792429613) (lf 1044909888931430408) (lf 68726792429613) (lf 68726792429613)) (node (lf 3277151) (lf 1062934181703254042) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000375941) (lf 1035935127148740636) (lf 8781496952580097933360) (lf 10000375941)) (node (lf 101716168319113) (lf 9150611967044938924060) (lf 101716168319113) (lf 101716168319113)) (node (lf 1859779) (lf 1071955128611618852) (lf 1859779) (lf 1859779)) (node (lf 16443547861) (lf 1062926485121859596) (lf 16443547861) (lf 16443547861))) (node (node (lf 1543675923) (lf 1144021519413788718) (lf 1543675923) (lf 1543675923)) (node (lf 91277957943850287122169870) (lf 9298023798844391161900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106603545) (lf 135805524607064) (lf 48934106603545) (lf 48934106603545)) (node (lf 70927023841401) (lf 846754801177296910) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 85232590957989897477251082) (lf 1144040762276560998) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9002839869819446395028) (lf 1144050653250650224) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 61029808136231) (lf 6493992579054663139336) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359023) (lf 8781496937186935144468) (lf 3359023) (lf 3359023))) (node (node (lf 55528088969251) (lf 9371810764144247308312) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723839311917) (lf 1062947927746248716) (lf 68723839311917) (lf 68723839311917)) (node (lf 1957999) (lf 639588121490604044) (lf 1957999) (lf 1957999)) (node (lf 3260781) (lf 90168543756324) (lf 3260781) (lf 3260781)))) (node (node (node (lf 13355835527) (lf 1026907585788018718) (lf 8781695110963702595632) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 8412526032412612132894) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15570878600) (lf 127555362160682) (lf 15570878600) (lf 15570878600)) (node (lf 113643491687329514818043960) (lf 6493920524759159963662) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 83418980840616371656237074) (lf 107214866874426) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3288719405) (lf 9297996781644673400884) (lf 3288719405) (lf 3288719405)) (node (lf 2072795) (lf 6051162634893771505672) (lf 2072795) (lf 2072795)) (node (lf 3547567) (lf 78073916227598) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 7084252369413516525592) (lf 15944730714125) (lf 15944730714125)) (node (lf 2023615) (lf 738665109102297096) (lf 2023615) (lf 2023615)) (node (lf 66527500754985) (lf 1071931485487185928) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277117) (lf 8781713109969049321492) (lf 3277117) (lf 3277117))) (node (node (lf 125905692598437) (lf 1035911484695953432) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399599773) (lf 846754799298174990) (lf 103916399599773) (lf 103916399599773)) (node (lf 139654017630382) (lf 693631314334793740) (lf 139654017630382) (lf 139654017630382)) (node (lf 3506547) (lf 8707755005684329529380) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1138821) (lf 774702708119928856) (lf 1044931877552914474) (lf 1138821)) (node (lf 15503532199) (lf 756690506821730332) (lf 15503532199) (lf 15503532199)) (node (lf 4228341791) (lf 846775146168942612) (lf 4228341791) (lf 4228341791)) (node (lf 2007219) (lf 76972122521612) (lf 2007219) (lf 2007219))) (node (node (lf 1269899) (lf 1116999921246863400) (lf 1062958370959065158) (lf 1269899)) (node (lf 59927477723173) (lf 810740299420041256) (lf 59927477723173) (lf 59927477723173)) (node (lf 6375989263) (lf 1044931877552939056) (lf 6375989263) (lf 6375989263)) (node (lf 16846250171) (lf 738668407033200654) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893331) (lf 1026937276360065108) (lf 10268893331) (lf 10268893331)) (node (lf 105564995961004) (lf 1035933474928508992) (lf 105564995961004) (lf 105564995961004)) (node (lf 15772442787) (lf 8559928836122088685576) (lf 15772442787) (lf 15772442787)) (node (lf 3293461) (lf 7305649324896429572116) (lf 3293461) (lf 3293461))) (node (node (lf 6375596059) (lf 756688307798474776) (lf 6375596059) (lf 6375596059)) (node (lf 12416524441) (lf 1071931485487259656) (lf 12416524441) (lf 12416524441)) (node (lf 8255299691) (lf 8781541966586139164680) (lf 8255299691) (lf 8255299691)) (node (lf 3260747) (lf 8707655920994969059354) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409359877) (lf 711654512359882780) (lf 8590655530) (lf 1409359877)) (node (lf 89464347790445215167578120) (lf 9150395794262824747036) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 8657575985) (lf 792723697793630244) (lf 8657575985) (lf 8657575985)) (node (lf 8121131061) (lf 8560136003903971360780) (lf 8121131061) (lf 8121131061))) (node (node (lf 95668115988618) (lf 1135014320024813612) (lf 1071986462277091436) (lf 95668115988618)) (node (lf 1062952877965025420) (lf 9150620980841263448104) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1761367) (lf 1071960072789655603) (lf 1761367) (lf 1761367)) (node (lf 16980484285) (lf 1062927584633110542) (lf 16980484285) (lf 16980484285))) (node (node (lf 84122774184073) (lf 125357412712548) (lf 84122774184073) (lf 84122774184073)) (node (lf 93091568025198314593337364) (lf 9150621006130030886998) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134706081079461) (lf 6051225685288554807304) (lf 134706081079461) (lf 134706081079461)) (node (lf 3260709) (lf 6936768486617095995412) (lf 3260709) (lf 3260709))) (node (node (lf 237593) (lf 8412526029114077249560) (lf 237593) (lf 237593)) (node (lf 35738222026781) (lf 846775145632071692) (lf 35738222026781) (lf 35738222026781)) (node (lf 110016824881924623630434348) (lf 5460875833932270125068) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3514795) (lf 84670986043418) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 1116999920441557020) (lf 8560181059691454447664) (lf 1105927)) (node (lf 128105521225897) (lf 1134992876326748188) (lf 128105521225897) (lf 128105521225897)) (node (lf 178127595274244) (lf 103358119960618) (lf 178127595274244) (lf 178127595274244)) (node (lf 1040503) (lf 1062926485121908748) (lf 1040503) (lf 1040503))) (node (node (lf 14161191059) (lf 1026927929504596020) (lf 14161191059) (lf 14161191059)) (node (lf 105015240155279) (lf 9150548925446248644652) (lf 105015240155279) (lf 105015240155279)) (node (lf 1549304248486510616) (lf 135805524607070) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 70927023808577) (lf 8781496933888400261134) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 102815008792731) (lf 138551552344176) (lf 102815008792731) (lf 102815008792731)) (node (lf 417831) (lf 135805256138803) (lf 417831) (lf 417831)) (node (lf 131407143526599) (lf 738665111987978248) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178801) (lf 8781541973183208931348) (lf 3178801) (lf 3178801))) (node (node (lf 55528894341157) (lf 9150539907251877609496) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570745373) (lf 1112519959240359948) (lf 68723570745373) (lf 68723570745373)) (node (lf 69826438291503) (lf 6493920523659648335884) (lf 69826438291503) (lf 69826438291503)) (node (lf 3211631) (lf 8560081973902582349860) (lf 3211631) (lf 3211631)))) (node (node (node (lf 2751537159) (lf 1116979578335592478) (lf 1071953476928258096) (lf 2751537159)) (node (lf 33538393350187) (lf 8412670147600688250910) (lf 33538393350187) (lf 33538393350187)) (node (lf 745551) (lf 135805524607018) (lf 745551) (lf 745551)) (node (lf 136905708437688) (lf 666610816484802574) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117108257235091) (lf 1135014320964337722) (lf 117108257235091) (lf 117108257235091)) (node (lf 7583703087) (lf 1026919678603984948) (lf 7583703087) (lf 7583703087)) (node (lf 2072733) (lf 7305541231908302716936) (lf 2072733) (lf 2072733)) (node (lf 3260681) (lf 78073916276750) (lf 3260681) (lf 3260681))) (node (node (lf 4093878293) (lf 702645112269930520) (lf 4093878293) (lf 4093878293)) (node (lf 9076653869361316282518) (lf 74770213584904) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 66528037642281) (lf 792708307113869320) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 6936714446720102334490) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 1143997876692451352) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472885) (lf 1044913185855266830) (lf 139101174472885) (lf 139101174472885)) (node (lf 70926084202601) (lf 8781343810401557757964) (lf 70926084202601) (lf 70926084202601)) (node (lf 3449251) (lf 1062939679261392932) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 864774700667502616) (lf 103359999082538) (lf 1138823)) (node (lf 15503581351) (lf 6862963500321660567580) (lf 15503581351) (lf 15503581351)) (node (lf 12953575583) (lf 98416223567892) (lf 12953575583) (lf 12953575583)) (node (lf 2023603) (lf 76974404222988) (lf 2023603) (lf 2023603))) (node (node (lf 95118293049477) (lf 878300894926897196) (lf 8590704728) (lf 95118293049477)) (node (lf 97318390243469) (lf 8412580081105698816040) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 1112518862144634928) (lf 14430150867) (lf 14430150867)) (node (lf 70926889607277) (lf 738668410120208398) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10671546515) (lf 1135023667417153620) (lf 10671546515) (lf 10671546515)) (node (lf 434227) (lf 9298276011418640646208) (lf 434227) (lf 434227)) (node (lf 7315726437) (lf 5682263782215928414216) (lf 7315726437) (lf 7315726437)) (node (lf 3195163) (lf 8707601874500905631764) (lf 3195163) (lf 3195163))) (node (node (lf 87421577519247) (lf 6420241640352802766872) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064422427) (lf 806222408020246540) (lf 33539064422427) (lf 33539064422427)) (node (lf 16846266603) (lf 1062924286098604040) (lf 16846266603) (lf 16846266603)) (node (lf 3227993) (lf 846761398649716762) (lf 3227993) (lf 3227993)))) (node (node (node (lf 2483134469) (lf 783712106397941788) (lf 127551939608618) (lf 2483134469)) (node (lf 97318121824421) (lf 9297996768450533867548) (lf 97318121824421) (lf 97318121824421)) (node (lf 869299194305118384) (lf 891811143516471332) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564533) (lf 891789697939456012) (lf 7852564533) (lf 7852564533))) (node (node (lf 3288457229) (lf 963877534318641198) (lf 3288457229) (lf 3288457229)) (node (lf 26941189349391) (lf 6862999537914772619308) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232775720983) (lf 135802303545404) (lf 52232775720983) (lf 52232775720983)) (node (lf 70927023726687) (lf 7305703364793423233038) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 101165338640532) (lf 1135032463510175844) (lf 101165338640532) (lf 101165338640532)) (node (lf 101716973625493) (lf 1035953266137808996) (lf 101716973625493) (lf 101716973625493)) (node (lf 1099005867797004452) (lf 7305604282303086018568) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3408169) (lf 8560081965106489327636) (lf 3408169) (lf 3408169))) (node (node (lf 1297071879068287000) (lf 8412553050711841521688) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 68723570860085) (lf 98415686647820) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307900350637) (lf 6493893502061884063756) (lf 130307900350637) (lf 130307900350637)) (node (lf 3359079) (lf 1062934183045595162) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4764917767) (lf 1144021518205829148) (lf 1044931877553242160) (lf 4764917767)) (node (lf 8560081976655523119240) (lf 9372080982320913285148) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1468220762757849094) (lf 135802974158890) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 2089207) (lf 8781695091172493295628) (lf 2089207) (lf 2089207))) (node (node (lf 1220629) (lf 1135014320561684532) (lf 1220629) (lf 1220629)) (node (lf 131404458745999) (lf 9371972904725949218860) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376087579) (lf 1112519965414375528) (lf 6376087579) (lf 6376087579)) (node (lf 70926889525313) (lf 8560181040999756775438) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 8043492070650799079562) (lf 1144050654123114616) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515687) (lf 630578722608611336) (lf 1515687) (lf 1515687)) (node (lf 9076870068535266164902) (lf 738665114269679624) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359031) (lf 1071938082557329428) (lf 3359031) (lf 3359031))) (node (node (lf 88255274414894044227608580) (lf 8486466127796380549144) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 95509714830349899516968988) (lf 1112470481350590478) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 110621361578709332299202606) (lf 666609716973174796) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3309935) (lf 846766895805202468) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10268778631) (lf 1144001176099864606) (lf 103360401965116) (lf 10268778631)) (node (lf 24741897609229) (lf 9150611968144450551838) (lf 24741897609229) (lf 24741897609229)) (node (lf 1925315) (lf 8590352426) (lf 1925315) (lf 1925315)) (node (lf 8523849851) (lf 666610818766503950) (lf 8523849851) (lf 8523849851))) (node (node (lf 117110136316053) (lf 1026926277485690944) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362477609) (lf 1035930176393625658) (lf 4362477609) (lf 4362477609)) (node (lf 69825364418591) (lf 8707493781512778776584) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244301) (lf 8781713106670514438158) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186389) (lf 6641539518842936737816) (lf 103914386186389) (lf 103914386186389)) (node (lf 3825639449) (lf 806241099449761800) (lf 3825639449) (lf 3825639449)) (node (lf 15638257893) (lf 8781442887394336833544) (lf 15638257893) (lf 15638257893)) (node (lf 3260741) (lf 8560027925209495666714) (lf 3260741) (lf 3260741))) (node (node (lf 8412490009117514285188) (lf 6198817663272125448220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103915996946589) (lf 1062947927880466446) (lf 103915996946589) (lf 103915996946589)) (node (lf 62129722695729) (lf 6936714439023520940044) (lf 62129722695729) (lf 62129722695729)) (node (lf 3219847) (lf 1062939679261442084) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 8781713118765142343716) (lf 155653)) (node (lf 2751782947) (lf 9150296715071022415900) (lf 2751782947) (lf 2751782947)) (node (lf 9298023808194401632412) (lf 98415821193230) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 958515) (lf 8707601870102859120652) (lf 958515) (lf 958515))) (node (node (lf 756688309476966532) (lf 1026913083346157608) (lf 1062952873400975420) (lf 756688309476966532)) (node (lf 33538393350181) (lf 8412490009113151242280) (lf 33538393350181) (lf 33538393350181)) (node (lf 893005) (lf 891809487940640816) (lf 893005) (lf 893005)) (node (lf 17114833147) (lf 7305604285601620901902) (lf 17114833147) (lf 17114833147))) (node (node (lf 7822230218758660702340) (lf 1116998270033264704) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318524526761) (lf 9298113881832055013440) (lf 97318524526761) (lf 97318524526761)) (node (lf 6913040483) (lf 6051171642093026263048) (lf 6913040483) (lf 6913040483)) (node (lf 3211535) (lf 6936669407425293664276) (lf 3211535) (lf 3211535))) (node (node (lf 10537312397) (lf 9150296712871999160344) (lf 10537312397) (lf 10537312397)) (node (lf 12953526453) (lf 74774777364488) (lf 12953526453) (lf 12953526453)) (node (lf 136904835899561) (lf 8560136001704948105224) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227975) (lf 84668301262874) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 1035935126880305176) (lf 103362683437098) (lf 1335435)) (node (lf 26940786647049) (lf 9150359765465805717532) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819226783) (lf 806241100657721370) (lf 12819226783) (lf 12819226783)) (node (lf 1859763) (lf 8560081960708442816524) (lf 1859763) (lf 1859763))) (node (node (lf 774704907278172292) (lf 1026915282369413164) (lf 130850474541144) (lf 774704907278172292)) (node (lf 103915460010125) (lf 8412679160297501147176) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973385299) (lf 135801498239024) (lf 5973385299) (lf 5973385299)) (node (lf 14020102025499227619436) (lf 738668412804562958) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1253401) (lf 117660831318102) (lf 1253401) (lf 1253401)) (node (lf 1532083) (lf 9150611997831264501844) (lf 1532083) (lf 1532083)) (node (lf 107598678076773038304280612) (lf 7305577260705321746440) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178785) (lf 891794094777778196) (lf 3178785) (lf 3178785))) (node (node (lf 104464276209806) (lf 7895981166252251250712) (lf 104464276209806) (lf 104464276209806)) (node (lf 855787295844221082) (lf 1112473779751305228) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68727060930661) (lf 74775381393416) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162463) (lf 8560181047596826542106) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9463472261) (lf 954870333855924252) (lf 846773493277622320) (lf 9463472261)) (node (lf 101716705222821) (lf 9298023790048298139676) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115490054320) (lf 1062947929356861476) (lf 106115490054320) (lf 106115490054320)) (node (lf 16712114357) (lf 891789700623810572) (lf 16712114357) (lf 16712114357))) (node (node (lf 401421) (lf 107214061568046) (lf 401421) (lf 401421)) (node (lf 61026049810447) (lf 7084387488397454164012) (lf 61026049810447) (lf 61026049810447)) (node (lf 1108003719927611542) (lf 1112519963132674118) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1148555360443678910) (lf 8781442890692871716878) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 32437673631771) (lf 1117019160754192486) (lf 32437673631771) (lf 32437673631771)) (node (lf 6936804533563976614036) (lf 1117019159479058534) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 61029942616135) (lf 8781343808202534502408) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260715) (lf 846758100114833428) (lf 3260715) (lf 3260715))) (node (node (lf 15235080355) (lf 8412580072309605793816) (lf 15235080355) (lf 15235080355)) (node (lf 35738221977629) (lf 135799082041356) (lf 35738221977629) (lf 35738221977629)) (node (lf 138554371817644) (lf 8559928838321111941132) (lf 138554371817644) (lf 138554371817644)) (node (lf 3309929) (lf 1044925280483098660) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355786375) (lf 864777999202385950) (lf 1062946276331208752) (lf 13355786375)) (node (lf 90067113590792198824411146) (lf 7895981169550786134046) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1908935) (lf 12013256746) (lf 1908935) (lf 1908935)) (node (lf 70926621024345) (lf 5682263785514463297550) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 46732801187861) (lf 1026927929907249210) (lf 46732801187861) (lf 46732801187861)) (node (lf 1071961176664227982) (lf 7084387492795500675124) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698569883) (lf 5239505895649074839560) (lf 14698569883) (lf 14698569883)) (node (lf 3260675) (lf 1044913185855569934) (lf 3260675) (lf 3260675))) (node (node (lf 1946378261) (lf 6198808653873847435288) (lf 1946378261) (lf 1946378261)) (node (lf 1466519) (lf 806225706286743560) (lf 1466519) (lf 1466519)) (node (lf 57731273498665) (lf 74773099266056) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178813) (lf 8707908119275567382548) (lf 3178813) (lf 3178813))) (node (node (lf 125906229436579) (lf 1026904285441196056) (lf 125906229436579) (lf 125906229436579)) (node (lf 103916399665325) (lf 98415820488718) (lf 103916399665325) (lf 103916399665325)) (node (lf 139654017663206) (lf 6051225687487578062860) (lf 139654017663206) (lf 139654017663206)) (node (lf 3359091) (lf 846766898489557028) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286739) (lf 702645114081869848) (lf 891809487940616234) (lf 286739)) (node (lf 11342766243) (lf 7084306414808068325404) (lf 11342766243) (lf 11342766243)) (node (lf 4362592315) (lf 98416223141908) (lf 4362592315) (lf 4362592315)) (node (lf 2056437) (lf 846753699786473484) (lf 2056437) (lf 2056437))) (node (node (lf 352267) (lf 92368305782824) (lf 1062952874743267388) (lf 352267)) (node (lf 59927477755949) (lf 7084333443002902364200) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449731143) (lf 135801497911344) (lf 7449731143) (lf 7449731143)) (node (lf 17114816747) (lf 8707556835206096961550) (lf 17114816747) (lf 17114816747))) (node (node (lf 5838675991) (lf 1144019867797536832) (lf 5838675991) (lf 5838675991)) (node (lf 864788446912544936) (lf 9371909865326282195008) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15369789603) (lf 7305550239107557474312) (lf 15369789603) (lf 15369789603)) (node (lf 3195157) (lf 738671705568083988) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 7822176175558769311768) (lf 1302559) (lf 1302559)) (node (lf 12953526441) (lf 1112516660436992008) (lf 12953526441) (lf 12953526441)) (node (lf 1925227) (lf 891787498916200456) (lf 1925227) (lf 1925227)) (node (lf 3162443) (lf 792718202718519322) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597603) (lf 1116999920173121560) (lf 127550328864810) (lf 1597603)) (node (lf 57727649128457) (lf 9150368772665060474908) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362575921) (lf 1071941381091909658) (lf 4362575921) (lf 4362575921)) (node (lf 8389599349) (lf 7305757406889440149516) (lf 8389599349) (lf 8389599349))) (node (node (lf 96217938911367) (lf 1116987274916986924) (lf 130850474541150) (lf 96217938911367)) (node (lf 846773498580074636) (lf 1026913081534218280) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916693) (lf 1044938479656304700) (lf 14295916693) (lf 14295916693)) (node (lf 16980549869) (lf 78071231496206) (lf 16980549869) (lf 16980549869))) (node (node (lf 5972893717) (lf 1144031966183538774) (lf 5972893717) (lf 5972893717)) (node (lf 33538661720085) (lf 1026938370301657174) (lf 33538661720085) (lf 33538661720085)) (node (lf 134706081112293) (lf 8707529810309797806088) (lf 134706081112293) (lf 134706081112293)) (node (lf 3178789) (lf 1062930883167993876) (lf 3178789) (lf 3178789))) (node (node (lf 253977) (lf 783709905562746904) (lf 253977) (lf 253977)) (node (lf 1548349) (lf 135799081615372) (lf 1548349) (lf 1548349)) (node (lf 110016824881924623630630988) (lf 8781713103371979554824) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3293535) (lf 1071941381092212762) (lf 3293535) (lf 3293535)))) (node (node (node (lf 11074117765) (lf 85771236016156) (lf 846773495559323696) (lf 11074117765)) (node (lf 128105521160357) (lf 1035913683719208988) (lf 128105521160357) (lf 128105521160357)) (node (lf 178127595274316) (lf 96760446189610) (lf 178127595274316) (lf 178127595274316)) (node (lf 16443547829) (lf 1071933684510818316) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812111379) (lf 837768496066019380) (lf 1812111379) (lf 1812111379)) (node (lf 91277957943850287122137102) (lf 9371810775139363586092) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 66526426882073) (lf 130849266401331) (lf 66526426882073) (lf 66526426882073)) (node (lf 70927023841393) (lf 846754801579950094) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 85232590957988797898440714) (lf 136348770959472) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9002857884217955877012) (lf 1144052852273938544) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 108203214782563847118798886) (lf 6936714436824497684488) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408175) (lf 846758102396534804) (lf 3408175) (lf 3408175))) (node (node (lf 29140078370853) (lf 7896161310237346398232) (lf 29140078370853) (lf 29140078370853)) (node (lf 33538661785629) (lf 1112518859728715788) (lf 33538661785629) (lf 33538661785629)) (node (lf 69826572574823) (lf 5682263784414951669772) (lf 69826572574823) (lf 69826572574823)) (node (lf 3309933) (lf 7305703376888051138596) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13355901063) (lf 1035914785042776094) (lf 1044931879163985968) (lf 13355901063)) (node (lf 90068884532267569981440010) (lf 8412553054010376405022) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 647245) (lf 127551335628842) (lf 647245) (lf 647245)) (node (lf 136905641238713) (lf 6936642382528994508814) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 83418980840616371656237060) (lf 1116994971498381370) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3288719401) (lf 9371783757939645825076) (lf 3288719401) (lf 3288719401)) (node (lf 1794205) (lf 630578717441228808) (lf 1794205) (lf 1794205)) (node (lf 3383707) (lf 1044913185855619086) (lf 3383707) (lf 3383707))) (node (node (lf 33537051025429) (lf 7895909108658213191704) (lf 33537051025429) (lf 33537051025429)) (node (lf 1368215) (lf 806234502379896840) (lf 1368215) (lf 1368215)) (node (lf 66528037642341) (lf 74775380967432) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309885) (lf 1062930884510711828) (lf 3309885) (lf 3309885))) (node (node (lf 125906229469349) (lf 9150620972045170425880) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100906021037) (lf 891811142040076302) (lf 139100906021037) (lf 139100906021037)) (node (lf 62129856946281) (lf 693631314737446924) (lf 62129856946281) (lf 62129856946281)) (node (lf 3252619) (lf 891802894763343908) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 878297595049787416) (lf 1062946276330831914) (lf 1204357)) (node (lf 11745419427) (lf 9297915703657241051164) (lf 11745419427) (lf 11745419427)) (node (lf 8523341871) (lf 1112492471986126868) (lf 8523341871) (lf 8523341871)) (node (lf 2056439) (lf 1044912086343565324) (lf 2056439) (lf 2056439))) (node (node (lf 1155085) (lf 1135014319756378152) (lf 108860241854534) (lf 1155085)) (node (lf 59926403915789) (lf 8412553059507934543912) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731087) (lf 1044933531652653104) (lf 7449731087) (lf 7449731087)) (node (lf 16846119099) (lf 6493992582353198022670) (lf 16846119099) (lf 16846119099))) (node (node (lf 10671562903) (lf 1035944475614822484) (lf 10671562903) (lf 10671562903)) (node (lf 105564995961000) (lf 1116998268758130752) (lf 105564995961000) (lf 105564995961000)) (node (lf 1876069) (lf 8707502788712033533960) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 738671708655091732) (lf 3326229) (lf 3326229))) (node (node (lf 6375596055) (lf 9150341748868272947224) (lf 6375596055) (lf 6375596055)) (node (lf 16711622825) (lf 1112519958971924488) (lf 16711622825) (lf 16711622825)) (node (lf 7449960491) (lf 891787501600555016) (lf 7449960491) (lf 7449960491)) (node (lf 3293515) (lf 8781442897289941483546) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483101701) (lf 756690508633669660) (lf 129749620604970) (lf 2483101701)) (node (lf 89464347826474012186542088) (lf 9297969746852769595420) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 96718788228421268288241712) (lf 806241101328810020) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8389566549) (lf 8707709956493916209164) (lf 8389566549) (lf 8389566549))) (node (node (lf 783713206178758790) (lf 1144021519279570988) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1062952877763625100) (lf 1116985074618597416) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 52232775721043) (lf 1071960077420576828) (lf 52232775721043) (lf 52232775721043)) (node (lf 1139548161054703804) (lf 1071934784022069262) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 101715094446217) (lf 1117018061242564708) (lf 101715094446217) (lf 101715094446217)) (node (lf 93091568007182266614972436) (lf 9371981935014948159574) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1099008067021611234) (lf 693629112224530440) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3309861) (lf 7305703368091958116372) (lf 3309861) (lf 3309861))) (node (node (lf 4362313753) (lf 810731503327019032) (lf 4362313753) (lf 4362313753)) (node (lf 68723839311931) (lf 1112492471449255948) (lf 68723839311931) (lf 68723839311931)) (node (lf 110016824868412175078228012) (lf 5682236762817187397644) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3375461) (lf 8707908122574102265882) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1006706695) (lf 1134992877333479452) (lf 8707755012281399296048) (lf 1006706695)) (node (lf 128104984289417) (lf 1144000075715706908) (lf 128104984289417) (lf 128104984289417)) (node (lf 1459221260487196676) (lf 103366105989162) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 974951) (lf 1071933684510867468) (lf 974951) (lf 974951))) (node (node (lf 10403111059) (lf 1035935128759353396) (lf 10403111059) (lf 10403111059)) (node (lf 131404458762415) (lf 8486529189186280128556) (lf 131404458762415) (lf 131404458762415)) (node (lf 1549304248486494232) (lf 130849266450483) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 70927023743041) (lf 846754803861651470) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 120407194837147) (lf 139651063988336) (lf 120407194837147) (lf 120407194837147)) (node (lf 93696104730989123072213014) (lf 135805658841139) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9076870068535266394310) (lf 8560027915313891016712) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375413) (lf 891794098670321684) (lf 3375413) (lf 3375413))) (node (node (lf 88253503491431971867082756) (lf 9298113859841822457880) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 95507501207548606221221916) (lf 98415686975500) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 110621361578709332567834702) (lf 6936642381429482881036) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3244399) (lf 8707655926492527198244) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2751668233) (lf 1116999920575774750) (lf 891816086621175868) (lf 2751668233)) (node (lf 26941055131661) (lf 8412679154799943008286) (lf 26941055131661) (lf 26941055131661)) (node (lf 876635) (lf 130849266098218) (lf 876635) (lf 876635)) (node (lf 1121531563521933496) (lf 8559955861018387841038) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 99516339658901) (lf 1144021520219095098) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288703017) (lf 1144013269855240244) (lf 3288703017) (lf 3288703017)) (node (lf 138553096568988) (lf 630578720528236552) (lf 138553096568988) (lf 138553096568988)) (node (lf 3293449) (lf 8707908115977032499214) (lf 3293449) (lf 3293449))) (node (node (lf 4093878285) (lf 9150287705672744402968) (lf 4093878285) (lf 4093878285)) (node (lf 1515577) (lf 98415417835528) (lf 1515577) (lf 1515577)) (node (lf 13282160193960349040680) (lf 792708307516522504) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178821) (lf 7305649328194964455450) (lf 3178821) (lf 3178821))) (node (node (lf 125906229436549) (lf 9298275989428408090648) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557073053) (lf 1044933529370951694) (lf 106115557073053) (lf 106115557073053)) (node (lf 62129856913457) (lf 693631317019148300) (lf 62129856913457) (lf 62129856913457)) (node (lf 3473785) (lf 1071946878650351652) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204359) (lf 878307490654584856) (lf 103360401735722) (lf 1204359)) (node (lf 15503515783) (lf 7084324429206577840156) (lf 15503515783) (lf 15503515783)) (node (lf 17114341567) (lf 1044933529773604884) (lf 17114341567) (lf 17114341567)) (node (lf 2056419) (lf 6936768482219049484300) (lf 2056419) (lf 2056419))) (node (node (lf 774704907278172292) (lf 837764098019508268) (lf 1062977062656868440) (lf 774704907278172292)) (node (lf 130304007577765) (lf 8486367057400671240232) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698602707) (lf 1071953475719815216) (lf 14698602707) (lf 14698602707)) (node (lf 70926889607229) (lf 738668410522861582) (lf 70926889607229) (lf 70926889607229))) (node (node (lf 14429642899) (lf 1144030866671910996) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 9372062987713613070400) (lf 483379) (lf 483379)) (node (lf 59930430971941) (lf 6051198663690790535176) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244315) (lf 8781388850795878055956) (lf 3244315) (lf 3244315))) (node (node (lf 105014032031887) (lf 6641602569237720039448) (lf 105014032031887) (lf 105014032031887)) (node (lf 67624059232299) (lf 1112467182681440268) (lf 67624059232299) (lf 67624059232299)) (node (lf 16040943843) (lf 1071931485487562760) (lf 16040943843) (lf 16040943843)) (node (lf 3277145) (lf 8560136011600552755226) (lf 3277145) (lf 3277145)))) (node (node (node (lf 106501) (lf 878297595318222876) (lf 129750962896938) (lf 106501)) (node (lf 92919941079177) (lf 7822284264148849655836) (lf 92919941079177) (lf 92919941079177)) (node (lf 869299194305118384) (lf 98417297260580) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852433461) (lf 891789698342109196) (lf 7852433461) (lf 7852433461))) (node (node (lf 122889) (lf 1026916381881040942) (lf 122889) (lf 122889)) (node (lf 61026184060971) (lf 7084360466799689891884) (lf 61026184060971) (lf 61026184060971)) (node (lf 48934106488855) (lf 108863664357446) (lf 48934106488855) (lf 48934106488855)) (node (lf 70927023726655) (lf 792711605648752654) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 828746454143238280) (lf 1144039659006836836) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103915996881045) (lf 9150621013826612281444) (lf 103915996881045) (lf 103915996881045)) (node (lf 1099008066820260004) (lf 693629115311538184) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457321) (lf 8707655917696434176020) (lf 3457321) (lf 3457321))) (node (node (lf 1335331) (lf 837753101091291160) (lf 1335331) (lf 1335331)) (node (lf 33539064438813) (lf 135799081992204) (lf 33539064438813) (lf 33539064438813)) (node (lf 139104127639725) (lf 6936615359831718608908) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408231) (lf 792723697592254500) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4765048839) (lf 756691608145297438) (lf 1062946276331159600) (lf 4765048839)) (node (lf 8560118005452542083208) (lf 7084306415907579953182) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1468229558850871302) (lf 5905997866) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 2023655) (lf 1044912087954685964) (lf 2023655) (lf 2023655))) (node (node (lf 29138736029715) (lf 1144021519816441908) (lf 29138736029715) (lf 29138736029715)) (node (lf 855780697969049742) (lf 1035922479812231212) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12765696389844703002650) (lf 1071986461069115443) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 70926621089857) (lf 8707754993589701623822) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 8043618172539944263818) (lf 1144050657881211000) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515671) (lf 1112466082901360648) (lf 1515671) (lf 1515671)) (node (lf 9076870067985174806694) (lf 792708304429465608) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408183) (lf 81372451110932) (lf 3408183) (lf 3408183))) (node (node (lf 95119098552483) (lf 963853890657894424) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557187765) (lf 738668407637180430) (lf 106115557187765) (lf 106115557187765)) (node (lf 110621361574202983892762670) (lf 8559955859918876213260) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3342703) (lf 846766896207855652) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11342520455) (lf 878296496611885096) (lf 1044938474623008828) (lf 11342520455)) (node (lf 59926403964965) (lf 9298185920734395400222) (lf 59926403964965) (lf 59926403964965)) (node (lf 1925339) (lf 16576938026) (lf 1925339) (lf 1925339)) (node (lf 8389615675) (lf 6051225688587089690638) (lf 8389615675) (lf 8389615675))) (node (node (lf 117110136348821) (lf 1026927930309902400) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446953) (lf 1144016568390123578) (lf 62126769446953) (lf 62126769446953)) (node (lf 12913288357382577635406) (lf 8781280757807751200776) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3260685) (lf 1062927585975828494) (lf 3260685) (lf 3260685))) (node (node (lf 10537361557) (lf 6862900447727854010392) (lf 10537361557) (lf 10537361557)) (node (lf 8120639541) (lf 1112485874110955528) (lf 8120639541) (lf 8120639541)) (node (lf 128108608659625) (lf 792708309798223880) (lf 128108608659625) (lf 128108608659625)) (node (lf 3293509) (lf 8707601877799440515098) (lf 3293509) (lf 3293509))) (node (node (lf 8412526037914533249156) (lf 6641539521041959993372) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100905971885) (lf 1112518859862933518) (lf 139100905971885) (lf 139100905971885)) (node (lf 70926084186161) (lf 7305649320498383061004) (lf 70926084186161) (lf 70926084186161)) (node (lf 3391869) (lf 90168544182308) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 286725) (lf 3178881) (lf 1062939680603734052) (lf 286725)) (node (lf 3154452519) (lf 6346436651858344083484) (lf 3154452519) (lf 3154452519)) (node (lf 9298010295745849426076) (lf 806229005626982420) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1007667) (lf 8781388846397831544844) (lf 1007667) (lf 1007667))) (node (node (lf 106507) (lf 1026927928699289640) (lf 103362683715644) (lf 106507)) (node (lf 26941055082509) (lf 8486276985408123666472) (lf 26941055082509) (lf 26941055082509)) (node (lf 630797) (lf 891811144321777712) (lf 630797) (lf 630797)) (node (lf 16980599019) (lf 693632413846421518) (lf 16980599019) (lf 16980599019))) (node (node (lf 7822230220957683957892) (lf 1116999922857476160) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783085) (lf 9371900858127027437632) (lf 106114751783085) (lf 106114751783085)) (node (lf 6778806307) (lf 639585916695986184) (lf 6778806307) (lf 6778806307)) (node (lf 3293455) (lf 8707556838504631844884) (lf 3293455) (lf 3293455))) (node (node (lf 12684861589) (lf 9297870665461944008728) (lf 12684861589) (lf 12684861589)) (node (lf 12416622761) (lf 135798813556744) (lf 12416622761) (lf 12416622761)) (node (lf 15638241449) (lf 8707709954294892953608) (lf 15638241449) (lf 15638241449)) (node (lf 3260743) (lf 1062934181702877210) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 83572212760600) (lf 108857557303338) (lf 1597579)) (node (lf 57727649128485) (lf 9297933718055750565916) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114325167) (lf 98416626171930) (lf 17114325167) (lf 17114325167)) (node (lf 1728691) (lf 8707655913298387664908) (lf 1728691) (lf 1728691))) (node (node (lf 1171471) (lf 1026927928967725100) (lf 127551939608670) (lf 1171471)) (node (lf 130304812884133) (lf 8486466136592473571368) (lf 130304812884133) (lf 130304812884133)) (node (lf 5704933397) (lf 103366106218556) (lf 5704933397) (lf 5704933397)) (node (lf 16980599021) (lf 792711602964348942) (lf 16980599021) (lf 16980599021))) (node (node (lf 1677910037) (lf 1117010364661170262) (lf 1677910037) (lf 1677910037)) (node (lf 1466531) (lf 1135023662652325972) (lf 1466531) (lf 1466531)) (node (lf 130307766132963) (lf 666607517547266056) (lf 130307766132963) (lf 130307766132963)) (node (lf 3211553) (lf 81369766379540) (lf 3211553) (lf 3211553))) (node (node (lf 104464276177038) (lf 8412490000317058220056) (lf 104464276177038) (lf 104464276177038)) (node (lf 1126004373065261234) (lf 806234502648332300) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 62129722662957) (lf 8707908112678497615880) (lf 62129722662957) (lf 62129722662957)) (node (lf 3211615) (lf 84668704292890) (lf 3211615) (lf 3211615)))) (node (node (node (lf 10000343173) (lf 963877533110681628) (lf 8560136023695180660784) (lf 10000343173)) (node (lf 97318121808009) (lf 8412670146501176623132) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630403) (lf 1112518861339328548) (lf 1630403) (lf 1630403)) (node (lf 16980549861) (lf 76972122898444) (lf 16980549861) (lf 16980549861))) (node (node (lf 401417) (lf 1116999921649516590) (lf 401417) (lf 401417)) (node (lf 61027123585039) (lf 9297996777246626889772) (lf 61027123585039) (lf 61027123585039)) (node (lf 135254360244374) (lf 127555362160728) (lf 135254360244374) (lf 135254360244374)) (node (lf 140204511772862) (lf 792711608333107214) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 85231410240267290920763402) (lf 1117019164512288870) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9002857885867424759972) (lf 1144040757645934694) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 61029942616103) (lf 693629117995892744) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309867) (lf 8560136008302017871892) (lf 3309867) (lf 3309867))) (node (node (lf 1017911383462019235) (lf 864774698855563288) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 68723839311925) (lf 1044933529236733964) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135037413930598572) (lf 8707502790911056789516) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3178861) (lf 1062939679261016100) (lf 3178861) (lf 3178861)))) (node (node (node (lf 10134610055) (lf 878307491057238046) (lf 96765613948976) (lf 10134610055)) (node (lf 90068884478223274941366282) (lf 9150359766565317345310) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630345) (lf 16576659498) (lf 1630345) (lf 1630345)) (node (lf 66527500640313) (lf 6051198666989325418510) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83417800140907063963435012) (lf 1035935129162006586) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 8486340042399976734772) (lf 1450033) (lf 1450033)) (node (lf 16846119067) (lf 5460866824533992112136) (lf 16846119067) (lf 16846119067)) (node (lf 3293443) (lf 1062927584633487374) (lf 3293443) (lf 3293443))) (node (node (lf 1946378253) (lf 6346382606463792283672) (lf 1946378253) (lf 1946378253)) (node (lf 1564839) (lf 806229004821676040) (lf 1564839) (lf 1564839)) (node (lf 66528037642343) (lf 1044909887320309768) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195197) (lf 8781695095570539806740) (lf 3195197) (lf 3195197))) (node (node (lf 99517413531813) (lf 9150611964845915668504) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399665309) (lf 792711603165724686) (lf 103916399665309) (lf 103916399665309)) (node (lf 131407344877742) (lf 6493947545257412608012) (lf 131407344877742) (lf 131407344877742)) (node (lf 3391859) (lf 891802892078989348) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 9518673074317735018500) (lf 711652313336627224) (lf 96762929217578) (lf 9518673074317735018500)) (node (lf 11745435815) (lf 8412471988117571960860) (lf 11745435815) (lf 11745435815)) (node (lf 4362592287) (lf 792714901700608020) (lf 4362592287) (lf 4362592287)) (node (lf 2007267) (lf 891789696731267084) (lf 2007267) (lf 2007267))) (node (node (lf 1155211) (lf 107213658914856) (lf 1071960073998024764) (lf 1155211)) (node (lf 59926672416781) (lf 783718701655769128) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302181903) (lf 96763331895344) (lf 5302181903) (lf 5302181903)) (node (lf 17114816731) (lf 8781343811501069385742) (lf 17114816731) (lf 17114816731))) (node (node (lf 5838725143) (lf 1144021520621748288) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912544936) (lf 8486529200181396406336) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15772475619) (lf 639585919782993928) (lf 15772475619) (lf 15772475619)) (node (lf 3227925) (lf 6493992585651732906004) (lf 3227925) (lf 3227925))) (node (node (lf 2080595983) (lf 8412471985918548705304) (lf 2080595983) (lf 2080595983)) (node (lf 12953526425) (lf 1062947927477813256) (lf 12953526425) (lf 12953526425)) (node (lf 7449976939) (lf 891787499318853640) (lf 7449976939) (lf 7449976939)) (node (lf 3195211) (lf 792718203121172506) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 1135014318682636312) (lf 129749620555818) (lf 7158066364012550996100)) (node (lf 89462576903014139050622984) (lf 6862999529118679597084) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 70922862567473) (lf 90163376373796) (lf 70922862567473) (lf 70922862567473)) (node (lf 8121131109) (lf 846753701665669132) (lf 8121131109) (lf 8121131109))) (node (node (lf 86871016292486) (lf 1116999921515298860) (lf 8781713156148537688168) (lf 86871016292486)) (node (lf 1062952877965025444) (lf 9150611973642008690728) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16443416725) (lf 1112516663926652988) (lf 16443416725) (lf 16443416725)) (node (lf 139104664527037) (lf 78071634149390) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 48929945329673) (lf 1035953271707844708) (lf 48929945329673) (lf 48929945329673)) (node (lf 64325524299813) (lf 9150611998930776129622) (lf 64325524299813) (lf 64325524299813)) (node (lf 130307766132901) (lf 8781316786604770230280) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195173) (lf 1071938082556952596) (lf 3195173) (lf 3195173))) (node (node (lf 4362330137) (lf 7084360455804573614104) (lf 4362330137) (lf 4362330137)) (node (lf 35738222026805) (lf 806241099718197260) (lf 35738222026805) (lf 35738222026805)) (node (lf 110016824881924623630630956) (lf 1062924287440945160) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3318163) (lf 1062934181703303194) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 107212853608476) (lf 891809489148756016) (lf 11074183301)) (node (lf 128104447385737) (lf 9150620974244193681436) (lf 128104447385737) (lf 128104447385737)) (node (lf 178126521466884) (lf 98418102239274) (lf 178126521466884) (lf 178126521466884)) (node (lf 16443416757) (lf 76974404599820) (lf 16443416757) (lf 16443416757))) (node (node (lf 10134659219) (lf 878307492533633076) (lf 10134659219) (lf 10134659219)) (node (lf 97318524477583) (lf 7896161321232462676012) (lf 97318524477583) (lf 97318524477583)) (node (lf 66526426865689) (lf 130853897093208) (lf 66526426865689) (lf 66526426865689)) (node (lf 70927023841345) (lf 8560136005003482988558) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 85232590957989897410068490) (lf 136352529055856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 466995) (lf 9372081032898448162936) (lf 466995) (lf 466995)) (node (lf 131407277777123) (lf 7305649318299359805448) (lf 131407277777123) (lf 131407277777123)) (node (lf 3440943) (lf 891794095985967124) (lf 3440943) (lf 3440943))) (node (node (lf 55528357437477) (lf 8412670144302153367576) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570810925) (lf 1071933684510515212) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129856897071) (lf 6051198665889813790732) (lf 62129856897071) (lf 62129856897071)) (node (lf 3342701) (lf 792723700276658212) (lf 3342701) (lf 3342701)))) (node (node (node (lf 7305658333200028598407) (lf 86870747643934) (lf 8781713125362212110384) (lf 7305658333200028598407)) (node (lf 1417261) (lf 8412580075608140677150) (lf 1417261) (lf 1417261)) (node (lf 745549) (lf 135805256138794) (lf 745549) (lf 745549)) (node (lf 136905708437736) (lf 7305577264003856629774) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 86321931657363) (lf 1116999922454822970) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695688745) (lf 7822284277342989189172) (lf 62125695688745) (lf 62125695688745)) (node (lf 2072789) (lf 6493884492663606050824) (lf 2072789) (lf 2072789)) (node (lf 3178761) (lf 1062927584633536526) (lf 3178761) (lf 3178761))) (node (node (lf 33537051025421) (lf 8412417942723020161048) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023591) (lf 738665113665699848) (lf 2023591) (lf 2023591)) (node (lf 62129454227497) (lf 6936768480020026228744) (lf 62129454227497) (lf 62129454227497)) (node (lf 3350935) (lf 1071938083765469204) (lf 3350935) (lf 3350935))) (node (node (lf 125905424130181) (lf 1116976278525575192) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115557138605) (lf 98415820865550) (lf 106115557138605) (lf 106115557138605)) (node (lf 70926084202605) (lf 8559982881516640485388) (lf 70926084202605) (lf 70926084202605)) (node (lf 3375481) (lf 90166262431780) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 878300893584719896) (lf 96765613572138) (lf 1335429)) (node (lf 15503515811) (lf 6420241642551826022428) (lf 15503515811) (lf 15503515811)) (node (lf 12953575611) (lf 891811142442729492) (lf 12953575611) (lf 12953575611)) (node (lf 2023651) (lf 1062926485121482764) (lf 2023651) (lf 2023651))) (node (node (lf 3020136461) (lf 1144021519011135528) (lf 129749620605016) (lf 3020136461)) (node (lf 59927477723149) (lf 8486340035802906968104) (lf 59927477723149) (lf 59927477723149)) (node (lf 5839167571) (lf 1112516663121346608) (lf 5839167571) (lf 5839167571)) (node (lf 9372081034554964132026) (lf 6936714440123032567822) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10268893319) (lf 116561319690324) (lf 10268893319) (lf 10268893319)) (node (lf 105564995944616) (lf 1135012667536048192) (lf 105564995944616) (lf 105564995944616)) (node (lf 7315693667) (lf 8781289765007005958152) (lf 7315693667) (lf 7315693667)) (node (lf 3227927) (lf 738671709057744916) (lf 3227927) (lf 3227927))) (node (node (lf 6375596047) (lf 9297915701458217795608) (lf 6375596047) (lf 6375596047)) (node (lf 16711622809) (lf 98415418540040) (lf 16711622809) (lf 16711622809)) (node (lf 16040960235) (lf 74773099642888) (lf 16040960235) (lf 16040960235)) (node (lf 3342667) (lf 792718205402873882) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73733) (lf 878294296783290396) (lf 8590704682) (lf 73733)) (node (lf 89464347826477860678582280) (lf 7084387479601361141788) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115691421873) (lf 846766893926080548) (lf 106115691421873) (lf 106115691421873)) (node (lf 8389566517) (lf 8781496932788888633356) (lf 8389566517) (lf 8389566517))) (node (node (lf 1006739465) (lf 878307492130979886) (lf 1006739465) (lf 1006739465)) (node (lf 8707709976289488437388) (lf 1134999473396514856) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106587207) (lf 1112519962461585468) (lf 48934106587207) (lf 48934106587207)) (node (lf 2089087) (lf 78073915850766) (lf 2089087) (lf 2089087))) (node (node (lf 828746454143238280) (lf 1117018065000661092) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916265447589) (lf 1117010363386036310) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003074085041039229092) (lf 6493947543058389352456) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326245) (lf 792714904183635988) (lf 3326245) (lf 3326245))) (node (node (lf 532509) (lf 9371756720948718764056) (lf 532509) (lf 532509)) (node (lf 33539064504365) (lf 891811141905858572) (lf 33539064504365) (lf 33539064504365)) (node (lf 110016824881924623227781164) (lf 6051171644292049518604) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3391845) (lf 1044919784536080410) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4764803079) (lf 1135014318951071772) (lf 891809491833110576) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 9298275991627431346204) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630279) (lf 108856349188138) (lf 1630279) (lf 1630279)) (node (lf 974935) (lf 76974404648972) (lf 974935) (lf 974935))) (node (node (lf 14161240211) (lf 107214464221236) (lf 14161240211) (lf 14161240211)) (node (lf 131403519221903) (lf 1026915280557473836) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794139) (lf 1062977067421630568) (lf 1794139) (lf 1794139)) (node (lf 70926889590897) (lf 891790797451083790) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 102815008776339) (lf 1135043454868357240) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515699) (lf 630578718045208584) (lf 1515699) (lf 1515699)) (node (lf 9076870068535266394278) (lf 8707601867903835865096) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391797) (lf 1044916484390453268) (lf 3391797) (lf 3391797))) (node (node (lf 88255274378863047984037892) (lf 9371900836136794882072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 95509714830349899919622172) (lf 135799082319884) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 110620845065368920025317422) (lf 7305577262904345001996) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3260783) (lf 792723702961012772) (lf 3260783) (lf 3260783)))) (node (node (node (lf 9740061028098481635332) (lf 1134993976845107230) (lf 8707755018878469062716) (lf 9740061028098481635332)) (node (lf 59926672416811) (lf 9371909846634584522782) (lf 59926672416811) (lf 59926672416811)) (node (lf 12175328519692063703050) (lf 130853897093162) (lf 12175328519692063703050) (lf 12175328519692063703050)) (node (lf 136905708339384) (lf 8707529813608332689422) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 99516071190661) (lf 954870336271843392) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362477613) (lf 9298023806540972556346) (lf 4362477613) (lf 4362477613)) (node (lf 69825364451415) (lf 630578720930889736) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326217) (lf 8781695092272004923406) (lf 3326217) (lf 3326217))) (node (node (lf 33537050976269) (lf 9371648634557661675544) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543157) (lf 135798813179912) (lf 4362543157) (lf 4362543157)) (node (lf 13282196226605860028456) (lf 8560081958509419560968) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3195205) (lf 738675007189975066) (lf 3195205) (lf 3195205))) (node (node (lf 6641602578041397330052) (lf 9372062965723380514840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472877) (lf 1044913186862333966) (lf 139101174472877) (lf 139101174472877)) (node (lf 70926084202545) (lf 738667307521572876) (lf 70926084202545) (lf 70926084202545)) (node (lf 3539321) (lf 90168544133156) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335431) (lf 954870333587488792) (lf 1044938474622779434) (lf 1335431)) (node (lf 8486285992611741450374) (lf 7822194192156302082076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819325103) (lf 1062947928283119636) (lf 12819325103) (lf 12819325103)) (node (lf 2056403) (lf 7305703363693911605260) (lf 2056403) (lf 2056403))) (node (node (lf 85771370446980) (lf 864785695783780396) (lf 1071984262045827160) (lf 85771370446980)) (node (lf 103915728511117) (lf 864783494948585512) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134419) (lf 1071955129416925232) (lf 14430134419) (lf 14430134419)) (node (lf 68727732019261) (lf 8560027918612425900046) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10671546503) (lf 1026938372113596502) (lf 10671546503) (lf 10671546503)) (node (lf 417827) (lf 9372081002112122585152) (lf 417827) (lf 417827)) (node (lf 7047258149) (lf 666607514460258312) (lf 7047258149) (lf 7047258149)) (node (lf 3277083) (lf 738671711339446292) (lf 3277083) (lf 3277083))) (node (node (lf 855771350710796430) (lf 6862963498122637312024) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94905178124558541550665770) (lf 806225706555179020) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16846282987) (lf 74775381344264) (lf 16846282987) (lf 16846282987)) (node (lf 3342681) (lf 8707709964190497603610) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483200005) (lf 837755301926486044) (lf 130850474541098) (lf 2483200005)) (node (lf 128104447402149) (lf 7896071240443822080028) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115624304824) (lf 98417297309732) (lf 106115624304824) (lf 106115624304824)) (node (lf 16980582645) (lf 8560181039900245147660) (lf 16980582645) (lf 16980582645))) (node (node (lf 401423) (lf 1026927929101942830) (lf 401423) (lf 401423)) (node (lf 61026184060943) (lf 810742498443296812) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232641372183) (lf 108863664406598) (lf 52232641372183) (lf 52232641372183)) (node (lf 115457138711704186634747966) (lf 792711606051405838) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 101165338640520) (lf 1144039662764933220) (lf 101165338640520) (lf 101165338640520)) (node (lf 134702859460773) (lf 1117018059967430756) (lf 134702859460773) (lf 134702859460773)) (node (lf 1099008067021611172) (lf 693629115714191368) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3162411) (lf 8781442893991406600212) (lf 3162411) (lf 3162411))) (node (node (lf 2885984291) (lf 9371783742546483036184) (lf 2885984291) (lf 2885984291)) (node (lf 68723570860077) (lf 76972122595340) (lf 68723570860077) (lf 68723570860077)) (node (lf 139104127590573) (lf 7305550241306580729868) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424615) (lf 846766893926006820) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9597689991) (lf 774706006654812190) (lf 1071953475720118320) (lf 9597689991)) (node (lf 8560118009301034123400) (lf 8412471989217083588638) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15503909063) (lf 12013207594) (lf 15503909063) (lf 15503909063)) (node (lf 2023639) (lf 8781713105571002810380) (lf 2023639) (lf 2023639))) (node (node (lf 29139004497941) (lf 864793392365174842) (lf 29139004497941) (lf 29139004497941)) (node (lf 1071961176731410598) (lf 9150620983040286703660) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1794259) (lf 1071986465699643500) (lf 1794259) (lf 1794259)) (node (lf 14167680482238152966208) (lf 8781541969884674048014) (lf 14167680482238152966208) (lf 14167680482238152966208))) (node (node (lf 8043618171440365453450) (lf 1144052853146370172) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2023609) (lf 639585917299965960) (lf 2023609) (lf 2023609)) (node (lf 1908841) (lf 846751500763217928) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 1062930883168419860) (lf 3424567) (lf 3424567))) (node (node (lf 99517145063587) (lf 9150548914451132366872) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557187757) (lf 806234502782550030) (lf 106115557187757) (lf 106115557187757)) (node (lf 131407411994799) (lf 8707529812508821061644) (lf 131407411994799) (lf 131407411994799)) (node (lf 3457393) (lf 8560136017098110894116) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10268778629) (lf 878300894658461736) (lf 1062952873400926268) (lf 10268778629)) (node (lf 33538124898317) (lf 1116979577060458526) (lf 33538124898317) (lf 33538124898317)) (node (lf 1794187) (lf 846773490995847216) (lf 1794187) (lf 1794187)) (node (lf 8523833451) (lf 693632410759413774) (lf 8523833451) (lf 8523833451))) (node (node (lf 6641530511650192507012) (lf 1035935129564659776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7583703081) (lf 9372062984415078187066) (lf 7583703081) (lf 7583703081)) (node (lf 12913148743045081579550) (lf 630578723212591112) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293453) (lf 1071934785230585870) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186381) (lf 7822131139562495524888) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543145) (lf 846751500763291656) (lf 4362543145) (lf 4362543145)) (node (lf 16712016103) (lf 7305757404690416893960) (lf 16712016103) (lf 16712016103)) (node (lf 3342661) (lf 738675009874329626) (lf 3342661) (lf 3342661))) (node (node (lf 8412526040113556504708) (lf 6862900449926877265948) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100905971869) (lf 1071934784022142990) (lf 139100905971869) (lf 139100905971869)) (node (lf 70926084153393) (lf 738667310608580620) (lf 70926084153393) (lf 70926084153393)) (node (lf 3416479) (lf 8707908128071660404772) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155655) (lf 3211649) (lf 1071946879858491428) (lf 155655)) (node (lf 6912548903) (lf 6420223628153316507676) (lf 6912548903) (lf 6912548903)) (node (lf 9298023808193998979228) (lf 806234503185203220) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 111830139851395718072385586) (lf 738667313292935180) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122891) (lf 1035920282600914984) (lf 8707908141265799938108) (lf 122891)) (node (lf 59926672416805) (lf 774711502401011752) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315496973) (lf 96762929242160) (lf 7315496973) (lf 7315496973)) (node (lf 16980599003) (lf 693632414249074702) (lf 16980599003) (lf 16980599003))) (node (node (lf 7822230220957885309060) (lf 1135012668542779456) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783081) (lf 963875880890449984) (lf 106114751783081) (lf 106114751783081)) (node (lf 15504023779) (lf 6493893499862860808200) (lf 15504023779) (lf 15504023779)) (node (lf 3326223) (lf 8781343814799604269076) (lf 3326223) (lf 3326223))) (node (node (lf 12684861581) (lf 6641584554839210524696) (lf 12684861581) (lf 12684861581)) (node (lf 12416622745) (lf 135798813605896) (lf 12416622745) (lf 12416622745)) (node (lf 16712016041) (lf 8781496930589865377800) (lf 16712016041) (lf 16712016041)) (node (lf 3293511) (lf 6936768489915630878746) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 107212585173016) (lf 1044943972181000234) (lf 1335443)) (node (lf 31338833158153) (lf 9371720694350722990108) (lf 31338833158153) (lf 31338833158153)) (node (lf 17114325151) (lf 135800021516314) (lf 17114325151) (lf 17114325151)) (node (lf 9224480056518695862450) (lf 8781442889593360089100) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3154370575) (lf 94567329038380) (lf 1071986461069115486) (lf 3154370575)) (node (lf 130303739076749) (lf 9150548923247225389096) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973385237) (lf 135802303217724) (lf 5973385237) (lf 5973385237)) (node (lf 139105067180221) (lf 846754799298101262) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 48929945346057) (lf 1117010368419266646) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466515) (lf 1144030862041284692) (lf 1466515) (lf 1466515)) (node (lf 128108474425509) (lf 666607517949919240) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244321) (lf 81370169032724) (lf 3244321) (lf 3244321))) (node (node (lf 2080612377) (lf 9150359763266782461976) (lf 2080612377) (lf 2080612377)) (node (lf 1126003273486450842) (lf 1112479277309526028) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68727060930605) (lf 8781695088973470040072) (lf 68727060930605) (lf 68727060930605)) (node (lf 3244383) (lf 1044919782925336602) (lf 3244383) (lf 3244383)))) (node (node (node (lf 11074084997) (lf 1026906486276390940) (lf 8707709976285125509168) (lf 11074084997)) (node (lf 128104984289445) (lf 9371909845535072895004) (lf 128104984289445) (lf 128104984289445)) (node (lf 1728707) (lf 1071946878650048548) (lf 1728707) (lf 1728707)) (node (lf 16980549813) (lf 1044912086343942156) (lf 16980549813) (lf 16980549813))) (node (node (lf 1204243) (lf 1135014320159031342) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122169894) (lf 8412580083304722071596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 66526426882133) (lf 129754385449048) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204243271870) (lf 7305757407988951777294) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 85232590831888008332066826) (lf 1135033563021803622) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9002857885867424759956) (lf 1135043453861691504) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 61029808365639) (lf 738665108498317320) (lf 61029808365639) (lf 61029808365639)) (node (lf 3326251) (lf 8707709960891962720276) (lf 3326251) (lf 3326251))) (node (node (lf 1351717) (lf 9298023787849274884120) (lf 1351717) (lf 1351717)) (node (lf 35738221912093) (lf 1112516660705427468) (lf 35738221912093) (lf 35738221912093)) (node (lf 138554371768492) (lf 8781289767206029213708) (lf 138554371768492) (lf 138554371768492)) (node (lf 3244397) (lf 1071946878649974820) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208351879) (lf 963877533244899358) (lf 8707908134668730171440) (lf 11208351879)) (node (lf 90068884532267570048622602) (lf 9371720695450234617886) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1908873) (lf 127550328561706) (lf 1908873) (lf 1908873)) (node (lf 113643749955258445950943288) (lf 666610812995141646) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 83418980732527781374738436) (lf 102263910432826) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 26941189365801) (lf 837768494254080052) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794261) (lf 5682227753418909384712) (lf 1794261) (lf 1794261)) (node (lf 3318163) (lf 1071934784022446094) (lf 3318163) (lf 3318163))) (node (node (lf 4093878299) (lf 6641530511643681980440) (lf 4093878299) (lf 4093878299)) (node (lf 1564823) (lf 1112473779482869768) (lf 1564823) (lf 1564823)) (node (lf 62129454243881) (lf 1062924286098227208) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244349) (lf 1044916486001197076) (lf 3244349) (lf 3244349))) (node (node (lf 95119098552453) (lf 9371972893730832941080) (lf 95119098552453) (lf 95119098552453)) (node (lf 139100906021045) (lf 806241099852414990) (lf 139100906021045) (lf 139100906021045)) (node (lf 139654017663150) (lf 7305604284502109274124) (lf 139654017663150) (lf 139654017663150)) (node (lf 3424627) (lf 8560181053094384680996) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1106053) (lf 756688309610414104) (lf 96763331870762) (lf 1106053)) (node (lf 11342766215) (lf 8486258964412544385052) (lf 11342766215) (lf 11342766215)) (node (lf 4228341807) (lf 806241100255068180) (lf 4228341807) (lf 4228341807)) (node (lf 2007251) (lf 76971719868428) (lf 2007251) (lf 2007251))) (node (node (lf 1171595) (lf 1116985075893731368) (lf 1044943972181147718) (lf 1171595)) (node (lf 33538124849165) (lf 8412526037910170271784) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449862223) (lf 98418102616112) (lf 7449862223) (lf 7449862223)) (node (lf 17114816699) (lf 693632416530776078) (lf 17114816699) (lf 17114816699))) (node (node (lf 84023517438318590189256710) (lf 1026937272601968724) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318457409704) (lf 1026926275673751616) (lf 97318457409704) (lf 97318457409704)) (node (lf 15504007331) (lf 639585920185647112) (lf 15504007331) (lf 15504007331)) (node (lf 3277077) (lf 6936714443421567451156) (lf 3277077) (lf 3277077))) (node (node (lf 4228112411) (lf 8486258962213521129496) (lf 4228112411) (lf 4228112411)) (node (lf 16711688377) (lf 1112518859460280328) (lf 16711688377) (lf 16711688377)) (node (lf 7315742763) (lf 8707754990291166740488) (lf 7315742763) (lf 7315742763)) (node (lf 3244363) (lf 8560081968405024210970) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1089541) (lf 1144021517937393688) (lf 130849266401322) (lf 1089541)) (node (lf 89464347826477860678582308) (lf 7084360458003596869660) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8657575997) (lf 98417296883748) (lf 8657575997) (lf 8657575997)) (node (lf 8121131093) (lf 846753702068322316) (lf 8121131093) (lf 8121131093))) (node (node (lf 95667109314694) (lf 1135001673426501676) (lf 1062977063999078504) (lf 95667109314694)) (node (lf 1062946280693858444) (lf 1035920280788975656) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134154714497172) (lf 1112518862949941308) (lf 134154714497172) (lf 134154714497172)) (node (lf 16980549821) (lf 1044913185855193102) (lf 16980549821) (lf 16980549821))) (node (node (lf 5972893705) (lf 125353654616164) (lf 5972893705) (lf 5972893705)) (node (lf 93091568025198314593337380) (lf 1035945569556414550) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705812644005) (lf 666607520231620616) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227941) (lf 81372450734100) (lf 3227941) (lf 3227941))) (node (node (lf 532511) (lf 7822230218754297856024) (lf 532511) (lf 532511)) (node (lf 35738222026797) (lf 1112485874379390988) (lf 35738222026797) (lf 35738222026797)) (node (lf 110016382146554406048989228) (lf 1071931486695702536) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3342687) (lf 1071941381092261914) (lf 3342687) (lf 3342687)))) (node (node (node (lf 738671712145571973) (lf 1116978478823964700) (lf 891809489551409200) (lf 738671712145571973)) (node (lf 101716705222793) (lf 1116978477548830748) (lf 101716705222793) (lf 101716705222793)) (node (lf 178127595208708) (lf 135801497583658) (lf 178127595208708) (lf 178127595208708)) (node (lf 991351) (lf 1044912086343991308) (lf 991351) (lf 991351))) (node (node (lf 10403094675) (lf 1026919680415924276) (lf 10403094675) (lf 10403094675)) (node (lf 131403519221927) (lf 9150539918246993887276) (lf 131403519221927) (lf 131403519221927)) (node (lf 1549287205854937112) (lf 129754385449054) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 70927023808625) (lf 8707709957593427836942) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 87421711769747) (lf 138547794247792) (lf 87421711769747) (lf 87421711769747)) (node (lf 466983) (lf 135800692301860) (lf 466983) (lf 466983)) (node (lf 131407277777063) (lf 738665111585325064) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522863) (lf 8707754996888236507156) (lf 3522863) (lf 3522863))) (node (node (lf 55528894308389) (lf 954846691403137048) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570810909) (lf 1071955127001006092) (lf 68723570810909) (lf 68723570810909)) (node (lf 69826572574767) (lf 666609713483513868) (lf 69826572574767) (lf 69826572574767)) (node (lf 3162479) (lf 792723700679311396) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122313) (lf 107212987826206) (lf 1062946277673500720) (lf 1122313)) (node (lf 26941055131685) (lf 864777997390446622) (lf 26941055131685) (lf 26941055131685)) (node (lf 876621) (lf 129754385449002) (lf 876621) (lf 876621)) (node (lf 1121531563521933496) (lf 666610816082149390) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 99516071190675) (lf 1135009370007896122) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362477615) (lf 9298023803242437673012) (lf 4362477615) (lf 4362477615)) (node (lf 1745053) (lf 6936606350433440595976) (lf 1745053) (lf 1745053)) (node (lf 3211529) (lf 1071934784022495246) (lf 3211529) (lf 3211529))) (node (node (lf 1946329101) (lf 8486204919017992585240) (lf 1946329101) (lf 1946329101)) (node (lf 2023575) (lf 1112479277041090568) (lf 2023575) (lf 2023575)) (node (lf 66527500738601) (lf 7305703361494888349704) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522881) (lf 6493992588950267789338) (lf 3522881) (lf 3522881))) (node (node (lf 99517413499013) (lf 1134990677303492632) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557138589) (lf 98415820914702) (lf 106115557138589) (lf 106115557138589)) (node (lf 62129856946225) (lf 8707556834106585333772) (lf 62129856946225) (lf 62129856946225)) (node (lf 3408249) (lf 1044925280483475492) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597573) (lf 837753102903230488) (lf 891816085010481194) (lf 1597573)) (node (lf 11745419399) (lf 6641602571436743295004) (lf 11745419399) (lf 11745419399)) (node (lf 12953575599) (lf 98416223518740) (lf 12953575599) (lf 12953575599)) (node (lf 2023635) (lf 1071933684510441484) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136196747268) (lf 810742500255236140) (lf 130849266450520) (lf 81000834017453136196747268)) (node (lf 103915728511141) (lf 837761897184313384) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107603027) (lf 1062947930162167856) (lf 6107603027) (lf 6107603027)) (node (lf 2072701) (lf 7305649321597894688782) (lf 2072701) (lf 2072701))) (node (node (lf 14429659287) (lf 1117009268907638868) (lf 14429659287) (lf 14429659287)) (node (lf 1466419) (lf 1144019866925006912) (lf 1466419) (lf 1466419)) (node (lf 6778806309) (lf 639585922467348488) (lf 6778806309) (lf 6778806309)) (node (lf 3162395) (lf 8560027921910960783380) (lf 3162395) (lf 3162395))) (node (node (lf 52228882915343) (lf 9371702677753190219800) (lf 52228882915343) (lf 52228882915343)) (node (lf 1531963) (lf 135798813884424) (lf 1531963) (lf 1531963)) (node (lf 15906726115) (lf 1044909887320686600) (lf 15906726115) (lf 15906726115)) (node (lf 3211609) (lf 846761398247063578) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1409392645) (lf 774704907143184412) (lf 1062977062656868394) (lf 1409392645)) (node (lf 89464347826477860678565896) (lf 9150422815860589019164) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 106115557171377) (lf 846775147242684452) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852564565) (lf 846753704350023692) (lf 7852564565) (lf 7852564565))) (node (node (lf 122893) (lf 954870335063883822) (lf 122893) (lf 122893)) (node (lf 1433647) (lf 1144006672785473576) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 103366106546236) (lf 52232775721031) (lf 52232775721031)) (node (lf 70927023825007) (lf 6936768483318561112078) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 84122707067016) (lf 1135032459752079460) (lf 84122707067016) (lf 84122707067016)) (node (lf 103916265447573) (lf 1144031961552912470) (lf 103916265447573) (lf 103916265447573)) (node (lf 1062977070778040484) (lf 6936669400828223897608) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3375401) (lf 792714904586289172) (lf 3375401) (lf 3375401))) (node (node (lf 532505) (lf 7084387477402337886232) (lf 532505) (lf 532505)) (node (lf 33539064504349) (lf 1112497969007476748) (lf 33539064504349) (lf 33539064504349)) (node (lf 139104127639781) (lf 639588115719241740) (lf 139104127639781) (lf 139104127639781)) (node (lf 3457381) (lf 8781713113267584204826) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4764852231) (lf 1144000076588236828) (lf 96763332198448) (lf 4764852231)) (node (lf 8560118009301034123428) (lf 9372062967922403770396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1468229559387799623) (lf 108863664209962) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 2040055) (lf 8707908114877520871436) (lf 2040055) (lf 2040055))) (node (node (lf 7748434236364146507923) (lf 1116999922052169780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 9298185928430976794668) (lf 131403384938639) (lf 131403384938639)) (node (lf 8255168603) (lf 1112518865902731368) (lf 8255168603) (lf 8255168603)) (node (lf 70926889590849) (lf 891790797853736974) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 6862900449933387776138) (lf 1135043458626453624) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564857) (lf 806221308240166920) (lf 1564857) (lf 1564857)) (node (lf 9076843046387410583718) (lf 8781388844198808289288) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473717) (lf 1062930883168370708) (lf 3473717) (lf 3473717))) (node (node (lf 88255274414894044026257412) (lf 8412679151501408124952) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 95509714816837451367415836) (lf 806225706689396750) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 110621361578709332567638062) (lf 666609716570521612) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3285391) (lf 7305757420083579682852) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92919001325703) (lf 1135014319085289502) (lf 891816088902877244) (lf 92919001325703)) (node (lf 33538124898341) (lf 1026907583976079390) (lf 33538124898341) (lf 33538124898341)) (node (lf 1794243) (lf 135805658841130) (lf 1794243) (lf 1794243)) (node (lf 2056315) (lf 8781316789903305113614) (lf 2056315) (lf 2056315))) (node (node (lf 117108257235077) (lf 963877535526600768) (lf 117108257235077) (lf 117108257235077)) (node (lf 7583703085) (lf 1026922977138868282) (lf 7583703085) (lf 7583703085)) (node (lf 69825364418639) (lf 8559919828922833928200) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178765) (lf 1044913187466313742) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 6346391613663047041048) (lf 86322065875085) (lf 86322065875085)) (node (lf 3825639465) (lf 792708304630841352) (lf 3825639465) (lf 3825639465)) (node (lf 136904835916005) (lf 8707655911099364409352) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227973) (lf 738675007592628250) (lf 3227973) (lf 3227973))) (node (node (lf 8412526040113757855906) (lf 9372080980121890029592) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139101174472861) (lf 1112516660839645198) (lf 139101174472861) (lf 139101174472861)) (node (lf 70926084186217) (lf 6493992581253686394892) (lf 70926084186217) (lf 70926084186217)) (node (lf 3187075) (lf 1044925280483524644) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597575) (lf 1026904287253135384) (lf 1062952873400696874) (lf 1597575)) (node (lf 1384489) (lf 7895981168451274506268) (lf 1384489) (lf 1384489)) (node (lf 12819325087) (lf 1071938082557026324) (lf 12819325087) (lf 12819325087)) (node (lf 2056371) (lf 792710506137124876) (lf 2056371) (lf 2056371))) (node (node (lf 94567463469188) (lf 878307491996762156) (lf 1071986461069115480) (lf 94567463469188)) (node (lf 130304812916909) (lf 9150449844055423057960) (lf 130304812916909) (lf 130304812916909)) (node (lf 8043744303020015894674) (lf 96765613596720) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926889492541) (lf 8707601871202370748430) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429708439) (lf 1035945575126450262) (lf 14429708439) (lf 14429708439)) (node (lf 417811) (lf 8412679184486756958292) (lf 417811) (lf 417811)) (node (lf 7852630117) (lf 6493920521460625080328) (lf 7852630117) (lf 7852630117)) (node (lf 3293467) (lf 792714901499232276) (lf 3293467) (lf 3293467))) (node (node (lf 87421510402190) (lf 7084324427007554584600) (lf 87421510402190) (lf 87421510402190)) (node (lf 94905178124558541550665754) (lf 1112470481216372748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126030764565946594) (lf 1062924286098653192) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3440987) (lf 8781496940485470027802) (lf 3440987) (lf 3440987)))) (node (node (node (lf 172037) (lf 864776899690758172) (lf 7305757426680649449520) (lf 172037)) (node (lf 97318121824393) (lf 864776897878818844) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115624304816) (lf 1044933530847346724) (lf 106115624304816) (lf 106115624304816)) (node (lf 16712114405) (lf 8707754992490189996044) (lf 16712114405) (lf 16712114405))) (node (node (lf 106505) (lf 1035923581135798318) (lf 106505) (lf 106505)) (node (lf 61026049810471) (lf 9297969755648862617644) (lf 61026049810471) (lf 61026049810471)) (node (lf 135254360342726) (lf 1062958375723958342) (lf 135254360342726) (lf 135254360342726)) (node (lf 140204578824383) (lf 8560081961807954444302) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 101165338624136) (lf 126453166243942) (lf 101165338624136) (lf 101165338624136)) (node (lf 134702859460757) (lf 1135032458745348196) (lf 134702859460757) (lf 134702859460757)) (node (lf 1892455) (lf 8559982879317617229832) (lf 1892455) (lf 1892455)) (node (lf 3195179) (lf 792714906867990548) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 7822284261949826400280) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860061) (lf 98415686696972) (lf 68723570860061) (lf 68723570860061)) (node (lf 138554371817700) (lf 639588118806249484) (lf 138554371817700) (lf 138554371817700)) (node (lf 3178857) (lf 891802890870800420) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10134560903) (lf 783713205909569566) (lf 96765613899824) (lf 10134560903)) (node (lf 8560118009301034107016) (lf 756691606333358110) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15503777927) (lf 16576610346) (lf 15503777927) (lf 15503777927)) (node (lf 2039929) (lf 1062926486464200716) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 878307492936286266) (lf 46731190542357) (lf 46731190542357)) (node (lf 1071953480082833550) (lf 1144008871808729132) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 2056411) (lf 1112519965682810988) (lf 2056411) (lf 2056411)) (node (lf 3162371) (lf 891790800135438350) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539877081226) (lf 1144052856904466556) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564851) (lf 806222407751811080) (lf 1564851) (lf 1564851)) (node (lf 62129454243941) (lf 891787497708011528) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359035) (lf 1071938082557378580) (lf 3359035) (lf 3359035))) (node (node (lf 125905424130211) (lf 9371909843336049639448) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557187741) (lf 1112479277443743758) (lf 106115557187741) (lf 106115557187741)) (node (lf 140203773485231) (lf 8781316788803793485836) (lf 140203773485231) (lf 140203773485231)) (node (lf 3482023) (lf 8707709969688055742500) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11342520453) (lf 837761898996252712) (lf 1071960072789884988) (lf 11342520453)) (node (lf 59927477723179) (lf 1144001175227334686) (lf 59927477723179) (lf 59927477723179)) (node (lf 1925259) (lf 846775148047990832) (lf 1925259) (lf 1925259)) (node (lf 8523833403) (lf 6493947546356924235790) (lf 8523833403) (lf 8523833403))) (node (node (lf 7822122132367603810436) (lf 105562445316160) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7583834161) (lf 9372080998813587701818) (lf 7583834161) (lf 7583834161)) (node (lf 12913288357382577569822) (lf 5460875831733246869512) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326221) (lf 693635709294297108) (lf 3326221) (lf 3326221))) (node (node (lf 10537361549) (lf 8412426949922274918424) (lf 10537361549) (lf 10537361549)) (node (lf 3825541145) (lf 1112497968739041288) (lf 3825541145) (lf 3825541145)) (node (lf 15638257833) (lf 846751502642413576) (lf 15638257833) (lf 15638257833)) (node (lf 3162439) (lf 792718200034115610) (lf 3162439) (lf 3162439))) (node (node (lf 8412526040113757855876) (lf 7084261378811794538524) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298023808194401697964) (lf 1071955127135223822) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13577380161132323209264) (lf 738667311011233804) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3383707) (lf 8781695104366632828964) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p30970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12b425584812357112431351a987320f523b2c7f90ec9469e1ea873d0fee1d8a8d2d0ff0f891f263e483d50ed31f5c3b446ff8eda1bfa394c7d70e51467e046919ea34702440679132a343023c8cfc05d0159467628c851d200546561b086230aa91f0e3e1844ea31b1b9c3bd471d8fae1c728b4c327064a00b2051c0210026028a4aec20721651f2e3d687ca8d8b0e4409e43e3823613021d1c65908421b121a2c32307c60d1c1a283a3009a0784067802c92b319e432886cb0b9e1af24aac32101e60e1c1a3494f8122242e191894e920f23bc36b88ea9207256448189070d92242a481c6d10dae257247fc8ff1206255436c894aa22b06f486ec4850a3a43923cac79508e9253e20f83a290eb106c21d46718cae19c242fc87510bd21e6047917a9033195c88a46758cae19d2406c831014e20e21cfc80d232a20648c6843f22d20fd41f0885f073e21d642e826110c120364068091011e067c8ce48638cae437240cd1671032218c8c7880d035e21e443a86d110e2195c8cd91869033459c4a78818a33b465443a494fa33a459c406894f035e21d24a7d18f22ce19648cd919f129e21c28cfc1af233b459c431d19510c520668c388190356218a8cdc39521b9465e048808f0832047c0ce485b8b7e0aba406d19522ce465c431916910be10fc8c7869708fa0e7c42d844106ce0da420d841510f22184364826110e221741f98831036220342798671095a04e242dc08d00220064047838d0716203442d808300e633b405b8d06a2d3023c20b9168873f02340478ea5016e38220a1c31b02860e7a8ccc31b073d4636048808f2319465e8b3918f0db206bc43651958122023c8ca8f8d031a3af28cac091011e06440ca8e7ea32713640cb8146a3230d9c22047758ff21dd28c7c08f1d8a023405b8e28a31b1064220835b0339462e0a390c30ded44562c39114a3131bfc3b6877ca30f06bc0db880ca30b0384198475f8ffe1d7a8c1d183107e06bc4185183835206d4431518181220f9c897517f8422155a8bdc41722f545f62928626a2af195c1c99156a2f7083418382da8b07195c2c1866ea2f31064220476f8c9e0dec3b75177841a0b8a8bac4250bc9433e1a990cf0e6d229e36a88a6a2cb10848b2433186320cc28b9c6590d061b028b8c83f0db6212a8b7c091011a0fbc0c4516d86420fc41c18647068d253e43186db10d923fe4a786d70daa23fa4a7c94f0db6241a8b1c3810c9e458a8b5c7f304691cee3ef873aa2d311041ac82daa2cf0244047819ea2cb0244191868f07510d2e190834aa2bb0244191915ca2c708d433487f38e761f7c3f9516186420e0c1a34f0382ca3c0a8afc3810c9e0c6431881cb0edf19a419787550fdd068e08984190339067e0cf836703451ba6374876ea2bb10541d1515b8cae18fc8ac83590cdd1f8e32b8643071219ba375c6eb0fc6181a8acc5070aad1d563fe87548d8b1a3c36247598dd61d641a947b98ffe1ee28abc63d0cdd1f763ef87dca2ab187c1b851538d06189a8a8c659084a1b14363861f059e0dc28a7c32107da0d128a6c3230cb21a3c3134897912e07340e588ce912f228c0e78896a2970c841a2434986420d228a2c08d228a45268a39013052638228a3c27904f638924acc95512b21b344815009852a40221cec31b0739451604691439fa637dc1408fbaa2831a0c361513f85c244ec67c913d84f633aa89dc2e1052609e46b342e1811a33a46a382811aa90b7e16f836505c144e689b80e6843b06fc10e51378ef21c3e3eb870ea26b1264257513389c20562898c323074a184c1b8434386420d0a897c3230d120e9a886c65d022e1264260453d86460e8a29bc6572219110e32d82150a1e155209fc5370c1a14f209bc13f06b604da21fc44306ae10fa896c391027a0dac12d512b86ae0d9412d4b4796262d1c3668b48a2531924299512788361b12892c04b2201448e0468049013944861c6813c8f871dec2b986e78dce1f0a04fc08d054e012c04f47c78f8e1dde3f58776a23f01240c1809ca23b0e3c33a511b89a644663ba87f90f2d1d7616583530e9a1fc43ae51178cae44561c98674a22714642fb8b3c84bf08442ac425984b20d6412f4673872619ca888c0f9095d443e1ca8674a21b0e54339510b93ea277c26389d4a213023c05751078432141c2aa51058c7e19b2881c5f921f14406046809e84cb022c13250ff8fee1cf287ec6f70ee61134250809702c213ca87dc4830a3200d422750f9890614642d750f7870610f287ac299013d43ce290844ea1e31dcc877c4830a42010422750ed8c8a189a3a2c6e70e8943ae2ca8480a1d313a42df50e78a2616fa872c041089e075c871c77b0e671eb439950e18b2a170239fc7f90e7d1c0e381873ea1bf164c15d8264a1bb18f433850db8082089428e81d4a1b30e3422050d78ffa1f923bfc7f70efd43562f785aea1a7163c2d750d186a61d4c867c7ff0eb1433615b830ea1971cf43fb86f6a193109c863c6832181431614d85c08e031fdc38050c38fee1c5a381c7f90e051cbe3f5872ea183196436241ed8cb608441b841df83be07b401650bf871a04e285ec6590bc242ee10c855a956342ec5a1856d156142ee2af8563156542e61088554a16f157c2818522a16b045c260424184a209041b8406b80d61182859c5030a95079e0ed81e70059) (ReplayFast.packedGroup 6 0x4a7621481b8a53714440e2470385861c0a86ac52121a94a5e02e91f1047e4a5a94cc371252f04cc8ec5295823e131286ac58d21a94a4e2269119099d440e2c79102a50b01749429286a523059426c819109fa1e943d387190f06051c0038458a3e302b48f89108a51f0e1c1a3528d894e49a489b844ca517492c04b528989564922943c05d10114a160569109026604c48f8c42323e14a0e15b9108a50305ec93fc0cf02b949f6240815d0d220e9293dc1e3005949e61ab81a0a4ef064426c8146a4eb164c13250f5891643d28f3c19b23cd49ce06787ff09e605740cd87708d1f4924240442188421a3c1d25271803a07ea937c737046949b622290eaa4d3129c934526b8196039a934c12b01cd499e224922ca4cb16342e685aea4c71aac25684f2a4c348cc313525f870e04f292ec0430139496e3a286e4a4b30a9c025809aa4af0a8405052558e1a1c6a91ac6432469494e25b924ca4a30774016524f81fa193407f524d8916150c22b524ba312113a924c599248f165c31352458cc647ca921c0fd01fe19348a552418c960d2a91fc1f503f214c41a3523d896e11628a3c593037a451a91dd1e50c4e166424052398eb61e9291bc6210981483e245920ea46b0e24338523381a2127a083c02703f104060838013020148c62718626a45f1eec3d08522a45b16fc8edc6ab0d4a47948ed8626a457091c1875229883a1dc2862c5952189489e3a28710a44b129c22652238baa1f443e9873f0f061e3c910c00908b5487e34b85bea2fb14ac8be521d8a0e155290dc499098148660219100a42f1c7423a52158a261702907c51d241d484e3bf8772a4231474227520f889e150c3b9877f08b5483629685c0a41713f4904c7a90f091bb63bf86eca40f012c14c809aa40b14840de85b3234a0992901c119023a00b2900c0cb028d47fe1d287710c3a182c25784f28e0702a43818264a3fb06f413251fb8c4214ea8fcc063005947a61c3914aa327464c13251afa3d6020a8c9c7470f29462e3d687baa28f0b0c13251118fb2175287ec0cb029543d62a1845aa1bf116c859c5d51c171f643c34809808e20224aec2450629202612280828fff033c0ac47fd85aa44223f4c4d90fd11fee16a80b08ff301a405947f784da0c5211fc23f049e0dc23f8c06901591fae24290fc8fd300dc8c547e78516382a3b7c6310edd1f9604491928fbf194c4ae47d784de451a3e7c64d22211ede04690f484c7022c1314269811609a23d8c6532165152e329854a84d7022c13542678116099a3c7c08b21bd199e32786668cd3193c33446bd8ca21af20a6c089029905160448144829702240a54149811205220a3c089028d0cbe18c832e86670c6419940a9810e02a204bc085012d1dc619191ae8e9f1dc43a7476d8fe21e3a3a3c76d0e8d1cd63b687348e431db439047138eda1c4a383c76d0e0d1d6e3fc875a8e5b1fe439644db8f62136a3dac7df0f6d1eb63fe87e48f471ff43fd47a18ffa1ed23b0c7fd0ec11d263ff87488f3f1eb4404476b8f5a1daa3cdc7d70f35043e3f5810e8dc31fac37047998fd61e623c1c7eb0f051b8e3fb86e28dbf1fdc36f47938fee1f3a3c8c7f70f45181e3f486068f1f1f9c30344db8f42136a3c6c79f09b511d63c884748f171e3c23a475b8f1a11d238ac79308e91b8e3c5847486a71d6c1a9410f8e2a043a006c6e300191b96372800c8dc31b8400646df8dbe00328cdc519006a465624191e8a2ff195c8cd4959882625628adc65b22fd0f8e24e83e2a28319648a045838726160a2bbc57722b5456632d9158a24f19648935133812244ca882c6572209447632b911c8ce7195c33951078cb6441a12fc65b04bd056e048815a82af02440ab415d812205720afc09102bd118622284608167023c059406b888a01aa360c6590d810ea619183a8874f0c8c1d346c38cb21b0a0acc09102b1127e223849e81430234050409b811a026a337c6570cdd19b632b866c8d8f196436340d7864e035a1a3c321068d155e32d8556a177196c85d455b8cb6156a2a9c65b0aa542e632d90b88aab196c2aa45598cb615620e2c325038902b604780ac813b023404e50b58cba42d225fc65d097d130632e84c0898b197426246198c3246528fbc5d709fe1f563ea87a98fae1ea28c5c08502d2032c8c58096a3eb091c0fc51f38d722d228f2c4df23c947c616683708fb31eb43ec51ef8d72175a8f6c2d50bc947ae02f806106e147a622787c70b5d1bd63b686f4a1af191435941ff86a6181c86b875a83ef07fc00a81f6815f023c03382d7015d479e0cc8370a3cb137431351e38e8a1c7a38cc7f90e3147861c58438a3bf0ac40ff4e0b851a382a8eec0c51b09476e22384809c1709d470551bd8d1a430239ed1bd0e79476602e80450105475e72286631c9d47560618e54a21f195c88751d3818a36b21d2c323074946de31391b70892120238bc71701ce1fdc38451d1818633ea261c65d09851ef63f887bca39f126431351cd849204cc04147e58fca181a8e5c32901f947262658a3ca23f023488f51bb8e2e46ec0dc51c7a1861d8a8e2c01f09011c2e3fc870aa387044c89051c1841a0b72386c7eb0e1946fe38b91bd8fee1dca8ddc7f70e4546e602e9108a36f16742cd86268163023c05851b583f60ce41b851b38562286a8d8c0cb01c946be34483a4a35b)) (q (ReplayFast.packedGroup 6 0x4dc1b3836b0226058c0c6883107de0f941fc885f276f0b6c0408314a76b02340488de91c1e375c1c383471c5a182c1cc816b074e062441e53b38d62170a9aac445088e4d5243ac38f10e94ec6262835b0ce94ebe1b582dca75b20648878082a7570fcc21f53a9808e0cd412481f4813705fc04d478f837a1e3a357c6af0c4d4e8602593a0a74f012c1519100a74b012c04e53a38336033c93e53a18546026a979c59325e54e7e0289282a73b062c058539b870e0d0a9ccc05721e94e5e0a281ad07a54e5623c802ca7270b549765391851e025a9c7c48b08b542ce24590b308b51f6e2ea87478e8e1f6a9c6c5070aa51bb63768074a717003c88053898e3e4e1e3a28268a70b0e141a15383867607d29c0c23b037e07d29b2c59326c94dfe29885290c4d47de056910903160adc8fb422d86fe01cc116537d8b2a46f4240537b83f207dc0e0833d0c4d1c56044858f04fe0e6423a87150e3a1d140a5800b260143ce02090f30ef61d143e58521090606f413d858f21ca4c042d98329072e1a5c2025379855202829bbc055096e482c22c5375a18643fc0a4826303161f329b9c4850076113222dc05508b54dc620b82dca6df047c260536d8a5a171a9b5c0d5093d4da63bb844aa6cf10dc1218314a6cb1ae42e94ac387322b0a9b1c32b0506285a9acc027002a040a3f9c22f0cd31fcc3344aed88364d5a51dc41903420d6c21e40df94764d6406f8aeca6c305c42178a3aa6bf15bc8b14aed81ba2bb29acd35912d14d762228480a6b704a44b3c32b12cd4d664d680e3137d4d5e1c6843ca6ab045c261535386ce0d5c09e5271801e49c29a8c0bf1cbd4d3e0268103269b009c0fd534ba4e2020a960c0452582020a9a4c48d188128ee4b48a2f01c228ea9a3c0cb0fc94d1635886af0a654d0e0c28100a683109c3635339a6723a7428c8e9ea67314742908ef281ef061c04d40f181ee03c401643c7878e0f2c1dd8ae294374ce499f8a17075a286a99fd33907620edc55d4ac5852a2b1299ec29b25cd421e8439037052a4072843c28104fa421a99dc4c108c14ce650c8ab907862b0a999cc0f065630ca991c27d051216d4809531ba6464ccc98d5323a6464cde2da8e1b04fe3822991d3231c494c5698a8e1ca0133d1c253907c9f7b0a4c1408fbc958b09f41478fc4957f40245648abf075a2b12804d00915860ee455d500987660f1455c45b585024022088c115022200b22d6c5ad08de16d299ac22515554cce1469322a663462404b532f8e664cb637e8096a65714948f2532980a6015c67853278906113a08dc11b00594c962a88460a6474c8c823828f1fa54c8e14482851fbd4c6e98d8e330506380a990c11900594c7e70085211cad4c7602b848d015128962d18a24a6370a34143828b1bf12cfe32d86590bc52bde02680fc95e32cfc57b83b915e14c662bc9158a62f15348f253159c4212dc70f475b81161d6a989c05708b54c0e25b84cea5f7010c94f4ff782ba4b6c0ac4fe7891e3f4635c84fe9ef3061c14e80a0987f1c7c3a282668ecb30fc78b93031fde3fdc800812b1fce380497d8fd1262609b4150829d1ffa3f7434f842f0eca1c940dc818b03223de40bf931522651d9661f8f1726061c643b2927707aa3de41cb84e102fe057498ac01301394c4e61f8f17260602840bf8f79032249a297dcfef187e3c5c98180c5017a354c021809d1d3a46840bf818b24d23de27f3cc3f1e2e00dc05f80b70186354c74e8fd100ba4684884818b05aa3ffc24786b908ca3f9c24284b725f614043c88772a623164c24385ed0502175c04b86ff0fb54c1e25b8c4180ae116261fd11f188230fc70080bf016e030c6a98e9d1fa201748d0910908460b5494b8fff033211947bc8ff71fde3f9c2479306a61f1bdc04b530989124c1e25b9290a6074c0c0b08c41187e4c1c6a993091c02059405b80c31ef23a747e884e10ffe4c360cd930b83324a5a984d30302c2448a983d30302c202fc8918e00a607058478b93031c0205c47ee80a1013a0a740218fd1018a354a982c35902754c0e0b78f16866f04cc19b80fca603163c13452ff80aa116297ec03524494bee22684a71fdd4be602e87fc8ce7161c33952f78432155297ac683224d1a1e016916904260dc2342c6850d0e1202979c2bb04cd4bc63188668a5df0fbc21e52ed80d2442230bc6090c2e12ba975c3fd12a94ba63238954a5cf16542e152e5884e1b0a971c49f24911ede02587b6a5c316542df52678b2a499c24052df8e761d5a950d2a10ffd4b6611792d90a454b76270815902ba13cc96dc41f0ee14b663d08738a5af01240c1809aa5ab13840ae52d38cae1622923c5c70b821a1492352d1848e0a6c18a52cf8c42167a3e6c2b701611cd639a87cca59b3c8413c8f0e83ab06f40ea52cb80821cf487950e38082147486d90e3089d4b2628c85f9232943ce24190f2a58f16542f352b78c964ada962d1110e29466e2fc919aa587438c0ea510384ea440a960c01b02054afe020852108a54af62c786e2a5771e0c3c552b9809205dc04e52b783e2452a3adc58f0eb54ad68cf842323714ace2c7827504c94ac615c92af8b1e0992956c043255705fc04e52a98a324652953c73d089d49a6065803f24d24a34384846d2186051a952c48308994a8e35c8974a4ef032c93b52a1883e057294fc2a12201) (ReplayFast.packedGroup 6 0x17040d1847f0b7e068c14d829f045a220c1f288e101f623e41d8893305e61f8446783b705c11f861c186018c8e452a1d8c38f10c50bce4978571125e13c442382f30d9e24ec864887e85e7023404790891da638dc23380b51b1103ee1f288e1034624bc14d829f045a220c17285a106fa102c07d82f312661b6c2b8860108661ba43f042f3a2fe205a07dc3ad119e191c8b88933075a0ec4467884701720d2c97480fb103e1334487422d834611fc116830911f216fc0da82e189e2211a116c1a308fe17020d1c1a3045a23e41fe81af036e21a440f81130d8a091412981b7103e0204896422d845a023401180111062228c0fe82f3228a24bc170887904a64474499889d052609ec70c85f71c252276046889d04f2392472f88a78cc6395a44ed03b205a198c81b487990f202fc89d487990f202340478cf9112f02ec6e24879811a023c149827b1b6e02ec67542e1811a023c43c8db51c06381c05d85f705c2094c3b2483186120ff61fe839e845b0e1411688f91062225c9e08868906320c4470808f22f622ec04683ed07e20fbc4518937108e02541308e150b4e24ba116c385035e06dc0da8869103e211c08980f30271068e0d1822d11f2459c0d7886891371d7c8cc4817836e207a116c883012202340118011011e205c0e381fb07da20c415888e105ca0c1418d88bb040a103c44b8869232e10640ce891d0212044c32a881f06fe433c1164897835606a444d881e902f023415782b3086a0fcc423881710ff06a443448178122023c0ce81130362207a0d1c8830122008c008808f03f2205c43f8897034621a244bc8a301220234047889710f236d40c68de2912f225c0d4889b908e03cc8b7487f91460bcc008802303f20c548a24879811e02dc74f885d85023a42429c24503f120fe31e866c907b02440468ce719d60e646774837884a1b1a40bc8a3103e023401180110032220c0fc808300e644fa1fec92f05e20bfc17e83fc901710742f342f385d20bd417983fd917623e443c888287cb02441f5912e8367237446583c511dd02e604680b91c1e02446f4880b073206cc726923507ca0ff48b2918112050ff646e84f1120d0f9604680b91c1e02446f4880b07320eac1fe83e500220064418889b102e4edc43f808310a5204687f90c304ce098c239800b0295202e1f283fd0366023405c8e2d07f220441f781b7113906ce1fe808d012202e46f4808f1b7e383c1f281b3106e202c41e8e2d07da06dc41f483d87560e6441e894f277906ce45383fd01720f9404688ab10ba38b41fd88110366227242ec8a7011a024405c8de907ca0044010816b10ba375a455c8a707ca0044010885d22d9229e04680b91c9a0ff40468091017237a4707923511fe20c445383ed1c5a0e6447388eb0daa23ba453c8af114e22aa429c07319e50ff605c808d230e4f0c6eb80911bd2393491a885322da0ff40b1911490a748d405c808d1c9a4f1472491872786375c0488de911fe0fbc0b1884b0b4e214a9e2d18704da11fc9d95187a78609b40468091017237a4707847f1c5a09dc13f83991bfa39249068e470b8617043239181278a461c9e688e6a787023405c8e0f279639249e4826d08fe170c9e78e2d07fa0fc49e18e4ca79f11fc136808d0172383c9e58e490b86460432385c1012237a413b83991bfa239c90681eb1c8e461c9e6c87f0ae223aa9e5c27f04f637f419d8e2ca79309b40468091017237a4707847f02ce38b419d8dfd04f64ecc72453c786d60b8a7d2c1951f4940c61399030a78b0e1432581eb06914f0e41f884b0db648d442753c1883210f29dfc389068d461e1c4866ea2e30e24321914a90bb13b407f40b987ca006404780b9016e3aac8b8918710ba09cc13c8ebb10123a628c3c037007239bc19d8e9890bb02dc8b883e50022006424280830172217404b86f90eee461a9ddc1bd03a5461e23f808f08ce3b8c908844f1d32144c28c81e51dca20dc1fe85c4a2e302dc047915d817e343288ad171109d030686085e281730f941948019011e03047649019017202d48208d7f1012119c7ec907b037a437613c90dc81830f9400c808f018209f414782891d5640347e080b510123582060c0b7222a0f940478eab073203049db889b22ba253c8c3889c818302440088019011e020c0608d0d1d764efc03993bb102d4efe048887f2777457429e841d06254ede23f808d070a0794159914b0c96191c2df53b5856e0c4a88ac3e5012200640478e851f06445413982791f163dd440493b4a22b02447c1808f1d0a0f941948019017202d47c58d3b1012119c7ba91151f4d2176048808f02ca4eda418c3db22b90f968b383e501e603e423e808d011e4eec9df8e0f1b7e063441881671c5a0cec2798dfd0d620fec724827b10b94efe9dd83e501e6023c0b293c0a777023c0488e85011a02dc6f453b5816a34ea060c0b9018234321f2c3e5276a0e1c09c811327764efc9da83e5070e04e408993bb011e39bc0b493c1a77220c29dfc165277b063441853bb8122023c9db43e5a76a0244047885f07ca4ede05b8e8490bf0244046818887cb0fe41f283ef07fa0e1c09c8137276e044c42f53b9831a06447705031851a40b242fc08f08ce1f8c47f8ee92062063442f53b7811e04e409b836706d64eda9dac387012202340478dd71c1e36fc6f493b50272))) (q (q (ReplayFast.packedGroup 6 0x108c5188c2102ca051438d8777089e144c2e34a3199220c640c088e10942327c64388690cc611343bc879b09a606dc0d88a41193628c265cc58b1972312a658c0cf02f2013419d810498f3139491845c588f61712630cc61051209cc6284c6198fa09f46254c5b811e28840bd93a296bb121401d828f265e24720f6c66309a5014e02980b703da02fc5ae4b91802e00ac0fa4b71866a07da572c64b22950c5e305861b0a7107b618b81ed00a6121401d8b7115c907b616a859523da1ff42f3830f062202c408e8427071607b25b8c053063e0c5c18d831d090a00ec0428c5b017e2e445b885930d62171c289844f0ef61dcc3a286df273e09aa62dc2d50b2a47b43fe830f062202c408e838b086a07b262ac65d023e0dc25a9c3ff02a2101a573c65b25a52b9605f8b7d17222dc45738ae4969f1ac42e34ae596fa3b4c5b84853861e0c441c5825a80a702dc18d831d090a00ec5728b4f00a62f842c9846717e22d4c5ed8245061e0c5415b826b0e821ddc20b844f05c6144c109885296a70c7418c803b04f214748b78fa0944b121401d828f265e28925a7c0b715ca0c7c18d831d0632121401d808525ce4384233851317e2113c3bd87730e8a1b7c0288be121ba2f6c1228809061e0c5415b82d304c64d5c04a83e107e20fdc5164aeb891e47ba572c05d22120b3415b80ad0846119c62d92f906360c74242803b268211942ac8aeb16a6164c13587410eee113c28985c10b8e11e42cb877115ca2d3c943824526ae0c525a7c05d22120b340568423062e2d3c0e287e122f60c525a9cc6718aa31e46308b458a8617c435c8b4495d74be418f8485196233046658cd302e6459425b913f16a52b9e13e817322e92b9618d831915d62b9c2e58ae4a2f70174047823f00fe4c828bac745265931ce322853898b7119c242803b25f2017418d831d0d62171c2e185130b16442415b8465089e1dec3b987450efe09ac6398c6718aa316c9298c6096a310dc18a4b4f969e14745a850dd863a0c6486e516f8e821cbc0eb516782624762615c1130271307e19d81f696a7017405692f9062e2d4c60f930d1855211e0208846a2cb00fc946514584f6481289fc489252144ee2449376a22b123c9b243c7878e4cfa86ac041241d433e0b19268921f120c48742e18daa0b8285cc48d260d42361d593228b6b0a342da4337808a0cda7dec2951f79422e1c192eea11301049084c4185364832477c48311dd1dbe18c876e8a231444620508588324d5a1fec55f07f942060239380a0ef1234989504b89064afa811c37b25e11f7e2b187de8fc30fc43f04bfd8c8e4baa1f1c65d07c5160e31f858280a7014c5fe4fe3a37e113a7d0c31b063a3d2e2c982689da7164c65c4e3789c24d726c4c6fd0b264e1a66dd2350b1132e618d831d04fa09a265bc1130349326e1c18440988f1ac44704c418d22167a5e6c2792325289601d831d0632147414781d6925f45d42f1405380a624ba429c04710a5253e283857b217124ee0269382923b0c7418c803903ad0036387800c80a724740439219172244040508053005e012460f831f063a1b7c3848161063e0c6409480e4923b24745c88053017a326c043893b04da0c7c18d831d05320a846238cdb18e600cc4a74a2182f6468a4a7d25b260124ee05a8bcc923b02f464d891d125f02dc5e6491d84da0c6c18e831925f60a6466d8c4718e64c0429087410e5e01040eb48f9863a0c6401c81d291df0a1c86a48e189c2060427948dd8552440244ec5950bc911c646e8e37090a00ec47c9089113a3624232908120ee11c47a584a702de4dcc9468773016e030c003877f11c23b4a238c89d1b12119483b908111de2474238847309aa421425b84d91f4205ec067892f02ba1dec3b983970e8a1dfc62086731da600248dc82b704d6408a49bc5430ba923be44e8d8911ba38dc0c591a111dd247644e8d8908ca41dc840891d1f4224bc3b98791210a24ce25b848909f924be06788dd1c6e4dcc250817b25b9247644e8d8911ba38dc242803b11f2422465c8cb7016e3b4c48e92111fc64a14061904a923b22746c4846520ee237471b80b71da6059447c90890ee6430c3bf8147000e030c470d0f511c1243e25392be920f46848dc890388460b7247cc89d08ce3622477c0b71da523ae1ca867091cf1dd43e848e1a0964be484648dd913a3624840925d02c2447c7a588dd1f4249a40c5818d23423b4a46ec17f113a49746c448cf8e5e1d02465c0ef005922ee2748480913b227405f8e36915f289451048ab8902228e22391aa913b00d405d80c51da6412c3db8fe3204606f444e908d05aa1ff43fd800f03160274880816104da0a8484584830a4243bc4238779043e01cc394929d0625227605d8ed3018a412c81187b71fc6227484582a1014244040b0800f009202b47a5818b210249a44418fa0913b164c0de80350a4209ec87791950ef61dcc2f587450efe422495784630b9a4e3c83b488382fe1384046809d0026005c899819b24f921fe0b1927690f3058c93548698c8219b242fc5e50bd2109c2ce90c0908f4b0c2274831893212fa40fc3eb2451205e06781568ce7122491e45df8bbe1202333c64d01f24a3a315c0f310bd0ff610485cd0f610f963af875285e7190433942e18c5615c4333422d840a08ba0d1c635066103ee1fe81a308fe) (ReplayFast.packedGroup 6 0x40049f29038a7cf163428c85eb23294f9687793e38e7a1e8a49bc48b126d16c634f85b0a7c30a5c30147f387021fca9efc52125e54f3e9e78d86a7bb148428c9000a7b71de438780eaa42f485c22753d997162e241b845ad8bee16bc2d6858f0d3e3a9a2d5c58d0bd616aa7e4c2811f914f5e32c85e8a7ab148428c8764a7a717dc2f59006a7a30f9c0ae4015804e005408253cf9b3634b45bbc03b090a2dda9dad1a3276a07522d8c5ed0b61464e2f69192983f0a5c60f53cd82c2025a42ec29310b943e62c790f8a7970a4c9e4c2811a8d4f162c7930f0c0a3602987c39902da204498753b5843e4ed29e1c2170d0d327e19d8c9ea4e705ec2709272a77b05ec78153b7812e492e289924aa75f05a4989930ea747123c665410f8912043a9cfd09b0a3a3fc29c1c58d0bd643e29c0c48500761464227528d819a4a329bbc0510dbd164622481c10059135e2c884d70dc54d9610c8558a67f13840af532f87060dc2996c77721114c8e14282731f894c86976821912054c4e2478604a44b00fc91252c58b1a4b12986c2b724d14af604592bc94330e6450c5307871e162297fc41708754bbe01a8129065605c497790e4a363059c094832b23614bce241844f0f8f1f1c2d952f180aa19ca977c00b01c94bae2bc8460a5d3163424586e2a5bb129c43c52d388361b1a965c187014145be2c7827f22dd4b0e25b9230a57f4aac69a52b38d220e9a94ec19109b213fa948c167251f0e641eb528d819e0682940c39902ce28d23e4c42d0f9149fe01f92c88b6316342d8527b805607ea335c66b0b1149de082802703f948be0bb927e8a97140c917854aa4eb0bf4480526ba1ba1dea934d2cb2345496e29090dca20717e4881523d811248f28d5c133235548f626c9239199548c60958c8ca453032c0b19164a43f0d9c9d752178ef61f2c2d652158a42211a908c6210a6545162c79144a41f14848ca4c3f987e0512906c0410a420a1c8ca520586420c940fd5201864e0c840818c0e83cf079c410c821036e23ea8c5c1e5070a0fe41a14c8d807e129c94947b1830e0ab225ec5431919128e19083250c22188c29981fa86a7011409880cd01fd04961a9837323cd043e49984b709ae016a064c3650341016e22b84590002016c227844d0f6218dc251918a80b3032402c8125097a043a8f7c4ad0c4d05e60bc815ca30f45ec8c351cd896e332a8dfc11306e146ae19c8af6a34b1dfc87a4155823205528d1c58f04f647f2881c5190b1e09d488180052329465e8f38a20a32716348ca5187a2ce0682881d103234a4aca8c0c4a1089545ee023805d239a479a646c593191905361cb814c9da7011c1248ed285b30b643fc50dd850e1f2c2c790dd21a545be34f85b0a1a709d486950e782c6480286ec7450e66075417691fc8f930a2c2fd869f0f9216c278bc04b2555362608980d32265326e143858f1b12326a78ac17f1e071384279421d8a9e0872769c33903e923be15d827511dd36268d291fc8e2f04a443f816301961c5a669c27102ce0e6497991e307ad332e0c884d909f9330604484d9242e21fa38ac1670e2932e62188ae099531ae458b4c9f819e05e457b415b89c2056a302c0890c0923be3d191a511dd326e29082870b5d240e3f8890325d9324615b92ec991b0aec2ea4155883e05540d04c5b89c2316a643c4e12501320e78b8f111e263c549298f1a98fb0174034846898c30b440588419062107ce0f9927a98a307dc8b68314820f004c0834c4b86420c940fe4c35a176118c2aa4c2d869a30b40ae4c3182e605bc7814c2d81aa4922610cd6904fa361a606c47b0b852fa603391f097cb196c32e8be180d211825edc16d02ea34625bec485007640848178f2d16ef05d42538b71812e46242264b5d890a00ec0b683991b12025a5a7cb4f1fc209f47e34b4f851e09e48104a31853e2d3a512c51d037a211a50fc91d25da0b4416687f1088a0174047804522ce47648b48133252e315432d8460923b01fc127825325da0b4416687f1088a4be402e808f22d23154230865b088645ea47cc29f27651e8e0de92748d47122c97f460589b21b8a301c24316e10f5e26c819102910d46190832308090d36193832302b90c7608c811315ed01c6056819923e1014e061807100a602dc5f2829f17d205cc03880b717ca014c14d8bdb17c20a7c5f4826d06360c7418c84850076025c5ae86fd0a261d143b5826907ae162c90f431f8e6e1d2416540718186014c136831f06360c74242803b010a0d341a88071012d0d4637e86f70e8a1b7c9cf826280e305cc1a6807100a631f414d80bf186a2df486e846719510d36038805304da16841a88c51185a1814301831b0632121401d80bf02e6025c37e87330ed60d341eb83d30e7210bc3d186a280e3014c136831f06360c7401d8085053e0a9450f8c4b18621b940289109056e098c3a0872f11f22474038851d16ee119c6484a1f8e8a1ccc136831b063a0a7c15286b1189630c4134891d0b16439a1a8c29b18950d361a68351144a08d447c405380a602dc50f80c317c9287e0618a3100a60c7c18d8485007631f405f817316ee46840c58465190e45946068a1f1842051438f871b0e8a1ddc65c9215089d287e6418c87033205ec2628c8d096e318450f4a3181861ac4029831f0636121401d80bf16ee46848dc84670316)) (q (ReplayFast.packedGroup 6 0x1dec3ec8465126e3efa1dfc0b7021e09b414083bf007612143b685a10aba1194754878d1cce05bc7558519089e1dcc3bf9165000e19cc756478d848a06149f4476d816e21721dfc281021e119c05b8eae83b30b4c1b8410f890a00ec05f83bf0aba1464227877d0dfe043c3b693e7012e02dc0b98d0903b2361a087c03b090a0efc28c844f0efa1bfc2ae810f017e1db49f3809702c205bc3c688af03b234b2457c2970aba168419d93e9048611a4026808f088a2f9403487f122d20c748f8478d807612141df8519089e1df437f876d012e05940b78161016e043c14b80bf19fe340419d8a21193e4d9c18e813c8edb453c140803b090a0efc28c844f0ef61f642ae80bf0eda07646b4476d9ad617dc2ae858d1ac62bac15b8c7d2211125e3048532877f02fc242803b077e2da445784971b0605cc04b86fd0df21dac3bb844d09421db46948b771b2d1db66b28d8324e636a469f869f085e46a224bc8af16d202fc242803b19b61a0404b86f90eee113c28984968d0305bc0b98d20892f121405f810f077e118c66d93cb115e2da401d92a7012e1be43bb844d276a1a0415b82d5092e4f3a340c24701624424189800f003a019c28fc06508324d3a24bc03b090a025c37c8777089a1bdc04292e9092e1bf43a28fa10916113c28a851f0efe163c13392af278a1a0400484590caa1db43c6867309ea4c446ce4cdb915e02fc08783bf16d2118c0268247090a00ec8e580970df21ddc227844d0a26128457393ed19b602c48da9108a397121401d816502e635f46bf8d811a6e12dc93984a103624a4a5c5c04d062a31849ab843d067207d49ac8027171313bc07e48af8b4202fc08783bf16d2121401d88af171234a40b780970df21ddc9128d9697132e245c58297090a00ec0c293e9048608e48cb8d3f02ca025c37c8777207b113c2268513094240f2457c3bf021e0a5c5b484850076091c18a830f05aa472c9f280970df21ddc227851318a222bc0fb53e5821e02fc01d816f254e34b4697851323254f2e6af8d611ac648ae9618d1ca3970efc0878297048e0c3c16a936718c2118c05f8b69011e013449d81852796009c00e802b16ea02b48e5868696d30efc08780bf04da0a541408d6516ea2dcc6ae922b18c24d9c16a82cd06e235a46b580650b1a17b40388d631a66123c26c86b923ed0efe05f8b69077d40f602682970676061493b4b69a29e02fc5b480b720794ed669184a71b1522be1f788aea54f05840b9816502de3464690829727d540f601d848519fe05bc04b86f90eee4ed49524b69821e091c05f803b090a2da404b86fd0dee1be43a2876b21861ddc2278513183e02dc0268d051a1240f46438d01251e343a81ecd091a0a0e5c98081bb03f60ca41ec8d1696d3043c12380bf02e62da415b903d254d2da60b980bf16d24a9e05b8d0896d3043c12380bf052e4a9c5b453cb852e40f415b92a6a79310f418952a78076121495353b599fe129c686522b84da48ac087514f8502354e05f93fa96d32dcc5ba816102ca05bc6998d1d1962321c9f293ea877f02dc688410f817e00ec1df810f0aba2da414993e727de0adc16a92691ad12da601d810f0aba0efc05f93c927ce355c0ecc2d527dd043e1df80bf007612149e5810f21de1df437f809702c205bc877877b0e6614840478b690162442400d800f003e01940ec4b6d886e479a0ecd14f043e07540ec8d1c96d3148415b82d524d235a48c98d6a821f02fc1df93cb007612146a993b525da02c48848d4d031601449fb80970dee1be43bf87910eee113c9fe851516d22db46a8810f1a9d4ff63bf8d4d091611646a793f9896e35429fbd10900ca007c00d80b116d62dbc047816102ca34c40cd8241229d4ed605f8d470b1e0efc01d8485056e0b546ab93b5012e1bf43ec8d590bda2bac6a853b5817e0efc16a8d5705a20b345b58b6f02e605940b78d4b1a62346c8cb81b51aa21b1c21b8d590d7217b458b489b84820c3a1dfc0bf007612141df8519089e1dec3be87330e8a1bfc9fc8097016e05840b9816502de340c6828d091a0233fc9da90f307ba321a1dfc0bf05ca00ec24293f927f6163c9fb852121de06f493492f30ef61df490a90e50e8a1bfc10283772602025c11a840f077e19ec0b2889b0e6d4fde05f93f6a7f702dc68253f9817e0a4c9fbc0b71a054fd611481d4a36b019c189841923694fbe9768468a69f2b9c9f7527b8026005c93e4cdb85a20b341238ae7011e01348da80ad24f613bc0bd81a1019a044c2c8934f2176336a8dac04d240a007403291b4a4f7091c0269205183e0b44573808f0156472c8f881a106721384067927b24f9472e026824706b6033418e8591067648d485d843d0b1207c418a514f861e0c4c20c81a109c212040ae869107ba0e920ecd14f043e1b148e581d8a29f0c3c18991c301fa493c1c1914ea7e710dc18952db9442321c96d93bca7e33b342d88ef6a7df4cbc0fd53ed85aa02bc3fe80b10626006c03291c30832040c997c321265d4fae270824703ee041c0ae83db06294fa6026833b183e24ec01381c1225204129f2c4ab095a149c1d08626a54f24ec60f81bb0a264a9c957503d852e0c3a10ec06704390f6634f842f07b1400629091a3119e07527e4c03b090a4f74227877b0e8a40f47e493e720013f261498fc8a07b401c8d1903ca003) (ReplayFast.packedGroup 6 0x59473a8e8b008a033c64384e11d620e5c1d081bd04d243942c58329235a04120cbc0b7032d080e562901f04f23f7a0cbc05b040602dc02d8ad50f1a09b414984851cea065c5fd8bf9008e09144ae8435086e46bc77d81231dca4894754c4a71d4f198c88d4ad5816e2b5274ecf1904f23caa6a9c05721a9090e0b781731e8d041e0fb810727a108e6121823906e12d4e227844d0a26128493b478d816e09b4149855d00b602fc689878d032f016c0cb478d8f1a080a14ac279051e4072149c0b7052a0a4c2428e7316a605bc7758ee3244a45943b980070efe19cc2328ed896a72d4c14ac4670529336e1b58359027131460038672852b336c14980b7090a00ec05f8cff18a2144c296844f0efa1bfc14a83be98a333fc6288a311a122ddc6864c5184da314414a4d0ba59a09f41478f0a8ed71dac13e828f1a8d3146123852d18a24db2282c3590a09336e2338b0e996b025c37c8777244a3b92101cecf04fa3ac20e4c1c9040532ce0108011020a47a407f4cada6ba11a25fac5c70b82438418a830f0b2e0ec45f8d0bb0b110a4e05b82928a0b0d5c1714335a4c613cc352926085270cd42828bf108ce2fdc5f9848500760a4c7668173012e1bdc37c90c30eee113c2898bf485270a7c0c286b1146223e45b48c0d0b320a4c9bf4cab89da16fa614c1bd16b92fc65f88b5297eb3abc51887711d9a3a240b9928f1dd52fc65f8915c8ee3321c510841f0ee12fc6282833508c6121401d80bf1a16343c25b913f1a02321c510841f034a044c08f87710a26113c3be86ff012e05cc0d88d09053e268a3b8ca31074a1dc42cc85be926f11ec2794505816e2c3c02d84671de5080e101850525b116b615b91fc866b02dc2d6833504fa3aba2d6c467066a09f46a94335866a24dc2338335016e02fc684433584da0cd40228bf10b5a091419d876d12764d9c18783152102007421a8bf5010516b619a8467016e16b25fac2e30262165459f850a97e30cd402d8467016e3bca19ac0b706692da63588a3111f230342cb92630a710cd619a8b53817e344219ac335016e091c5a94335961e02dc19a8b53817e0a52587c0b700b62b5605f8d128ed7352c13c8d5c8b63123424890728b5b3a7413c8eae8a2b31c413c8c4487ab0f9c082439b9f0a09e47bd43358a5a307a14acd0304f23412149c4ab09e5065e74f82791d61043e24984d9032e3f4202dc4850076043c149829500b64be48dc91a105a20cd428c93e7089e1df437f809702de05940b98f491f3e32cc65a930a866b016c08791b9056e468497c8295066a121401d839b07aa05cc04b86fd0df21f2c3a28777089e43bc2898515008e0914943811302720e1c0fd81bb255e3ca45bb902a8a2b3ffc2d893dc87ab0e6c14a83350526121401d8f4502de025c37c8777244a41ea1cdc05b021e46e416882cd056e468414a83350526121401d8045073605cc04b86f90eee113c28993d5048a48148c3861318da0e949878c8718510e6e6568cab203a4a149348fdc80b70a5414984850076016c28c844f0ef61df43e586ff012e02dc0b985ad08e1016e05b810f0076121414a8293066a119449b8173012e1be43bb844f0a2a1bdc3bf86fd0ed61f2c5f88bf51d5e3b6477183d51dee10bc775839b091212dc02d43d5890a4fc21cdc69d07360f5214ac3350526043c2d0848500760a541408ad525f246e415b90872042119428c858d0bd6405c227848b0a8644443bd4ad585260a5414080b71d4d24de05b8ecc915f0c3c18a841726ad19ee91a86710c7e07ea285c37103b20c4c198c41b0bcd076616781d885271684149850b066a043c1228603052e0cc494391a102264d9c09c450b866a043c19892f905261684242803b027e46e48d082b7059a19ec227877b0efa1d1437f809702de06c40da88af0a160c0c1828b0f153211942ac8b0d0ace1d948d18f288a1726942858ac6915f0a4c33d803b090a043c1988335089e1df437f8097036a1dec3a291b905a20b3415b85a1027e017497c808f008a287c2ac88af06060c148b391d911f62c3c5868a99026645a42b383710eca468c63648af866a043c19892f923720b3450f8559008a0a4c33d803b090a113c3be86ff012e06c416882b72342168409f805d011e22944d28ad322d202040898a83252e2b547e485670bda336233dc33527a9142e21b8c2a866302dc2d082930662043c12283350c06121401d850b089e1df437f809702de39cc733858f232a17dc73c450b890a00ec28c8e7302de025c2858ee28c070a5c242803b27d2307c0b093b68a17462491243bf82de025a198c29307560cd41df80b70b42121401d9339089e1df437f809702de059473283311ccd0efe05b80d90b420cd409f82930756043c242803b2672113c3be86ff012e05840b283bf0a160cc6227877b0e8a1ccc198450b9d5e39f475580cf066e3ad433a83e58cc6444a1dfc5a126721d94748858f232a17dc751433588ce043a198d2690b1e06f40ea92f321ca4c0431a8377066219ec20783e523310a4e08785a104da0efc14992872372468423382d102260cd424bc047048a1db460f893b250a142c24b433582724ea419a84370c06142c299860b0c8a2d4c1d483fe90bb0dbc1ae81388edb0c8419281f48527043c1df92f905020a4c242803b1f8e16348dc82b708ce3f0c28c85eb089e)))) (q (q (q (ReplayFast.packedGroup 6 0x171c2cb8538818f119c8dc82d1059a468402d80c704da05d402281bb0382091424b876d18e2461a0e0c1bb02ea031c13691b905a2468402d84850076080c8108515030a4a5c8b3819906a60c1c1cd84a102ca113427687730806430c1cb83d71ff209e481941bb82ea011450f80c704da119c8dc82d1059a0adc8d0848500764be43c99287048a1db408991871716068481e88f91276321c3bd87730b1606ec1cb87450efe09ac63b8c6d18b231949298c5e82eb031c13691a103824a1c12281748383031c23391a1031646e416882b700b64be40e08e9d090a090c7e290031ffa40147f88ff90b2617c491288e715d5090e2428279206e40b481d908902563aa20e0c26d090a00ec23282430d6228c447c8c0d0a260c5c2c58597089e14e43b987790c92192c3bf872909e623840b083a907fe10a414a8279190607047f98fed26263dd214ac1b9052a04ac7968f2726263bfa14ad029205e4c4c7c14243890a00ec14a8b4f1a1605bc12186031fb209f47e04603894e489409591650ee61de4003877f0e1e1ca487a80eb03720f047eb4243890a0a3c13c901920364b0c80b41c1a45248c47b984b71eed031e23391b905a20b348d080c70382090c9438245022604cc30186fa8487119c3f4910f2342044c0e08243030a031c09f804523720b44166805b00ba023c94681a109c20d3494b861519ae31146648ce1038a1474331893500591fa60e08243030a46e402282d12342121401d91d9060e0c0c94680ff094211343be86ff012e06d40d8899e848746e40e082d1059a4684121811302661bee5ed83a504cb321c0d0424383820114063846723720b4415b91a100b6121401d808525f24764127928d248605840bd84f109d6025c3f586f921fe1ddc65741c1818e119c8d0818b23720b4415b805b25f21fa49438047048a048c0898139070e090c14b93e127520704894934511c20682121c2b700b6121401d82431f86025c37e86f90df61d143bb8729089e1134289900903f606ec1328593037210bc85847e9890a3bec78c8f691e563ef47b140c788ce46e416882b72342121401d80c7008a1e4c943824505361db4942812302262e2c0d088f9207a24ec658858b0ef61de40dd84a10e8a1e6c1328c5f18da07b463d4793a34246e4168928d08ce2da43c98113026606840bd8ad48f2701148ec824f0606490c7ff84ef0205031e8d080c70d5f4a1c122829b02eb044c85f8314818f119c242803b018e0a7c3588a3111f230342898597089e14e43be86490dfe4f3427940c788ca119c8d0818b23720b4415b803b010a4be404780c7024602040899085221e0c5409c84c503420d741aa84e111561fac87f877f0d5e05d47a48f6d1eca3d447af8f59085e198c25b8b0882eb05d47f98b771fc105d6242803b02ea4894844909c8d5f121401d86af19061fa43c9933091571a9435585bb11551e4e3d181731e411abe242803b0d5e05bc04b86f90df61ddc39492251fb23fd421781b88d5f121401d8175244a32d460941758efa1bfc1df40c7a3720b4415b91a1090a00ec042805d25f2023c66f86af16fa05d427080c702c213c404b87eb0df243fc3bb844f0a2616fc2c591fd1e3648947f94175890a00ec0ba8f071e9105d6242803b02ea025c37e86f90e8a1ddc912913122251abe047805d237246841688cdf08ca119c15b84850076021497c86af09c2031c0b084f1012e1fac37c90ff0efe1e4c3bb87e9244a304c7f78fc11fda3f947fa85431e89304e3d1908920551fa664187a31e15031e8dc82d100ba023c063824f24f6020a063c34d234206648dc82d1059a121402e91e706862f6c7e383a50026031c04183031436329c609816f22c91abe0c584850076024c0c481a106b60d0c61880970dfa1bdc37c87450efe1ddc22684a11fba320c91286af0fd13f763d1908920723c2c9b0901c99bf121401d843d060e0c141ad80830342004c00b84e124fa058427880972496171a657d0871f8a3f7c9878f7a98e331c413e8cae99bb337466f83709f87407c7958b7720590a5614a8fc304fa3f72785cf0b21123ca27cfc32b21c905d60ba81691f3d1fa681487e91f051abe242803b0b2645540b493af012e1abc7f651559f4e3ef47ba514f8c4a186499d4f079e5a4c3c7835131a05e4c3c7d551139fb240643d1907ea22312dc22b50cba2ce4a62843d089206e1e8c856502198de09e46214b69853e06145b44fff95ca18042e34fd1823e11827e4c11303413f1e0cc913102b93ef69f190889f431dcc3bf924c9e8b17c488a4efb890a00ec0b780970dfa1be43a28777244a427c81687a31fe132d60b791748d5f432c3d146a98d521aba5fdc15f02b20f7c1f4831497b7184c8aa4ad580ba138456a4b538d662c3e306859e95ab05741a683a50c2647c2101cfbd04051e3619d878c958b2f6c69b81691a411e360268b52832f02dc0cb4149828a0524005847304d1065e02d878d1d9e065c562805b0f1a3b3c0cb8485007605cc04b86f70df2430c3bb844d09423ac4767817315aa4a3c7764ad5a5b63a2a562ce7516ee3b923c6c0b70f1a065c149855d00b6121401d8b0f048a180c73a816f196925768948621095d1e3605b878c87f30fe4081478d961e0a4c2ae813f032e016c242803b17f22fec74f9339211203ec3bd877d0e8a1bfc04b816102de) (ReplayFast.packedGroup 6 0xcec082802712753116015851109012fd6123852d17e930c60bf92ab09c2004c0ac815d083e47fa609d2291a9d1bee0de808b0df52f6e9ed844c979b09dc6754bcb8b9a1e8a3cec19110fe13643ce4ba58726096a5d1c48b096e4bc435c8b8b8f0a1ea427d46fb81960e6437087410df52cc613b8b308e3b0cac06583990df61d043a1870d0e3a1da49cb80e4801b032c0064b7d83162b525a8c0cf02f11f4e3e98e4c96630e6437d4b2fa5764bc2586c29d02fa0282376c05504521bb487a4b09870208ba56ed0ef0ef21c3c290848305224bba3e9d2f11ca91f46323834a877f163424585d50fa21f4c39f878324424aba01bc037077d1ebe3d7887e95ab122c35c84b70a0100e601c9390954b022c2c981bd1799287e22181c5246e11823d7cccb0e431c843d749d98be217523edc5930fb61e8a44cc56d03a51fde25b8933241249323d5c12b13c51c4e44c81cf1149039601e81710656039208bc11709891bee0de8f4a8c0713640b58399037a164c13b938921f9100e19581d6818f0a7c5a84071a5f2031c20186fb048a01c43018713223e2f42301c7b7179d01c620186fb250e04cc0988245008a287c03880c725f2119c8dc87b7059a180c2ac84a30e26182430a8bcb176e14cc3d546fb8806447c37d47e9a50649a23b6c27b03a91c4e201805d23b2459c09991f08df74be4063871300ba38140388e5d0df64422389c7130806287c97c846723720b342ac8071027e0adc063876d1bf638043d5c5430a3217ac59c476d8b1a43bc934877b1c1a384c3ec848b0a8617ac2ea47138806287c97c846723720b342ac8071027e0b440638e0317922f2c71f8e572196150c28e830701021c4c4f046af896e064466584d902ce051e3d287a70e321e0c62881468807100c3db87ab00e2031c97c8e5d1bbe120c23286ae8807100c3d580c700ba4be470280430ed91eae02e91b923420b443d5804324320c0c0418113255a06823d5d1b9059a0adc23391a100e2031c97c87ab250e091423281130ab230ac1ca87e9090616343fb8ddb1baa14642f5848b0a86175448ec7d10fa61dd43c1844f000243d23fbc0c700e2119c3d5824508ca4684943811323720b3497c855918560e543f4838d007e120c48e87f727cd24767238e3d2586393a3f4ce3f1c92395c2a18e51098a0e6e25b839a8f5746e415b8467080601c40638e031b9a3804241858d007e14642f5844f0ef61f646ff8aeb1c0d05168f181448f270a7418744038806010c02e876da43246e48d08303053a0b44041811311060682389c1b71619100e06392f9080601c472e91b90df74c3470b440380e2031c20184831bba397c72484a7008201c406384670256395c28e86632236114224bc04104f64002201d1b9056e119c03880c70806125c2c690ef24d21dec70987d90bd62bac70c44979c2a395c2c990890ef61f6456e8e5e880739449348e1087af185429c429597462e841b8426b97562ea41b8424f8d722cda038c0710df646e416692f900e2287c233855904d60b4402e80ad052a09b497d80c723b2459c127813307ae4a5c3018c550cae2eec5db8543073612dc5e1439b954a2cbc2b88b3084d701c40e387928383112423c85c318e61702038c1c100ba02b40c591b905a20b3414a826d25f6031c97c8467092e38046e68e05174e2e942328dfd0ab237ec867812b0a86378c0cc80711bfe131411f84b7062a0e344ec424f974a090e023876c8407383413b8e2a838309ac97c805d018e4bec233824308d611b423788192372247412f824f015a062c15b829503822f445e7820300e237c2135c24308de11b42358467038e0174056818b23720b3415b829504da4bec06392f9062a119488e8559073607060e08e3b1c8a393c72a85430cc617c45a141c1838e09b420187a50f561e9c38c87d90f0609ac5be8a3111f22e2c358847b161205d40e0864909e605840a38007019643d46ea426b84ee373c7078e0d065605c413546af9ca639049618e4a8487119c0e3805d015a062c14a826d25f6031c97c824307371fa45c58712848746e423382b7052a031c23281c704da4bec121839b0ef61dcc13b85930fb22b545848b8b16fa1aba5c5c6b114622384324817496fb11c456e8e30961337b46f98deb15bb17c45754ad5a62637649148e448fd3385c13b8e348f3b1c643d284fe8e27080c6f846af9c2209dc7174295852a1abc37dc2450f251abe8dc82cd25f20a5450f84670ab24bec06391d922ce04cc301879325f6459c1eb8045143e0a6c3b692850cae2edc2a18add150a15c456d460380ba2f145e391f087af46e416892f917a22f3c94b4295818e4be48dc91a108ce0adc16682d1031611942ac849708ca4bec36382951c9638146ef8e531c82396409584a7096e010428e84cf2232114214ac3d708d611b414a8e011bf614567038b451bfd0a5614a8dcf1bb21e8c20187a90e850a5628a87a31c1e38347088e130a3a0a5228ac0410e821d0c3bb87a90806391472784a70a3a1142201c4ff0d7239344998e4287af0e6c1eb84031b99125e35791a0880737ec6ff92c31bf90f5e9f182428737373c7078e0d2586384214ac03f094e12dc7d0845084d700fc09584a7096e03ac26787130f39090e020844d2112376c2538e468407392c8678dde8383393c43f8dda8377059c71841758b86)) (q (ReplayFast.packedGroup 6 0x2c4189800f00a2062c214809d0dbe058406d81b8a107447c3db8d211a96243c6bf507f8116357283cc7f1015a01942624fa5a7723e9474250738746109c0cf81a5237a04640ae50718c16187489184aea0d742e4832d21321dd1c0e2c987028a93151c2a481fea0bf122435750558586382a0a3c4d9032212240a391cc9fab11142344fb580664fd27cac04127bd3cfe2bc85e88d7b182c35e4ec58c5e01cc26691629c53159c5564d7ba38a442259cc06f08d12abe6bd8b39155615845574b398ade15a459c4d7b8ae215942b58aa897e30c0c5f8480198fa1ff23eec07102791af630d853a8bff1af42ff87dd1001328e2388fb5073240e2650c2150a1e071251ec36506ae095239ac76d0e6a434a16bc2d720c925ae2f385e30432155a48fd3531f910b5e16b905508ca35ec48f907885af0b5c714891f9faa41ca16bc4551faa3cfc650918f194602fc05b8d7b1d8a01148d091b900ba108c233928d20be4a5483584b7227e3e540bd819912d60cdc16b8687213a41c42a1891e92d702fc6bd80b71d8a01747ea8f3f008a463c6518471087e05cc51e8845036e1a1c099896aa0fb064426c913aa0df273c4c5857113a1405690984509fab41fc6bd8fd501763b12073c0cb02d6039a0b4c0cb007e05a489c93729fab41f483f8d7b20be129c7ea8f950e2e41927ead2ab110605fc80f804b26f244247ea9015261a41ba83fd07d255a3e5482f90cf031606348d08ec482fb05f4238507d9c5241f47149065090a417c961846520a941f605f8d7a90f304ac43c5079817e38a283ac483242941ce88f8f3e85af0b5c8f34b4b8bc2441a5a3c41903492ba62bc921c95c706447cb43bd879a0ef457143c1a292450a1d7c3af07920f045744b17847a2d1c5a58b169fcf2c94238911f11064a7c7a08f97001e21fc0c884d90ffa1c6483f87a51fcd2c5658a8e37844608ac3b24b159b0608946a545b5a11a16d211ec6b51629087611e821c8327024471b40598326016238bc0310e2d411e14b9366986b086461a478f84de1e3a821c0cf2541286e31d8a1aa03f003c955501b85364db2170c38105c13e7608f921a9f33123c8fb4f47812249f23f5c0850fd53b3e902937a9d971a2c2404e33a68220dc0584d859b0a411c76580c31c653b2e6c2904720fa4774956901b223e3e747678f4720e646826c2d01f1b0a3b2c7cc907d203e36143f8818b017e38cc88f88831e8e433c7ce501f88ca3e6683e8f991b0a01c476781971c66406e88f92ad1e8e3e747edc18d219d3e6683a8f9916491bb601986ec9f3341f47a18f47223e3e627a1c0550ce61e143cd84b71e853e6605f8e329e8704b47174ecb81763b3a717c4a7099d16d62da901f04e6411a657c153090114962928cae91371ff403282d518c2226a6c0c2a70b812ca62f1892f23792c9e2188470964b2c9c88f8b24964f2c9c592ce2f016e2c947654b27964e3e647a180cb01122ca46c080bb025200c40628ecb20861edc7ed901b037a41e486792dd03161c249bb80ac96533d0c5938f9916523b2c8d0907920e7062c8674b2988ca41cc0218b271f323d0c0658089017a015c82187b7253e3f6c80d9083007a06f436f90f0964f2c9c76588831c5e2c9605f80c316492c9e59380b71c5d2c9e0bf925d01763602592d04300e23602582c03f27cd2c0e36789d496032c045818b050db22ca2581c6cb0da62c0a580cb2516021b3459350bf851a4c8a705d3991c1617562f585430b1a122c2ea509da17608643118370a10f3f7416e502fa7aa4e7a5a6cb4b168e2c665a58b4c962b2c645a38b4b16292c6636786d30d962c625a6c6d916992d2e36d86d116952c5636786c916292d2e36b8b4aa0530d8c31284c0a0434c7c28c851d1c0540262ee82190a1905e62728178926719cc9048932a0070e6440890018ec60f4a7ffc2150a1e155a1eac185019e0f546434ffd80e20a4a7f7c491096e482c9a44fed871e18fc3384a35865e4b7c1194a1b86f2038419943c794360f1c51a8a2d075e28ba51ac3c1076a28d27f0c04d067607f208ac113022a02b27efc36b26093f76884842301592a36320867095172a3417f82f115152a3654682ef15393f1e20d84150d293f0e02e836106be3f0616e91089f43003c3fe4f738536091c29681f69ecb002486d4f5f845208945bc4c758586313255cc035007e2d8a185c39915710af6171830a850b0a14619827918990a161428273185d0ae615c82bb057a2f8a15ccbff057231d27a8c8d5075a23a2126c0430c4618441928321054607f40fa824d0a653d262de853a9e8b1cbc0e94f0b811a3c2a14cc323064e4cfa121c29904853cb60de8403807a100a785c0431d510d460c283509e0f0d7c1b18323064e055e0d281569df70a6c121c2450485314e094812f182d0d463588350986f314c617827d186d314e13c828f18a5227616a889c9d530c94193844523f13a760bf834c9487290c1dc8a349c0306041a64d0b981e0124900434d89c20d3266fc1870d620aa41a84cd781fe0e1c0824ccba48e1aac2e34cb5852e1ac49b64caf8a5648ea641c30d06b20d9421e4179819e0e840bc4c7b898231ce30e92ce98e3486c279450d8a1a1552636d2df065d3196289918080034f9c9c18001234a1f1262cc52b2655097e12f938d088607e2628c27723f924ee0268297048e) (ReplayFast.packedGroup 6 0x37da0a1c411028507766c28e2504e2385205cc0b9087d06ee13e930e833b10640d040fb882e085c99740ef80e211a205cc0b90fc245c440b850b037603ec0778aed033a4d5c9a98467037f3ff472d419d83e61b543648a5281df42141c380b9229618243f0917115ca38a440b81bb05ca1d84428884f146e280c5278a4914aa03bc2088a2b014e06fc0ce8201042a0b2c2e68a4c833b06ec40b8e29017245c41c38ae514921f8452a81bf210a280c0538761146e10448a586090a1618ac07d82e5033a4cbc52b93530b9e1b2c0f182c9073211c20dfc84f10a21d343a787bd10060ff44ac8a4d14ae08540ce40ef81de03d41828417041502e605c9235210a0e1c33381bb102e38a41a081bf038e03ec172813d12864d5c03780810812106c20b81e103ba1d2a0f1c0711ffa36ca0f0c84f1066215c41c880d0702081411b87370e920b2c2e7884a83bb078445741bf90864d5442284c70ce2214205cc88b038e38a407780f5102e06ec07d82e50cce0e1c05c81bf03c607ac49f8835108620ec31785590fe6081c42441bf8172222c0e38e2901ea205c285862b037603ec17287610cce0e1c4a5894303ba06fc20c841726a601bc03888cb093e28a4503862f070219a411b449f910e083c24f862d1489221e504888713f1232e5028a1d041e28520dfc1bf265e232c6138ca71432317a0eec247010207747ea874a929702e40e380ef01ea0b941c38309060a078441d893f928600b241dc83b106a083c421488b9c520d041c386711c52205c31581bb0ec2222a465c1bf265e2eec653827d18bd222e0778387027a01c40ab8fa51405221e05382611d55205e31580f303121edc9cd47dd870e3ada315c761070e38a407780f3102e1f740ab420b870e4cbc10593c3061d06fe0df81f88c0303bc09c450ba40e448c9cd41bb8a1618040b080fb070e04f492e81ba8c0305843338f028a1705841c38601240e45b40b080fb0ec20e1c09e9085102e06ee23381ba893f08143f9420f840a2c241c0862f0cd106ee10781bb1bd9083e0b281731f3507ce5288a550d9e29620f8cbf7016e2f1a07dc55d0fc603ea0abc41902ad07be24f86950c4d067632c841b265d03ee3158b3b033a232c0f9830f03e20e1c55781e103de03ec107821b110e1d2c2858346910f22142b889308a17232c1a08e28841f196c465855d070e4cbc20c820f027203bc2c8874b088a155a107c07908be02c403641f3833a2cec4658761070e0c1420b8559155e192c1a3895501de481c0f98217265e083c2b8856915f22b6c5d98a4a841f083c2b28a0f150a2ecc54a420f94222a5c5d98a8683e7142c1078565111622340f9420f9112221c107450b8ae215a44a0893f041d067659d819d0ab2142c5574559882e196c10c932e8a17232c0ce8b3b0aba0e1c190864b068e03bc2858559128701e409e45598ab2250c2b3888f112207ca4a1c94b129a07ca2acc943128a07ca285c65b03b2441a0cecb3b0a160c3a0abc1570339142e59d862b119615741c3832103c207c407d8935155e196c71482150e96117c2ab85590b36142a75bc0f302692ece04a83bb176518ae3158b3b9196091492f462b8c56144c46588af03c20c14557865b156238a43a5821500f2117c997806d083202c2558c51316762ac2714c387027118ae28988cb0cce0044011847d0c5607e414d8aaf1c5245b42794e298cb618ac23f847d11961574333838706420d0427993570d660d9430d850b0aa9232e33387e111964e6c0798e1b88fa13ca465c8cb070e157470d808104b5386e9cd8387229618348b88ae50aba2abc2ab844508be32843a548cb870e4e6c07980ef01ea1f848b88ae50cce386c1ce8aaf042b08544654e1b88ee13ca59dc56f0ad62232558c891129a15b449a4aaf955e2ac459e8e291675232e10d874a8ec310549ab423f88ba130a107c1f315c9082e1c3832106e208fc7ef820f04161d2e07a88ca873b083c84142c7881e0ba413082c7073a1d843a54d6da22e21a496048aba08235b44558eb69adb02ec6b68e1b255a447c7c38fdb1e6140fe2f886631691386e05b8e1a915722ac6b69049207e02fc8658e1aa09335b40379048a197220c88f87f11f0e3cc40c590cf2081412605f8e1b223e3cc46b69041025a129c5928d6d208b12dc97887850f36133a640c92f218d316e242844e91571194592903f08ce316c3c088ab2091316e592903f20821dd462d90cb1c35316e820903f164a12dc2429373244a1284798913f25b63e1a455cb25190231fc23390452082432c70d803b090a316c3c08775089e4e042898d850b2a17042df839f09d222aa865d25d02c2051c9568f8698b7410485c8eb70ce6014405684b70912115c29f8c5b04da16d42ca85e32192170a62dd04121723adc3398051015e3f740569041090a024c25b8c8118fe119c8228471258644fc3318f311f0e49cc865917b18b60bcc15588aca093410481f904524a6412284ec2931c6122762ca80af05aa227498c80b10bce43242df508d8cda441431e85bea107082c0164767837a0e6480183d305d63d143b3468b8d161b0283fc58f270d1b7e04790ea81b7036c6c2929f0092348400780ad0316220c7f390cf1a6d036e6ae907f21061dec3b987790e661d14394911f0f6e34846a5803d037a09ec29091a30eda075c15b821f2212))) (q (q (ReplayFast.packedGroup 6 0xae2251c4a300f603e45ab80bb173205de0bb84688947016c07c426b84fe090e0de85210b1e120c8778f9521ca1dec1dc907e80ff0b0c934407b8a16087c1af82430b920d8407c807105c6119c30c846509460d541b1807b00fe143c29a862b0ab209ac62b8c2f090a354a2acc2c30ab2150c3008bb504f230e2315c293178918062a18bb5187212147de453597322f8c5ee8bf3090a09e4512450f86c6189412185c908ce1194261850b010201fc03d835f06c203e403882e30c4618442518539011a4bec90c911f22d209b4257850f0a6a0b0c5eb8bed2672129c488453598ae31bc0008c688a1f188c3088539117222f445b881327aa13249cf450b8486172423386190c461844251853901f201c41aa866f155e2fcc3b28c6905260b0c5e2926925f63352251c4670a150e6e90990b8848703e403884a304862fbc65e8f0b0a69090e251836301f201c41af81a50c461844312839b08ca2ed45f5824325f6447c0ca853b197e3054257846719764f542538a708a1703e477d82450a150e6e25180f900e211941cd44a381f201c42518bef0a1e14d605b8bbe8a1f318c12192fb2432447c61e8ccf04da0a7460c8521037a120c7cf8b248947143c29a81950c4a0d8c22a84c301f201c41af81a5094603e4311861106c20d7c1aa8363179e333412192fb096e14ec6248cdd0a4229ca251c0f9032a18941b184550986188c1b0835508ce155c25180f90c4618442998601179219fc6638cd50a3a12dc53946018c021d2c88f8bb90c562f123a5cc17183618ae25b851914e51806241848925862ee462e8e9d0b1e3304612453581f201c45cc911f25f62f5c5fc848325862fb2287c36308aa03e4038862306c20d5405b8bff08ce065c2ab84a38b2a178c8a885e4873702dc5f543258db21b5c4f642b9816e02fc5af42858cc617dc126c4b71669079e33185f113d905de1b180690ffa453a09dc6b90f3903e60bb8b79027630cc023839f1d52188c30f836106be0c9419384670aae079c5d680b717ce017407c80c11f85079e0bb8b7908ce0e7c09d8c33008e188c308835f06aa0c9c04f9219049a325c29984a3087218ac03d808103cd09562a1839a82ef04ec6198177192e027c12a417784aa04ec619806f0b42012c0bb861f0c220d541b18c89057216142878c7f027a0a1416b86b31a161a7c09684a713a50ae609d8c33009600d4192832103ea481413682a30a26313463f858f25e61a7c16b417786c20d5412e84a2827704ec0e386230c220d841aa846708fe119464982570aae05da0bac23d169a2c7209dc3630c4a05d46498463098632246428b7906aa0a1415c8c0f027604b425389cb096e323a15ccb7906aa0d8c06c813d017e342c5d642858c221894257911f04ab02fc5d64175838e188c308855d0a7214740ba41778aba18441aa828482eb313415c8c971ebe0d840e3835504aa2aac2ae8b7902ea09b47da872b21fe05dc15585350b7e162c2ca850d23fa32742e68aa88a6b2aac308835507ea19bc16b8a990db62ab20bbc321151e0c8c5498175038e0aa463f839926660edc611817714190ae67af8b79006631343b687330ef643ea0bac1c70c4618441b083550572324c12b8175192e14d428d86011ebe1d2c54146018572188c1b0874f0c220d5415c81c706c2095c31181750a6a324c142c66f155d05d60e382b91926188c3088175175a0a143a6876108ca14e42e0851d0b2a180456947618c460d843a7c4650aad1d360e38175175a0a1415c8c931ebe0d540e383610572095c64986230c2214e4333c51d150505d60e382b90c22028427881748573071c3a78c4d05720a1413b8bad19be22aa15cc2b90e9a2eb215cc2b909e2028215cc74f24322de41b0835f06aa0d8c97382dd220201243338c0f02760ae4644812d13311d3e64b81c70c4618441b0835506c6313413d874d175a48645bc82550a7614845419101009201cc09d89a48e9b119c05f8b788e9709ec626467f8f6e310a333c36106be199a334c03b27cd199e0078fc08c5714646494601993a150c64242b98572327463a8be68ab322fc46091688a1f012c1518c4a8a17011c251449f8bca1b0a23fc4670a710ff60ba813e81730d9412b4077870e04e403b864b01720fb41f88387067604f41fe841188ce04fa1fec5c308ce142429c43db926e4eca163c67f058d0f0617083810ae245aa1a0c41b0881070e1e082870385085e1398f2a841707343b241f1a7aa3f4a0f7cba7016e2f7a0e1c2751be903e623f939480ef497c233807681671ae45334077870e180403b407980e2110203bc0b907de0fc403b90b5093631c203bc0b907da497c059838700f201da07acc9501862f1a03cc65706d2196c220807103e20204557407781f202e41f783f100ee106c8de84f280ef02e41c3807900ed02ce02180f680f30cfc09c407781720fc41f780f91c36497c49b820b07da0f6c1c3832103de112403b834901ea4b5c33882170386106420b843500f202ca164d0bf078102ce224802d0166143c557876503e6395c8798e1283871124190932f23d6070c0164217873a4cbc21a825680ef186c2248621008e3b3c70d807683df47940f74215947a110203bc04700ee4942105c0b907e20fb42e340f9870e03e409c41f3818602dc75f41eb85ba02c20f1c36d17d107866768e230452) (ReplayFast.packedGroup 6 0x1194347c0bb19ed034601480d10d1d28de05e8e2294570c9c06a937e9453262c8ac85e2944b155c4c5938c943b13a42788ff694330a4c75f4a1581763722508c3650aae24ba1fcc10307f245c210dc539053614ca031c0630436155a49fc48b21bd0e461c8893e941f03841bc495d8c922572506ced3004e46aa505d0591dc601c46cb4a09a0b63b940388d988f174da43c5437f8832105c058423386fe08cc96f8a1a940f105c1838440845b18d40e5832f25be08b214ac32f052a42da219c6d905f610ca502d23909fd2776307921093ab0fa418549d387160c2421c42e7882e0fd41828438845b0b9c11649cb8042004407e437986f2068a4d7c639039e28d24d2c0dd0345266632d821906e1262e2f182190bcd256614e921892ab3ffc2ab84490059252e2ca85e2920f12ac25691b68faf0154096807483ab01040ea42c9a372083448341c383860b2470a87d71c05070e16481c2928711f436f48cb89e624dc23b88ca927f083428749118a32485a425c16f02c205cc42543db8d620f6a425cd191a6e212c0618d3490972d9c5b2805b1a820a7c47c867f11390f6e9d9867f07b5005619d80151095242e14f8314919711f42df48bf86b60d5c0d248b98b6e120245bc35706b605440d048af87fe2afc455489d8d620f6a1fcc3f901fd11f626e847d0a49222e22a8543271a2d0a443c2a3109d16be2c7827b0b5d215e7fb912e909f005c880484b854a3f82353c6a70b851ab636589008d4f1a9c35688a2908728f48f0483b86ca0d5c12e48398a3a075241ac58f04ea4b22419c62d26bd205e079939a90270ea4200480d8b2a423238bc7fb1ee2447c78787171a964bec6c287bd1007120c91447fb82fe1384955801322663fdc0ae84f3083e41c41d247178e2e02ec74a4717a23e3c3c03880db11063dc45928717094e1ef63fd87bd1c591fee59288031b0a1edc7ec8521223e3d0401f84830ff605fc7cb8ae309b23f8c87347fb900636143db8fd90a42447c7a0803f09061fec3b9844e8ff7406404e800f24ba35fc3db8fd91006361487f91a3056e44243fd48038f7a38b497d88030f7a3f9c71648039afe1fee05d8ec88f7b02dc7648071017e35fa28fc4630a3d1e560bd84e11442410c0d24761850e22aa3a7c3f308791d36068874b809a061419d84ab020919fe23d92632511190e7ee81a08c57150c15d87da877f150c15d83be8223044409c46258b2a23e2311c00700e9186616a92ed1139147e14d8bf4843b0b5410e82470ffa02c4189800f003a147a300d10900ca0c3c63082388b3f167c17e82f9147d167e50882ff1415103618c840d21a213e229ac38f0cdd143e21191be89f318d41e2832e8987190447543498c864efa185c15112150ae632183890691046e090811a85330c249d542958f6a1d5a132c68b22e6170a11fc18726f105de0bb823f00f603e41b0835f06aa0d8c191813d04ca0a6415c8bc917722e740978ba9190e0a54185839917620a7c1a8430b86aa0d7c1b18361052a0c8c0d08bbf032225ea15cc26505320d8c03d8355027a08fc07c835f223e1edc60e8c0718a60a846058e9d19be301460881a11832064413b8976853305dc03d8b63223e2d5a132c36300f60d5409e8177047e03e430883610c4a0c8406c84af04ca2e345c08b570542129c09587b7134226bc5b581cb03a2262c4e6858504b509961b1807b06aa04f407c823f02ee184431280d9095e09940968321094e26bc14c87b70572310c05d832b17f2361414e850e8533129c30f835f06aa2efc38b8ba105320d3470084f127822f4c8608b00857303e411f817706c601ec1aa813d0c22189406c84af04ca129c096902913964a7c007835f06c602ec15c8e9d03410ae630f897d035e26fc89380ad13aa13e45f74265998e2ee43db82a118ba30ec74e8cdf184a0c2c652417780f6099426180f9064205dc7b9848500760ae40b78535244a1df437f8097186e380424280bf24522d9215cc0bf16c505de0bb82b8898708fc03d80bf17190996261800f057209940564535817e2e02132c35f06c60c8c132417780f605dc07c44c380f60d541b18321064e04f45c481028947022c2c9848b0f290c2e191832104ee0cac185423f81f2128c88f807b0a6a2d8c1aa836106c60d7c26193d90f6e096c9ea86230c22168429d86250cde04f45c084af155e129c11f906f163e132c591453580f60d8407c84a30f6e0d54261825b27aa188c30885a10a76447c55c84830c4a0d8c227877b0e6604f4257853518363314253812d139914d630883550cde14d461d8c07025a1566253906e8a6b0d8c3128aaf047e08a45568aa10eda2a8c2638c5c898703e425186230c2216843db853b223e01ec1aa862506c6130c5b18b6b0a4204f45c084af094e04ac4e644c381f2128c1b1807b0a6a184488f83550c4a04f425783630c4a118c26187b7223e168430f861106be0d547bc85590ce24304359843d18a6442c11e80bb1805156660b8c3b15ba329229ac0f90946188c30885a10f6e14ec23185a10c4618441af835506c6143c74e81a10ce202c43fd8bf08a1f0234311861f06be0d8c0509101001e005c05687fd0342167c65744a38946118c07c805b176a01ec5ab861f0c220d7c1aa862506c619c45e990c1027a2ee42618bbf025e12dc4ef89dd0a171b3c4ed42b980f6)) (q (ReplayFast.packedGroup 6 0x111c2228e4d097e11140f28e431caa12dc47b81b5108908660df80c3017e0b5c14f8197037e0a7c038805b1b5906fe1e783ef037e1124167844521760c0c1fb852f1ffa086405f8da8843314bc1f781bf04da00ec242847102e6025c37c877718b6144c22482cf088a42ec18182e502ee079423c802b002e00942c48ae7246a07ec91682b2837f14bc1f783cf08e209b40f2801f22121a542338219037e0fdc12283de8d2b007c884852f07de0a4c2b3c55d1fa90fde2ae84490ace22242b68571125a0fdc4a242cf87de0f3c23c8449088a1a5440a87dd059e17948ad855706b20d949e442cf8892005c00f844506060b3c2ab8719221e020c7ea47dd8a5e0fbc3ee801f102d205629783ef003e157440a8817a2120a4a40ac3ef0aba14bc3eec2d505251a5629783ef08f214fc8f685e506061a543a5c55d05251a5629783ef079e0a4c2b3c4490aca159c2af889107ee2212297c3ef079e079423c852f08ce396c33f86950432179438c83030e5315942b388908433112400b801f088a456c2ab808306ca08649ab83128e3311e42f28945060615c4444469587de14bc23383cf0cfe0edc0f280711b92015c72d826d089211147308553000243d42a18e5f0f02251414d872d0ae215ac70c81d51c0d14be0f283ef079e11c4224801f088a33f434a852f0176372488480ad0ffa42ec9a08e61036e06d438c85cb1092208c4ea811511ca1f741d688d28e33007c0568859105e275408a88f30fba0eb446d469583ca0fbc23c8477004a0c146bd8a148a5f07941f783cf0892007c22280bb1b92442405687fd217639849a088fd0b9624321fbc63f04350fbe1e782d705fe030c21f82d703ca031467e8467102e396a1e7c3cf0e960b5a1e7c471003e0f3c8848071015a0c1448081b7036a209c426811513aa1f747a843cf88e209b41e78293032e0a6c1efc03b090a05cc05b80971d464cb437c43cf83ca005c00f8dc9017633f423381bf0cfe0f3c48083050612230c04180a7210a21ba1e7c94d08ce11e42248445085206dc4138081111a0c4c5588569126225045a58a24876f0794222830b9c8602dc06180bf1dbe0b5c0388d92854708442ad42438c8e07ea0f2c1e50546090c00b9101013a4a7c9d542a383ca213c15082a905ae10ac238424383ca090c394871908f2007c42782a105ae0a8c4408a3d07de16142bf9109015a16fc10690c912960b72151c1e5109e0a841854243802e44040f2871905420a9c16b8259110238dc5158da883cb207438c8243102a0a8c0f28881061749d416b41e58e32090c40a82a305ae28fc40e83df08e20a2c44f81e5119a0c2c46f83b9076e24242788840861711c400f83cf061602b41f7c0bd018a345a1e7c477005221041e7885712110f7e4438814854711e423b802b002e10fc9d082a307de0f7c1fb8b9103fa0e2c220836906be106c41d86950a5e228a10ac38b0429290e156910084871edc1214a3f947e090c38c88111b5928fe38c8dad0f6e204240ec815103a4e9c238481d8f6e10ac16b481584860b5c38c881523a60104241852121de1dec86e80c51ad5205638c80c51ab1090e38c8017223e440404e826d053a090c8028f1d1fea120c914817f1ef9090e238813704863dac6d690a102520cac2538815103a19341a54243848635ac56e8f2e945708ac1128d588e33497438c818708e11c6690c925d07561c6416b93ab08ce10ac05e88171dee468418588df255a328a40bc449088a1d2c17e867f110224148ad856511f91c6690c826d24ba11e42248017088a447c3db929f08ce04fc40b830322b6462c2f28a43147e28ac38c8fea947f3dac7a980011ed9205e00f801708ce0eac041910f102e290c51f8f6b1e3a090c7974a43a15e1d941219038947f04fc515900527aa28e649888850ae224d2515c32b0a3a2342408c0c505ad1d9e00b910107e602723a5c2e508e210fc21589008e5311e42968d808e33401400090068d4f0c0c2f242ef88f20a7c35341d3873206f43b382f905de074c408872a8d5f16349ea91948cff005c00f93ac8a631914299452982de3c22255d0a50933440c81a445386b6464219aca43075a0f1451c4015830a00520a6c09109c249b2003c52d0a520cd41529345000e4b9c72c40078a5a393c0038ddb029a37b4247813b1cb5053619a85290a5a4d147278bc7178a144c00384ab26fe376c515818111c2384c89984a10932062c72d8e47091e00fc35c845308da13fc0a687a488a7172401f84530ee61c043c8853115aa38f4034846125ee4bb2298cdc305864c7405d8e3d08ca33da255c599054a4eca19ac52d1c62001c6ed8171007e144c7238e5b1c9e129c095842f066a370c22887790e521e6c0dc84cf031612dc3f88e3c866b14b40038ddb1c8e04ac253803f0a2606540dc8725029b1dd422840d18536170a003c52d01a238f45e385290a622f148f28e471cb6393c25b80071bda321c510817b07464a5419a84ed095619fc9bf81791c6210bc51485c31cb20a6c35c843f1615001e29680d11c7a393c2448e470a52473426c81910d5e1e944998e310e32001c0c2833b054a4d140a6840481a314b45e385290a622f148f284451c2628fc936935d117248ec0688e590b7212ac3a593bd1c62393c1328ded25660e6472d91050d722bf457d86d515fd28fe296808f1b86) (q (ReplayFast.packedGroup 6 0xa544a68079024e0ccc119847906f21a7c2d185a7126a24b496985e50af204fc14b8e30837f0a544a68079024e0ccc1198449002e007c22290bd128a08d418383050a5e224438c88e52202169c1ba83790ffa06fa1bcc29319f2119c72b437580de01cc415838d027a04541498896846b0a541198079024e0ccc20d81ad08820e2c1c68841105601cc14a823300f2049c199841b08820e0c46b8635088a112485e8945035a0e2c4208207071a20ac38c8373087e0eac4a68a35039624b49d5885101ba0de43ab873b05fa08d2116c295046601e40938333083611041c188d7071a20ac0d6838b10820dcc21f83ab129a0bb4102822d046a24b439c93ab0eaa214406e83788667256c36a8952852b08cc1c78657024e1124222833307de10f41af83650836105450388a3246a236c479855b0c5218fc1dc881905290cce119838f024e11e423b8029075619fc40c857d0b0248d4338867b0b7e18a4305829508360d0452886c30bca47b418281970ece2fec1d4840506660746389888510fa074443d43339bfa380c6f18483245206146e6429592a622544a4893d11b6168c1bb81cf052908ce51c81ad0466233431a8079120219fc40c85810aba15f444088fb11fa0ddc0e782070b46140c96c85f50a9508ce91a8a38824f01e435a81270466285217dc4470f9d08ce36786cb12ad049e03c802b002e0bec1678233246a0ccc46c863b024d0cce03c82cf046618cc17d802b002e049e88e8fed0aba20642be81fb024d08ce48c86cb1229049e35a84790bc601e4093893912a22364449894706ee073c2e587df1fe61eec25387550665049e35a84790bc61944365867911aa24c4446894106320ddc0e78503040e049c9aa8923092a1bac3a987b3065e1a7c291412791aa0ddc18c84a10ca2005c0148103104e038450d82331e363c4c3a986bb024e1d6217dc1ad0d5a01e20d6ca4d035a160433f41ad835a01e449c8951059e246431b867f103215742be8893246a251c1be82fb040e236428181cf045e4b645158736859f005c22380290986190454684ef071228920d6c1ad036a2934206865300f21b642248445059e24544988a3f217a18cc49189411032195424a88170a06223491a88d50632073c1ba87530eae1bac3da86990a45194e03c86d90852112422384450b0618fc2bb88eb059e24544468827128228fc8a6863306fa194c103892311d2042c18d840b07661d643a9918511aa219c3f141ad949a01e40d682cf268219fc2be885e881b13bc36b41ad949a01e436c88c310de28fc4918655021a1034498863f11d606b4413440d80f21b6440c888d246a0df410288d5039e103252ac3e90841294e2138fc894a3109c860467f8cfe3f52526c07908520702525c91501c62352356c6ad121129263fe819e948b11dc01483a302b90f9e323868907ce1aca51fc447088a12fa51cc1c100f1073622481cb039a236449c864b0a7528ae3dc85ed0fbd1b5e03c8477002e111c014885509e61b5c42884c3246a1904512c0fd095d28564a689530d92254233dc02b002e0e3c33d42438056005c322824294230fc487b483380e6132c4194a0788f20cc620b8330914b168c45249d5802e0272496c8b111cb22b436a88a8910f11e42248445103a1794443843c91bf17dc45485a9926216a44a848a1956228e219ec4490056005c09f8533067a07d23e9c449088a0d641c585570fa5221e1ac8556869f1b3c49a423791aa235c36788da846308dc1a782308e271c4c0e581cd11a1219e2c081c090af13b448a484f8726218a424c88d0d9e0ec44484841908a21044494845911a0e2c48048418daa224241dc9450ad624b240ec47908921114508472983d2095a38cc7290e32253240bc55f0ac6223227cc6590d06228a1bac37509f1205631f85388fbb251436789488fa725344a087198ad2223234ac8c3118a1b54463452f88f2170c18281c0891b11242238b910a72491a1fbd35706ce04e21f7c47908ee0e3c7e3843c838307044a8894d0dae24021efc01f060a44221e7c855109a1b5442843b7916622a436788ac83cb079436986db12b50cde36788c8861716044ab42cf859e1b4c36c895e859f254c366895083cb243436789048383070448486d51209070636d86d912ad06fe9a080ac80f307940df82cf1cbe2f545e9807908f21124012830a837f07041728177037e0b3c03c84790892009405f8b971b5a0c2e8ed85c2859f0b3c02d82cf00f2079401580170616144c28c85211cb647d4703430b83ca06fc67e80350906113c3b9877f03ca0edc0df87d319f90b3e0df81e505ae07040628cfc8383030c16b41bf83ca11141858079037e070416b80c3037f06fc0f28e4c82930e640a441bf837e01e406182d70383007c00b846700e211e40158447032e07042e1824510120c540fa87cf00ee45b45fe835284330e2c50341bf83ca06fc6e48057091a079423c8447088a395425f84b7217206543c287890f521c1c491850101521ad42e782b70bce39820dfc07105ae079403c8447088a395425f84b711420bdc491407983ca086472681e5043206fc03c81811be606146f0801f219e062c0c680ad1b9101e60df844703ca08642228e4308ee00a416783dd02ba37cc7268e55097e064426c84b7219e3fbc89d88671bc2372467e8419066e01e2167c1e50432) (ReplayFast.packedGroup 6 0xfe61fc894d081f0fe44a0856112610fe641d855f0aca24d2179c2f3043206b2179c2f3024d0f260538ec287773b0c1bcc0b71c4d0bce179841b03590bce06e82f28547112422282a2842308442bf855685e7007c88482f3121206bc43b81b7196e20b2179c38b0212110212ec35b06d6097215cc20d26e107368439108824f0374093895e8213042423c8449088a0de42ae915b079207342b3824501020ae441d83bb10450ae62ae84790aca157c4158935027e170c18481b7120907360848379039a09142b341cd88f204241bc855d039a16fc1e484450892456c00b801f0572440420582f3060e44242f281971cba38548108dc5058622f2179c10906f215740e683c908f216fc15c801722020fe41c98311041a096c03881972042208215cc55d088a11248ad83f905e60c2415c43f981023f5215cc01700520fe415c88210abe146428e88231226234c0708f1887931114224810906f215748ad8479002e25041e4894d039a16fc49885190a3a3f5412280711fd2065c2a18e03233a1a9c88041cd88f211240a1863f03d207321e4c445089204241bc855d22b6250423c856112623f541228081027e209c2e18309036e24021ddc13f0b860c240db88fc86f304241dd8379081e102a1bcc10908f20eec2df801f08660f24183910906f10f2608483c90b0e28e21bcc197112e0de2219c109002e4404207c309035b03740d68908879304241dd83c88817102c45888a51151102e2d485a70b4a24e21e4c4450892456c23c85bf035a03744a889091272251c18483071162231c2f285a50b9a42b21ddc10908f2112422281ad01ba049c484895f06120c1c20d85c30776456c29985e50c161b0a1ddc479048e15ec35e849e82130374084437d8b9a2522185c37d08160ecc21941f9832a3fba0a1c449102904264498143127207e418581090eca15b44a841098616050c49c810912ae224c0e787e311b10c2e0a189390212255c449830b039e0eea185c143127204244ab889306160eee91a88d886170b941bb820b0e6e1ce43dc87a10c7215f44a88947216e1f7c2f680788417157411782070afa251a0fcc10912ae00ac0a18017246a07ea0a1c10912ae11e4224863f0286086c0e6c5c30a65050e185810983f2224c32f82e50892111c00f844500f206b409381771212257c32c841b02120c1485e89510a5e22c44a38571040e073458487370ebe082c5c8864b2116189c8a68855148a19dc47883bb028621dc524934084171af489341cd838e07320fcc1f9021306b4084812712124b4c4af41f9912624e42b7865f1272224c224802b002e11140d681271212257c18290bd0b1222c40fc820a859301c416440db80e2036a1dec3c9077910363698b1887df12248e641a78256069a1f6c48322890f7601d8c5a87130e3461543758f7a4102199c63d0a690c6e24d936e85f7106c8a040dd8d2e0372177c2770df50a660b1871c852b00ec3f54235807e2f6a119c27d185108b624784d6837f120c64d41a9806646c20d3c03f25b9068e23d8c2c82af09f45ae410981ba06b4484812712be0b940bb8a3f1252195444985c90836196423c88c70bca0c3c10281570aba153c2be857912ae24e41c08833105a4d5c10282e5075610dc1ee83ed06e223c446c81090636103c4d780bb0eb9055e06e81ad1212049c4af830f08f2179400f87fd0836112401484450aae0dac1ac88870e9e0f7442a8157035221da085c1cf1279037614a8233024e01e400f8333083628fc08586d5124606fc06e88d521160f3c0d18827034e21bc9a087fd20e5068e23b82fb09e5037603c810b0daa049c14a833301ba209c51f8923046606fc116841b087a1964172817705de08d40d184c7122a13bc5228a5310de06a41e741a386f60eac23b802920461fbc3aa81a301b204e46158137022a21bc7fe80810ece2fec6df818d1bd108d623c8477004a1574656808111420cf414b813e81bb042c1bd8079024e0a541998a3f0daa248c0df865905ca05dc119841b045a10f417783ab0246132c06e87550fde408c2ae807908f211dc00b8025003e32b40388767032e020c4048e49061204fc46f40dd8346283c06e891509de0f3a116c10b00f2049c14a8333147e1b5449181bf04660e341c18437104e235426587bd0772108447441bf80f21b541198127052a0ccc20d81ad087e11041d58373071a0e0c422882711aa132c0df915f204624b43f793ab0eaa26941e741bf8aba1f4a085c23300f2049c14a8333083606b40df8695021611041ac838b071a2104415823500e608b211ac449088a157438c85571289042e0df8295129a01e40938333046611e400f910902160a642e1819704690a66037841b06122244039882b071a1d3c8e18851035221ca11ac01711ca44042d3889682170b940bb8079052a06fc34a894d0466049c199841b0cb211e400b801f088a042c2e185bf05de0c2421e935708420d641c1808311da4c6446b83b90bca25142e68d8682170b9403c8295037e1a540938333147e249c32a894d0466106c0d68017046a27543b391010e9e422c14c935706e6210446b882b14aa081418c810b11da0ee42078d850eb217dc9374235803e06fc8848197052a01e434a894d046611e42248445046a15742fb85f11b8a397405385e510e6155c1b58b46846b007c0df9109032e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d407f92f5123503fe27680dc816b01e407f86cf0056037427680b481ff00ac42b80dc816b0ec448b402b81ba13c425080dd002e00a4015916d142203fc1b380768057005c08584a10052041401580b5109a06c441340b5871a0fda015c017094200a408280dd021602d410f802b07ea07d40d681c1149611242238c0718121aa20e0c10b109906b646a81cb1151042e06e83b10382157405a82fd01ba05dc2248447021606b40e888d706ee07c4103882b26ae07bc32c86a8840f01cc50d92df046107be00f80b501ba07042ae82fd02ee042c0d681d111ae081c056895b041223141bb81f1043e11240158017088e0e349ab82e70ece07d40f786a8840f256c10488c506ee0bf40bb807904161d5c39d822f0462080410380730fba20ac32d838d0a1d082e31d832f14360eac842882a841318ec1bb82fd040a104c2e7822f0e6e1ce43a4875505960cbc50d80a7075620ac842887283e3112422283650812105c5038419083623142ad8873040a082c053831f045d07460d680b505fa03740bb821f0892005c00f84450c8e13e4508836706ca105c7ee8a07083201dc462855b10e6020c415820b014e01cc68a41ad81ba02d417e81770382157408580790d9e07440f8864709f206b41078209082e28420f8d2f511b5074606e80790d9e02d417e817703821574085821f08f2112422281d10c8a090c2c481f104da17042788211217a06b442c83cb0edd084600b826d22020c3c0e141f18aba4bd403c81ad1166408c10787ef03e208220e8c0790d9e18bc0bb810b09f206b4811820f03a21fbc10488b303e31d5420b83051436436441741ad899a06b20e8c4f90d9e112422387f30ede081c1da87dd11e6196c3448626821701e422481c70fc2074408586450a7613e42de823703960eda0e8c1c70892235c0e781cb126a22b43228f48838302d417e80dd02ee01e419981c1038e1f840e886450216235c0e789348217071c3f080790d9e4bd4085823683a3071c22484f90a7208dc0e7834f1279070606e80b5043e0bf40bb8333024e01e40e081d0824f112422384771142196c093864522a5074606e833302ee01e43b2824309f2256c24f81270fba172c83487b71cb2037427c849f19b2007c02d8293215a3f741ef8a110919070617e821f0ae218bc3678765048613e409387dd040e3b143f981ad905e131c9aa892a824f1124222849f0aa502d623c8449088a01e409380b5035a0c1c10885e4835b281c1c58440816b037417d82a3035a02d415c8209041606b405a81c10ece10fa0e0c01f056e442432f80dd05f607041db83f5087d070617483ba816b197c15180dd05f6005c00f82e506120c1c0bb9101076e44241298209041607c40e081d103f6091405a826111d21b3c4794209866e230a0f8cbd1016e30020d6c2a301ba0bec00b801f035a0c2418391012212082412981f10cae25144ad88c511da17441308c7684a71a2420a83e1074907c618382e502ee0a8c17d81c103e2230c46288c91182455c2e5824703f607420f8c2a305f607c4105c20b06fa254a105c5cf0ba22502104c84f115907c60e881f103f6091c19988ed04c202d66b48eb3016a385a0fdcb4f1c0a09dc70b41f184a609141998b4f11da098470b41d19da238d405a8c21048a2d3a0e0c449088e1aa20d6c2b901ba06b41fa83e107560a8c17d81c1129a25144ad88c511da22b42e58209058d07061d880dc835b0a8c06e82fb0716007c97f843b221210641d8894d128a256c46288730b960bc41e4414384fa22aa093c0dd024e4bd444a412780f2212406e41098a3a148483340dd835a037408483830682049a06ec3cf05e60cf40a1853503e207440a1810900f215740e080dd024e236420d8a3f0c6215e44948947040e436441680730996458a0f8c2f3021211e401580170b7e07ec10582ad03e204241798503041507c608482f30416005c04e81f0841700ac00b81fb08f216fc20541f18056005c0fd847910b507460a182f3021211e4015801703e216fc45081fb0eca074421981f105e604240a188a1079e00ac00b81fb0eca11e42df90670a42221449a893912620b843fa86e903a2148c10588fb11560c2c1f488e28a4704240a182f303e22284015801703f61d9423c85bf03a20fcc15641f183e20f3e06e82f311260bf44a841f18286042400b81f1013a14dc1e7852f0a46050c29a45378212388c29785230a6b03744ab452f81ba2542291c2f30ae20cf606e889283e30bcc0f8833d0a070fcc0d644d7890a00ec945433d88f2170c19e43cf80f2049c1e78a4502ca3e3a0f8c10903e1130e0d7887288ef1c6444489410ae225120f8c43f0359050e179814303e218fc00b801f0106160429b41f1828616047ea414382860eac179810908f200ac00b85bf03f607c423b82b50817102c0e88fd288ef0424179802b002e07ec23c85bf02860eac521420b927223441e288fa83e30bcc0a183ab0212125443a812682870bcc084847908ee050c2df80dd1126254446c893904160bf40e781f0893f11e400b8025003e00a4222898b12aa178a0a1c5810285125624a888d05f2240224ac2fd05fe2202105c2f31126254446c893905fa0ddc31c81cf18da082a23bc2f30056005c0fd863f003e11dc7ea8537010511de179802b002e16040fd440fa2b6103a219c09d055d) (ReplayFast.packedGroup 6 0x52613e81488a534a448f18b308a4b1a2c360868d0409148e28984f10b8d140e14f8350897b0aec25e44c38f52140225ec593097a1e3a0e7d10515e62adc0e78b40897b1d1c2eb448d8b2e156a206c48d0a7a024410243dba5661032184c5f3097905e6700817883f70eac0fd4025861200921a8c35107b50efe13a83be84df09bc2614495a20a12521dac4850769037632e80dc83c70d840f144f98b92222a1edc18507b513ce2418910877f17bc1df44c38be618aa14cc277053112a601887d683c70dac0f144a589261c0a125d23510c6092c0fb423b80ba02b47ee808f008e0d6c1b7811504a6076c8d74077808e0dac1ac823b210201dc8d7449f852638f216dc33105b512563f1911703ed108e01a803f00763392210c5291be50ebe4b491c914810b661d782d8881b1084405853c866b0cd45168a33076628ba1dec42701690ed601d8b7085b7262c16d85e6875f109c21185e6861b0ebc55f83bd15de0ed457a4175847a05d458b840d0daa2c6a169c2d306190ebe21483af157d0c36963841b0619075613781d4891b1a4c1d2448191560cac7344127808206f441c8399024d11f632180ac88df09dc134c1bd25220e6438f871b0e8a1ddc134846f211111e60c681951eed11de65084608407080c6fd8fd704fa3efa101c20304f20a3c80b4449851e10ea223c7890e0e02a20d6c16b03590fa61f48cf687af18241eb4445862e0a248608a2883a706f413b832b007a074a21dc51d09ad090e12182568867144c3b844198526338a18cc08b063106b613781ac8667138411b4319807a06f41cc82770632032c19944158696193435584f288270aa49d9411b82361312207c4a509521eb2205c4892221101e307853887d30fa41128ce888070244067802c87f308a47e943f7962a22aa1f0c3e11a050fa671b81e087c30a0c684428986ca456449741438512050c6ad4289851209cc6ae43df852e4fa21e7d24904090f2e0c5818d144237ba1e4c4ad25110eee5108c8703360e920e8c18503a105e63a68cb102f247ba1dbc6b1030a0a9419d8405080e10541d443a78cc62cd21cec01326990df6332866103fd0dee67d80711b8d0d061a08d5486ef355c0388ea0869f366c0388ee6868b094c0d24337866e36121a0c0711d3d0cf60c3925c866f150c0f743338dca11cc9c3432f81b6342218fcd1b00e2399218cc16b019602240de83990dc21c6c87e40fb87324dd202fc01d00be03ec0fa41d1848e0742185c1291bad0bee6f28a211ba10bde0948e6e85eb3a640388d4e81d3165459f80e885e70aec80142ef85460b5c21788aa85d33abc75f878f1de90b9e8cf91b9256a487c0d042e1807a0bba167c38306850b2e38b88aa858f3abc03890108017002c20142b9819e410c103411d823a1d8a151c42b164d07c602b81f0802f005c45c4261802e22ea129c0172405046e00b811a8223005c0884243802e0e7211bc0170dbd08c600b8524845f005c2ef40f1802e03c2108c01726f9083e00b91688417005c3424209802e1a1a103c0171e8d077e00b81de840b005c240402d802e00b20f8c2c30b2624fa0f7c2710576164c91140e181c246ba0f4c277228d07960588065084e06820e9c8991e59074660f8c651275072e1cc80cb187d070634983a6835b00f419581d2824f1cac08ed0ff04d1043612893f282171c3400140e9802e165436f80e908fa15342df8c81129503fe32d93d681ef0a7407b40eb84ee3cb2074c0170b2a023c4a1922c81c304c403b40dd8c92473a024c18325ae02342708017019e012491781592086069445f8113023a493c1a280fc800703ac00180e881734b6c35893bc816b005c8de8ecb218101e671b9061045608a47e7402b85221d82014c1291ead00961c589d303d202e200fcddd1b9e09d46e840178056042c48080dd01c203fc085894d021a157403c802b002e009400f8029088a1b444a984f906aa0d840bb895505ca125405a872907f104362ae8449088a1844322840f024d042e07f80e10aba01e401580dd089211142fe81e502ee13e4093864522b60fe207fc0e10aba19fa070c10b0056037407081cb119a23ec07f82cf22fe23d440d8819092a070444040ff8056042c0e588cd063206b403c80dd08f2079448286832192193c1bd80ff10ca23d451f88f7021a131c811917321821fb42048425103a24bc3ac88b50afe081444041cb81c206b4085807901ba1b6c17f81770396432427c863d0985072e17f80790da600ac06e81e5127a236c167917f123620bc40c81c1112903860d6810b00f200ac06e84790892005c223801f0052111432281d102ee13e40f28657059e45fc2bb85830c4e040c2f180830d1207bc36988db123620bc44a88f301c2081c03983ad038e072c68f8d210d7a0a7c45941ef802e00a4081890d119a23d440d88fd110203842e580731a59074606e86450056112424a82ff05ee227c0f48f48835b00ac48080dd00f206b44a686d112a643240d7886e835b042c46a802b01ba0b3c8bf8915104e06b44988819092a22340e0c1cf040d06b606e917f104e0b3c48a863d0cae042c46a802b0892111c2c18495111a05dc1038627038e06b42de86bc821701e401580dd0642191c27c810b1202254c36892351299042e06e8647064213e403c802b246a079205ac2f505fe22a2015c02b01ba)) (q (ReplayFast.packedGroup 6 0x1e6c09584a726051a1e72b8e3d1c9e376c31bc483258507c602b90f50a861e040f887751c2a373c137c483244901fe03f826f0a6b10cc6dc80c519c510ce05d80bd19d909be13784331b7e338c29a8dbd08c610cc6df8ce3025e37046da8ce31b8608a46df85c91b9217c433186b90c0e44b48878ab28b4b169426945359b8212dc97887850f361ea429a83ef094236cc62384a725b636c2219c5a3017610ca315c18d1bd510ce137843308c618ac67b8cf50b9233f42f886630d72181c9a9910f0d8e2d22315ccf719d233d40ca8493036e33f42f886630c6d10ce05d932919d233c467a867303f201043c0846d09b21dd4912844f19ce10cc672426f84de36d46e2868708c609bc6da8dc519c600cc6e1862b27cd1a1e6e08ce31b7e36f483292f08b4b198c6e4426f84de118c2d24607904a14944f8426f8b4609bc05d8cf919e241ac67a45a584de02ec67c8269008244f435745a3817633ca137c0bb19d109a667b85eb19f101fe03f846704d236e46da84651b8636f4245826f1b6d09a61348583817a387a134c269017a12962328e1c88ff02f470e4269946e015c05e8df721aa38840e9c46d03f101fe03f84671b6a36fc6e184651b7a074c6d880410a3a370436b87810f0a1dd43d4845107de12846d9820389c215ea0e9c03d1b7e370c28e84a708a21dcc3bf86d680ff074c233807f094a391c23f8e0e80ff11945db807f0a0638ec6fd80411c7a14747158e0d0d0e080c3a082690eee379c22884e10b0501fe03f8dfa8a2b0a449f344a58a2a2da402b85a30b4a38c472784a51c25169602b939921aa1e04236873f03f22c940f48e108b471d946fa8dff27320b0c0ca85a28a2b015c28a83cb0b49145628a86928b4b395c7018e510c0e435228ac48300ae41ac86a8e4e83a7119c0e944db9b9a4b0c6ff41d383a6391c707847f08ca38e223fc2c30b26124c2a18e45032a4c7438287d913b239320e9c5c903a611fc26d8465146223e471d8e3d1c864414345863089b7136c232807f9c1a01fc71f44db88ca37ea23fc5c908aa136c51888f9271a165c345851508fe192462386d11bb63f6c6f644db80ae11542d2848309b6435403f8e1283a7124c34e84651c7a1a243488dfb1baa38ac70687410e5e074a34ec69d0da2376c7188e130256129c08546d18082015c9cc851d21aa1e04236877503f21144350c4a71bb11a7622a87651bfe136c0ca860788da1fda252c277037a065425245158a2a1d922d2d0211cae37743688e0289b716943b24437852214842c68493010e015c83590ef1f2a1dec3b986a10d3a1f2c380877f0dc64d2483b84b50a8e499430380a9031a136a085c1710656042c0f4400b8522002a002c2c304fe10dc9f380050f8918de35c86dd100e20143ba87910c6e422238cc03f094e032c89c84508e2735c46bb8d6f1ae641ac6a4470389b22e8a37dc48325f91bae25386e9819605ac07392550fc916966fd85a51b991b9624a86318be24912087c493021d0f46112851d0aea463422843cd862a18c41884235879a0f4411a40a780ae43d43c287a90f0e1f642a184930be21ae40538ad48dbf1b5c3c387d9061236da03bc07705c51b5e9cc92531b811b469cc8041094e4052360c519090624722d2c5a524490b8602b82e08d7b415470746958d2a3cca35acbe5176d1ab628e80ea82f302440bc410f89b2043a002c00521fe4aba005c12b001510de13f90f8857b0914023808302720a5c122807106b20d5c21b82bc87bf06141ef46a786ce4f1a34cc18102b51a5679b905f1e011a4e3b290551be91a461018dfb1c7a37547158dbd1c1a1a2401e832b058603ac0de87db0e82158c7a246898d0e36f2075c1e9119e03aa343ce2b1bf607a470646859d0a198c747468387ea0ac233fd21f08f919ee09781291eb119e69758a30883f0594425410f810e163491c810e82b3013c01640a382fe138415080a302b24b5420f840c857313840bd82b88acf159c69e818d1a1d19de0b6884a8ccb0a3c5e64661958a339c0b58ce48cab0a4c67b46539f6614747bd4127845209dc0934235894e04b411a447780d21fc423e811f08ee094a328c2991ab5193e4d989c5075a26ea321cd0519fe0a6468046418d7233f22ecc5930bb118f6094812f1e2518ee0d49227166118de23684fe85ef04bc17b4635806600c478c46339c1e45bc71640c986d603222ecc2c315d5159e0ca8566814f029c2ec46298d2218a2014c12f005110361d2869108190b3603492ed0fe20b340cc8a1e8c6344ac8bb462f8b261f348fe410b82161d02315c27b1b6d18a634982048c4f1f9c2da81dc897b1ae425e45e7914e39222efc4b7074d173e8879235222e44149a545cb8cc6146c59e45538082154a2d4c51909ad169690993988b471e24383931c8b2312dc3d74583894215ee0bd83528aef21fc92a81a68adf04bc6b881291e6905e6067859102f10d161a28a208acf0644680434589c20244026817b20860d122a9c52124d6412a1a9c7ff20860d4c0d2449d89122cba036c36306c201b4107439b8736489224dc49b093a057229ec5f90a791536695812b1b310fa694a9078820b38dc1f440fd87c603f4082454b896e276c59a84cd164114f628d93348a77081429bd00908c114d609784ce8a5f05c44b340fda21a03f2005c00b01c907ee0fd8b4f1c69) (ReplayFast.packedGroup 6 0x49fc7364087a4fe399a000ceb900023b0203fc0870f6e03dc043807f0f6e0b8203fc04b2556027c88f87b7017602f48928d1f04da01fa043c7b724324ab488f809f08ca09b404380bd03d24162043c0bd024e01fc79980011e7501fe01f8fdb27ce3e42015c07f005607441be81d1068a074412c808703de17cc112911f026e2644134c12f025633fa0f7c08703a20964683812f0452147488f81371cd2263412f813f047e22aa043c08703a317240e887651dc64ab488f8e891ce6069c388874505d1074692e9219223e11940c3826d03a23aec74c83cb1da907460f78269079639b40e88ec6879714742a182250be615cc3e087bf0e5a1dfc7b290f484d309a473441ef9d263a5c74a85f30916150c0f78e9086fb3afc0628d10868b3aec1a0c0c51a19021e68180c51d2500ae03f808701ee00ac170c0bd058f02ec6b8402b805603ac05e80bb223e08fc68f82699156074628e825e805702f407580bb1aee0d0413692cb0055021e03f804303a223749568465223e021c3b28269211e41ec7d38f5505c240aa134c0bd03d33ce47ed8f8e810f021c0f480bd1e6a22ac356900c83d302f445581e91e661ab480541e9a7321e0439f81e91e3e3f6c7bf4087810e02f47b78fdb1e19097e020812b02e20cac2538451226e000a0e8c07f24ba1ec490c4127a0b6000482640f7817a02ec6ba40eb817602f46a44087817a3f3203fc08d0b9201fc97d82a125ae021c16280a11ef211a40b0826509d613c49ae85c70b16144c88280f701d634347648ee31d0a049c75540eb858e04bc0758e890e3239ca075c0eb1d0e3a3c34285f123e503ae0758e6b024e399a07bce991a06399473d80eb825e1c62043d2fb05424b5c09b82c501423de40cf84f10b8e144c920808701d61ef413481d081d702ec0758d3f1fb634a2075c26f01ee34640758d3281ef063407b8d1d08de349a07bc12b065625e2043c25f021d01fe03f808701ee3de41a28d0d1dca3b2477180330a290d1604393391ef20b1488f83451a223b347448e73025e0df21a2c08701ee04fc99c8f79223e04dc1628345025e08a44c6881913ca198c34284711cf20df60b38718868b344c197829106810b1e321832e81ef021c74c8d03223e04bc7328f790e2e05c499c82c50e3239ea043c2e500de010c92e80f72556440488f826d08ca021c1638a091416000476a42c7a67205841638e8b1cea04ac38c42c786820b1c1358ecc868317ac02086ae810f010c232910104da01bc1a08e9700021d9203fc07f1ef2021c08783450176365a1a2c7bd223e09a605d8d250d5a3582043c2c51ef2447c09b808704d10b167bc87fa810f04fc88f8087058617ac28d80bb04de1eac1358d1c858702ec6a08fdb1a5509be69b8fdb1a4109a67bc911f1862097e05d8d311fb6346a0e8cd971eaa40ac31d8fa6821f02ec6a74087810e02ec6c14087817634a469f82991ac901fe02180f72202447c136807f0f7a1194043902f021e1d940758f54821f043c0008f570d5a3fc2087cf4d0d5a3f92043d02d20560004812407f80864404136911f255603dc232810f00fe1d9404381d11f663f6c7b141d1a4d21d9203fc07f03a2361412591470d5a1d047a787832731092e78c8fdb1ef50746000926927ce00fc788410f858601fc3b28087a06e409c6358c67203a120c21b407f80fe01049f38f2b1fb63e1203fcfbf00023f12002c07f000a092c67181d1010e172414d810f010e0a6c1258dbf0b92370c6e08dc904ca1b92125c005049610ca053c5f3014d092e04385c90536097c087c2470a5a406c6208cb50496165c2c48463021d097e04380050b460a6c05d8cf519ee172413284950c6233f2087cc351906156a043c005010e338c08781d1818a36e2087c0871b8a16340028ce31b7e3704247810f090607442318dbc83a300d46e0812f096e4bc49619293247a1e046d884a11b661dd40e892da821f021c6e08dc50b1a00146718dbf025e17246e1848321f61dcc3bc93130f3636cc1378db1094e1692043c0050b46097c23180bb0b92001467c8cf704d233d4241808704de339c0878cfc84df02442708345188a321a043ccf90a32120c2c68b5916aa124c0438ce504de04ac2538c8d0ef61dcc3bc878b09ea12cc25c87d9045a1e6c2e985d709a615042a282c506f9097e00285a3000a097c99480bb092633ac1e58cf484df33e41378ce484bf02ec67841f1817633b203bc175061a11c2002c467000a01dc6dc84651b8636fc6de848b0dbd01de002858308ca01da054c1950c5501de002807708fd029e21886630d721b7203bc0bd1c46388405382d6800b011c2e4824508ca119c002829b062a0c3c12f911d25a60adc03b81f1015236f46e08b451b9107c671c8e45168a393203bc29b048a0c3c18a841705ca01ec5e3807681532abc0548e3b0c62390a054c49300ae4e643c487070152065472a85f10cc613e2002c46708ca09140028dc31b8a36f400086c104da43342ea400588ce11940028e491c721af472340058926119412281f107be001471e8e4f1c26015c1e5c1950ce60b0c2234005879638fc7068e2b0bd600121e5c49300ae43d43c487070bb238541e582c3015117667058001056e09b418741f188ca1a1c0f88e3f1baa383471d84830bd6489472188e70bb107c602b81f121ea17ac3c28ddd1ca2))) (q (q (ReplayFast.packedGroup 6 0x347c0698d5a80bf002c00e925d030e22ac0c18465255a1a547ed8f911f1a3e24241839a803b002c05b81f1001602dc01e8e271c4a03e40528e21032a00746e8805f1bca13647f784a4803b120c1cd84a48017002c00e80b7007a056c72e41e9894e04ac2338e591cc20766753922482b700f472980a5090602ec67d84671cb214640ad8ddf08ca39040fc90b909aa13643c08df10eea46042bd415b807a02ec2688cfa803b0074005c0a50f6e447c7bc82c5033e056c0f481d908c60b0c29090ef0ef61de4399870f017607bc7ed800b1a6d07661008d8503b23f6c05d8d2a84034f5405d826f04d6097c68e415b858a3de488f87b7011a119c92e8465243210440b084ef09d609b4102858b02b6361412581d91fb63d740a38f4e83b33c14329825e82b74f540ad804121de3e548ca877303b2097c135869f1e5d07662418471164a16c42fb906b0c0a3e8a0adc4790eca4f545388131094e3c7200ec15b003a05dc05b80a5034a067c0ec846309f1076623f80a90d1e04c40ebc0bb19f904c63318130834b0244270817b019e28846439043040e06941d08cb706de241c08083e72779056e00e8177016e0294233846500be067c0548063021e048c08d81311b0a394471f905f1bdd04c628c85f714fa441453b411b9bda427408d8e4e8247475c3318ded213a046e82f849e821f395472184f51be5018e0378177030a043c0319021027e29dc5008a79036206d44bf8a6d026204cc0408a5d0ae22f1c52e843514ee07641b8830f04020f041fa8a7a80c709141ef405f812213840bd80cf1442321c1a99043040e06941d0836f120d015e13f869f25e5007605b815b08ce1194343801d00ae37646ea84f51b95015e0958fdb00c614646f7401d82b6119c05b84650d0e024427082050b36017c00e812319b6443c04085570532018c6ec8dd51bc2124402b84b70cc60382031c03f094e11443bc879b03da133c72a84b71c85007634381d7008e09141be8809003a018c08d8aaf12ba0a5c6ee8dd91baa37842fb854a852f04ac2ac41d783ae37346ee8dcf04d6374a02fc467016e1194343818100be336c6c4910f0102155c09c8aaf208e104202fc68706522e7c6ee8dd91baa120c83584db048a0a5c404830f00be0c52194c12b094e075c122829706fa2024187831520de185c02f41d7894e00fc0959021027e278c22889cd0ef61de443487330f3627940f685710972397a0adc0b702b602ec67a8ce70aee33920adc423016e02940ad80bb19f233bc67a8ceb19ca120c13f839b19e2118c67e86550d3e17dc279415b81221384102859b0b3a162c21180b709c604dc05280bb19f233d46758ce50906065425380d3073633a4678829702b622fc0eb88e1139e218c5288cfd160627420ebccf908c644a432a851913c617dc67e415b92ee26044be85a709da2612069c48303021384290890f04f606f43bd87cb0e661d142d981d726021a5c194839702b6057420080d3168d145625b80e089f302ec67a8cf119ce13d626c81f889c704ac0978ce489a30e6c2328e408973386470380410ed912ce05d8d76892702ec6bc447f817633e223bc03d08df02ec67d4459817634d2223c12b068a347a15ec67b025634b2070c4590f0a1e6c268403d81c2029405b8005013e00f2070c0bd0176038415e84471aee447c9568f3b1fb63e42223c2bd014a000423382bd088e0384241858d0176347c6b980e10126029401e804b0176124c66092be888f447c15ec0a5057910ce05b8cec882f060c92e42bd816e0012070c0b7088d0186172807b048a0a6c070830f062a10cc353843500c20af2070c04d048a0c5418784170a0a0b8c1b680e12101111e22380a50f6e0012219c4170a0a10ca223c0a5007910de35c8d2e80c301841714433848a0a6c023923f04260b8a1e8c08f08ed0f2e02083d0877f00a42a6437d808e173a1a2c06f0add05260b68148821f443c087434185ca189a19bc47b16510c26245830883c70d640f142e989c64daa14cc513155d017e007805e84770d8c11d424f8be213e211accfd096e17d4127410f8fc621a4080410b8bda1ae43034049800a00f403f8049058a0b82024c07f223e043c0248f7905c1012617087bd017634ec69282991ac100f6002807f007a012405d82c5026e03ac05e817f1a3e042c6ad80a104da4de46bb91470e7a243a085c17f03a2021c455403d800201fc88f803d0216061c07580bb017a4de469a8d1f005635da085c03d01d602ec05e8d1f1a6a1944455403d85ca118c7bc81e9092602ec0f7803d164a34dc2c88d7c807b00f409580bb094e042c69986e91ac507a607b82cb0176346c01f81e883df34646908d2320be349a0f4cd1b1aa21bac69841d18696191c3268f14824f26a44cf83b3133903de097812b1a35021e095852e80ff119c000402b921e44dc0d34001805601fc3db80011d760d047719219223e027c1368e6f160a3b92000c07f00021edc1be925d255a447c04f81611d1239cc77980cb09064592000c07f0f6e000404f8087274e012c07b80c51a2503de2c6911f01ee466c93f8cfe81ef09b404d828b1cd6200c7404087a74e22ac6838087013e3b02043c03521f6120c28c93e70ef609b43e592d70b5608d47344001a74e486488f809f08ca09b400085f3010e3b6c758848b066d021e2c68087077e) (ReplayFast.packedGroup 6 0x37a426c80631c5a1c547074105820a078201ec0bb0079048e0ad92e6807b00f405b800b021e33cc068925705c1043e052859503f2067c00580c1017a008c70f403d817600f40c480b7024600f40874123807a002c09187b7031a353a01ec0b7007906ce05e905a807b00f40d981c103a7002c05e8f34838300fc005811b08ce4ab405e8f8b20ae416443f871b0eee416c28c93268367002c23381c10366375a0e0c00b014a02343db925d12b20b14208902f09e21ef403d819f1f4a29ec53583b3077229b41678a68836700fc0058e391c9a39247238e45090614642fb8195089e1dec3b987cb0e02430c3bf931d10fe41dc15b8de90a7e17a442f863307461a6202bc58f00ad06260058d9881af118c9ea403d816e11940058d9908ca002c692818901ae119401f800b1a9e14840c68d7108c6365c112803d1ac106367bc8d6104d635fa0c4c4650247002c679411b8016160a06bc0d708ca043e00582e081af02dc00584650f6e33ca069ca29051202d2054c663079501ee95981c10409017e30791fa807b0a1c0de876d119e4ac200cc21f0f25004602f82b88017004488f8019007a0a5c00c803d01a601ec23d800b03d2006401e846511f2035a03dc011223e01ec00c8467053101ee054807b001607a400c803d01a600f414b8465007a28c406bc0b71be238d4729905f1c8101ee008911f00f600f400c829680f7004420b803d00321194882807b01a702f41bc407b83d2004400c800b271a00f40c680a5033e0b94030807b01a6081447c886d10d621c405b85650235034e1eb8597079216e429c83510c1e07ec25f8a6314c2131c5324019803202a688f80108033006405481e9016e13e200cc46301a607a4054800b0022043c2ca80190b7e431435584f109da32cc1304019901a02940cf812309d613c493692e7267a0f6c00c831701ae23fc23881890c964adc10d835b0c4213049924189836602dc05d883c824716540919183066210f49ab83831395048e4068595040a098426f84e7066e4b9c06b85510436192c0809353218205d405b81d6821f02f413740d3814a07a40cf80a90016165459f80110c4a1ac41a881850b7e0a9418b82db230632b427383370aa214e419f934308024d4c1d440a980160304054406d8b2a01b422282a525cd008e2ca846708ca008c35284f104c201b40fa40a9801616540f480a5017a02dc2338465101a067c0548341021e08141cf88710c4a048a008c1e90022034c01e80bb1a863f6c69640d38312002c97d801101a5062600881d30531056e32285070a7103462ca808d09d60812008c011001603442ca808d040a0cdc13085950af216fa068c00b0b2a0044046820509d6002c00880c1026e165404682610b2a104c92b82ef014a023410284df05b6030492c83370b7e141c29c92410c92037c05e815a81831654046820509d64972036ca290512431a008c201001616540f480a5033e08bc0c4801108c601b421f9183040a098419b85bf0a9e4c62036c00b0b2a07a4100822f0312004423180a5033e310402780d10d4a1aac03680c103eb43848c180d7a24e0c1496340c180161a942de85950b0a15e416980c080db2cfc102806d262e0cda068c201001616540088c41009e07a4117818908c602940cf85bf0a56034470d84af0c3a15e48c191270bc503462ca8b3f040a01b462c4011801607a4100822f031202940cf81370b2a2034008843f05de11a48c18205066e11741d780bb0cc2092a008c201002211a2011c59501a211142df4011801607a4100822f01ae1a9435583530022008c10c9127258e0c140fa90e08433002c0f48201045e0624052819f230507d62ca912722c24b1c2f182190aa207d429c43538b2a098206bc1e90016080411781890b2a4b9c2df80d70032386c3249135264a086a06bc00b0b2a03442df831703d208041179241009e0f6c406820509ba0cdc650818908be00b406b835b06ce10f4860817508e20cd405d8660845f165431286b1276616fc152804f06a615e42f185e5066e0e6c1174353814a067c234831705b60d4c2758205073702f41cf4353a3060d4a16dd12705b50d4e18b820509ba0cdc2a8845f194214e4016864b01ae0d9c22988128683137c2ca90e9065328a4860833706ca4562100c00b03d2029405e80b708ce1194054810f040237448678de4840320340cf859511f2048c0c488711406081413081b1066e16fc4c18cdb263107a601e8201065207a416280bd09250ca600581e925f60804069c0bd01a507a6100803d03d20a5a161c4e1012208141e480b8853302dc23b4297816e11ba0f4c4e100160244052820503d205ec05c8f0707920dbc3ca41e98402074e01e80b71bbe11940f48e4103a6394a137c0bb0865092e05d80b719dd0806005859503f302442708204801702f400541f1851649fa0c6c18d032a3eba0f7c4830aa506962fc85fd1b59060e8878869020503ae17283412365017e70081a4803b05bc72d400b807a002c00e805f0926034e01e925d255a060c7c98fdb1e79017e00e911f0016017c0ad80d31fb61162069c00b00be00741cf817f09c208142c5859b01a6118c9d280bb0e25034e00e817f0016056c09b84470966034c07588ab02e225b49d293d482b702ec68f40eb92ba14c478a40d3801612cc00e93a7014a4aac01780bb01d6)) (q (ReplayFast.packedGroup 6 0x45c2a0802b0a0d045e2c684830a4243bc12f87730a964c4c2a640f38b1a12cc20a83b30b46120c2458cc081db0a44125847f0c6e1242012c0c509250016108844701da12f4012846f00aa001423b845f07ea198c09784890a290096079845901da12f422383f5096e001423b802508be0df433185fd08622cd45898453098903ce07684bd088e0fd425b800508ee0094122845f06fa198c0798b35124a2a9c2fb856d08222cb42ca80d281e7045c2628121101103b62e7800508ee111c07685a5025a117c3318031004a129c26987970eea43ec22884110a2643142e240ed8b9e17141fa8025009a00142328433002211bc27a819f088e0644097811b097e0f6c1cc816710c225ec4fe935301da13c407980b508be060c9ab81748237111c00284770c4a1044098845e800b001423184bc800b001423c8025058e10cc11e84110b1e120c223846708de022c22285a5002213d408d83f4888b0b1c012800508f208f42088483088e4b0c1fa42c788ce14d211ec59518810096223823d004a12f4163800508f21114237846708ee117c1fa851d096e172c2088595004607e40cf45cb8b4217dc09f8b2b2762172a222c025097a111c1638445082243bc3b9877f25e20fd2222c23d000a11e42238025097a165431281f9097e13d482f83f4847b11641638041047a1044241852121de1dec86e8432847b08f423b80250422165425e844703f213d41fa84d9032244ec233846e847b1164163851d044a111c0028479047a16540fc84f507ea009425e82c707de1e9439685d2847b0b1c0208411106a10ca108c00508f10096231846508de171416384770a3a1194237800508f2111c097845f0422198c40c912b225a2794414813f24da02d42ca88f909d230344fa8025047908460028479058e11dc28e846508de08a4223812f088a117c33185d513262ab4447813726a604fc936850304224d5c27481748bab443c882898c8ba7075421945cf88ca11ba2e2c0c508b116e61468281078516ce13b93ba8b6316642cb864901ba19e429c45ab82e60ed2134c87f032246ea005c00b04d10bde00582f68903002c2404419801610621f0c00b07c10cbe005832e869f002c1a7437b80160dea18fc00b063d0dde005837685eb002c17a45a7801628622d2c00b1b61168e0058e848b23002c74745838016344a2bdc00b1a2915ce0058eda8ae3002c760456f8016341a2acc00b1d75155e0058e788aa7002c73a454f80162f5a2a6c00b1ce1152e0058e628a8b002c7344541801639aa297c00b17b114b60058edc8a57002c768450780163a0227cc00b1cf913d60058db289e7002c74644dd801639fa26dc00b1a0113460058e82899f002c73d44cd80163a22265c00b1d0d13260058ebe897f002c6dd44bd801636f225cc00b1cd912ce0058ed4894b002c749449f8016342224ec00b16c1125e0058e908927002c681449180163a6223fc00b1cc911e60058dc688ef002c6e1446f8016338a22fc00b1b9111660058db8888f002c6df444580162e6a21ac00b1d1510ce0058db68847002c739441d801639da20ac00b1cdd10460058dc487eb002c6e043e780163bba1efc00b1d850f660058efc879f002c75943cb80163b9a1e4c00b1d910f160058ec68787002c75243c18016399a1d9c00b1dc10e860058ed6873f002c75e439b80163ab21c1c00b1dd50de60058d0e86cf002c776435380163bc21a0c00b1d710cfe0058ed88663002c76f432780163be218bc00b19fd0c160058eb485cf002c68242e180163aaa16dc00b1dc50b4e0058d108593002c77b42c7801636d214cc00b1d410a5e0058ea28523002c74b428980163b92143c00b1a2d09be0058d0c8497002c74d422f80163ba210dc00b180108660058bfe8403071c9b184150fa249042e241fb891e17d425e41f583ea268c56884cd159907d60fa89a109962b3a0fac4c9098e269a0f4c04109061cd4178849683a71ae4247879c807305cc01c41c1883a02c205ec9ef0d9227b205dc9210a4a2cda05bc4b7171619ca052c05d1fba46e402182c905ba0b9c04192b919b501260bf81d1142d00f61cc8194801702f405d800b20ae029405b803d03821edc024403d817600f40059096831b120c29087c7209502ee05d911f038102ee0e081d3058a3de43db818d017600f405b800b014a1ef402481fb02e23eac851832b05224d1c8e383d883a702f40e0800b03a6497416341d38176120c248818d03d2163466081c1001605fc7c541b38fce4cda0c6c0b70016375c0c687b703a5063605b80a50092063205dc1c103ea06cc0e380b7014a012405d92fb03d102ee0d9803d001602940e380b7009202ea0fac1b3038e02dc00580a5007a012484f41b383ea070404f81c10f6e002c0d941c1816e002c0528005038107ee05b800b014a01247f941f5816e002c0528049007a3fca05dc0bb1b3507a605e800b007a41720f0d38506860e0c18a41d78bea32a20e0c03d1c9506262c68188832b469c1334021864e008406a8c79079d0636005803d1eb106262f68aea82b70f0c1e28a128237136424e410f82c606444b040639c6e365c1128d4e8023024400884e10b2a081201ec0b700c6447c01e4063823600f4005911f00c6392405d810f19e5018e005803d223e16841728e45017633cc2338483032a12440528011033e) (ReplayFast.packedGroup 6 0x6ac1ee93732112489428984a1052e155c00a830508e209f405c859102da055c04b8009234a1bda0d5c331045e0b243b9877f24a60d4a093c0c30009012e01285828007136c0018d351a8a023c69d8d3d0096118c69c8127221202c40288065031606741de867306261e142bf87a90bd22b546a141279a76000c69a8d3d09b6012c2318d39096e0fa46a282d105aa20dc6a186b9024e068453a81af03562c2c89089de824f136c0328115015a277c0d881b70256291c5858d19030a28ea025cd3d1a76351426d8d3f08d231f433192ed272611f441b8d4306b617c435c86751691000e17282451a7a447c69d8d190256136c69a804b024e3504033809f085634c4253832b00061c24386877f0e4e06e40c587f1015a34e40288672824f346469a8d3b024e34dc1458483258634e4699858f08c649fc69f4127a74e34c425381be8097058414c809d0096049c69d8d351a3234c4253817100ce35040dfc1ef1a65049e14c82a702c202740079109056e058c0b381271a3e019c6958d1d037e17ec69742a789b6058c18b4299883e339c0b18ce4848b030c673423d818635ba0e8c6b903a1088e1b580650399084e25b80ba84232bac3ea81ea841b030c100c02508dd07ae27f850109aa12c429b8cac83a3123c25b854324a61e1c3c287d90f5213ec280847303161f342ed414b8d7202ea0a4d39d029104d691c84fa824f4e948918d1a81db15cc076852c821f030c1cf40e79bde394467c8e5f1cba38fc3818e48816f032c01f80e70e121c3c8618779029611b422640a3891202da04dd21f015611f40e6814f042600b2043c4250169019e012823f1106019c15080710c32495c0f1929f09e2003c2e380ad08fa2ba451d811f00d60c542c2846880cf009411f888300ce017406080a280cf009411f8b25115611c4441809f011a10fc09a84630166028c0938067010e28f40e88191021e02ac06282eb0136361a0e8ca8b0156064408740b38b2a08dc057833704c202ca09ac025047e10fc4558471013e023412c83f7026a165411b8337151609842f0908d02e904d6012809f047e220c1fb8259115610fc63e867f1515049e45580c51a6d048697286c3084a02c2087c10f14b60bf4537410f85fe0be452f40bd821e01cc05e89f0821f2adc55986c9156902ce98c85be814719fc884403d80d200f2043c1cd00ca06840f5404988aa11a201ed32108c1009601e859503f2049c059804901b204d4043925924ae4904012819f01b204840b8832b13f604dc9ad8566810f04d40cf8127007a1654059804901b243846c082a1014604dc0128087093e141c5928129021d021e0cf81710656021c7d289fa826b034401e4127807a1654209403d807a049c04f8298824f07440c3803d016615ec0248129038e04d406c852b059e4e6c3e8938506860d2c1e783570c1609dc1d2812705420f7c111842b1311074601e925707be02cc062857a826b00f409a823f0a5504d601e809f05320124059857b0062036419581d107be0a8410083cf0d4e141413b820d00e604d44cd420d853209dc54083df060e2aec55e820d056e0a642d982e3079a1cac20484250aba43fc5608c510da619f42ff4201807a495c0b082a1013e0a64024832b016615ec0188311061e0f3c214821f04ee16cc398876907a60e6416284f283a300f404f829900920cac059857b00620b9411183cf0b661ccc37981d104b2118c29684a90795074601e809f0532012419582e5016615ec11182df15120bc454840b3807a012490c82a70552030497d83df0a560a641e78043255606b427940a38b2a0aa415387d1248216fa024c049223e1532024c0490b2a447c06880c103f2104c92c9257062e152c0cf85410a8a0f6c0b3842b00de06444ff89fd10860e644fc8223092d012601e911f083900f6024803d223e1edc15085c90146067c13281d108fe15041e0854b0a9a155c13b81910165074601e804901461edc10081d1099e092c0e98296840311c459281d30a0d0746024803d0146084417292fb03a20cac13b8200842313e41cd81d306090806024803d223e1edc15081e125f604dc17b899a83a303cc17384db093e180c1bc40499ef200f601e80c50091026e2fa8cb880ff02340478004807b01fc96b8001009201fc90c81d1093e10ac18b81710402012c9b6809b05ce1a5c26d8593057609c401e4201809201fc90c81d1093e10ac18b817109260f84195820102fe136c17982e683a301fc90c8049274e124c173828703f60de2024c049013e129208bc4a7137d012611f83c3038e01fc90c856f115609dc08b8545090218ec0b8804909b9045e96b807f80fe045a0c1c14709b9045e1538117004b009425241178552045c090c8ab018a127a08bc001022e0f0c2b782a70552118c1a08055223e151418c84dd0ade1514094848105de10fc09b81d11359045e2e482df0552045c11182e708560aec17e843f15c1045e08b82bb018a0b9a08bc26d018a0b9c215878f21fe1d4418085f5050d03ce2b787b7092503b6079807f01da124c1378483223e0c5c9d2817f2452136a076c0f301da045c06284a4822f045c08dc0c50ab1045e241804b018a447c955854524521372079c0ed00fe03cc2b788ef05cd03ce06282d721de1dec3e58521090617b42d783c281db3de43db911f058a000423180f301da)))) (q (q (q (ReplayFast.packedGroup 6 0x4d40c584b70fe235ba028cd351ab615bc00c8ced1156050c33b804b8076121404b81bb0dfa1bdc15b87452186052200cc04b012602346bb8019013e352403383ab223e220c68f8d351ab605ac0658399063206f413b8051221202b415b818b028a098a046c019011a447c3db8099016f019c92b82a1253e0eac0bf80a983c2003c03d80b7147602b204cc7b7223e0064049804b1aaa34ac6b38f79058a06f406d8dad1a8205c41958277085e0e6407d83d308e60472049c0190096026404980db274e061c6a4809d01a2356a049c04b013200641d588831a6a012c04c911f1a3e120c049922903a9026604c800f2202027413682c50032000c0258f7901b61edc88f8483011a13ac102858b01521a7c7ca8c13063d02a66ac826b1ad5026600c85a1223e1edc0258f7901b60b140018167011a01ec0f180a9015a11f451d835b068602dc0728335013213ac129929b04090396130820b16a502de05084f1061902a600c804b016e02a43fe9109015a0adc079804b1ab6163c00c80db04fe062c0258d5b0032036c4418d3502e2072a054c04b003201a40548d6f00a235c407280f3a23e347a072c483244a1dcc3bf86731ae502a600c80e5009602dc06d8483223e1edc135831f007e03cc9ea8d4f01ee02a2079c26b00ae3562072c04b003202dc06d8d5b223e1edc68e8d470a42097c6b040b78032012c05b80e51ab5036e06d88aa816f006402593a7016e3524072c7fd053a4e2a05bc019016e034600787e8816f061c04e4019809600942c1856f01e60b9c13d81bd090614841359269108e0cbc15b80188097034402580930402027c6a780670756447c4418d1b1a62129c6a3816b073203dc05b40d185ca447c09b80d1274a4e9c892817f2756000c072809303a903961518161022e13bc07241179a5634746908d2f0906163c1cc87c881cb04ac08b40d1a23e012c6aa8d4f1a3603dc6a382750b1e49fc24187650153129c01f846325264fe46a6404b835a034488f804b1b5a10c469581c705ca366409b83bf094e367c0548da508c6363c1f484b713b6270417e821501c902a60d280a8835b120c02090ef0ef6496c06882e5035a071c09f82590a7a35920d6d11f05ca024c020848321de118c3bd81d524b6358c68e92c31abd03461728093011a08040fd81d500ce0eac88f888300f610fc09b842b00064a041cc80d1136e06b415e8cd31a4d07ee0e380670126080488f83ab110634cc68e816b16e60b9421f81fb01d2034412c859e83f7024c100911f00ce0eac4418d6b1a3a34cc6b481d31ac507561378cf31ae207546cc809f00ce35846a783ab04e206f40fd846d223e220c6ce8d251a7610b419580fb82d60e6407d900083f735c40ea8d991ac209bc04f8d4f037a09c45c090e31b2e07ec0748d9a83f707546cc809f1a9e35846ce81fb1b290756137911f1a4a07546bf88831a7605ac6b084830b1e0e643e48d9c83ab447c692803f09064e9c6b08d4f037f496c3bd90ee836b030c2ac41ab9c6e0fe20beccf919d633f42fd90d281cb203c4c880e5132e05f44ca86d91312106c05a417d932203944cb817d13261b6c97a898882fb218c1ab90c681cb1b3c36586d3132a264c1d889888183139c7ce853a806701bc09b817d035608a4060803301ca06fc4c681c70aba031416b81b50c32078c57441bf84521574037851308d213c497685bf132240242af898e82fb0394060806f0aba071c12c8619006605f44a781b580de023c275846918fa08143f884610b2e101c9b7417d88d213c497683030b8d03960608033011e06ac03781370452071c2ae813f0a3a263412c81e304b60d6c1c58385138626c42348c7d27261fc423e814f02a20b3401689b9009e0eb40be40c1835601bc09b8229038e157411785570a3a02fc12f800508e2019c7bc813f04b22632019c1ab00de04dc11481c70aba00cc4b180c1027e14744b640c18aba445c4b981c704b21864060896f129e25b42b58970818315944b84033835608a401981c70aba01bc072851d0182056c23881b502de39345e98163094e108422886b111c207e4199877b0efa398470c87450dea1bb43c780751c860b5c02885b1146106d605f8de082b705c40b98de0818304dc03383ab0182495c21f9241014209644c489870b7a056a072c1c70a3a04dc07241ab825204bc7ad40e58aba04fc4c6825903c6096c1c581b51385030604e80a1001e4424060830304b1030609b81b1131900c60ea8ffb037e368c0f790a5045203047b08031025206ac238832b206a16cc39887330e1e1bcc31180e4835706fc6d181ab044a3de416b4225837e03146d141ef83de118c84941ef837e368c02a80bf1caa20440ea8ffb01823d841628f791f6240d418c847083ab075472a81bf017e368a0eac7b7037e20446d141bf86a6023c0df90a908ca075405990aa83ab0d4c0608f612132129c0df90a908ce4294232909303aa3fec04f8e5526e61dec3ec807105ae0c2481a41d586a603047b09099094e119c852803f00e20b5c28e822508a21dec39981d5206906fe0df8467214906fe1a991b9056e01c424c82d681830d4c06090a9037e368c03891b905ae0adc23384aa81830d4c0df8da300e20b5c8ea8071014b030405241bf817e447c72a41ab817e39520b6c02502af02fc0024015890a00ec198822f0592) (ReplayFast.packedGroup 6 0x12e2ae8469001601442c18dad0aba023c03493930fe24bb46d5818b056e012c2f885931b3e123c35c821080a30064028805b19e9014602881e305ca002c00c81770906016c5ad8cf301260b549c9804b016233c4234858f10be122425b889b263215fc91e821d0626339c5b682b281270064028805b19e633f467d86b90bda021467883e90425021635c848f011e01a43f892ed08c6062c15b81eb0faa062202cc6290751014600c80050016065a025c00b1ace006402d8cea80170164005804b013235a414d80510a3e12540a4405980160474173405180160b9c028868d00a71664079405180160484173404b80a2351c005c09900a2002c136829b010a124c5b78b6b1ab20bd408e83771aa2123c35c805300060b0c0254053a5221c8494e404b80a200646748b77063d002e04c805100961894029849d092609bc143857b0a0632d409b800b092a079c16940538c4a014400c8e3300a633a45b78d5905ea0ddc6a885030d720c7c07b813702de074c4ba81810005014e518862503c62ba41728cb5208e05dc2348c7d17ca1fc47e891f0809702641728051009611c424f8d4b06ea04746c38e330a3e2c9424a86311b05012e04c80510032014c67e8d59050e147c02540538132014c028801900b204747198c61012633a417a876b06ee35440b986b915be2b2c51385f1087a4d5c277876506b60e3c0fa84630989024e02c8099023a38cc00c851f092a012c67d8cf319ea1ae481f8cf6809709f40b9809905ca05dc23484d700962f9428980031996171c06a8a1c80b302640288201092609bc0b9827d0e961254169866309ae148c51140538852014c2178059010b014414d829f1a9501662148053085e014402c84931a9604740f186b11c660c540ba85871749016621492d10852014c24a8059085e127424f82d304de1ac4281800b0cc604dc19289f280b30b940bb849500a6023c08e8e3308d231f47ee831502ea2f943f882390d5613b413084e9023e0464971405380a235641438b95172e0a6c0478601062a3184968823908d231f43f8811f023211840ef90090b8101460298051013e0b940bb80f911f2024c04782050a4a098427584e70b7e232c2c0835d06d22e5c21e817480a7014404f855d0032106402880f908f6162c04f82e502ee118c0f18143010a121402980d11b2a35846cd8b83170a362c13c816b06ea05cc2d580390466135c25086fd0dee1be4001851701721d141168d2518a218bc02c840f05820afc09240d182861214028809f08c60b940bb8135028a136400180d116ea357c161922a81a303e40288135028a13640018143090a027c231847b0b160104172817704f205ac15c8681076a025c25386fd0dee03446968d2f0e8a1e445be862e82d709e414f8a310d62161414a830f21fe16b20a2c14300a2027c5c38d6304f205145928a310a06144c693816f09ad05166b1827901f236842d5823316ee128400180b91a4d04d60a18485010a03e4028846308f6162c09a8da11ac63634245827909461b8c14a86ff0d6200e459241358286121404280f900a2027c231858b05ca05dc0b58489096e051409a8b970d722e4a0b5c0851b22357c6c9848f154a1ae415b939d140905162428085091212dc98492c3026a000c16184371a59050e2cb8051013e078c07c84630ab60fa4719858b05ca05dc00c8b5b06f633ac6798cf119fa33d424586b9096e2cdc59985cd028613ec3d287a70e7e1e645e58c5104da33bc1a88ce509c638ba0a1c01916b611b426c92c319ce0b0c672409380a2024c04f40f9823a03e402880938aba006420c40518132024c08e80511c66050c0a28d8308e22c943de86b90be240fc3f18819039d05160a18093023a38cc00c8a31220a05240a28cf719ea33f43188cf2829335846b18d6b0d7240fc6b241458126078c0e3829f10a60adc3588c0d028609e43d190ff0529050e049811d00a200641bd8b931b4e361c6d7834f1ad228c414f85030cc609e488282bd026e269a049c051093e0b4c24e82010126140c173831704f205bc21d405180a20b4c0a1828f02e610ea0a1c01900a2001208ec61901f101461d581c70032047467b814300a203e412c8105050633ec2f982ab150d050e08e801919ea186400c8cfb091e023c63e8469221202b415b8ceb0cca062c3d187430f5219040f5411d851e121406180510c3211a401c817325da1bf421d82b70e8a369c3d18d64822f2c4c9d58a4e8133026407c805100324744028843101f2027c049808f0a4a030c2fa801919e633dc67a81170cc61ae488e8b488133006404c8cfc822f006467d81d719e903ee10590ec81f3024c04f880d046e023c2ca8051003211a463e82d9029a11f413084df09d64304001825d08a6167c0ba816519f9027e231809e81e7023c10240db8b2a1232068cb7f0586348a04fc0510032024c04c8cf319e22d5c0748cfb1c660fa411a8cf48133030c0284093841a0142046c40d03360702028c0510ade03e45bd83330586023421f82ef1a3e15bc6bc82d7011e35cc29286b91ae204dc09589c8811b0064676856f01f22dec1618d1f02de0ccc6bc82d7030235c409b8e3302564a8c6b940519ab60144358801919da02342ca92e70b7e09b4289841f09ad02362b782d7003233b42428d35010a35e42c98d711ae6136424786b9140a)) (q (ReplayFast.packedGroup 6 0x32aa00ac011004a00140f993730ef21e6c01b8455002a06c40f64061802213b42778001095a00dc22a846901a64b9c2e185c704ca00542cc83fd02ea28340309179087e28841db40d3806e115423487e30002443c6b640d1806e08bc1a9859120be11c201bc0bb006e1194008859503f2067c0128005004603b205dc00302da004201bc011004a00140058465006e03b200cc011004a06d4002401180220a24068800500b606d2008c001003202ec008800b08ce169a008c0bb01a200140cb8571002205040b280bf01220262008c00109ba00442dc866907bd034688f8000817700040628003082e049a048c465000500fe23380028003000420a803f000a002c01f80050a9a02442a5930908ca12e2048c46709c202440688553007e00142a7852f0846034c289851d24ce11fc03080ba81a7108c270809101a2154c01f8005090a00ec2a6854f0a5e113c3b9877f08ca12e4929841d0b2a034c93340d1807e00142d08197017500fe2a6803f255a4974232854b02c2051c25c403f804a154c2a68003007e067c2a584d9032244ec25c84630aae04c4211403f858a0342000c001000604a409b803f0766038c0cf8fa50b46058c43f89610e361c3405f8005030e0f240d484910f6e046a071c00302ae000c162811a807f00040018129017e001407180c5058a0094253803f0ae20e7c24192a525861de41a0879b09a60b5c33184630991038e05f8005004a03dc2bb843509064b0c268846301f1000600080e3094e04ac07580250b2a00140fc819f004605a406184dc81d703ac00292ad08ce03e607b8577086a13342c8848301bd03de1b38803099503ae0758197021d03ae24292c3032e03da071c3b301c60a240758005032e06d2075c483007e4ab423385a305b621fc28c8fe281c700942ca800503f2067c01181b48003038c0008025000a06d4012800501d603de23280ed81860d02000c0e308ce00040028465036a05bc075857306820cfc14685a881d71214961810e80031194000852d064e0f9c31b83ca81c701bc23380e3000a0094232800101da0c9c1f38637069d038e23382e5090a05bc0cb8465006e0a4c01c801501be0ecc0e985a301c6128462383750892018424840e3876617c42a193730ef61f6488a82e081bf129c09581d881a303142a240bb8186151205cc9e10aca2792053c17511fe02d204fc16502e6141a04cc34103060e7a03fc16502e613742838503032d01461c1833f2612133201cc3cb004a001410d8219090a0f9c25b913f246213cc161841c802b0094002801507b100de0b6800308ce12cc1d0833f004a0014242852d0662198c2f886b9006e0a4428e90890ef61df4373879f0dfe15d436e8039043e10a448583c4809701bc005403785361254132903e805f03140014019a23e0012005c0bf0007000c00c804b00a20012004cfdd04124422001c02f014e000c02580c31a3d000e02580b9005e030c005800308c602642c78009005e027c0258d731ae200dc69a93bd19621a5c7ca8d48801702642c7802f013e012c03f82d71aea17dc01d92a88007023c00492db00f6012c00c800b056200bc04f843f01860bbc0018d5b158622aa04cc02f0096002c04c40b980fe356a053c04b00fe35c4025800b1aee35cc0178485013e05bc96185a91ade118c6ba407f818600be00c8cfd00fe00640178ce5001633e40258ced19d609d400480a702c20a6421888e119e604dc27180b9133e26841f880e3133502e634183fb01bd029e03f8019005e33940258ced19ea10c40538ce704d2138c67940a78032002c67c804b19da33ac13a800911c20604679813709c62594341896880ff00640178ce5001633e40258ced19d609d41588cef19fa1a7c216843f02e203ac2788ac8805f0064675800b19f200bc0258ced08c633dc6489102805f00646798ceb005e002c67c858f011600246788483014e01fc67383d5057101fe00c8ceb0116002c67c858f19e633c42418cf5091201fa053c01919ea122400493bd19ce01fe26c84750f520fba017c019001633e40258ced005e01346748483037d00de02593090479002601b801919e6006403f8cfb0012002c67c85ef19ea029c6788831096e052c67e40a78032002c67c848319ea01fc67d80090942118c67b851908961dec3cf80a719f9024e35c89de806f030c004c4a10096002c6bb807f1af216346b9801919da121c2b793730ef61dcc3be87450efe4c4c37f8003006e347c6438d71072e027c6ad8f4b04ce002415b867325da35ba01bc04b001635dc00c8ced090e027c01b407f8126023c03f809f0942012c27383b501e6030c0bb816f0b3a2dec4838d1e8127024c03f409f8096002c04f8d67051a356a04fc04b00160a041398d768133030c6bb407f8032002c67c8483009633b4250807f19ee1464225877b0f9605f203fc01919e6002c67c8483000a33d45ab8b5b00fe118c67892c319ca139c483859d01e502563058b0e8127012c028c0c30add012e00c800b00a233e42c1804b1b4a12140f18b8f171a118c6cc8d9f1b1e4b0c9848d2b1a82465c04982d5021a0ae2049c00b00a2160c0258da51b32118c6c78d9f003233e424292c31a5636b49848d411442062c0fc858b190e0e8c1cb817b091212dc1f48dab15aa1ae43d287a70176291c39f8783012a115c6b385cd04cd) (ReplayFast.packedGroup 6 0x37ec055808f091e0262055c00105aa3cfc10e409f8002120c0388003006a00ac2448055012e13640c889331c1e163c0308715257a33046fe8e2d0ee640f46eb40998d72281204bc001002200ac0038de700e2000c0328483006a122402a80930b420fa46f4812f25e212dc91885150f02372c32f8775089e43bc6f985131bc601cc81e821d26a6045489080e5014d024e000809305aa20da049c001000e0794884408f8002001c03880031be2390483e8e4a80cb03bc000402b80561edc17280651ef20b2a032c011000201942d08483075601c488f81370f6e000c047869f012613c40728fa10139024e0008011085e18f404989c71c6602d435f9126812700041d5863d085e27dc4f789c70d9e0dfc21e838f13e5023e7f58ff51e3a4b0c7fd4065802200042d08007075601ec3db911f03c601a423193930fe211f43b2813f27aa016c08f806b0686143407984e927a62bc2015c02b00c3000413d81bd000e49a483a82b7043e00ce8848313016201940ce402b800200cc88f807100063de40308463000e00ac77f8f271e423c9482f8f2280570004003807100060b9456e8f8100560dd2030cf2915ba4072019c00100e2000c114851b0aba1edc88f85a103c6001c234813f00661fc42fb805b04b62aaa02dc35b24f100e633a89ec806f1fc40004023802203ec0ba4021a5da0002007c48925e212dc2618784800f0b940bb800f002a000416a805103c603fc0108371021a226c0588007058a0acc42f8579043900564008000801f0004008800f00a2001c03881370d8a04f41c68313062a07e45108c870156144440f80f12779003e00780210d8e0144003802306e6094401c8037058a118c262801500c2016c0008071000604bc05f8bc11ca62ef42f689f113b61aec35b84b50976023c4f692350afa16044d989e913c618e42a4408f8cbe131c05e84ed139d016e02d8e3a80c3000400a807100060184097807300b63902039c055091212dc28a89db0d9e277a00ac00100e2000c039812f017e38fc00a8e5c80e702fc7284037800200e4007802304a20084363800700e2000c1628037000201c4001807300c2016c722407380b6392a030c6b9021617b40398ab68073001c01c90a1058a016c7264039801e07bc0118001000e01c400182c508c64d4401c805b1c8500e6000807100064bc43c08775000201c4001805b0df643bc6f08e07019e0ce40bd8af6804700040038021007201440f183710046338402d82c517a9008e0118051800201940cc80ac8047000400380210072078c1b880231992016c02840238002195c32e80210d8e001c0388003025e008c0308cd100b60b145e1406180022f9432e86b91986015424484b70a161452011c9f1221627d436a84ed13ed003e00080230002066400081f9000e078c0388c7b000207e4234850d17c1001e000802103c601c430c800f00a6001c0fc8a31188e38042cb850d01ba11a463e846080a700042728052809301c40244015896e024a003c001002201c403082b9026e008400781e30c3207e428684e1058a06640c5800308d231f45f292ed08c20304258902907c613041038a1d0c1e0584336808f053608e42e38315085202fc01a8513002a001c0dc906f0e4a1c8c3ba8791089e11ac23684fd0d423912047c001002201c4166815880ff157c2b589ea80c30004010800f00471fc4077402180020b440cd80b0801f000423183e90c3201c4001800f015a0664010835d0cb204f40308b0d00462eec5db8bc317a22f5425b812f01250186011800100c2003c056819900e200841ae813d0cb2195c309846307d2186400182c507762f0c5e88bd50c2e005435c910a80c300040108071000602fc028c2c51775008600084630a3e003c05680390332078c03883710482014400881f90586165c2cc80db009e071401680d5004245f433540518002003c056819903c600e41b88241018e220a01cc2e502ed003e172800f02ee00e2007c35d00a210f400080510cae003c94f801b00e2000c50e80a7017e2f52028c00100360a7c5188585061e13840558bfa8073000403281e306e209040008011018e023400d846307d2078c0fc84e125aa036c0af84ef01560ba41898231260d00de05f8e48804b3dd47d492691f050036006887880470004005c071001500662da81b303b90056097830a8023023c000c00108ce02ea002c2610b7d000601b845508d2000400a820300fe025c068819f0022001416d801907663e94011803904ca1ae42f88a7e800b00dc22a846900020054101807f012e0184068819f01a60044012800500a2198c04c84f125ce171c12780388133198c01b8455002200940028a4f018617c404c80230071025e0088001030a227203fc03708aa11a4000801504060044012800504da025c0c286b1054a24dc2df851307ae135c061807e812f09b401b845508d2000400a820301a600440128005007612140688061012e135c37b877f01c6014421d8663013e133c26585070536102c217855f022d038e1368011004a001416d801908760a6c248409f80c209b401b84550022009400280510876198c984824b164a0a6c21781170bfa0262030c011004a027c00240158022009400280010942018413683b5002a0ae404f401589420044012800504da0ed401b8455053e006400a859500da))) (q (q (ReplayFast.packedGroup 6 0x3de0b380f70216074c09380ed035308fc3fd41a7863a06220d2c675014d039e0b5819c81371424298401982e20e3c0734007800e0062008c0110779000600380010022026a0cfc1d1000100f6003803d000102360468000810f0044043419d800e073400040f381e600020cdc00723bd030600880c08167000400880b283330fa4000407b802201ea0cbc3d1000106560088007048506460038344831f0044292418988fa0002074c0e90001061e1dd80008307001c177417f800e0bea03cc00700f104260038108803f001c00f417d800e470200bc011002d05ee00381c282e7001c457417186fe00020b7c01104c105b60088252822300440884105800e041207ac00701e905ae11b800082d300449ae4167800e0b5a08ac115000105967ee800082c32f94000415f800e240c000415998fa00020abc7f90001052e8dc80008293001c98a41478022083a0a2c011245902be05780008287001c8364141800e3e3209ec0071f1104ee0038e24826b001c79d4131800e414a095c00720cd04a60039012824f001c82d4125800e418a090c00720c1047600390568237001c7c74117800e313a087c007175d04360038c9881ff001c64540fb800e3cd207cc0071e6d03de003905c81e3001c16e40ef800e3e42076c0071f1503ae0038de481cf001c21c40e5800e10fa071c0070881037600382b081b7001c15540d3800e0ad2068c007055d032e003900e818f001c80840bd800e3c7a05dc0071f7502e6003904c816f001c82740b5800e3cca058c007201502b600390508157001c12b405d80ba0002054c00704b102960038fcc8147001c7e9409f800e3f3a04cc0071f9500b6008802c812f02b40004093a2120002047c1990001022e0038e20810b001c704407f800e389a03ac0071c3901c60038e1e80d7001c711406980d20002032c0070bf617dc711406389b2028a030c0071c6e06ac8334059800e4c6a02bc3950a1d00260008011001101260008007044500e6003835906ca1102019c01100020ef404380b0805f00bc4f489ed0ac2278a017c07f017100ae30d859d12d500a600382d704e60a3481d4025800e204200ac001000e416400a8e47004a220c014802f0002449402e823b08f900a60008007002a391c0128029243202941564029800e00bc82c4025800e00547239059274e08fc19e8765213640ac03193d503d1005600380c320b1002e80680078002002c000800705aa02c49c9807100ae11a2003c001004a00ac3db911f002a001c03880031ef23614014803900663edc7b490b102ce10bc134403380020054012911f0f6e00ac7bc8d85007201c409b80030052001c0198f6b1f72401431d903a80670044000807b1b0a149435c89bd01ca27dc21783b9139226d41bf90f6804b000400a80251cbe39740198e570be2001c6f780711ca2039c26c86b900d23e642c98e14806700040128015000e01c423180e6804b00040f1800700e200942348005800a0002012c001004a001c231851f00661ad471d8de71c8238346fd85770a5237542818e2a80670044000802508c60fa4292800700e2000c01992f1096e023c3c287a9009237cc35c8ad5025e277c0d7811522422c2a024d2f10f0a1ea425b93a280670004038800300aa009428f8007178637ac7298e111bfe164c01a812f00b21bbc392878100ea1a8c9c7821f044e088425a84bb0a8e00cc15b806102ce058c0244061800201c4001812f1caa38445e08bbd000e37ac0308b25085e09dc1cc900303720654196818f0d3607fa030c00100e2000c09780071bd62f0c51885030a261c646ec40599c22001c6f58bc30e161cfc0d38b31009337642818b24800b01a40024025804a39140158025002a425201cc001000e01c40018f5d20663eb4853863b1ff100ae00880010f6e447c05b402580220004003802b223e1edc0128067253e0a841d580a8804b00ac0128001223e005403880030f6e18d400390911fe240b47d48f5700aa06f404580cb0dc21c6c43f4025800200ac3db911f002a001c97682b71fe2427c012902d1eae180c7bc8d848057005472480010056078c0038e3900d2118c002c7f1000a118408f847c800b0044574850d000900ae725802b05ca122400a80071c9237a45dd851f1c1e37f4726813b0a52375c28183748057012400040158002019401580150072394c16a80b100af00cc2bf885e8073004400080650056001c6f580151c8a120c9148dd900e2000c09780310b9217b4292803900ae02c4019891f0afe27c44d585d113d1015e000801100ca00c42f6858d00e2000c015803508c638ec5e18bbf000e0adc16890b31c22016429f80611bfe091c2c485130a4e464c02b826d164a1d340c2833b0d52101201cc011000200ac0328bc3177e078c00392351032160401982d11c2201640308dff24e2307c0568b251476016c287864e806700040038032802b0004015806500e2000c722812f00622f0c5df81e3000e475c00a8e4f1ca617ac23480010fe24bb402d850f0071019600080110056078c003807100ca01a49c987f108fa016c08f806b08c614fc574850d0aaa18343378cad09aa021472c8e4b07ca3982042c00108c64bb415b800700e2123c0428e5b1be617ac044848325890196015809f1c1a00ac04f8065012e0644721848309b20224049858f00c2) (ReplayFast.packedGroup 6 0x6240ce836d034500060498097008602748808001004205ac0a981888023001400680110fc619b433a8393071e21a431f883f06ae016c47080dd081a0c340fb8d8508e24f5456c8ac70d9a2b5a01bc17101c500a630f861106c20d7c1aa836306460c84860867101c600a402e8037028e062402384e1069a380407384f101a6018201bc05d0086051a014c0c502ed0036006801f80be00fa006c05f00ba010c04b91012556059401081a0800f01cc0014005800a09b4880805f0085001600f8485006e0a34140800b000a00fc0638007017a037c0144007803e00dc146828102f6001c00281170676017404b8185001a069a002c28d000900de01b8051024d00de00f8485000e05ec014803d009a09cc002810d00ba00fc048812b0262037c9848037001a03ba026c01f018604a201ec12504e640ca01bc2170269002602e80770011007e027801f027605ec1368167000a00fc048806b092a01940cc8149074d007e0bd826d003e394472f80c5007e024472b84950bce066401ace3f0bfa093200fc2751c22014413a8035003e120c06280912586383201ac27500a2001c0bd826d030a0cec0268bab01fa384401a805d001a059404b831d034100d624180350f1a1dcc3bf92f11c1a00dc231853f1c2617e428c803d0f850146818804e80430d6c08c811302da000c0ed819480330144057837080271384079805d012e0374009850900220394010859d007e435c29991050c960182009c0590692006427080f301ba162c02780210b3a00fc0038013092a05cc186807d08e217f4718405989c203cc06e858b00ba025c027801101ca00fc010859d00fe004e34b84f10d6628743238013004e0f1c0fe80591ba636146fc84a70319008603d84e101e601740b28071009e00840788079000e037404a8cdb0ce207d203fc175001e11c472f8de103e2396a03ec059061a05cc6c2920d1bf101ee02e8097011e0244262407986b20d5c078407180ba024a027c04f00f201747078093056e01c4048803f016600548818e4880f30314038404f9c8a3934725818f009e375c0e98de903f2393472580710862075c0628039012200fc28680791c71013e7268e451c9601c40c7801b009e38e4062805d008a00b401f844300f32d1400a404f818a0242001c04f000501de099800280e70924001406f8102000a034c07d0005010e0218002808b01140014047808e000a02ec05d000501861ff80768037033c00d40578cae015a02fc0c500090156046807a80a716dc04d404f80ba020a020d26904f614840de8483108e01042c7920f05da001400182b7029500f61158004806f01a42304021812a31cc257400d809a05e2002c005009e0152002c04f001a01a40b28021006e118c00280c109c201fc623803d00e60f8c103404f801a008415b805300d2118c027803708c20c6c0b5806300de047c260805f0152018455740638eca04ac93480c680c300340348463006e013c230811f0982183c336404f80a60034010816102ee15442ee808500c203440a2808500a6003403080d1015e01a407380db004217842a8806f08c600dc29c85bd09ce192c31f800f23860fcc080804f029a065a030c06300a6003403484630aa214e431f808500c216f415480210bba059401b819302ce28ec0534063801a018401085dd0aa205840bb814480c30034231805300c2035c031406180a6003488f8463004217740b484d508ba17840378191026e04fc03780a9006a279c4c689d700f2018427b8483089e1dcc95e80c7045202ea042c00d0042177423180530112021405084eb02d1022609185c0810b0034037805308c602a409f817b010a4f5454180bf0209021609f806f015204ac05180610ccd01d63b2812b07da031a031c1090145014e031800d08c601a40b28021006e02140608075000a014c6238073074a00f424d936e800b118c01b80c9000901d6031800d08c616540a68074810b018c006846300ff19d4406835902bd018e006846300aa02bc006806902ca008401b806f02ee01fc23d85dd08c2315408f83e3243613044ee8063009a0ce466b8103116e1b1448f922f16a2066a031c06f026e003401b806908c2047c260860f02ca02bc0bb8c5500b6064478b866d005e018a03fc00d02d2138403ac00d00d2059401b805b02de059c07181a480e713c40b380e5014d018e05f806a80ab003401b803d063605a4639936e8037006c0668188801f05d40b3400d811202fc88f808b017e022488f807300fe01c40b3807500aa003435c800f00c6062c0bf4073817e022488f8b3900e2059c03a8055021e01bc0bb80e9011600cc0cc8149027604bc24492f101c2120c042904500e61e0432f875b094204549a9912109aa136405380f3246603ac2cd86a925b5022600680b501f601bc0b38191026e03e4019819900e5003604c811d0132003404480bf024a05040d4808a8113003404c80bf0282022c78b901f013e024c98680ca801b0294044812d094e015401a887902c648a400687090e1e1c2c38c846b09061dfc378879708b612a42b184d3070218b40e440a5816e026605280b90aee02fc09e80751e2e1fec80f8099047e024c058930d026102967a180a5017e01c2052c48901b201bc59c8f43032203640bb813701ee03a4093800b0906163c66080ed1e2e407c052930d0125)) (q (ReplayFast.packedGroup 4 0x59404b807100520004006885d0272336c1c4839100f20e1c1ca8fc9010e07e4804859b0026009c0e2800f09e205440c080dd00c1003e0fc84e100020034103815d002e24dc00781752252167c557801d1ecd005e02983eb020d004e0388115027201e402e809702ca00fc7e481f90b3640240348087072a0e1c014885d07220e2415b8001001a00b400b815501aa05d401186970d522abc1ce8013018601d2004c36d022a011400d8008802f059c2018111005a21741c38155029e03542cf815b08e21aa42004007808e001a000c01f0062008400b80010756019c02786b1004a017401f8071012205940198e5b26ca390c0cc8e6102fa0952010c01f02ce00e4062803f004201c201cc02901d2203200fc05f003d00ce03692e0803f0004358801e802f005c00086b10096007e02e803f00e202440b28033016600e407840178186059a000c0430306039400f8001002e19d401e815901260594012809101664d94024817d02ce2a7c54e8a9b0186159472d404982ce01245898b11018615a472d404985fa059a021c01f06b60d640ac818909c2039a000c01f02b2017c000403d814e05d42138425031e1afc0ab859502d60ca49704033806605640ba8093101a008603c8674802f13a407980170b76007c87085c10d5613c402a804902b2) (q (ReplayFast.packedGroup 3 0x5c0b38125027604c4331819f096e121498492c302862b4407781350056003c06840178186397c72885e70069005600a8017018617e470c8e110bbe383200bc16701620a1406540158a32163c88181670cc617dc59a919500760522005c005001a013c00a803b0186059c00581270b1e17dc954401383320004006865b06de0d741b686090c26185432b80f5031200dc2998aaf005e02ac00780130302005c0db81b1075d005e02780c301fd004e00680dd00aa0d1c3598060801f327c0c34009807e01740b2809700e200a4000800d022a003c03b80091332143c02b86090c2a03d4299806f155d003e08a803f00ba) (ReplayFast.packedGroup 2 0xbe00fc02e80970002004402e803f0122002403880870026066415b816500520004006800b000a003c031812100d602b402380072612000c08d801902f9003e00680c31c9e384c72d8e571c7a12dc02084310bf61d94583800701c50016000800b03320004002800d002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30970 : (runProg 6 (evenMask 217) (s30970,get4 s30970 0) p30970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h34 h80 h85 h98 h102 h103 h104 h108 h110 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u110 (R u104 Z2463 104) 110) 112)
  have u128 := (R u112 (R u110 (R u104 Z2475 104) 110) 112)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s30970 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R Z7563 u128 128),(R u1 Z3 1)⟩,⟨Z936,Z5067,Z936,Z936⟩,⟨Z1549,Z6164,Z1549,Z1549⟩,⟨(R Z2885 u40 40),Z6955,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u100 Z187 100),Z4272,(R (R Z7717 u108 108) u128 128),(R u100 Z187 100)⟩,⟨Z1105,Z5314,Z1105,Z1105⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z6452,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u57 Z3124 57),Z7057,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z508,(R Z4540 u120 120),Z508,Z508⟩,⟨Z1223,(R Z5721 u120 120),Z1223,Z1223⟩,⟨(R Z2407 u48 48),Z6732,(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3382,Z7176,Z3382,Z3382⟩⟩,⟨⟨(R u110 Z707 110),(R Z4933 u120 120),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u27 Z1403 27),(R Z6002 u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u100 Z2687 100),(R Z6834 u111 111),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3644,(R Z7321 u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4100,(R Z7586 u85 85),(R u65 Z28 65)⟩,⟨Z992,(R Z5098 u120 120),Z992,Z992⟩,⟨(R u91 Z1592 91),Z6245,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2942 121),(R Z6977 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4340,(R (R Z7831 u108 108) u128 128),(R (R Z297 u72 72) u102 102)⟩,⟨Z1137,Z5384,Z1137,Z1137⟩,⟨Z2117,(R Z6490 u128 128),Z2117,Z2117⟩,⟨Z3176,Z7093,Z3176,Z3176⟩⟩,⟨⟨(R u91 Z558 91),(R Z4634 u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5792 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u34 Z2560 34),Z6753,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3449,(R Z7216 u85 85),Z3449,Z3449⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4957,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1483,Z6038,Z1483,Z1483⟩,⟨Z2753,(R Z6876 u111 111),Z2753,Z2753⟩,⟨Z3739,(R Z7352 u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4148,(R Z7636 u108 108),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1022,Z5145,Z1022,Z1022⟩,⟨(R (R Z1657 u80 80) u128 128),Z6388,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2975 121),Z7007,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u8 Z365 8),Z4404,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1163,Z5442,Z1163,Z1163⟩,⟨(R (R Z2219 u108 108) u111 111),Z6593,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7115,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z618,(R Z4696 u120 120),Z618,Z618⟩,⟨Z1353,(R Z5859 u120 120),Z1353,Z1353⟩,⟨Z2595,Z6776,Z2595,Z2595⟩,⟨Z3521,(R Z7241 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z866 65),Z5004,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1511,(R Z6083 u111 111),Z1511,Z1511⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6896 u111 111),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3794,(R (R Z7494 u85 85) u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4206,(R Z7678 u111 111),(R u65 Z117 65)⟩,⟨Z1044,Z5213,Z1044,Z1044⟩,⟨(R Z1817 u103 103),(R (R Z6429 u85 85) u111 111),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z3066,(R Z7036 u128 128),Z3066,Z3066⟩⟩,⟨⟨Z475,Z4490,Z475,Z475⟩,⟨(R Z1198 u85 85),(R Z5538 u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z6708 u128 128),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3321,(R (R Z7153 u108 108) u111 111),Z3321,Z3321⟩⟩,⟨⟨Z671,Z4904,Z671,Z671⟩,⟨(R u91 Z1384 91),Z5960,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2649,(R (R Z6811 u85 85) u108 108),Z2649,Z2649⟩,⟨Z3591,(R (R Z7286 u111 111) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z914,Z5042,Z914,Z914⟩,⟨Z1530,(R Z6117 u85 85),Z1530,Z1530⟩,⟨Z2850,(R Z6916 u128 128),Z2850,Z2850⟩,⟨Z3832,Z7520,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3891,(R Z7567 u85 85),(R u1 Z10 1)⟩,⟨(R u27 Z954 27),Z5076,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1553,Z6180,Z1553,Z1553⟩,⟨(R u121 Z2930 121),(R Z6959 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4296,(R Z7729 u128 128),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1109,Z5327,Z1109,Z1109⟩,⟨(R u37 Z1969 37),(R Z6466 u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z3138 121),Z7064,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z512,Z4548,Z512,Z512⟩,⟨Z1238,Z5729,Z1238,Z1238⟩,⟨(R u121 Z2519 121),Z6737,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3412,(R Z7187 u128 128),Z3412,Z3412⟩⟩,⟨⟨(R Z718 u80 80),Z4941,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1424 91),Z6014,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2695 u120 120),(R Z6838 u128 128),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3651,Z7334,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4110,(R (R (R Z7613 u85 85) u108 108) u111 111),(R u65 Z32 65)⟩,⟨Z1005,Z5106,Z1005,Z1005⟩,⟨Z1606,Z6280,Z1606,Z1606⟩,⟨Z2946,(R Z6981 u128 128),Z2946,Z2946⟩⟩,⟨⟨Z326,(R Z4356 u120 120),(R (R Z7847 u111 111) u128 128),Z326⟩,⟨Z1141,Z5403,Z1141,Z1141⟩,⟨(R u34 Z2137 34),Z6517,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u110 Z3194 110),(R Z7098 u85 85),(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨(R u16 Z576 16),Z4644,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1307,Z5816,Z1307,Z1307⟩,⟨Z2574,Z6760,Z2574,Z2574⟩,⟨Z3472,(R Z7223 u85 85),Z3472,Z3472⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4964,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R Z1499 u85 85),(R Z6050 u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2771,(R Z6880 u128 128),Z2771,Z2771⟩,⟨Z3754,(R Z7380 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4172,Z7641,(R u65 Z66 65)⟩,⟨Z1029,Z5180,Z1029,Z1029⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6394,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2980 121),(R Z7019 u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u1 Z408 1),Z4420,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1172,Z5462,Z1172,Z1172⟩,⟨Z2227,(R Z6644 u108 108),Z2227,Z2227⟩,⟨Z3265,(R Z7121 u108 108),Z3265,Z3265⟩⟩,⟨⟨Z642,Z4708,Z642,Z642⟩,⟨Z1357,(R Z5870 u120 120),Z1357,Z1357⟩,⟨Z2613,Z6794,Z2613,Z2613⟩,⟨Z3536,Z7246,Z3536,Z3536⟩⟩,⟨⟨Z887,Z5011,Z887,Z887⟩,⟨Z1515,Z6090,Z1515,Z1515⟩,⟨Z2806,(R Z6900 u128 128),Z2806,Z2806⟩,⟨Z3814,(R (R Z7500 u85 85) u128 128),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4230,Z7683,(R u65 Z127 65)⟩,⟨Z1067,Z5241,Z1067,Z1067⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z6434 u85 85),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨Z3076,Z7041,Z3076,Z3076⟩⟩,⟨⟨Z482,(R Z4500 u120 120),Z482,Z482⟩,⟨(R u8 Z1204 8),Z5596,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u112 (R u110 Z2358 110) 112),Z6717,(R u112 (R u110 Z2358 110) 112),(R u112 (R u110 Z2358 110) 112)⟩,⟨Z3339,(R (R Z7157 u108 108) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z676,Z4910,Z676,Z676⟩,⟨(R u91 Z1389 91),Z5973,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2656,(R Z6816 u85 85),Z2656,Z2656⟩,⟨Z3602,Z7290,Z3602,Z3602⟩⟩,⟨⟨Z922,(R Z5047 u120 120),Z922,Z922⟩,⟨Z1534,Z6125,Z1534,Z1534⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6925 u108 108),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,⟨Z3840,Z7536,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4062,(R Z7574 u85 85),(R u65 Z20 65)⟩,⟨(R u91 Z971 91),(R Z5084 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1565 27),Z6190,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2934 121),(R (R Z6966 u85 85) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4304,(R Z7779 u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1113,(R Z5348 u120 120),Z1113,Z1113⟩,⟨(R u37 Z1973 37),Z6477,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z3149 121),(R Z7082 u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4600,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5743 u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u121 Z2532 121),Z6744,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3418,Z7206,Z3418,Z3418⟩⟩,⟨⟨(R u16 Z728 16),(R Z4948 u120 120),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1428 91),Z6021,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2714 37),Z6854,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3666,Z7340,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4122,(R (R (R Z7617 u85 85) u108 108) u128 128),(R u1 Z37 1)⟩,⟨Z1012,Z5124,Z1012,Z1012⟩,⟨(R u16 Z1626 16),Z6353,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u57 Z2950 57),Z6988,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4364,(R Z7852 u128 128),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1145 u85 85),Z5409,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2170,Z6525,Z2170,Z2170⟩,⟨(R u110 Z3204 110),(R Z7104 u85 85),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z593,(R Z4680 u120 120),Z593,Z593⟩,⟨Z1330,Z5829,Z1330,Z1330⟩,⟨Z2585,Z6765,Z2585,Z2585⟩,⟨Z3493,Z7227,Z3493,Z3493⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4985,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1503,Z6058,Z1503,Z1503⟩,⟨Z2777,Z6884,Z2777,Z2777⟩,⟨Z3763,(R (R Z7391 u111 111) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,Z4180,Z7656,Z88⟩,⟨Z1033,(R Z5188 u120 120),Z1033,Z1033⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R Z6405 u85 85),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7028 u111 111),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4448,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1182,Z5485,Z1182,Z1182⟩,⟨(R (R Z2248 u36 36) u48 48),(R Z6680 u111 111),(R (R Z2248 u36 36) u48 48),(R (R Z2248 u36 36) u48 48)⟩,⟨Z3271,Z7126,Z3271,Z3271⟩⟩,⟨⟨Z647,(R Z4716 u120 120),Z647,Z647⟩,⟨(R u27 Z1368 27),Z5938,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2632,(R Z6801 u111 111),Z2632,Z2632⟩,⟨Z3545,Z7263,Z3545,Z3545⟩⟩,⟨⟨Z901,Z5026,Z901,Z901⟩,⟨Z1520,Z6096,Z1520,Z1520⟩,⟨Z2824,Z6905,Z2824,Z2824⟩,⟨Z3820,Z7508,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4242,(R Z7687 u128 128),(R u8 Z147 8)⟩,⟨Z1097,Z5279,Z1097,Z1097⟩,⟨(R u37 Z1879 37),(R Z6440 u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7048 u111 111),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z489,Z4508,Z489,Z489⟩,⟨(R u8 Z1211 8),(R Z5639 u120 120),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u112 (R u110 Z2371 110) 112),Z6722,(R u112 (R u110 Z2371 110) 112),(R u112 (R u110 Z2371 110) 112)⟩,⟨Z3355,(R (R Z7166 u111 111) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u16 Z683 16),(R Z4917 u120 120),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u91 Z1393 91),(R Z5977 u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2665,(R Z6822 u108 108),Z2665,Z2665⟩,⟨Z3620,Z7309,Z3620,Z3620⟩⟩,⟨⟨Z927,(R Z5053 u120 120),Z927,Z927⟩,⟨Z1539,Z6153,Z1539,Z1539⟩,⟨Z2864,Z6930,Z2864,Z2864⟩,⟨Z3861,(R Z7549 u108 108),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4078,(R (R Z7581 u85 85) u108 108),(R u65 Z24 65)⟩,⟨(R u91 Z980 91),Z5090,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1585 91),(R Z6214 u111 111),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2938 121),(R (R Z6970 u85 85) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z290,Z4320,(R (R (R Z7826 u108 108) u111 111) u128 128),Z290⟩,⟨Z1133,Z5367,Z1133,Z1133⟩,⟨(R u121 Z2093 121),Z6484,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3160,(R Z7088 u108 108),Z3160,Z3160⟩⟩,⟨⟨(R u91 Z550 91),Z4616,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5750,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u34 Z2553 34),Z6748,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3443,Z7212,Z3443,Z3443⟩⟩,⟨⟨Z761,Z4952,Z761,Z761⟩,⟨Z1455,Z6030,Z1455,Z1455⟩,⟨(R u101 Z2734 101),(R Z6866 u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3727,(R Z7348 u111 111),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4134,(R (R Z7629 u85 85) u128 128),(R u1 Z41 1)⟩,⟨Z1016,Z5136,Z1016,Z1016⟩,⟨(R Z1653 u80 80),Z6366,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2955 57),(R Z7002 u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u8 Z356 8),Z4392,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1151,Z5431,Z1151,Z1151⟩,⟨Z2177,(R Z6532 u128 128),Z2177,Z2177⟩,⟨Z3219,Z7109,Z3219,Z3219⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4688,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1347,(R Z5853 u120 120),Z1347,Z1347⟩,⟨(R Z2591 u98 98),Z6770,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3509,Z7234,Z3509,Z3509⟩⟩,⟨⟨(R (R u16 Z800 16) u48 48),Z4996,(R (R u16 Z800 16) u48 48),(R (R u16 Z800 16) u48 48)⟩,⟨Z1507,(R Z6074 u108 108),Z1507,Z1507⟩,⟨Z2786,Z6889,Z2786,Z2786⟩,⟨Z3784,(R Z7396 u128 128),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4188,(R Z7669 u108 108),(R u1 Z103 1)⟩,⟨Z1038,Z5192,Z1038,Z1038⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6416 u85 85),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7032,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z459,Z4464,Z459,Z459⟩,⟨Z1194,Z5498,Z1194,Z1194⟩,⟨(R u37 Z2291 37),Z6696,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3279,Z7141,Z3279,Z3279⟩⟩,⟨⟨Z666,Z4726,Z666,Z666⟩,⟨(R u91 Z1380 91),Z5955,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2645,(R Z6805 u128 128),Z2645,Z2645⟩,⟨Z3572,(R Z7276 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z909,Z5031,Z909,Z909⟩,⟨Z1526,Z6104,Z1526,Z1526⟩,⟨Z2831,(R Z6912 u111 111),Z2831,Z2831⟩,⟨Z3824,(R Z7515 u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4250,(R (R Z7713 u108 108) u111 111),(R u100 Z176 100)⟩,⟨Z1101,Z5300,Z1101,Z1101⟩,⟨(R u101 Z1899 101),(R (R Z6445 u85 85) u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z3106 57),(R Z7052 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z501,Z4530,Z501,Z501⟩,⟨(R u8 Z1218 8),(R Z5698 u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2401,Z6728,Z2401,Z2401⟩,⟨Z3375,Z7170,Z3375,Z3375⟩⟩,⟨⟨Z703,Z4924,Z703,Z703⟩,⟨(R u27 Z1397 27),Z5982,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u100 Z2676 100),Z6827,(R u100 Z2676 100),(R u100 Z2676 100)⟩,⟨Z3637,Z7316,Z3637,Z3637⟩⟩,⟨⟨Z932,Z5057,Z932,Z932⟩,⟨Z1543,Z6158,Z1543,Z1543⟩,⟨Z2872,Z6948,Z2872,Z2872⟩,⟨Z3868,(R Z7558 u111 111),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,Z7564,(R u1 Z5 1)⟩,⟨(R u27 Z938 27),Z5070,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1550,(R Z6166 u128 128),Z1550,Z1550⟩,⟨(R u57 Z2918 57),Z6956,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z188 u72 72),Z4290,(R Z7724 u111 111),(R Z188 u72 72)⟩,⟨Z1106,Z5321,Z1106,Z1106⟩,⟨(R u37 (R u34 Z1911 34) 37),Z6457,(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,⟨(R u121 Z3132 121),Z7059,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z509,Z4542,Z509,Z509⟩,⟨Z1228,Z5723,Z1228,Z1228⟩,⟨(R u57 Z2490 57),Z6734,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3384,Z7177,Z3384,Z3384⟩⟩,⟨⟨(R u110 Z715 110),Z4934,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u91 Z1421 91),(R Z6003 u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2688,Z6835,Z2688,Z2688⟩,⟨Z3645,(R (R Z7325 u85 85) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4104,(R (R Z7587 u85 85) u128 128),(R u65 Z29 65)⟩,⟨Z1001,Z5099,Z1001,Z1001⟩,⟨(R u91 Z1596 91),Z6246,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2943 121),Z6978,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4346,(R (R Z7832 u108 108) u128 128),(R Z298 u102 102)⟩,⟨Z1138,Z5391,Z1138,Z1138⟩,⟨(R u34 Z2119 34),(R Z6492 u128 128),(R u34 Z2119 34),(R u34 Z2119 34)⟩,⟨(R Z3179 u46 46),(R Z7094 u128 128),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩,⟨⟨Z565,(R Z4636 u120 120),Z565,Z565⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5804,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2563,Z6755,Z2563,Z2563⟩,⟨Z3469,(R Z7218 u85 85),Z3469,Z3469⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4958,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1494 u85 85),Z6040,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2764,(R (R Z6877 u111 111) u128 128),Z2764,Z2764⟩,⟨Z3750,Z7366,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4156,(R Z7638 u111 111),(R u65 Z62 65)⟩,⟨Z1026,Z5146,Z1026,Z1026⟩,⟨(R (R Z1658 u80 80) u128 128),Z6390,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z2976 121),(R Z7008 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z4408 u120 120),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1164,Z5443,Z1164,Z1164⟩,⟨(R Z2220 u108 108),Z6596,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3259 u128 128),Z7116,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z621,Z4698,Z621,Z621⟩,⟨Z1354,(R Z5863 u120 120),Z1354,Z1354⟩,⟨Z2600,Z6777,Z2600,Z2600⟩,⟨Z3522,(R Z7243 u111 111),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z872 65),Z5006,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1512,(R Z6084 u111 111),Z1512,Z1512⟩,⟨(R (R Z2803 u102 102) u120 120),Z6897,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3799,(R Z7497 u85 85),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4210,(R Z7679 u111 111),(R u65 Z118 65)⟩,⟨Z1063,Z5214,Z1063,Z1063⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z6430 u85 85) u111 111),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z3069,Z7037,Z3069,Z3069⟩⟩,⟨⟨Z478,Z4492,Z478,Z478⟩,⟨(R Z1200 u85 85),Z5587,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2320 101),Z6713,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3323,(R Z7154 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u16 Z672 16),Z4905,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1385 91),Z5962,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2651,(R (R Z6813 u85 85) u111 111),Z2651,Z2651⟩,⟨Z3598,Z7287,Z3598,Z3598⟩⟩,⟨⟨Z918,(R Z5043 u120 120),Z918,Z918⟩,⟨Z1531,(R Z6118 u85 85),Z1531,Z1531⟩,⟨(R (R Z2853 u103 103) u120 120),Z6918,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,⟨Z3833,(R Z7521 u128 128),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4050,(R Z7569 u85 85),(R u1 Z15 1)⟩,⟨(R u91 Z964 91),Z5077,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1554 27),(R Z6182 u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2931 121),(R Z6960 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),(R Z4298 u120 120),(R Z7731 u128 128),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1110,Z5329,Z1110,Z1110⟩,⟨(R u37 Z1970 37),(R Z6468 u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z3142 121),Z7065,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4550,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1248 u72 72),Z5731,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2523 121),Z6739,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3413,(R Z7202 u85 85),Z3413,Z3413⟩⟩,⟨⟨Z724,Z4943,Z724,Z724⟩,⟨(R u91 Z1425 91),Z6016,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2700,(R Z6849 u108 108),Z2700,Z2700⟩,⟨Z3661,(R Z7336 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4112,(R (R Z7614 u85 85) u108 108),(R u65 Z33 65)⟩,⟨Z1008,Z5112,Z1008,Z1008⟩,⟨(R u16 Z1620 16),Z6285,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u57 Z2947 57),Z6983,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z343,Z4358,(R (R Z7848 u111 111) u128 128),Z343⟩,⟨(R Z1142 u85 85),(R Z5404 u120 120),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u110 Z2150 110),Z6518,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u110 Z3201 110),(R (R Z7100 u85 85) u108 108),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨(R u16 Z578 16),Z4648,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1324,(R Z5824 u120 120),Z1324,Z1324⟩,⟨Z2578,Z6761,Z2578,Z2578⟩,⟨Z3488,(R Z7224 u85 85),Z3488,Z3488⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4975 u120 120),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1500,(R Z6052 u85 85),Z1500,Z1500⟩,⟨Z2774,Z6881,Z2774,Z2774⟩,⟨Z3755,(R Z7381 u108 108),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4174 u120 120),(R Z7642 u128 128),(R u65 Z67 65)⟩,⟨Z1030,(R Z5183 u120 120),Z1030,Z1030⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u36 36),(R Z6401 u85 85),(R (R u34 (R Z1733 u33 33) 34) u36 36),(R (R u34 (R Z1733 u33 33) 34) u36 36)⟩,⟨(R u121 Z2981 121),(R Z7020 u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4422,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1173,Z5463,Z1173,Z1173⟩,⟨Z2233,(R Z6645 u108 108),Z2233,Z2233⟩,⟨Z3266,(R Z7123 u111 111),Z3266,Z3266⟩⟩,⟨⟨Z643,(R Z4710 u120 120),Z643,Z643⟩,⟨Z1358,(R Z5871 u120 120),Z1358,Z1358⟩,⟨Z2616,Z6795,Z2616,Z2616⟩,⟨Z3538,(R Z7247 u128 128),Z3538,Z3538⟩⟩,⟨⟨Z894,Z5021,Z894,Z894⟩,⟨Z1517,Z6092,Z1517,Z1517⟩,⟨Z2811,Z6901,Z2811,Z2811⟩,⟨Z3816,Z7503,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4234,(R Z7684 u128 128),(R u65 Z129 65)⟩,⟨Z1068,Z5252,Z1068,Z1068⟩,⟨(R u37 Z1873 37),(R Z6435 u85 85),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z3093,Z7042,Z3093,Z3093⟩⟩,⟨⟨Z485,Z4502,Z485,Z485⟩,⟨(R u8 Z1207 8),Z5597,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u112 (R u110 Z2359 110) 112),(R Z6718 u85 85),(R u112 (R u110 Z2359 110) 112),(R u112 (R u110 Z2359 110) 112)⟩,⟨Z3341,(R Z7163 u111 111),Z3341,Z3341⟩⟩,⟨⟨Z677,Z4913,Z677,Z677⟩,⟨(R u91 Z1390 91),Z5974,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2658,(R (R Z6817 u85 85) u128 128),Z2658,Z2658⟩,⟨Z3603,(R Z7291 u128 128),Z3603,Z3603⟩⟩,⟨⟨Z924,Z5048,Z924,Z924⟩,⟨Z1535,Z6134,Z1535,Z1535⟩,⟨Z2860,(R Z6927 u111 111),Z2860,Z2860⟩,⟨Z3854,(R Z7538 u128 128),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4068,(R Z7575 u85 85),(R u65 Z21 65)⟩,⟨(R u91 Z973 91),Z5086,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1571 27),Z6192,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2935 121),(R Z6967 u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z247,Z4308,(R (R Z7790 u111 111) u128 128),Z247⟩,⟨Z1114,Z5357,Z1114,Z1114⟩,⟨(R u37 Z1974 37),Z6478,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z3150 121),Z7083,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4604,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5747 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2541,Z6745,Z2541,Z2541⟩,⟨Z3420,(R Z7208 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u16 Z731 16),Z4949,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u91 Z1429 91),Z6024,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2716 37),(R Z6855 u128 128),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3668,Z7341,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4126,(R (R Z7624 u85 85) u111 111),(R u1 Z38 1)⟩,⟨Z1013,Z5125,Z1013,Z1013⟩,⟨Z1628,Z6354,Z1628,Z1628⟩,⟨(R u57 Z2952 57),Z6989,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z352 u103 103),Z4368,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1146 u85 85),(R Z5412 u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2171,Z6526,Z2171,Z2171⟩,⟨(R Z3206 u128 128),(R Z7105 u85 85),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z605,Z4682,Z605,Z605⟩,⟨Z1331,Z5831,Z1331,Z1331⟩,⟨(R Z2588 u98 98),(R Z6766 u85 85),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3495,Z7229,Z3495,Z3495⟩⟩,⟨⟨(R u16 Z789 16),(R Z4987 u120 120),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1504,Z6060,Z1504,Z1504⟩,⟨Z2778,Z6885,Z2778,Z2778⟩,⟨Z3775,Z7392,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4182,Z7657,(R u1 Z89 1)⟩,⟨Z1034,(R Z5189 u120 120),Z1034,Z1034⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z6406 u85 85),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7029 u111 111),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4452,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1183,Z5494,Z1183,Z1183⟩,⟨(R (R Z2249 u36 36) u48 48),(R Z6681 u111 111),(R (R Z2249 u36 36) u48 48),(R (R Z2249 u36 36) u48 48)⟩,⟨Z3273,(R Z7127 u128 128),Z3273,Z3273⟩⟩,⟨⟨Z648,(R Z4720 u120 120),Z648,Z648⟩,⟨(R u27 Z1377 27),Z5946,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2641,Z6802,Z2641,Z2641⟩,⟨Z3563,(R Z7264 u128 128),Z3563,Z3563⟩⟩,⟨⟨Z904,Z5027,Z904,Z904⟩,⟨Z1521,(R Z6098 u128 128),Z1521,Z1521⟩,⟨Z2827,Z6906,Z2827,Z2827⟩,⟨Z3821,Z7509,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4244,(R Z7700 u111 111),(R u8 Z158 8)⟩,⟨Z1098,Z5286,Z1098,Z1098⟩,⟨(R u37 Z1885 37),(R Z6441 u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z3102 u108 108),Z7049,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z497,Z4512,Z497,Z497⟩,⟨(R u8 Z1213 8),(R Z5649 u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u110 (R Z2380 u102 102) 110),(R Z6724 u108 108),(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,⟨Z3357,Z7167,Z3357,Z3357⟩⟩,⟨⟨(R u16 Z685 16),Z4918,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1394,(R Z5978 u85 85),Z1394,Z1394⟩,⟨(R Z2670 u36 36),(R Z6824 u111 111),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3632,Z7311,Z3632,Z3632⟩⟩,⟨⟨Z929,Z5054,Z929,Z929⟩,⟨Z1540,Z6154,Z1540,Z1540⟩,⟨Z2866,(R Z6931 u128 128),Z2866,Z2866⟩,⟨Z3862,(R Z7550 u108 108),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4080,(R (R Z7583 u85 85) u111 111),(R u65 Z25 65)⟩,⟨(R u91 Z982 91),Z5091,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1586 91),Z6218,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2939 121),Z6971,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z294 u72 72),Z4322,(R Z7827 u108 108),(R Z294 u72 72)⟩,⟨Z1134,Z5368,Z1134,Z1134⟩,⟨(R u121 Z2102 121),Z6485,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3162,(R Z7090 u111 111),Z3162,Z3162⟩⟩,⟨⟨(R u91 Z554 91),Z4620,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5751,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2554,Z6750,Z2554,Z2554⟩,⟨Z3445,Z7213,Z3445,Z3445⟩⟩,⟨⟨Z764,Z4953,Z764,Z764⟩,⟨Z1456,Z6032,Z1456,Z1456⟩,⟨(R u101 Z2738 101),(R Z6867 u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3729,Z7349,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4136,(R (R Z7631 u85 85) u128 128),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1018,Z5139,Z1018,Z1018⟩,⟨(R Z1654 u128 128),(R Z6374 u108 108),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2956 57),(R Z7004 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4398,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1152,Z5432,Z1152,Z1152⟩,⟨Z2179,(R Z6574 u108 108),Z2179,Z2179⟩,⟨Z3220,(R Z7111 u108 108),Z3220,Z3220⟩⟩,⟨⟨(R Z615 u108 108),Z4690,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1350,Z5854,Z1350,Z1350⟩,⟨(R Z2592 u98 98),(R Z6772 u108 108),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3512,Z7235,Z3512,Z3512⟩⟩,⟨⟨Z830,(R Z4998 u120 120),Z830,Z830⟩,⟨Z1508,(R Z6076 u108 108),Z1508,Z1508⟩,⟨Z2788,Z6890,Z2788,Z2788⟩,⟨Z3786,(R Z7489 u85 85),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4190,(R Z7670 u108 108),(R u1 Z104 1)⟩,⟨Z1039,Z5197,Z1039,Z1039⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z6421 u85 85) u108 108),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7033 u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z462,Z4468,Z462,Z462⟩,⟨(R Z1195 u85 85),(R Z5499 u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2299 u46 46),Z6701,(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨Z3282,Z7142,Z3282,Z3282⟩⟩,⟨⟨Z668,Z4728,Z668,Z668⟩,⟨(R u91 Z1381 91),Z5956,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2646,(R Z6806 u85 85),Z2646,Z2646⟩,⟨Z3574,(R (R Z7277 u108 108) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z910,(R Z5032 u120 120),Z910,Z910⟩,⟨Z1527,Z6113,Z1527,Z1527⟩,⟨Z2832,Z6913,Z2832,Z2832⟩,⟨Z3825,(R Z7517 u111 111),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4256,(R Z7714 u108 108),(R u100 Z177 100)⟩,⟨Z1102,Z5301,Z1102,Z1102⟩,⟨(R u101 Z1901 101),(R (R Z6448 u85 85) u128 128),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z3112 57),Z7054,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z504,Z4532,Z504,Z504⟩,⟨Z1219,(R Z5704 u120 120),Z1219,Z1219⟩,⟨(R Z2403 u48 48),Z6729,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3376,(R Z7171 u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u110 Z704 110),Z4925,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u27 Z1398 27),Z5984,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2677,(R Z6828 u128 128),Z2677,Z2677⟩,⟨Z3639,Z7317,Z3639,Z3639⟩⟩,⟨⟨Z933,Z5060,Z933,Z933⟩,⟨Z1544,Z6160,Z1544,Z1544⟩,⟨Z2874,Z6950,Z2874,Z2874⟩,⟨Z3874,(R (R Z7560 u111 111) u128 128),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3887,(R Z7565 u128 128),(R u1 Z6 1)⟩,⟨(R u27 Z941 27),Z5073,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1551,Z6170,Z1551,Z1551⟩,⟨(R u57 Z2925 57),Z6957,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4292,(R (R Z7726 u111 111) u128 128),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1107,Z5322,Z1107,Z1107⟩,⟨(R u37 (R u34 Z1912 34) 37),Z6458,(R u37 (R u34 Z1912 34) 37),(R u37 (R u34 Z1912 34) 37)⟩,⟨(R u121 Z3136 121),(R Z7061 u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z510,Z4544,Z510,Z510⟩,⟨Z1229,Z5724,Z1229,Z1229⟩,⟨(R u57 Z2497 57),(R Z6735 u85 85),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3388,Z7185,Z3388,Z3388⟩⟩,⟨⟨(R u110 Z716 110),Z4935,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u91 Z1422 91),(R Z6004 u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u100 Z2689 100),Z6836,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3647,(R Z7329 u85 85),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4106 u120 120),(R (R Z7598 u85 85) u108 108),(R u65 Z30 65)⟩,⟨Z1002,Z5100,Z1002,Z1002⟩,⟨(R u91 Z1597 91),(R Z6266 u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2944 121),Z6979,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z300,Z4348,(R (R Z7845 u111 111) u128 128),Z300⟩,⟨Z1139,Z5392,Z1139,Z1139⟩,⟨(R u34 Z2126 34),(R Z6506 u108 108),(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u110 Z3192 110),(R Z7095 u85 85),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R u16 Z566 16),Z4638,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5812 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2568,(R Z6757 u108 108),Z2568,Z2568⟩,⟨Z3470,(R (R Z7220 u85 85) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4960,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1495 u85 85),Z6046,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2766,Z6878,Z2766,Z2766⟩,⟨Z3752,(R (R Z7378 u108 108) u111 111),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4160,Z7639,(R u65 Z63 65)⟩,⟨Z1027,Z5159,Z1027,Z1027⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6392,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2977 121),(R (R Z7017 u108 108) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4412,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1168,Z5452,Z1168,Z1168⟩,⟨(R (R Z2221 u108 108) u111 111),(R Z6638 u108 108),(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7117 u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z639,Z4700,Z639,Z639⟩,⟨Z1355,(R Z5865 u120 120),Z1355,Z1355⟩,⟨Z2601,(R Z6778 u128 128),Z2601,Z2601⟩,⟨Z3524,Z7244,Z3524,Z3524⟩⟩,⟨⟨(R Z878 u85 85),(R Z5008 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1513,Z6086,Z1513,Z1513⟩,⟨(R Z2804 u102 102),Z6898,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3810,(R Z7498 u85 85),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4212,(R (R Z7681 u111 111) u128 128),(R u65 Z125 65)⟩,⟨Z1065,Z5219,Z1065,Z1065⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z6432 u85 85) u111 111),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z3072,Z7039,Z3072,Z3072⟩⟩,⟨⟨Z480,Z4496,Z480,Z480⟩,⟨Z1201,Z5593,Z1201,Z1201⟩,⟨(R u101 Z2322 101),Z6714,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3325,(R Z7155 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u16 Z673 16),Z4906,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1387 91),Z5966,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2652,(R Z6814 u85 85),Z2652,Z2652⟩,⟨Z3599,Z7288,Z3599,Z3599⟩⟩,⟨⟨Z920,Z5044,Z920,Z920⟩,⟨Z1532,Z6121,Z1532,Z1532⟩,⟨(R (R Z2855 u103 103) u120 120),Z6920,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3835,(R Z7532 u108 108),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4054,(R (R Z7571 u85 85) u108 108),(R (R u1 Z18 1) u33 33)⟩,⟨(R u91 Z967 91),Z5082,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1559 27),Z6185,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2932 121),(R Z6962 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4300 u120 120),(R Z7732 u128 128),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1111,(R Z5336 u120 120),Z1111,Z1111⟩,⟨(R u37 Z1971 37),(R Z6473 u111 111),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z3143 121),Z7066,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4552,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1249 u120 120),Z5738,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u121 Z2525 121),(R Z6741 u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3415,Z7203,Z3415,Z3415⟩⟩,⟨⟨(R u16 Z726 16),Z4946,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1426 91),Z6018,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2703 37),(R Z6851 u111 111),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3663,(R Z7338 u111 111),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4116,(R (R Z7615 u85 85) u108 108),(R u65 Z34 65)⟩,⟨Z1010,Z5115,Z1010,Z1010⟩,⟨Z1621,(R Z6349 u85 85),Z1621,Z1621⟩,⟨(R u57 Z2948 57),(R Z6985 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4360,Z7849,(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1143 u85 85),Z5405,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u110 Z2162 110),Z6520,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨Z3202,(R (R Z7102 u85 85) u111 111),Z3202,Z3202⟩⟩,⟨⟨Z580,Z4676,Z580,Z580⟩,⟨Z1325,Z5825,Z1325,Z1325⟩,⟨Z2580,Z6762,Z2580,Z2580⟩,⟨Z3489,(R Z7225 u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u16 Z783 16),Z4980,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1501,Z6054,Z1501,Z1501⟩,⟨Z2775,(R Z6882 u128 128),Z2775,Z2775⟩,⟨Z3756,(R Z7389 u111 111),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4176 u120 120),(R Z7653 u108 108),(R u65 Z69 65)⟩,⟨Z1031,Z5184,Z1031,Z1031⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u36 36),(R Z6402 u85 85),(R (R u34 (R Z1734 u33 33) 34) u36 36),(R (R u34 (R Z1734 u33 33) 34) u36 36)⟩,⟨(R u121 Z2982 121),(R (R Z7021 u108 108) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4428,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1180,Z5473,Z1180,Z1180⟩,⟨Z2239,(R Z6646 u108 108),Z2239,Z2239⟩,⟨Z3268,Z7124,Z3268,Z3268⟩⟩,⟨⟨Z644,(R Z4712 u120 120),Z644,Z644⟩,⟨(R u27 Z1362 27),Z5872,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2621,Z6797,Z2621,Z2621⟩,⟨Z3539,(R Z7258 u108 108),Z3539,Z3539⟩⟩,⟨⟨Z896,Z5023,Z896,Z896⟩,⟨Z1518,Z6093,Z1518,Z1518⟩,⟨Z2813,Z6903,Z2813,Z2813⟩,⟨Z3817,(R Z7505 u108 108),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z139,(R Z4238 u120 120),Z7685,Z139⟩,⟨Z1095,Z5262,Z1095,Z1095⟩,⟨(R u37 Z1875 37),(R Z6436 u85 85),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7044,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z486,Z4504,Z486,Z486⟩,⟨Z1208,Z5599,Z1208,Z1208⟩,⟨(R u112 (R u110 Z2367 110) 112),Z6719,(R u112 (R u110 Z2367 110) 112),(R u112 (R u110 Z2367 110) 112)⟩,⟨Z3351,(R Z7164 u111 111),Z3351,Z3351⟩⟩,⟨⟨Z679,Z4915,Z679,Z679⟩,⟨(R u91 Z1391 91),Z5975,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2660,Z6818,Z2660,Z2660⟩,⟨Z3613,(R Z7292 u128 128),Z3613,Z3613⟩⟩,⟨⟨Z925,(R Z5051 u120 120),Z925,Z925⟩,⟨Z1537,(R Z6142 u108 108),Z1537,Z1537⟩,⟨Z2861,Z6928,Z2861,Z2861⟩,⟨Z3858,(R (R Z7547 u108 108) u111 111),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4072,(R (R Z7577 u85 85) u128 128),(R u65 Z22 65)⟩,⟨(R u91 Z977 91),Z5088,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1580 91),Z6198,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2936 121),(R Z6968 u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u8 Z261 8),Z4312,(R (R Z7824 u108 108) u111 111),(R u8 Z261 8)⟩,⟨Z1115,Z5358,Z1115,Z1115⟩,⟨(R u57 Z2067 57),Z6480,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3155,Z7084,Z3155,Z3155⟩⟩,⟨⟨(R u91 Z546 91),(R Z4608 u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5748 u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u34 Z2547 34),Z6746,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3425,(R Z7210 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R u16 Z733 16),Z4950,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1430 91),(R Z6026 u128 128),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2729 101),(R (R Z6864 u108 108) u111 111),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3670,(R Z7342 u128 128),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4128,(R (R (R Z7626 u85 85) u111 111) u128 128),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1014,Z5127,Z1014,Z1014⟩,⟨Z1634,Z6357,Z1634,Z1634⟩,⟨(R u57 Z2953 57),Z6990,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u8 Z354 8),Z4380,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1147,(R Z5413 u120 120),Z1147,Z1147⟩,⟨Z2172,Z6528,Z2172,Z2172⟩,⟨Z3211,(R (R Z7106 u85 85) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R Z612 u80 80),Z4684,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1344,(R Z5832 u120 120),Z1344,Z1344⟩,⟨Z2589,Z6767,Z2589,Z2589⟩,⟨Z3496,(R Z7231 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4990,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1505,Z6066,Z1505,Z1505⟩,⟨Z2779,Z6887,Z2779,Z2779⟩,⟨Z3776,(R Z7394 u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4184,(R Z7659 u128 128),(R u1 Z92 1)⟩,⟨Z1036,Z5190,Z1036,Z1036⟩,⟨Z1765,(R Z6413 u85 85),Z1765,Z1765⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7030 u111 111) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4456 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1184,(R Z5495 u120 120),Z1184,Z1184⟩,⟨Z2276,Z6690,Z2276,Z2276⟩,⟨Z3275,(R Z7138 u108 108),Z3275,Z3275⟩⟩,⟨⟨Z656,Z4722,Z656,Z656⟩,⟨(R u91 Z1378 91),Z5953,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2642,Z6803,Z2642,Z2642⟩,⟨Z3564,(R Z7274 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z906,Z5028,Z906,Z906⟩,⟨Z1524,(R Z6100 u128 128),Z1524,Z1524⟩,⟨Z2829,Z6908,Z2829,Z2829⟩,⟨Z3822,(R Z7511 u128 128),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4246,Z7702,(R Z165 u36 36)⟩,⟨Z1099,Z5291,Z1099,Z1099⟩,⟨(R u37 (R Z1888 u33 33) 37),(R Z6442 u85 85),(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7050,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z499,Z4520,Z499,Z499⟩,⟨(R u8 Z1215 8),Z5661,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2394,(R Z6726 u111 111),Z2394,Z2394⟩,⟨Z3359,Z7168,Z3359,Z3359⟩⟩,⟨⟨Z688,Z4920,Z688,Z688⟩,⟨(R u27 Z1395 27),(R Z5980 u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2673 u36 36),Z6825,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3633,(R Z7313 u108 108),Z3633,Z3633⟩⟩,⟨⟨Z930,Z5055,Z930,Z930⟩,⟨Z1541,Z6155,Z1541,Z1541⟩,⟨Z2868,(R Z6946 u85 85),Z2868,Z2868⟩,⟨Z3864,(R (R Z7551 u108 108) u128 128),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4088,(R Z7584 u85 85),(R u65 Z26 65)⟩,⟨Z985,Z5093,Z985,Z985⟩,⟨(R u91 Z1590 91),Z6222,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2940 121),Z6973,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4326,(R Z7828 u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨Z1135,(R Z5369 u120 120),Z1135,Z1135⟩,⟨(R u121 Z2106 121),Z6486,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3167,Z7091,Z3167,Z3167⟩⟩,⟨⟨(R u91 Z555 91),Z4626,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5752,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u34 Z2557 34),(R Z6751 u85 85),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3446,(R Z7214 u128 128),Z3446,Z3446⟩⟩,⟨⟨(R Z771 u80 80),Z4954,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1469,Z6034,Z1469,Z1469⟩,⟨(R u101 Z2740 101),(R (R Z6868 u108 108) u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3732,Z7350,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4142,(R (R Z7632 u85 85) u128 128),(R u1 Z43 1)⟩,⟨Z1019,Z5140,Z1019,Z1019⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6382 u111 111),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2973 121),Z7005,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4400,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1158,(R Z5439 u120 120),Z1158,Z1158⟩,⟨Z2188,(R Z6582 u111 111),Z2188,Z2188⟩,⟨Z3233,(R Z7113 u111 111),Z3233,Z3233⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4692,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1351,(R Z5857 u120 120),Z1351,Z1351⟩,⟨(R Z2593 u98 98),(R Z6774 u111 111),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3517,Z7236,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z836 1),Z5001,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1509,(R Z6081 u111 111),Z1509,Z1509⟩,⟨Z2797,Z6892,Z2797,Z2797⟩,⟨Z3787,(R Z7490 u85 85),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4194,(R Z7671 u108 108),(R u65 Z115 65)⟩,⟨Z1040,Z5202,Z1040,Z1040⟩,⟨(R u100 Z1799 100),(R (R Z6422 u85 85) u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7034,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z471,Z4470,Z471,Z471⟩,⟨(R Z1196 u85 85),Z5500,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6702,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R Z3289 u48 48),Z7143,(R Z3289 u48 48),(R Z3289 u48 48)⟩⟩,⟨⟨Z669,Z4730,Z669,Z669⟩,⟨(R u91 Z1382 91),Z5957,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2647,(R Z6807 u85 85),Z2647,Z2647⟩,⟨Z3575,(R Z7284 u111 111),Z3575,Z3575⟩⟩,⟨⟨Z911,Z5033,Z911,Z911⟩,⟨Z1528,Z6114,Z1528,Z1528⟩,⟨Z2845,Z6914,Z2845,Z2845⟩,⟨Z3829,Z7518,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4264,(R Z7715 u108 108),(R u100 Z182 100)⟩,⟨Z1103,(R Z5307 u120 120),Z1103,Z1103⟩,⟨(R u101 Z1902 101),Z6449,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z3116 57),(R Z7055 u85 85),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z506,Z4536,Z506,Z506⟩,⟨(R u8 Z1220 8),Z5706,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2404 u48 48),(R Z6730 u128 128),(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3378,(R Z7172 u128 128),Z3378,Z3378⟩⟩,⟨⟨Z705,Z4928,Z705,Z705⟩,⟨(R u27 Z1399 27),Z5985,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u100 Z2681 100),Z6830,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3641,(R Z7319 u128 128),Z3641,Z3641⟩⟩,⟨⟨Z934,Z5061,Z934,Z934⟩,⟨Z1545,Z6161,Z1545,Z1545⟩,⟨Z2877,(R Z6952 u108 108),Z2877,Z2877⟩,⟨Z3875,Z7561,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3888,(R Z7566 u128 128),(R u1 Z9 1)⟩,⟨(R u27 Z945 27),Z5074,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1552,Z6178,Z1552,Z1552⟩,⟨(R u57 Z2929 57),(R Z6958 u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4294,Z7727,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1108,(R Z5323 u120 120),Z1108,Z1108⟩,⟨(R u37 Z1915 37),(R Z6465 u108 108),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u121 Z3137 121),(R Z7063 u111 111),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z511,Z4546,Z511,Z511⟩,⟨Z1232,(R Z5728 u120 120),Z1232,Z1232⟩,⟨(R u121 Z2516 121),Z6736,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3390,Z7186,Z3390,Z3390⟩⟩,⟨⟨(R u110 Z717 110),Z4939,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u91 Z1423 91),(R Z6012 u111 111),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u100 Z2693 100),Z6837,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3649,Z7332,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4108 u120 120),(R Z7601 u85 85),(R u65 Z31 65)⟩,⟨Z1003,Z5101,Z1003,Z1003⟩,⟨(R u91 Z1598 91),(R Z6268 u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2945 121),Z6980,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4354 u120 120),(R Z7846 u111 111),(R u8 Z308 8)⟩,⟨Z1140,Z5394,Z1140,Z1140⟩,⟨(R u34 Z2132 34),(R Z6508 u108 108),(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨Z3193,(R Z7096 u85 85),Z3193,Z3193⟩⟩,⟨⟨Z574,Z4640,Z574,Z574⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5813 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2571,(R Z6759 u111 111),Z2571,Z2571⟩,⟨Z3471,(R (R Z7222 u85 85) u111 111),Z3471,Z3471⟩⟩,⟨⟨(R u16 Z778 16),Z4963,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1498 u85 85),Z6048,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2768,Z6879,Z2768,Z2768⟩,⟨Z3753,(R Z7379 u108 108),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4166,Z7640,(R u65 Z64 65)⟩,⟨Z1028,Z5171,Z1028,Z1028⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6393,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2979 121),(R Z7018 u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z406,Z4416,Z406,Z406⟩,⟨Z1170,Z5458,Z1170,Z1170⟩,⟨Z2226,(R Z6642 u108 108),Z2226,Z2226⟩,⟨(R (R Z3262 u111 111) u128 128),Z7119,(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨Z640,Z4704,Z640,Z640⟩,⟨Z1356,(R Z5869 u120 120),Z1356,Z1356⟩,⟨Z2606,(R Z6793 u85 85),Z2606,Z2606⟩,⟨Z3525,Z7245,Z3525,Z3525⟩⟩,⟨⟨Z883,Z5010,Z883,Z883⟩,⟨Z1514,Z6088,Z1514,Z1514⟩,⟨(R (R Z2805 u102 102) u120 120),Z6899,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3813,(R Z7499 u85 85),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4224,Z7682,(R u65 Z126 65)⟩,⟨Z1066,Z5221,Z1066,Z1066⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6433 u85 85),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z3074,(R Z7040 u85 85),Z3074,Z3074⟩⟩,⟨⟨Z481,(R Z4498 u120 120),Z481,Z481⟩,⟨Z1202,(R Z5594 u120 120),Z1202,Z1202⟩,⟨(R u112 (R u110 Z2356 110) 112),Z6715,(R u112 (R u110 Z2356 110) 112),(R u112 (R u110 Z2356 110) 112)⟩,⟨Z3326,(R Z7156 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u16 Z674 16),Z4908,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1388 91),Z5968,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2654,(R Z6815 u85 85),Z2654,Z2654⟩,⟨Z3601,(R Z7289 u128 128),Z3601,Z3601⟩⟩,⟨⟨Z921,Z5046,Z921,Z921⟩,⟨Z1533,Z6122,Z1533,Z1533⟩,⟨(R (R Z2856 u103 103) u120 120),Z6923,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,⟨Z3837,Z7535,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4058,(R (R Z7573 u85 85) u111 111),(R u65 Z19 65)⟩,⟨(R u91 Z970 91),Z5083,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1564 27),Z6186,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2933 121),(R (R Z6964 u85 85) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4302,(R Z7778 u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1112,Z5346,Z1112,Z1112⟩,⟨(R u37 Z1972 37),(R Z6474 u111 111),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z3144 121),(R Z7067 u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z534,Z4598,Z534,Z534⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5739 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u121 Z2529 121),(R Z6743 u111 111),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3417,Z7204,Z3417,Z3417⟩⟩,⟨⟨(R u16 Z727 16),Z4947,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u91 Z1427 91),Z6020,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2710 37),Z6853,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3665,Z7339,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z35,Z4120,(R (R Z7616 u85 85) u108 108),Z35⟩,⟨Z1011,Z5116,Z1011,Z1011⟩,⟨(R u16 Z1622 16),(R Z6350 u85 85),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u57 Z2949 57),(R Z6987 u111 111),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4362,(R Z7850 u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1144 u85 85),(R Z5408 u120 120),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6524,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u110 Z3203 110),(R Z7103 u85 85),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4678 u120 120),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1329,(R Z5828 u120 120),Z1329,Z1329⟩,⟨Z2582,(R Z6763 u128 128),Z2582,Z2582⟩,⟨Z3491,(R (R Z7226 u85 85) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4982,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1502,Z6056,Z1502,Z1502⟩,⟨Z2776,(R Z6883 u128 128),Z2776,Z2776⟩,⟨Z3757,(R Z7390 u111 111),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4178,(R Z7655 u111 111),(R Z87 u98 98)⟩,⟨Z1032,(R Z5187 u120 120),Z1032,Z1032⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u36 36),(R Z6404 u85 85),(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R u34 (R Z1735 u33 33) 34) u36 36)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7027 u111 111),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4446,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1181,Z5478,Z1181,Z1181⟩,⟨(R (R Z2245 u36 36) u48 48),(R Z6678 u111 111),(R (R Z2245 u36 36) u48 48),(R (R Z2245 u36 36) u48 48)⟩,⟨Z3269,Z7125,Z3269,Z3269⟩⟩,⟨⟨Z645,(R Z4714 u120 120),Z645,Z645⟩,⟨(R u27 Z1364 27),Z5898,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2627,(R Z6799 u108 108),Z2627,Z2627⟩,⟨Z3543,Z7262,Z3543,Z3543⟩⟩,⟨⟨Z898,(R Z5025 u120 120),Z898,Z898⟩,⟨Z1519,Z6094,Z1519,Z1519⟩,⟨Z2815,(R Z6904 u85 85),Z2815,Z2815⟩,⟨Z3818,(R Z7507 u111 111),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z141,(R Z4240 u120 120),(R Z7686 u128 128),Z141⟩,⟨Z1096,(R Z5264 u120 120),Z1096,Z1096⟩,⟨(R u37 Z1876 37),(R Z6438 u85 85),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z3100 u128 128),(R Z7046 u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z488,Z4506,Z488,Z488⟩,⟨(R u8 Z1209 8),Z5606,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u112 (R u110 Z2368 110) 112),Z6720,(R u112 (R u110 Z2368 110) 112),(R u112 (R u110 Z2368 110) 112)⟩,⟨Z3352,(R Z7165 u111 111),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z682 16),Z4916,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u91 Z1392 91),Z5976,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2662,Z6820,Z2662,Z2662⟩,⟨Z3619,Z7308,Z3619,Z3619⟩⟩,⟨⟨Z926,(R Z5052 u120 120),Z926,Z926⟩,⟨Z1538,(R Z6150 u111 111),Z1538,Z1538⟩,⟨Z2863,Z6929,Z2863,Z2863⟩,⟨Z3859,(R Z7548 u108 108),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4074,(R Z7579 u85 85),(R u65 Z23 65)⟩,⟨(R u91 Z979 91),Z5089,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1584 91),(R Z6206 u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2937 121),(R Z6969 u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z272,Z4318,(R (R Z7825 u108 108) u111 111),Z272⟩,⟨Z1132,(R Z5359 u120 120),Z1132,Z1132⟩,⟨(R u57 Z2070 57),Z6482,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z3158,Z7086,Z3158,Z3158⟩⟩,⟨⟨(R u91 Z548 91),Z4612,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1254,(R Z5749 u120 120),Z1254,Z1254⟩,⟨(R u34 Z2551 34),(R Z6747 u128 128),(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3441,Z7211,Z3441,Z3441⟩⟩,⟨⟨Z739,Z4951,Z739,Z739⟩,⟨Z1447,(R Z6028 u128 128),Z1447,Z1447⟩,⟨(R u101 Z2732 101),(R Z6865 u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3726,(R Z7346 u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4130,(R Z7627 u85 85),(R u1 Z40 1)⟩,⟨Z1015,Z5135,Z1015,Z1015⟩,⟨Z1643,Z6358,Z1643,Z1643⟩,⟨(R u57 Z2954 57),(R Z6991 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4388,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1148,(R Z5414 u120 120),Z1148,Z1148⟩,⟨Z2175,(R Z6530 u128 128),Z2175,Z2175⟩,⟨Z3213,Z7107,Z3213,Z3213⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4686,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1345,(R Z5834 u120 120),Z1345,Z1345⟩,⟨(R Z2590 u98 98),Z6768,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3508,(R Z7233 u111 111),Z3508,Z3508⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4991,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1506,Z6068,Z1506,Z1506⟩,⟨Z2784,(R Z6888 u85 85),Z2784,Z2784⟩,⟨Z3780,Z7395,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4186,(R (R Z7668 u108 108) u111 111),(R u1 Z101 1)⟩,⟨Z1037,Z5191,Z1037,Z1037⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6414 u85 85),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7031,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z455,Z4460,Z455,Z455⟩,⟨Z1193,Z5497,Z1193,Z1193⟩,⟨(R u37 Z2290 37),Z6692,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3277,(R Z7140 u111 111),Z3277,Z3277⟩⟩,⟨⟨Z665,Z4724,Z665,Z665⟩,⟨(R u91 Z1379 91),Z5954,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2644,Z6804,Z2644,Z2644⟩,⟨Z3568,(R Z7275 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z908,Z5030,Z908,Z908⟩,⟨Z1525,Z6102,Z1525,Z1525⟩,⟨Z2830,(R Z6910 u108 108),Z2830,Z2830⟩,⟨Z3823,Z7513,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z175,Z4248,(R Z7704 u128 128),Z175⟩,⟨Z1100,(R Z5299 u120 120),Z1100,Z1100⟩,⟨(R u101 Z1898 101),(R Z6444 u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z3105,Z7051,Z3105,Z3105⟩⟩,⟨⟨Z500,Z4524,Z500,Z500⟩,⟨(R u8 Z1217 8),(R Z5694 u120 120),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2399,Z6727,Z2399,Z2399⟩,⟨Z3372,(R Z7169 u128 128),Z3372,Z3372⟩⟩,⟨⟨Z702,Z4922,Z702,Z702⟩,⟨(R u27 Z1396 27),Z5981,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2675,Z6826,Z2675,Z2675⟩,⟨Z3635,(R Z7315 u111 111),Z3635,Z3635⟩⟩,⟨⟨Z931,Z5056,Z931,Z931⟩,⟨Z1542,Z6156,Z1542,Z1542⟩,⟨Z2870,Z6947,Z2870,Z2870⟩,⟨Z3866,(R Z7557 u111 111),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4098,(R Z7585 u85 85),(R u65 Z27 65)⟩,⟨Z989,Z5094,Z989,Z989⟩,⟨(R u91 Z1591 91),Z6225,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2941 121),(R Z6975 u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4328,(R Z7830 u108 108),(R (R Z296 u72 72) u102 102)⟩,⟨Z1136,Z5370,Z1136,Z1136⟩,⟨Z2112,(R Z6489 u128 128),Z2112,Z2112⟩,⟨Z3173,Z7092,Z3173,Z3173⟩⟩,⟨⟨(R u91 Z557 91),Z4632,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5790,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u34 Z2558 34),Z6752,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3447,(R Z7215 u85 85),Z3447,Z3447⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4955,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1470,Z6036,Z1470,Z1470⟩,⟨(R Z2748 u85 85),(R Z6875 u111 111),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3737,Z7351,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4146,Z7634,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1021,(R Z5144 u120 120),Z1021,Z1021⟩,⟨(R (R Z1656 u80 80) u128 128),Z6386,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 Z2974 121),Z7006,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4402,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1161,Z5441,Z1161,Z1161⟩,⟨(R (R Z2217 u108 108) u111 111),Z6590,(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,⟨Z3252,Z7114,Z3252,Z3252⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4694 u120 120),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1352,(R Z5858 u120 120),Z1352,Z1352⟩,⟨Z2594,Z6775,Z2594,Z2594⟩,⟨Z3519,(R Z7237 u128 128),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z859 65),Z5003,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1510,(R Z6082 u111 111),Z1510,Z1510⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6894 u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3793,(R Z7492 u85 85),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4198,(R (R Z7672 u108 108) u128 128),(R u65 Z116 65)⟩,⟨Z1041,(R Z5204 u120 120),Z1041,Z1041⟩,⟨(R u100 Z1801 100),(R (R Z6424 u85 85) u108 108),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z3052,(R Z7035 u128 128),Z3052,Z3052⟩⟩,⟨⟨Z472,Z4472,Z472,Z472⟩,⟨(R Z1197 u85 85),(R Z5505 u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6704,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3317,(R Z7144 u128 128),Z3317,Z3317⟩⟩,⟨⟨Z670,Z4732,Z670,Z670⟩,⟨(R u91 Z1383 91),Z5958,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2648,(R Z6809 u85 85),Z2648,Z2648⟩,⟨Z3589,(R Z7285 u111 111),Z3589,Z3589⟩⟩,⟨⟨Z913,Z5035,Z913,Z913⟩,⟨Z1529,Z6116,Z1529,Z1529⟩,⟨Z2847,Z6915,Z2847,Z2847⟩,⟨Z3830,Z7519,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4266,(R Z7716 u108 108),(R u100 Z183 100)⟩,⟨Z1104,(R Z5309 u120 120),Z1104,Z1104⟩,⟨(R u101 Z1903 101),Z6450,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z3118 57),Z7056,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z507,(R Z4538 u120 120),Z507,Z507⟩,⟨(R u8 Z1221 8),Z5707,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2406 u48 48),Z6731,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3380,(R Z7175 u85 85),Z3380,Z3380⟩⟩,⟨⟨(R u110 Z706 110),Z4931,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u27 Z1402 27),Z5996,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u100 Z2683 100),(R Z6832 u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3642,(R Z7320 u85 85),Z3642,Z3642⟩⟩,⟨⟨Z935,Z5062,Z935,Z935⟩,⟨Z1548,Z6162,Z1548,Z1548⟩,⟨(R Z2884 u40 40),(R Z6954 u111 111),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3881,Z7562,Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30970 ok30970)
