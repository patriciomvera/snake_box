import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s25471 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1134990678310223896) (lf 155653) (lf 155653)) (node (lf 130304812916909) (lf 9297996777246626889772) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925315) (lf 7305793440084505690132) (lf 1925315) (lf 1925315)) (lf 70926084186193)) (node (node (lf 5436219407) (lf 1144008872681259052) (lf 5436219407) (lf 5436219407)) (node (lf 93091568025198314593337380) (lf 16577331248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1745097) (lf 891820484667686980) (lf 1745097) (lf 1745097)) (lf 17114816747)) (node (node (lf 85232590831888008332066826) (lf 109960491827272) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1548349) (lf 90169885884436) (lf 1548349) (lf 1548349)) (lf 134705812644037) (lf 3277083)) (node (node (lf 125905424130181) (lf 9297915703657241051164) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953559217) (lf 127555966140476) (lf 12953559217) (lf 12953559217)) (lf 1925227) (lf 3293533))) (node (node (node (lf 1204363) (lf 107212853608476) (lf 1204363) (lf 1204363)) (node (lf 131403519221903) (lf 1144013269855240244) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465167) (lf 84668704227354) (lf 5436465167) (lf 5436465167)) (lf 2023603)) (node (node (lf 29138736029715) (lf 864790093830291508) (lf 29138736029715) (lf 29138736029715)) (node (lf 93696104730989123072213014) (lf 16577790056) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376087579) (lf 1062957272789778500) (lf 6376087579) (lf 6376087579)) (lf 139105000063164)) (node (node (lf 12684861595) (lf 1117009268907638868) (lf 12684861595) (lf 12684861595)) (node (lf 33538661785629) (lf 103364428267546) (lf 33538661785629) (lf 33538661785629)) (lf 131407277777123) (lf 3326251)) (node (node (lf 11745419427) (lf 7084387479601361141788) (lf 11745419427) (lf 11745419427)) (node (lf 112713432342661) (lf 129755660517446) (lf 112713432342661) (lf 112713432342661)) (lf 68726792429613) (lf 3244397))) (node (node (node (lf 13221798021) (lf 1144001176099864606) (lf 13221798021) (lf 13221798021)) (node (lf 7583703087) (lf 8486529204579442917448) (lf 7583703087) (lf 7583703087)) (node (lf 8043744303020015894674) (lf 882808885621522474) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7852433461)) (node (node (lf 7822122132367603810436) (lf 864793392365174842) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 1112496871911751728) (lf 1515577) (lf 1515577)) (lf 69825364418591) (lf 70926889590897)) (node (node (lf 1581215) (lf 1135032463510175844) (lf 1581215) (lf 1581215)) (node (lf 139101174472877) (lf 11006607396) (lf 139101174472877) (lf 139101174472877)) (lf 66528037642343) (lf 3522881)) (node (node (lf 101716705222821) (lf 1134992876326748188) (lf 101716705222821) (lf 101716705222821)) (node (lf 1035937878814244998) (lf 15972810846) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 9298226494919463764140) (lf 3252619))) (node (node (node (lf 4899282969) (lf 1116999921246863400) (lf 4899282969) (lf 4899282969)) (node (lf 97318457409704) (lf 1135043453861691504) (lf 97318457409704) (lf 97318457409704)) (node (lf 52232641470535) (lf 8781541988576371720240) (lf 52232641470535) (lf 52232641470535)) (lf 2089207)) (node (node (lf 14429708439) (lf 1026927930309902400) (lf 14429708439) (lf 14429708439)) (node (lf 12416524441) (lf 81373390077966) (lf 12416524441) (lf 12416524441)) (lf 64328745918533) (lf 3178761)) (node (node (lf 55528894341157) (lf 1135043454868357240) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 1048618) (lf 12953575599) (lf 12953575599)) (lf 108807456308923179341512744) (lf 3293515)) (node (node (lf 90068884532267570048622602) (lf 8486529186987256873000) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15638012101) (lf 846754801445732366) (lf 15638012101) (lf 15638012101)) (lf 131407344877742) (lf 756688309610414104)))) (node (node (node (node (lf 548883) (lf 878296495806578716) (lf 548883) (lf 548883)) (node (lf 129754989985965) (lf 8486403088396713525292) (lf 129754989985965) (lf 129754989985965)) (node (lf 1053962173263921290) (lf 8707745989688981749780) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 70926084153393)) (node (node (lf 1812127763) (lf 1026927929101942830) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 16577495108) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295834777) (lf 891820486949388356) (lf 14295834777) (lf 14295834777)) (lf 16846119099)) (node (node (lf 102815008776339) (lf 1117002671837872200) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723839311931) (lf 107762072190996) (lf 68723839311931) (lf 68723839311931)) (lf 134706081079461) (lf 3195173)) (node (node (lf 6641602578041397330052) (lf 7379472334386467536924) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 108864805060676) (lf 565315) (lf 565315)) (lf 7449960491) (lf 3277151))) (node (node (node (lf 1597587) (lf 1135014318951071772) (lf 1597587) (lf 1597587)) (node (lf 1071961176731410598) (lf 9150485882748046737466) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449862223) (lf 792723699739787300) (lf 7449862223) (lf 7449862223)) (lf 1859795)) (node (node (lf 29139004497941) (lf 1026919680415924276) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515671) (lf 16577839214) (lf 1515671) (lf 1515671)) (node (lf 16846119067) (lf 1071965570347958342) (lf 16846119067) (lf 16846119067)) (lf 115457138711704186634747966)) (node (node (lf 1302559) (lf 1026938372113596502) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919687708) (lf 10335518746) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 131407143526567) (lf 3391797)) (node (node (lf 15503515783) (lf 864776897878818844) (lf 15503515783) (lf 15503515783)) (node (lf 8412634141899923931268) (lf 770128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 110016824881924623630434348) (lf 3162479))) (node (node (node (lf 581639) (lf 878300894658461736) (lf 581639) (lf 581639)) (node (lf 62126769446957) (lf 9150620998433449492552) (lf 62126769446957) (lf 62126769446957)) (node (lf 51132995510293) (lf 6174670890) (lf 51132995510293) (lf 51132995510293)) (lf 16712114357)) (node (node (lf 7822230220957885309060) (lf 1116994971498381370) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120639541) (lf 1112497972765573188) (lf 8120639541) (lf 8120639541)) (lf 6913040483) (lf 14167680482238421467248)) (node (node (lf 1581209) (lf 1117019164512288870) (lf 1581209) (lf 1581209)) (node (lf 139100905906333) (lf 130852890460196) (lf 139100905906333) (lf 139100905906333)) (lf 66527500754985) (lf 3260741)) (node (node (lf 828759099802173604) (lf 1144001175227334686) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 57729259987013) (lf 15570305128) (lf 57729259987013) (lf 57729259987013)) (lf 69826572574827) (lf 3473785))) (node (node (node (lf 352267) (lf 1144021519011135528) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 1466487) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 1044931877553274928) (lf 14430036119) (lf 14430036119)) (lf 113643749955258445950943288)) (node (node (lf 1261038683667218452) (lf 107215269527616) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 33539064422427) (lf 96766553096206) (lf 33539064422427) (lf 33539064422427)) (lf 107598382910851810972958756) (lf 3326217)) (node (node (lf 88255274414891845003001860) (lf 1144050657881211000) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325087) (lf 11811815472) (lf 12819325087) (lf 12819325087)) (lf 136904835915977) (lf 3244369)) (node (node (lf 26941055131685) (lf 9150620980841263448104) (lf 26941055131685) (lf 26941055131685)) (node (lf 876621) (lf 78073916260366) (lf 876621) (lf 876621)) (lf 62129856946281) (lf 878304192119652376)))) (node (node (node (node (lf 1138821) (lf 864776899690758172) (lf 1138821) (lf 1138821)) (node (lf 25841409253391) (lf 1135001672419770412) (lf 25841409253391) (lf 25841409253391)) (node (lf 7315529805) (lf 8781541973183208931348) (lf 7315529805) (lf 7315529805)) (lf 958563)) (node (node (lf 10403094675) (lf 107214061568046) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460773) (lf 1466448) (lf 134702859460773) (lf 134702859460773)) (node (lf 2039961) (lf 1071964470836330564) (lf 2039961) (lf 2039961)) (lf 70926889492541)) (node (node (lf 8043618171440365453450) (lf 963886877818667092) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 9932881940) (lf 33539064438813) (lf 33539064438813)) (lf 9003074085041039229092) (lf 3326245)) (node (node (lf 8412526040113556504708) (lf 9371720694350722990108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 127556503011396) (lf 1728707) (lf 1728707)) (lf 15906726115) (lf 3375461))) (node (node (node (lf 172037) (lf 878296495940796446) (lf 172037) (lf 172037)) (node (lf 1450033) (lf 900825486107148352) (lf 1450033) (lf 1450033)) (node (lf 12396716465226540220488) (lf 7231970443788607258660) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 2007157)) (node (node (lf 46732801187861) (lf 98965375549492) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466519) (lf 98416223453204) (lf 1466519) (lf 1466519)) (node (lf 68725718556749) (lf 6308986960) (lf 68725718556749) (lf 68725718556749)) (lf 140204511772862)) (node (node (lf 12819095707) (lf 1135024766928781398) (lf 12819095707) (lf 12819095707)) (node (lf 139101174472891) (lf 130852219371546) (lf 139101174472891) (lf 139101174472891)) (lf 9076843046387410583718) (lf 3408183)) (node (node (lf 57727649128485) (lf 9371846795140289593372) (lf 57727649128485) (lf 57727649128485)) (node (lf 47834058006599) (lf 1048656) (lf 47834058006599) (lf 47834058006599)) (lf 139104127590605) (lf 3285391))) (node (node (node (lf 13355835527) (lf 900812293779554344) (lf 13355835527) (lf 13355835527)) (node (lf 7583834161) (lf 1144030862041284692) (lf 7583834161) (lf 7583834161)) (node (lf 14295916693) (lf 882802289357127728) (lf 14295916693) (lf 14295916693)) (lf 16443547861)) (node (node (lf 5838659603) (lf 1144021520219095098) (lf 5838659603) (lf 5838659603)) (node (lf 8120639529) (lf 1044942877702815812) (lf 8120639529) (lf 8120639529)) (lf 8634112179769926238370) (lf 3227907)) (node (node (lf 6644129827) (lf 136348770959472) (lf 6644129827) (lf 6644129827)) (node (lf 9298023808194401632412) (lf 13153894442) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 62129454227497) (lf 3211591)) (node (node (lf 1044936280432255142) (lf 7379535391378320605224) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7047028807) (lf 6936642382528994508814) (lf 7047028807) (lf 7047028807)) (lf 69826438291503) (lf 3416479))) (node (node (node (lf 3154370575) (lf 864785695783780396) (lf 3154370575) (lf 3154370575)) (node (lf 417811) (lf 16577052686) (lf 417811) (lf 417811)) (node (lf 16711868629) (lf 7305793462074738245692) (lf 16711868629) (lf 16711868629)) (lf 16712114361)) (node (node (lf 1253525) (lf 1144019867797536832) (lf 1253525) (lf 1253525)) (node (lf 105016045559963) (lf 9530114062) (lf 105016045559963) (lf 105016045559963)) (lf 128108474425541) (lf 3260687)) (node (node (lf 99517145063587) (lf 7379535382582227583000) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325151) (lf 129754184122416) (lf 17114325151) (lf 17114325151)) (lf 136904835899561) (lf 3490133)) (node (node (lf 59926403964965) (lf 6862999537914772619308) (lf 59926403964965) (lf 59926403964965)) (node (lf 876611) (lf 8781343814799604269076) (lf 876611) (lf 876611)) (lf 70926084202601) (lf 900827138058944536)))) (node (node (node (node (lf 1138823) (lf 954870333855924252) (lf 1138823) (lf 1138823)) (node (lf 97318524477583) (lf 9297996781644673400884) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480325) (lf 792718200034115610) (lf 15906480325) (lf 15906480325)) (lf 2007267)) (node (node (lf 14161240211) (lf 1135014320159031342) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 2023516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376104027) (lf 1044942872669569092) (lf 6376104027) (lf 6376104027)) (lf 139104664527037)) (node (node (lf 51129237069845) (lf 1035944475614822484) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738221977629) (lf 9933160468) (lf 35738221977629) (lf 35738221977629)) (lf 9003074085041038983332) (lf 3195179)) (node (node (lf 6912548903) (lf 7379508363183486566428) (lf 6912548903) (lf 6912548903)) (node (lf 97926090784102505085681668) (lf 13288210502) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1941613) (lf 3408231))) (node (node (node (lf 4630683653) (lf 107212987826206) (lf 4630683653) (lf 4630683653)) (node (lf 35737416622121) (lf 1144019866925006912) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 8781532974780047196196) (lf 14698586323) (lf 14698586323)) (lf 8389566549)) (node (node (lf 99516339626131) (lf 1135014320561684532) (lf 99516339626131) (lf 99516339626131)) (node (lf 1368215) (lf 1112496871106445348) (lf 1368215) (lf 1368215)) (node (lf 12839352759550854397980) (lf 1071986461069115472) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 70927023841345)) (node (node (lf 855771350710796430) (lf 125353654616164) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557138605) (lf 103365099356196) (lf 106115557138605) (lf 106115557138605)) (lf 62129454243941) (lf 3178813)) (node (node (lf 89464347826477860678582308) (lf 9150611967044938924060) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 98531217785703672605851654) (lf 15972810844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1135037413930598604) (lf 3482023))) (node (node (node (lf 4899151877) (lf 1035935127954047016) (lf 4899151877) (lf 4899151877)) (node (lf 106114751783081) (lf 1117018059967430756) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443416725) (lf 8781532981377116962864) (lf 16443416725) (lf 16443416725)) (lf 1040503)) (node (node (lf 10268893319) (lf 954870336271843392) (lf 10268893319) (lf 10268893319)) (node (lf 12416622745) (lf 108863664291910) (lf 12416622745) (lf 12416622745)) (lf 59930430971973) (lf 3326211)) (node (node (lf 1351717) (lf 139646433361931) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 770090) (lf 4362592315) (lf 4362592315)) (lf 66528037642313) (lf 3162443)) (node (node (lf 58827831877675) (lf 8486403086197690269736) (lf 58827831877675) (lf 58827831877675)) (node (lf 7047094345) (lf 6936669404126758780942) (lf 7047094345) (lf 7047094345)) (lf 110621361578709332299202606) (lf 3309953))) (node (node (node (lf 95668115988618) (lf 94567329038380) (lf 95668115988618) (lf 95668115988618)) (node (lf 1466515) (lf 12013830180) (lf 1466515) (lf 1466515)) (node (lf 1761433) (lf 882808889648119868) (lf 1761433) (lf 1761433)) (lf 17114833147)) (node (node (lf 32437673631771) (lf 954873085252239432) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261234) (lf 129751902421006) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 125909316706469) (lf 3408153)) (node (node (lf 99517413531813) (lf 8412471988117571960860) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575613) (lf 108864268189756) (lf 12953575613) (lf 12953575613)) (lf 1117020816129425576) (lf 3178845)) (node (node (lf 59927477755949) (lf 7084387488397454164012) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794253) (lf 7231970434992514236436) (lf 1794253) (lf 1794253)) (lf 70926084202545) (lf 83572212760600))))) (node (node (node (node (node (lf 286725) (lf 1135014318682636312) (lf 286725) (lf 286725)) (node (lf 130304812884133) (lf 7379562415175108132908) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925339) (lf 882786896999645204) (lf 1925339) (lf 1925339)) (lf 70926084186161)) (node (node (lf 663601) (lf 1144021519279570988) (lf 663601) (lf 663601)) (node (lf 93091568025198314593337364) (lf 12617932860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2040021) (lf 8560181070686570725444) (lf 2040021) (lf 2040021)) (lf 17114816731)) (node (node (lf 85232590957989897477251082) (lf 109958679560259) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738222026805) (lf 9932455956) (lf 35738222026805) (lf 35738222026805)) (lf 134705812644005) (lf 3293467)) (node (node (lf 125906229502117) (lf 6641602571436743295004) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953526449) (lf 129754989428796) (lf 12953526449) (lf 12953526449)) (lf 7449976939) (lf 3342685))) (node (node (node (lf 1335435) (lf 1116978478823964700) (lf 1335435) (lf 1335435)) (node (lf 131403384938639) (lf 9298023806540972556346) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989319) (lf 84670985928730) (lf 6375989319) (lf 6375989319)) (lf 2056419)) (node (node (lf 46730922074131) (lf 878307492533633076) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515699) (lf 15839158380) (lf 1515699) (lf 1515699)) (node (lf 6107586587) (lf 108857960038470) (lf 6107586587) (lf 6107586587)) (lf 139104597409980)) (node (node (lf 103914386186389) (lf 1135023667417153620) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570810925) (lf 107762474844186) (lf 68723570810925) (lf 68723570810925)) (lf 131407277777095) (lf 3440943)) (node (node (lf 15503515811) (lf 7379535384781250838556) (lf 15503515811) (lf 15503515811)) (node (lf 125907571875973) (lf 130855172161606) (lf 125907571875973) (lf 125907571875973)) (lf 110016824881924623630630988) (lf 3260781))) (node (node (node (lf 107763146588293) (lf 1144021518340046878) (lf 107763146588293) (lf 107763146588293)) (node (lf 35737416605737) (lf 1026930673720262728) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 1044942872669356074) (lf 1744981) (lf 1744981)) (lf 16980582645)) (node (node (lf 7822230220957885309074) (lf 878307492936286266) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543157) (lf 882808893070671932) (lf 4362543157) (lf 4362543157)) (lf 12913288357382577635406) (lf 70926889590849)) (node (node (lf 12953297049) (lf 1144039659006836836) (lf 12953297049) (lf 12953297049)) (node (lf 103915996946589) (lf 11006623780) (lf 103915996946589) (lf 103915996946589)) (lf 62129454243913) (lf 3178821)) (node (node (lf 128104984289445) (lf 1144000075715706908) (lf 128104984289445) (lf 128104984289445)) (node (lf 1035945575395639430) (lf 1048670) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1135037413527748780) (lf 3375481))) (node (node (node (lf 9740205152083657146372) (lf 1134999474403246120) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 105564995961004) (lf 1144050653250650224) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232641372183) (lf 96763332132912) (lf 52232641372183) (lf 52232641372183)) (lf 2023655)) (node (node (lf 14429642887) (lf 1035933476740448320) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 84671925010446) (lf 16711622825) (lf 16711622825)) (lf 59930162274341) (lf 3211529)) (node (node (lf 88253503491431971867082756) (lf 1135043458626453624) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 103365904662576) (lf 12953575583) (lf 12953575583)) (lf 136904835916005) (lf 3342667)) (node (node (lf 90068884532266470469812234) (lf 1026913081534218280) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 127556839325892) (lf 8560172033800502018062) (lf 127556839325892) (lf 127556839325892)) (lf 139654017663150) (lf 878294296514854936)))) (node (node (node (node (lf 548899) (lf 878300893853155356) (lf 548899) (lf 548899)) (node (lf 129754989961380) (lf 9150485875051465343020) (lf 129754989961380) (lf 129754989961380)) (node (lf 1679437) (lf 8781532965983954173972) (lf 1679437) (lf 1679437)) (lf 62129454063665)) (node (node (lf 5570256915) (lf 1035923581135798318) (lf 5570256915) (lf 5570256915)) (node (lf 101716973625493) (lf 13289021510) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711852185) (lf 107758448410692) (lf 16711852185) (lf 16711852185)) (lf 9372081034554964132026)) (node (node (lf 6862900449933387776138) (lf 1135017070347386952) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064504365) (lf 108861583835156) (lf 33539064504365) (lf 33539064504365)) (lf 130307497435301) (lf 3227941)) (node (node (lf 8412526040113757855906) (lf 7822194192156302082076) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 13153992772) (lf 581699) (lf 581699)) (lf 7181459499) (lf 3318163))) (node (node (node (lf 1597603) (lf 1144000076588236828) (lf 1597603) (lf 1597603)) (node (lf 1071953480082833550) (lf 9298059835337991585850) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6375989263) (lf 792723700545093668) (lf 6375989263) (lf 6375989263)) (lf 1859763)) (node (node (lf 46731190542357) (lf 1026927929504596020) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023609) (lf 1466496) (lf 2023609) (lf 2023609)) (node (lf 137453652033690) (lf 108860241739846) (lf 137453652033690) (lf 137453652033690)) (lf 140204578824383)) (node (node (lf 52228882915343) (lf 117660831318102) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899919622172) (lf 10335535130) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 131407143297191) (lf 3473717)) (node (node (lf 8486285992611741450374) (lf 9298023790048298139676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 15570108496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 110016824868412175078228012) (lf 3211631))) (node (node (node (lf 4764852231) (lf 878304193193394216) (lf 4764852231) (lf 4764852231)) (node (lf 7583703085) (lf 1117002666804641864) (lf 7583703085) (lf 7583703085)) (node (lf 12544308438262509879316) (lf 8590589994) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16980549861)) (node (node (lf 1237015) (lf 1116999922454822970) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 107764152664132) (lf 4362543145) (lf 4362543145)) (lf 15504023779) (lf 14167680482238421401664)) (node (node (lf 105563720745112) (lf 1135033563021803622) (lf 105563720745112) (lf 105563720745112)) (node (lf 7084401006900703232156) (lf 11006902308) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 57731273269289) (lf 3293509)) (node (node (lf 8560118009301034123428) (lf 6641602578033813061672) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4899528773) (lf 130857722298476) (lf 4899528773) (lf 4899528773)) (lf 69826572574823) (lf 3539321))) (node (node (node (lf 1171595) (lf 878297596391964716) (lf 1171595) (lf 1171595)) (node (lf 434227) (lf 9529876494) (lf 434227) (lf 434227)) (node (lf 118211661586583) (lf 8707908134668730171440) (lf 118211661586583) (lf 118211661586583)) (lf 13872528070710259515448)) (node (node (lf 10268893333) (lf 1116998270033264704) (lf 10268893333) (lf 10268893333)) (node (lf 34638576050203) (lf 103363622961166) (lf 34638576050203) (lf 34638576050203)) (lf 107598678058756990325784612) (lf 3162383)) (node (node (lf 88255274414894044026257412) (lf 1144052856904466556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325179) (lf 11811913776) (lf 17114325179) (lf 17114325179)) (lf 136904835915945) (lf 3260753)) (node (node (lf 33538393350187) (lf 1116985074618597416) (lf 33538393350187) (lf 33538393350187)) (node (lf 647235) (lf 6936669407425293664276) (lf 647235) (lf 647235)) (lf 70926084202605) (lf 864774700667502616)))) (node (node (node (node (lf 1204357) (lf 878307490923020316) (lf 1204357) (lf 1204357)) (node (lf 34637770743823) (lf 1144008871808729132) (lf 34637770743823) (lf 34637770743823)) (node (lf 6241755205) (lf 81370169344020) (lf 6241755205) (lf 6241755205)) (lf 111830139851395718072385586)) (node (node (lf 14161191059) (lf 1116988374428614702) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460757) (lf 974928) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711753881) (lf 107760730112068) (lf 16711753881) (lf 16711753881)) (lf 70926889361469)) (node (node (lf 8043618172539877081226) (lf 963886881576763476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860077) (lf 127553281785876) (lf 68723570860077) (lf 68723570860077)) (lf 8707908163813707907236) (lf 3375401)) (node (node (lf 8412526040113757855876) (lf 783712104586002460) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1859779) (lf 129755526299716) (lf 1859779) (lf 1859779)) (lf 16846266603) (lf 3391845))) (node (node (node (lf 303109) (lf 864777999202385950) (lf 303109) (lf 303109)) (node (lf 26941189365801) (lf 9371846814931498893376) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728595) (lf 7305793448880598712356) (lf 1728595) (lf 1728595)) (lf 8121131109)) (node (node (lf 83418980840616371656237074) (lf 107214464221236) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1564839) (lf 882803943590625306) (lf 1564839) (lf 1564839)) (node (lf 68725718556701) (lf 8590688336) (lf 68725718556701) (lf 68725718556701)) (lf 140204243271870)) (node (node (lf 10671546511) (lf 1144031962425442390) (lf 10671546511) (lf 10671546511)) (node (lf 103916399665309) (lf 10335813658) (lf 103916399665309) (lf 103916399665309)) (lf 9076870068535266164902) (lf 3424567)) (node (node (lf 3825541157) (lf 954848890426392604) (lf 3825541157) (lf 3825541157)) (node (lf 56630687899719) (lf 770140) (lf 56630687899719) (lf 56630687899719)) (lf 139104127590573) (lf 3309935))) (node (node (node (lf 13355901063) (lf 900827139132686376) (lf 13355901063) (lf 13355901063)) (node (lf 91882494649641645491191848) (lf 1144031961552912470) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 117112149942421) (lf 882802290162434096) (lf 117112149942421) (lf 117112149942421)) (lf 16443547829)) (node (node (lf 5838725143) (lf 900825487919087680) (lf 5838725143) (lf 5838725143)) (node (lf 8120639513) (lf 1112516664463523908) (lf 8120639513) (lf 8120639513)) (lf 1876069) (lf 3260675)) (node (node (lf 11208532131) (lf 136352529055856) (lf 11208532131) (lf 11208532131)) (node (lf 9298010295745849426076) (lf 13288128554) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66527500738633) (lf 3227975)) (node (node (lf 1044936280432255140) (lf 7379562412976084877352) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 57729796874309) (lf 7231790287708884205582) (lf 57729796874309) (lf 57729796874309)) (lf 110621361578709332567834702) (lf 3359103))) (node (node (node (lf 81605370723245044522893318) (lf 878307491996762156) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1482931) (lf 12013699092) (lf 1482931) (lf 1482931)) (node (lf 14430150809) (lf 882808887232200764) (lf 14430150809) (lf 14430150809)) (lf 16712016057)) (node (node (lf 12416393365) (lf 1144019866924638272) (lf 12416393365) (lf 12416393365)) (node (lf 138001394393243) (lf 9530212366) (lf 138001394393243) (lf 138001394393243)) (lf 128108474425509) (lf 3490067)) (node (node (lf 125905424130211) (lf 1116976278525575192) (lf 125905424130211) (lf 125905424130211)) (node (lf 1581121) (lf 130853695766576) (lf 1581121) (lf 1581121)) (lf 128108474212521) (lf 3359063)) (node (node (lf 59927477723179) (lf 7084360466799689891884) (lf 59927477723179) (lf 59927477723179)) (node (lf 876635) (lf 7231862348601457147924) (lf 876635) (lf 876635)) (lf 62129856913489) (lf 963853892469833752)))) (node (node (node (node (lf 1204359) (lf 963856091493089308) (lf 1204359) (lf 1204359)) (node (lf 131403519221927) (lf 9298023803242437673012) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465223) (lf 846761396367867930) (lf 5436465223) (lf 5436465223)) (lf 2007251)) (node (node (lf 7748434236364146507923) (lf 1144009972192886830) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 1466462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8255152219) (lf 8707908145663846449220) (lf 8255152219) (lf 8255152219)) (lf 139105000128748)) (node (node (lf 51131384569883) (lf 116557561593940) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311925) (lf 90170288537626) (lf 68723839311925) (lf 68723839311925)) (lf 1892455) (lf 3244331)) (node (node (lf 6912598055) (lf 810733702350274588) (lf 6912598055) (lf 6912598055)) (node (lf 97926681079912863791333380) (lf 13288308806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68727060930661) (lf 3309929))) (node (node (node (lf 4630814725) (lf 1116979578335592478) (lf 4630814725) (lf 4630814725)) (node (lf 62125695688745) (lf 9298276011418640646208) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698602707) (lf 90166128148516) (lf 14698602707) (lf 14698602707)) (lf 8389566517)) (node (node (lf 99516339658901) (lf 1144013270727770164) (lf 99516339658901) (lf 99516339658901)) (node (lf 2023591) (lf 135800692932644) (lf 2023591) (lf 2023591)) (lf 12839492372788972978204) (lf 70927023808625)) (node (node (lf 12953313437) (lf 125357412712548) (lf 12953313437) (lf 12953313437)) (node (lf 106115557138589) (lf 107763145932836) (lf 106115557138589) (lf 106115557138589)) (lf 66527500755045) (lf 3326269)) (node (node (lf 97318121824421) (lf 1035913683719208988) (lf 97318121824421) (lf 97318121824421)) (node (lf 127007083520135) (lf 1048668) (lf 127007083520135) (lf 127007083520135)) (lf 1135037413930598572) (lf 3359091))) (node (node (node (lf 335897) (lf 92368305782824) (lf 335897) (lf 335897)) (node (lf 106114751766697) (lf 1144039658134306916) (lf 106114751766697) (lf 106114751766697)) (node (lf 134704470204565) (lf 882802292578353200) (lf 134704470204565) (lf 134704470204565)) (lf 974951)) (node (node (lf 10671546515) (lf 963875882702389312) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 12013240400) (lf 16711622837) (lf 16711622837)) (lf 59930430971941) (lf 3416479)) (node (node (lf 29140078370853) (lf 139647305891952) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 15570108458) (lf 4362592287) (lf 4362592287)) (lf 66528037642281) (lf 3195211)) (node (node (lf 32438747488291) (lf 900812291967615016) (lf 32438747488291) (lf 32438747488291)) (node (lf 13490512069) (lf 7231817309306648477710) (lf 13490512069) (lf 13490512069)) (lf 131407411994799) (lf 109964249595915))) (node (node (node (lf 783713206178758790) (lf 107213927350316) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482805) (lf 1466410) (lf 1482805) (lf 1482805)) (node (lf 16711868617) (lf 891816086621175868) (lf 16711868617) (lf 16711868617)) (lf 16980599019)) (node (node (lf 32437539397651) (lf 1026930679290298440) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227824150620029082) (lf 130851414065166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 134706081112293) (lf 3162395)) (node (node (lf 95119098552453) (lf 8486258964412544385052) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575601) (lf 12617121852) (lf 12953575601) (lf 12953575601)) (lf 1049465172316979368) (lf 3195229)) (node (node (lf 59927477723173) (lf 7379535393577343860780) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925325) (lf 7305757411287486660628) (lf 1925325) (lf 1925325)) (lf 70926084186217) (lf 107212585173016))))) (node (node (node (node (node (lf 548871) (lf 1143997877564981272) (lf 548871) (lf 548871)) (node (lf 103365905588388) (lf 864785693971841068) (lf 103365905588388) (lf 103365905588388)) (node (lf 1794187) (lf 882786897133862932) (lf 1794187) (lf 1794187)) (lf 62129722499121)) (node (node (lf 1204243) (lf 864786795295408174) (lf 1204243) (lf 1204243)) (node (lf 93091568007182266614972436) (lf 16577429564) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1745049) (lf 8707755023276515573828) (lf 1745049) (lf 1745049)) (lf 17114816699)) (node (node (lf 85232590957988797898440714) (lf 109964249923656) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222026797) (lf 96766955749396) (lf 35738222026797) (lf 35738222026797)) (lf 128108474179749) (lf 3326235)) (node (node (lf 125905692565637) (lf 6862963500321660567580) (lf 125905692565637) (lf 125905692565637)) (node (lf 869299194305118384) (lf 130854501072956) (lf 869299194305118384) (lf 869299194305118384)) (lf 7315742763) (lf 3162463))) (node (node (node (lf 1597579) (lf 1116999920441557020) (lf 1597579) (lf 1597579)) (node (lf 131404458745999) (lf 8486403096093294919738) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731143) (lf 90165322530852) (lf 7449731143) (lf 7449731143)) (lf 2056403)) (node (node (lf 29139004465171) (lf 900818890849321012) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564857) (lf 16577822828) (lf 1564857) (lf 1564857)) (node (lf 8255135771) (lf 1044943972181082182) (lf 8255135771) (lf 8255135771)) (lf 2089087)) (node (node (lf 12684861589) (lf 1144030862913814612) (lf 12684861589) (lf 12684861589)) (node (lf 68723570810909) (lf 108861986488346) (lf 68723570810909) (lf 68723570810909)) (lf 131407277777063) (lf 3309873)) (node (node (lf 11745419399) (lf 7822257242551085383708) (lf 11745419399) (lf 11745419399)) (node (lf 8412670172896167502018) (lf 13288603718) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 110016824881924623630630956) (lf 3309933))) (node (node (node (lf 1105927) (lf 774711497837576203) (lf 1105927) (lf 1105927)) (node (lf 3288703017) (lf 9150611991234194735176) (lf 3288703017) (lf 3288703017)) (node (lf 51132995625029) (lf 1062957271447273514) (lf 51132995625029) (lf 51132995625029)) (lf 16712114405)) (node (node (lf 7822230218758660702340) (lf 102263910432826) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825639465) (lf 1112496872717058108) (lf 3825639465) (lf 3825639465)) (lf 12913148743045081579550) (lf 70926889525313)) (node (node (lf 1286297) (lf 1144039662764933220) (lf 1286297) (lf 1286297)) (node (lf 139100905971885) (lf 127554355527716) (lf 139100905971885) (lf 139100905971885)) (lf 62129454243881) (lf 3195205)) (node (node (lf 128105521160357) (lf 9298275991627431346204) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 129757942218856) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 3408249))) (node (node (node (lf 122891) (lf 1135014319756378152) (lf 122891) (lf 122891)) (node (lf 105564995961000) (lf 1144052852273938544) (lf 105564995961000) (lf 105564995961000)) (node (lf 12618104419007622332438) (lf 1044931877553176624) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2023639)) (node (node (lf 7895918115861830975622) (lf 1035935129564659776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9150449853405299277976) (lf 90169483231246) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 64328208785445) (lf 3227913)) (node (node (lf 88255274414894044227608610) (lf 1144050654123114616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114341567) (lf 107763951239216) (lf 17114341567) (lf 17114341567)) (lf 128108608659657) (lf 3178833)) (node (node (lf 90068884532267569981440010) (lf 9150611973642008690728) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 647245) (lf 891790796914212878) (lf 647245) (lf 647245)) (lf 139654017630382) (lf 878296495538143256)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755301926486044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 9371846803936382615596) (lf 1433647) (lf 1433647)) (node (lf 5436448837) (lf 891794095449096212) (lf 5436448837) (lf 5436448837)) (lf 70926083956785)) (node (node (lf 82814444134824463330082835) (lf 1035935128356700206) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025317) (lf 16577511494) (lf 134702591025317) (lf 134702591025317)) (node (lf 2040009) (lf 1044942872669454404) (lf 2040009) (lf 2040009)) (lf 2072701)) (node (node (lf 8043492070650799079562) (lf 1144024265844047944) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504349) (lf 9932767252) (lf 33539064504349) (lf 33539064504349)) (lf 134705543946405) (lf 3260709)) (node (node (lf 8412490009117514285188) (lf 774704905331245084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 13154091076) (lf 1614019) (lf 1614019)) (lf 8255266859) (lf 3342687))) (node (node (node (lf 7158066364012550996100) (lf 1144021518205829148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176731410574) (lf 9371846811632964010042) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449731087) (lf 8707655926492527198244) (lf 7449731087) (lf 7449731087)) (lf 1728691)) (node (node (lf 46732801155093) (lf 1035926879670681652) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564851) (lf 2023552) (lf 1564851) (lf 1564851)) (node (lf 68725718605909) (lf 1071965570348056646) (lf 68725718605909) (lf 68725718605909)) (lf 140204511772910)) (node (node (lf 10671579287) (lf 1117010364661170262) (lf 10671579287) (lf 10671579287)) (node (lf 106115557187765) (lf 127553684439066) (lf 106115557187765) (lf 106115557187765)) (lf 9076870068535266394310) (lf 3506485)) (node (node (lf 1384489) (lf 900805694897848348) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 15838576720) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 110016824881924623227781164) (lf 3244399))) (node (node (node (lf 10134610055) (lf 864783496760524840) (lf 10134610055) (lf 10134610055)) (node (lf 4362477609) (lf 1135017065582559304) (lf 4362477609) (lf 4362477609)) (node (lf 12544308434414017740820) (lf 7231970450385677025328) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16980549845)) (node (node (lf 2080579607) (lf 1135014320964337722) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 135802840023108) (lf 4362543129) (lf 4362543129)) (lf 15772475619) (lf 3162371)) (node (node (lf 2885984291) (lf 1144040758518464614) (lf 2885984291) (lf 2885984291)) (node (lf 9298023808194401697964) (lf 11811553322) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 66528037642341) (lf 3342661)) (node (node (lf 1044931881915957412) (lf 6862963506918730334248) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729796874311) (lf 15838740588) (lf 57729796874311) (lf 57729796874311)) (lf 62129856897071) (lf 3187075))) (node (node (node (lf 1269899) (lf 878300894926897196) (lf 1269899) (lf 1269899)) (node (lf 483379) (lf 12013649934) (lf 483379) (lf 483379)) (node (lf 1108003719927611542) (lf 8781695110963702595632) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 13872496543863466164280)) (node (node (lf 1253527) (lf 1116999922857476160) (lf 1253527) (lf 1253527)) (node (lf 67623924883483) (lf 107761669537806) (lf 67623924883483) (lf 67623924883483)) (lf 107598678076773038304034852) (lf 3211535)) (node (node (lf 88255274414894044227608580) (lf 6346382606463792283672) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819226783) (lf 11811930160) (lf 12819226783) (lf 12819226783)) (lf 128108608430249) (lf 3293521)) (node (node (lf 59926672416811) (lf 1134999473396514856) (lf 59926672416811) (lf 59926672416811)) (node (lf 745551) (lf 7231817312605183361044) (lf 745551) (lf 745551)) (lf 62129856946257) (lf 878307490654584856)))) (node (node (node (node (lf 1335429) (lf 900805692213133323) (lf 1335429) (lf 1335429)) (node (lf 61026049810447) (lf 7084387492795500675124) (lf 61026049810447) (lf 61026049810447)) (node (lf 7315497029) (lf 81372451045396) (lf 7315497029) (lf 7315497029)) (lf 2023669)) (node (node (lf 10403111059) (lf 1116999921649516590) (lf 10403111059) (lf 10403111059)) (node (lf 134702322458773) (lf 2023504) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117010369560772760) (lf 1044942872669552708) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 68726792364093)) (node (node (lf 1286173) (lf 1026937272601968724) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 129752305074196) (lf 68723570860061) (lf 68723570860061)) (lf 9003056068993060733092) (lf 3457321)) (node (node (lf 1368103) (lf 6862999529118679597084) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 130855037943876) (lf 1613893) (lf 1613893)) (lf 16040943843) (lf 3457381))) (node (node (node (lf 565253) (lf 878307491057238046) (lf 565253) (lf 565253)) (node (lf 35737416622125) (lf 1116998268758130752) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 882795693092667428) (lf 5839167571) (lf 5839167571)) (lf 8121131093)) (node (node (lf 83418980840616371454885892) (lf 1116991672963498036) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564823) (lf 98416626106394) (lf 1564823) (lf 1564823)) (node (lf 68725718491165) (lf 130849266450512) (lf 68725718491165) (lf 68725718491165)) (lf 70927023841401)) (node (node (lf 12819095695) (lf 1035953267949748324) (lf 12819095695) (lf 12819095695)) (node (lf 139100906021045) (lf 11006197796) (lf 139100906021045) (lf 139100906021045)) (lf 9076870067985174806694) (lf 3506487)) (node (node (lf 7046766629) (lf 9298113862040845713436) (lf 7046766629) (lf 7046766629)) (node (lf 47833655336967) (lf 15570108508) (lf 47833655336967) (lf 47833655336967)) (lf 130307497500845) (lf 3342703))) (node (node (node (lf 13356032135) (lf 954870334661230632) (lf 13356032135) (lf 13356032135)) (node (lf 97318524526761) (lf 1035953266137808996) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443416773) (lf 8560172052492199690288) (lf 16443416773) (lf 16443416773)) (lf 16443416757)) (node (node (lf 10268893331) (lf 900827140743299136) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 1062957276212330564) (lf 12953526453) (lf 12953526453)) (lf 57731139264549) (lf 3293443)) (node (node (lf 15235063971) (lf 138546787516483) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808193998979228) (lf 655402) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 66527500738601) (lf 3293511)) (node (node (lf 32438747504683) (lf 864783494948585512) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436416069) (lf 8781316789903305113614) (lf 5436416069) (lf 5436416069)) (lf 110620845065368920025317422) (lf 3383707))) (node (node (node (lf 86871016292486) (lf 900827139401121836) (lf 86871016292486) (lf 86871016292486)) (node (lf 1532083) (lf 12013748250) (lf 1532083) (lf 1532083)) (node (lf 1761481) (lf 8560172059089269456956) (lf 1761481) (lf 1761481)) (lf 1121531563521933496)) (node (node (lf 1515673) (lf 1144021520621748288) (lf 1515673) (lf 1515673)) (node (lf 138001528610971) (lf 9530228750) (lf 138001528610971) (lf 138001528610971)) (lf 130307497681093) (lf 3227925)) (node (node (lf 125905692565667) (lf 1143997876692451352) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567473) (lf 11812208688) (lf 70922862567473) (lf 70922862567473)) (lf 136904835670185) (lf 3490135)) (node (node (lf 33538393350181) (lf 7379508371979579588652) (lf 33538393350181) (lf 33538393350181)) (node (lf 99740291233317385855844362) (lf 7231916391796985692180) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 62129856913457) (lf 1026904287253135384)))) (node (node (node (node (lf 1335431) (lf 1026906486276390940) (lf 1335431) (lf 1335431)) (node (lf 105015240155279) (lf 900818889037381684) (lf 105015240155279) (lf 105015240155279)) (node (lf 6376005711) (lf 8560172040397571784730) (lf 6376005711) (lf 6376005711)) (lf 2007219)) (node (node (lf 1220629) (lf 1144009971319988270) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 2023518) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241869851) (lf 8781695121958818873412) (lf 6241869851) (lf 6241869851)) (lf 1139548161054703804)) (node (node (lf 51131384569877) (lf 116561319690324) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221912093) (lf 10335109146) (lf 35738221912093) (lf 35738221912093)) (lf 61029942616135) (lf 3260715)) (node (node (lf 11745435815) (lf 9150395794262824747036) (lf 11745435815) (lf 11745435815)) (node (lf 97926681115943859833552900) (lf 13288325190) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 62129722662957) (lf 3178861))) (node (node (node (lf 11074183301) (lf 1116999920575774750) (lf 11074183301) (lf 11074183301)) (node (lf 4362477615) (lf 9372062987713613070400) (lf 4362477615) (lf 4362477615)) (node (lf 14430134419) (lf 96762392346666) (lf 14430134419) (lf 14430134419)) (lf 7852564565)) (node (node (lf 117110136348821) (lf 1144013269854871604) (lf 117110136348821) (lf 117110136348821)) (node (lf 2023575) (lf 16576938026) (lf 2023575) (lf 2023575)) (lf 105181121517887267174711324) (lf 70927023808577)) (node (node (lf 1302685) (lf 1117018061242564708) (lf 1302685) (lf 1302685)) (node (lf 139101174472885) (lf 108862657576996) (lf 139101174472885) (lf 139101174472885)) (lf 57731273498697) (lf 3350935)) (node (node (lf 128104447402149) (lf 9150620974244193681436) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575462789314) (lf 15570108510) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1067481769849749676) (lf 3391859))) (node (node (node (lf 598041) (lf 107213658914856) (lf 598041) (lf 598041)) (node (lf 864788446912544936) (lf 1117019159479058534) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1098995421161226388) (lf 891809488611885104) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 974935)) (node (node (lf 14429642899) (lf 963877535526600768) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 127555362160720) (lf 12953526441) (lf 12953526441)) (lf 64328477483045) (lf 3547567)) (node (node (lf 55528357437477) (lf 139646433361987) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341883) (lf 15838576682) (lf 8523341883) (lf 8523341883)) (lf 62129453998121) (lf 3244363)) (node (node (lf 90067113590792198824411146) (lf 9150485872852442087464) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595147973) (lf 6493992582353198022670) (lf 128106595147973) (lf 128106595147973)) (lf 140203773452463) (lf 878287699444989976))) (node (node (node (lf 401423) (lf 1116999921515298860) (lf 401423) (lf 401423)) (node (lf 33538930286629) (lf 2023466) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430052505) (lf 891820483728162884) (lf 14430052505) (lf 14430052505)) (lf 16980599003)) (node (node (lf 50031738707987) (lf 1035937878545055816) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126003273486450842) (lf 9530507278) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 130307766132933) (lf 3195163)) (node (node (lf 125905692598437) (lf 756690506821730332) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557171377) (lf 12617220156) (lf 106115557171377) (lf 106115557171377)) (lf 1117020816129196200) (lf 3244381)) (node (node (lf 103915728511141) (lf 837764096207568940) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679499) (lf 846758099175309332) (lf 1679499) (lf 1679499)) (lf 62129722695761) (lf 1116976279800709144))))) (node (node (node (node (node (lf 286739) (lf 1144021517937393688) (lf 286739) (lf 286739)) (node (lf 1062952877965025444) (lf 9298023798844391161900) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1925259) (lf 8560172037099036901396) (lf 1925259) (lf 1925259)) (lf 70926084153425)) (node (node (lf 1812111379) (lf 878307492130979886) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447589) (lf 13154803780) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711852233) (lf 8781541999571487998020) (lf 16711852233) (lf 16711852233)) (lf 16846250171)) (node (node (lf 85232590957989897410068490) (lf 1117002668079775816) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738222026781) (lf 103364025614356) (lf 35738222026781) (lf 35738222026781)) (lf 134706081079493) (lf 3178789)) (node (node (lf 125906229436549) (lf 7084324429206577840156) (lf 125906229436549) (lf 125906229436549)) (node (lf 1597507) (lf 12617515068) (lf 1597507) (lf 1597507)) (lf 8255299691) (lf 3211615))) (node (node (node (lf 1335443) (lf 1134992876326379548) (lf 1335443) (lf 1335443)) (node (lf 855780697969049742) (lf 900822187572265018) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302181903) (lf 7231916400593078714404) (lf 5302181903) (lf 5302181903)) (lf 2056371)) (node (node (lf 46731190509587) (lf 900827139937992756) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515687) (lf 15973376110) (lf 1515687) (lf 1515687)) (node (lf 14698569883) (lf 1062958370958999622) (lf 14698569883) (lf 14698569883)) (lf 70927023726687)) (node (node (lf 103364630364308) (lf 1144030866671910996) (lf 103364630364308) (lf 103364630364308)) (node (lf 68723570745373) (lf 10335420442) (lf 68723570745373) (lf 68723570745373)) (lf 131407143526599) (lf 3375413)) (node (node (lf 15503581351) (lf 9297996768450533867548) (lf 15503581351) (lf 15503581351)) (node (lf 7822338331541218279556) (lf 753744) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 110016382146554406048989228) (lf 3342701))) (node (node (node (lf 122887) (lf 878296496611885096) (lf 122887) (lf 122887)) (node (lf 4362477613) (lf 1035937872975020104) (lf 4362477613) (lf 4362477613)) (node (lf 64327672045637) (lf 1071964470836232234) (lf 64327672045637) (lf 64327672045637)) (lf 16712114389)) (node (node (lf 7822230220957683957892) (lf 107214866874426) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825639449) (lf 891820490371940420) (lf 3825639449) (lf 3825639449)) (lf 12913288357382577569822) (lf 70926621089857)) (node (node (lf 1581213) (lf 126456924340326) (lf 1581213) (lf 1581213)) (node (lf 139100905971869) (lf 129753378816036) (lf 139100905971869) (lf 139100905971869)) (lf 66527500755017) (lf 3227973)) (node (node (lf 128105521225897) (lf 9372080982320913285148) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535120453701) (lf 130857453863016) (lf 44535120453701) (lf 44535120453701)) (lf 62129856929895) (lf 3449251))) (node (node (node (lf 221195) (lf 1144006673658003496) (lf 221195) (lf 221195)) (node (lf 105564995944616) (lf 9372081032898448162936) (lf 105564995944616) (lf 105564995944616)) (node (lf 14430134471) (lf 1071953475720052784) (lf 14430134471) (lf 14430134471)) (lf 2039929)) (node (node (lf 1253401) (lf 105562445316160) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 9529802766) (lf 1531963) (lf 1531963)) (lf 107598678076773038304280644) (lf 3293449)) (node (node (lf 88255274378863047984037892) (lf 1144050653250650179) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 108863462883376) (lf 12819325103) (lf 12819325103)) (lf 128108608659625) (lf 3211601)) (node (node (lf 1417261) (lf 1035920280788975656) (lf 1417261) (lf 1417261)) (node (lf 630851) (lf 891790797853736974) (lf 630851) (lf 630851)) (lf 1144045712696983726) (lf 810731505138958360)))) (node (node (node (node (lf 1106053) (lf 878304192388087836) (lf 1106053) (lf 1106053)) (node (lf 61026184060971) (lf 1116987273641852972) (lf 61026184060971) (lf 61026184060971)) (node (lf 6241787981) (lf 891794096254402580) (lf 6241787981) (lf 6241787981)) (lf 111225344864161882050265136)) (node (node (lf 10134659219) (lf 95666840666158) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 655411) (lf 103915996881045) (lf 103915996881045)) (node (lf 1646745) (lf 1062957271447371844) (lf 1646745) (lf 1646745)) (lf 70926889492573)) (node (node (lf 8043618172539944263818) (lf 1144024269602144328) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860085) (lf 9932865556) (lf 68723570860085) (lf 68723570860085)) (lf 9003074085041039229124) (lf 3309861)) (node (node (lf 8412526037914533249156) (lf 9297933718055750565916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630403) (lf 13154107460) (lf 1630403) (lf 1630403)) (lf 16040960235) (lf 3514795))) (node (node (node (lf 1089541) (lf 878294296917508126) (lf 1089541) (lf 1089541)) (node (lf 1071961176664227982) (lf 1144016568390123578) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965257) (lf 8781442902787499622436) (lf 7583965257) (lf 7583965257)) (lf 9224480056518695862450)) (node (node (lf 46731190509573) (lf 98963563118603) (lf 46731190509573) (lf 46731190509573)) (node (lf 1466535) (lf 882803943187972116) (lf 1466535) (lf 1466535)) (node (lf 68725718605853) (lf 1071965570348073030) (lf 68725718605853) (lf 68725718605853)) (lf 1148555360443678910)) (node (node (lf 10671579279) (lf 1117010368419266646) (lf 10671579279) (lf 10671579279)) (node (lf 106115557187757) (lf 129752707727386) (lf 106115557187757) (lf 106115557187757)) (lf 9076870068535266394278) (lf 3359031)) (node (node (lf 3288670245) (lf 9298059818845317169180) (lf 3288670245) (lf 3288670245)) (node (lf 1630279) (lf 15972810832) (lf 1630279) (lf 1630279)) (lf 139104127639781) (lf 3260783))) (node (node (node (lf 11208351879) (lf 878307491728326696) (lf 11208351879) (lf 11208351879)) (node (lf 7583703081) (lf 1144024264971518024) (lf 7583703081) (lf 7583703081)) (node (lf 14295916741) (lf 7305793455477668479024) (lf 14295916741) (lf 14295916741)) (lf 16980549813)) (node (node (lf 5838675991) (lf 1144016569262653498) (lf 5838675991) (lf 5838675991)) (node (lf 8120705081) (lf 135802840137796) (lf 8120705081) (lf 8120705081)) (lf 15504007331) (lf 3195139)) (node (node (lf 2886000675) (lf 1144040762276560998) (lf 2886000675) (lf 2886000675)) (node (lf 9298023808194401697948) (lf 12616957994) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 62129454227529) (lf 3162439)) (node (node (lf 1044936279962468516) (lf 7379472340983537303592) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436416071) (lf 15972958318) (lf 5436416071) (lf 5436416071)) (lf 69826572574767) (lf 3219847))) (node (node (node (lf 1171471) (lf 878304193461829676) (lf 1171471) (lf 1171471)) (node (lf 417827) (lf 9530433550) (lf 417827) (lf 417827)) (node (lf 1761493) (lf 8781713125362212110384) (lf 1761493) (lf 1761493)) (lf 16712114409)) (node (node (lf 12416393365) (lf 1135014321366990912) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 108861181181966) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 130307766132963) (lf 3244303)) (node (node (lf 95119098552483) (lf 702645112269930520) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325167) (lf 127555160834096) (lf 17114325167) (lf 17114325167)) (lf 136904835899593) (lf 3391829)) (node (node (lf 33538124898341) (lf 1144006672785473576) (lf 33538124898341) (lf 33538124898341)) (node (lf 745539) (lf 693635711844433940) (lf 745539) (lf 745539)) (lf 62129856946225) (lf 900803497686532120)))) (node (node (node (node (lf 1597573) (lf 900805696709787676) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122137102) (lf 7379535397975390371892) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7315628109) (lf 1071938082557378580) (lf 7315628109) (lf 7315628109)) (lf 2056437)) (node (node (lf 14161207443) (lf 1135002771931029550) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 1466460) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1794139) (lf 1062957271447470148) (lf 1794139) (lf 1794139)) (lf 139105067180221)) (node (node (lf 33537051025429) (lf 1035944471856726100) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738221977645) (lf 130851816718356) (lf 35738221977645) (lf 35738221977645)) (lf 9003074083391570215076) (lf 3162411)) (node (node (lf 3154452519) (lf 7084360458003596869660) (lf 3154452519) (lf 3154452519)) (node (lf 55531042054213) (lf 13154385988) (lf 55531042054213) (lf 55531042054213)) (lf 16846282987) (lf 3359079))) (node (node (node (lf 2483200005) (lf 86870747643934) (lf 2483200005) (lf 2483200005)) (node (lf 3288719405) (lf 1135012667536048192) (lf 3288719405) (lf 3288719405)) (node (lf 14430150867) (lf 8707745998485074772004) (lf 14430150867) (lf 14430150867)) (lf 8121131061)) (node (node (lf 83418980840616371656237060) (lf 1116999922052169780) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 2023615) (lf 882803944261713956) (lf 2023615) (lf 2023615)) (node (lf 12839492372788973043788) (lf 1071984262045827152) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 70927023841393)) (node (node (lf 87421577519247) (lf 1035953271707844708) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021037) (lf 96768029491236) (lf 139100906021037) (lf 139100906021037)) (lf 1908841) (lf 3359035)) (node (node (lf 7046832169) (lf 1026906484464451612) (lf 7046832169) (lf 7046832169)) (node (lf 98530627489893313900199942) (lf 15838576732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 139104127393965) (lf 3375473))) (node (node (node (lf 204807) (lf 1026927928699289640) (lf 204807) (lf 204807)) (node (lf 106114751783085) (lf 9150621013826612281444) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295802005) (lf 8707746005082144538672) (lf 14295802005) (lf 14295802005)) (lf 991351)) (node (node (lf 10671562903) (lf 954868683447631936) (lf 10671562903) (lf 10671562903)) (node (lf 12416622761) (lf 1112519962998456388) (lf 12416622761) (lf 12416622761)) (lf 55531981545509) (lf 3318163)) (node (node (lf 1017911383462019235) (lf 138551552344176) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1564735) (lf 753706) (lf 1564735) (lf 1564735)) (lf 57731139051561) (lf 3342663)) (node (node (lf 32438613270563) (lf 8412616109902717845544) (lf 32438613270563) (lf 32438613270563)) (node (lf 7047028805) (lf 6493947546356924235790) (lf 7047028805) (lf 7047028805)) (lf 110621361578709332567638062) (lf 3277185))) (node (node (node (lf 95667109314694) (lf 1026927928967725100) (lf 95667109314694) (lf 95667109314694)) (node (lf 1466531) (lf 16577151002) (lf 1466531) (lf 1466531)) (node (lf 2040023) (lf 8781532987974186729532) (lf 2040023) (lf 2040023)) (lf 8523833403)) (node (node (lf 1269787) (lf 954873081494143048) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 127552879132686) (lf 855787295844221082) (lf 855787295844221082)) (lf 130307497681061) (lf 3277077)) (node (node (lf 125906229436579) (lf 7084306414808068325404) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806208975238779568176) (lf 107764756545596) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1117020816129425608) (lf 3539287)) (node (node (lf 59926672416805) (lf 9297969755648862617644) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679555) (lf 792714903646765076) (lf 1679555) (lf 1679555)) (lf 70926084202577) (lf 1035911486507892760)))) (node (node (node (node (lf 1597575) (lf 85771236016156) (lf 1597575) (lf 1597575)) (node (lf 131404458762415) (lf 9298059832039456702516) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449747535) (lf 84668570009626) (lf 7449747535) (lf 7449747535)) (lf 2056439)) (node (node (lf 15944596496403) (lf 1144021519413788718) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857884217955877012) (lf 15570722920) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8255168603) (lf 1044942874280263748) (lf 8255168603) (lf 8255168603)) (lf 139105000128700)) (node (node (lf 10537361557) (lf 1117009265149542484) (lf 10537361557) (lf 10537361557)) (node (lf 68723839311917) (lf 96767358402586) (lf 68723839311917) (lf 68723839311917)) (lf 108203214782563847118798886) (lf 3309867)) (node (node (lf 15503532199) (lf 9297969746852769595420) (lf 15503532199) (lf 15503532199)) (node (lf 117111747322053) (lf 127556637229126) (lf 117111747322053) (lf 117111747322053)) (lf 68727060930605) (lf 3195245))) (node (node (node (lf 13221666949) (lf 1135014319085289502) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446959) (lf 9372081002112122585152) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569875) (lf 96763331870762) (lf 14698569875) (lf 14698569875)) (lf 7852564533)) (node (node (lf 6641530511650192507012) (lf 1144021519816441908) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361316282518) (lf 882803945067020336) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 12839492372788570325020) (lf 70927023743041)) (node (node (lf 1302681) (lf 1117018065000661092) (lf 1302681) (lf 1302681)) (node (lf 106115557073053) (lf 11006509092) (lf 106115557073053) (lf 106115557073053)) (lf 57731273498665) (lf 3408193)) (node (node (lf 128104984289447) (lf 1116978477548830748) (lf 128104984289447) (lf 128104984289447)) (node (lf 963880284776317062) (lf 15838576734) (lf 963880284776317062) (lf 963880284776317062)) (lf 1135037413930401964) (lf 3506547))) (node (node (node (lf 598057) (lf 1116985075893731368) (lf 598057) (lf 598057)) (node (lf 864788446912544936) (lf 1144040757645934694) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1761367) (lf 8560181059691454447664) (lf 1761367) (lf 1761367)) (lf 2040055)) (node (node (lf 10671546503) (lf 1026926277485690944) (lf 10671546503) (lf 10671546503)) (node (lf 16711688377) (lf 135805524770924) (lf 16711688377) (lf 16711688377)) (lf 57731139018789) (lf 3383707)) (node (node (lf 55528894308389) (lf 139651063988336) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575611) (lf 15972810794) (lf 12953575611) (lf 12953575611)) (lf 66527500509225) (lf 3260747)) (node (node (lf 90068884478223274941366282) (lf 954855487496159272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638012103) (lf 7231970431693979353102) (lf 15638012103) (lf 15638012103)) (lf 139654017663206) (lf 878288798956634136))) (node (node (node (lf 663567) (lf 1135014320024813612) (lf 663567) (lf 663567)) (node (lf 33538661720085) (lf 12013928496) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711868569) (lf 891820484533469252) (lf 16711868569) (lf 16711868569)) (lf 16980598971)) (node (node (lf 85231410240267290920763402) (lf 109958679560203) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126004372998078618) (lf 84672327663636) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 130307766132901) (lf 3244315)) (node (node (lf 125906229469349) (lf 9150341751067296202780) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559225) (lf 12617236540) (lf 12953559225) (lf 12953559225)) (lf 1117020815994978472) (lf 3277149)) (node (node (lf 130304007577765) (lf 9150422824656682041388) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794243) (lf 8560136008302017871892) (lf 1794243) (lf 1794243)) (lf 62129722695729) (lf 1116999920173121560))))))
set_option maxRecDepth 524288 in
private def p25471 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x842028475088219e4330840707fa1ac46a38d348c7b197c42f423f842e101401280210d8e18f43308679109a30fc42f88c906b23074240848f08ea247c3fe892d08820b34067865d086a1ac469a82b306de224c6a5823f0c32193c29888b5075e0c0c3a084649a97198433c840707fa1ac469a82a51a8f0ab4159862f099619e434f8d470d3530763308c3f10be19e420383fd1a6a067c35882a5055a0dc441d8c1d1a931a7c34d8c991a8f16f41018d11039532660128019099634643178467077d307648383fd00da01ac01280110c9a192c48f83a7127a153c1cb8c1d17c604ac64c4d43869216f242fc2e310bd30fe61f85671a6930fe61f856d1a6b19e433084071a6930fe203840507fa01ac0128023004224342b58907187e148c4604c3f909a23241ac826d07fa004401283a90cf230fc30c861b0c6219343278cc5116a224c181823f1a86198435882b508d9350e161891f092a350c6a2c7290e7f1b6c39f83769a870b0c14180b1028a208a61fc93d0cf2101c1fe8c3f090a11bc3fe869f0d3624b416680cf060216f41a28349116a208c31f8d418152346e68d87e0987f24f433c8661080a0094010891f072e1ac4499836f0882224c23c823f123e101c1fe802100221a7c34d85bd068a08041a480c5116a2fd40588822926719e433086b111820ab4290862e921b19e42bb8643090611dc2208c3f0d3518f635f86c7042e101c1fe8025003200444b2865f05c6190c33a85750ad6124424184771a7a14dc1d4890d03a6177c4a68805124a24cc4a1865b099218f421a83b3019e0e5c2328c870ee617ac36f879109cd34fe0ce8259044d34f632f85710ce932e630686030bf232e269dc65f10bd34e607880be9a6b1ac44608d3186de178261fc66105c619d42b5857109a216f431782ad055e1abc2f08255044d3066327829c981b22ec058892492730474594484d86d634d23f0c26b05051cbe1e583d51819085e10b848f0fc2052407a80ed0e5e340c02f82651a262132460c6610cf21ab2442c8110d8e207a42dc06b10b62e9c438c07f15e5216e036806b02322b8c03f8b26842f085c3f0885b100a1aec3fc485b842e1f8402d885a90cf09cc19e82d50c9e0a6a42dc8670d76216a426c90d0d762402400c06d015620040938810900302ac0568938842f1f8440086790cc233e435886ad06ae0dac1b8836f0b8a34e439782170fd61b1c3fc472f909a1b1c42d4217819a0b4c32b806d0e5e192c34d85b304be21c436388c5111e21e413681970472075410b8c19025630fa438c8c1110a34c4438493990220d1c450472f8cae24e4363855b1182221446f826d032e1cba49cc657118a223c49c826d032e1554397c6330e5d34e641986c7106d1cbe150866d0e5e34de3ea87c28e2b1ee438a4d3580da34ce13a868505fd218e1c08d0290031f84400805b10c61b0442d480190021b043fc42f784ea0cbc17b4d31846607545a64d2f8c961a7a696c071042d0a7e139829e9a571c543dc87c89a5308142d9818e9a4f09cc16a829a9a4b345c3e24961904622d40368d25064a0c344b04d25904622d401080110ffa02fc0548b069a47193c34f47778c9e19e434f47418eee0ddc36ec6dd0e8134860368afe9a3f197c3228d19054e19d268ec65f0c920b6c33a4d1b8df203a23ddc6df0f76184a37ccd170df1346626585309a2f1f443944d1585520a94036806b027133fe34286b098371b7c39782a08f2f1f543cb485f8c8619d23f0ccff10be124424687e0910301b441588411136220446780f90622075460d4d0f8c4e0afa685c6790c5d33fe67f8d0f091a016c6854d138cc20dbc35886b30c4e086c15f4cff891e124467f4d118cf21a6c100869e98230ecc608496192c20bf44644d0f80b61ff2428c2750cc21a1431747e18fc22142686c3cf1711342e02f87ee9a1309cc14c429d84e60a72629cc570d1e314a3f0c05d0fc124a649483971221341e59b8b4d1a0b07c45b842ef84da0bba681c06b0f8f1f1c680c07f00fa2da267fc85f00be241a67ecae500fe2cfa116c6790d5d08ae11582b3045933ee0a981aa8def1ec437b46a3826204b4088827505f2187c15f429784e60a5a350c6a30c2e1a8217ec2750cfe0bf2530c27505ed146633181a3099e14ba289c5130c32146251aca3514c21ae45314cf986ca1ac267bc2e103a11e6e3a585610daf1b5c3cd47c795e2020c57447478f421cce3e087468e470b740e883c185660e1210bc21705421c8c3e3873283a70e3c1e041cd839a0a9c0e94cf580d601da679c1a7099614ba676c5ff19d9077e03481de99e31f3438b4cef8712105426c8035073533b620a84d90b4d33ae3d8877e99d30e24271839a99cf0e2420a84e300760e6a38fc6d70e3d33962c7840899c700ec1c4839b02d633863a5870f8f161c3a66fc58f0b791c663e7871899bb1bac3834ccd999a1c6266dc589041e077a66cc7d10f791d3e3e6874e99af16142d34cd586e2334e33c8cca99a307fc2de46eb8f9a1baa667c7cd0df533363e786ec8e171f043854ccb8cc21ac2664c663033e0afa17dc36b0d0a0bea663c173030200b2662c6610bba330e0d385349983330452e855113d1330629c853f13d532fe29c853d149532f60cf852e99770b0c1358161062e0a020dfc1c7037e0afa28fc4c90a3d05be0b7817b0059) (q (ReplayFast.packedGroup 6 0x12f23bdc7cf0ef5205e157862b0a5d204629185e08f371e6c1cd47018f621c02402c0f11003115c06047fd83fa09723fcc0f108ae024401f80c08fef16a43fac7d50f011fce13c827700591e963c587a50b511fbe29183dd03a51c963c587248fd704cc09a82be8fcf066428f47d58f161e923e9c04107551dbe330836b19fd1d8e17181d0817709cc05d82d905351d163b183f48e7f13043b3473786ca0e12372c7c10dc91cbe11381a70bbd1ca669b87d28db71f3c3cf46b18cbe0b8c33a44c18f9e1d1223cc74f0f390b363c287cd0ec90a6605687e085071f5439b423f82fe0d2a09fc19f0a61006610b840707fa08fc14188e70032120c326848112a21af44ad86790d3e1a6c09f83490b7a19e433086b11a6a0ab41598567193104fe24287f919aa20dc42688c50c9a19e434f869b0cc2101c1fe881f01f20a643588d21054a02a44588c19068a04fa14cc64d0cf21a6c34f8661090a101c1fe80210022114405f8273068a18bc2de84cb1a69006611f891b042e0a0c473806d00320a64093813d028a0c041a388370ff222c416680cd0c8202b468d42998032085c20383fd004200440a28125018a1a8413982d70c9e0a640bc813f82fe16f200cc23f103e246c10b828311ce01b442d84c10032231413a82fd066e19fc19a830110f20bfc458835706ce0b0c32087e1111e1ca411a873e803308fc42d82170506239c00c87f91a4203e441b8d1519aa256c35e89510cbe190c33a857500ba240200cc85b07fa01b401280190022123c23c813f074e0efc480883701f21cbc5f644c18042004407880c0850701b40108011028e207c141891b09820bf4462814902821fe406088370156219c07c88b1061a2faa260c91b028e207c010801106620cf446280c7116202c40368141106e03e457f428390c61204480846f003200941df84850ff219340a3881f080e0ff4036802100220bf434f86a1118a189431384c1017e22c422e80a9061a0ea427e8bfb17fa0f345ff423f842e101c1fe806b004a008400c8011047e051c14184830c9a1214240846f077e1b6c431869f0d42189431384c1017e1dbc3b9c3611a7d130616e84c1053205e42de476f80da0bf40a3864d07fa0094008886708ba25840a083a90d7616cc44046db8cc219e41b2869f0d3634fc11683410b7a17842b3819f1a310a0e11f82830867198433c8cf88507085c11f814700420044219863d0506219c0a480c0850700840088147018e1b7c203806b02920504141891f12c220ec1bc87e71a7e178a141c141029200840088147018e101c35d89250506303442086070c121f9c5fb82590bc510ce11f8147042e14dc219857109821b6c43189610d760a0a36fc8230d7620aa36dc149047d130632582dd04e60cf40bf8298886714dc10b823f028e10cc35d81490507249431a882b0cae01b401080110182201443382d3015622ec336826b0f8a1b6c394828306020c3417e88ce8867051c203806b0042004436f84c10bbe1fbc21980c110ce1dcc2ba84770fd61f9c48a892511ee1dbc48847eb880e177c0a3881d102e20ac3b7881a8fcf01b43f387f30fd62fbc2fb8bf08fd704ac3f547f3982e17dc60947e7815602c43f347eb80d62b823b9c02100220304036806b12ca247c41187fd0fee02ac5f88bd50256305a260c02507fa00441d6814700da01ac010856b0ada247c49e8823120e0e5c26080c10ffa02ac6028bed02562f4a260c96508f224b42608b8e8dbf1b7c2b587ea8dbf00941fe8011075a051c203806b0042177c21987ef0182219c3f9889b100a22ec4928943129a173405686df0ee51fce0a3802100221fbc060886700321fdc3b983c503a615dc23b87f30ede22a449a89150fea02b460847f380420044060802507fa0eb43f9881b122224a40558c0a8fef173c2e5888a8fdf124424785768ee7051c01080110182219c3b9848d0fd7050441d47738042004406088a511ee1fbc0568b168edf009400c845f07860ff400883ad028e00841e2857709220304433876f0766172c5d1476f911622b448b87f70b9e02b436fc397181510ce12c822a847f08fc10b840707fa009400c80110dbe10cc4198cd511e21aec47585750ad6120c23b857111a60efc1d388e30bbe235c46d88df0766172c1cb8c8688671b7c11f8217080e10141fe806b004a008c0108019002210cc47585750ad6120c23b857111a60efc1d388e311ae236c48688df076623c41cb84c1190110ce36f8537047e085c20383fd0cae1aec478867908661934242869f0d361fac18082d31a6a159c46f85bd0c660d141a4866d114220443e280a90db61ca43f0474189de18ba219c8d70866236c21a80250042101422086350cce195c29b8d351266159c2b6864f11be234c24a88a1072e0b2433687c50db61dbc22680b1028a2042219c6350cf2198432b853708ea11e446987eb0d62230469a82d3056a148c2b3866d08da237c3e28433072e1b6c3b7844d013a200236fc23f042e0ff40128021002218f447586570d7623c4330867919aa20cc3a086190c621934327864b11ae22841d688df0592153433687c30dbe1dcc3588d35056614c41d7885f11b611d423c88d30fd603141cb80ad180d217e069843508c91d0633c86610e820a9435847418cf2198420383fd0e821ac469a82ad056635223a0c481004a) (ReplayFast.packedGroup 6 0x336601c8cd897f708545fd4d6b8952129c6b4c4f50a0e18ba6b3c3db074d3596282818e99db16146764d6388521b4a46bc07511ae33d26b0c4410c5d088e1118225057d235e1b688d69abf083467a468782221a1c17c44f1874e0ea42788c3e9a9705dc016483b8b12077a27cc4191a95129602083f90952129c27c83ac8947109441d444b8946129422587710c2535760898d5b86d61a1417c4d59807e355e20c8457074d355600e818e9aa700f46844d51871e33926a7c443018d353602a82be9a97142c66842ed833a08a2175c2eb05da1cc26a4c5230af5351e2c98d3f8b2218ba69ec6551a1134de34684b6927b16240a6893c9a6b162439a4d2189a60e6a68fc38d0832102268cc9070bc1345601e80c0900300fc40048a9883222a2049c46701261102464c027031922a628588a88193232414d40c38192004c0614d05894e18ba67fc7cf044201dc09a81330fd606fc1c1826499f304bc4a14cf386ce1e3a677c58f0f9e088403b812f0bc2178c29886830c5212aa668c58f19a1201601f880499b3104c66c4cdb89be0e6a66cc44907313336020850b0759330e1b586850d5d1d0627d8740997f132c2974cbd8fd601d403c804d043a0afa65dc075009a0afa65ac457075932be050806299531a3425e4c0b8832302a64cc70107e932061c4804907961b643a6839898f307041334c7389421d1438281009897164c2c88c3f889e11543174c1d893212e260bc46901c9304e26f83d7073530461bd8153045d303627f85bc9817142c2de4c058c9a1a7a5ffc41909fa16f25fec6d90e990e760438119020105ae2718087082a0e240338585029a0fd43a287590e021c44399810102d602c41ce40db81b6037c0164bfb80e633340ef46518ca211725fbc4170d1e180c2d64bf1829a077a5f7c52307792fae3a1849d0da52f562c2814d17a71b643a2496587960e624b0c49912b725440ef44af882e12ba4a8c7210e8925361ef81d289e705542794943823e1f6249ec21503bd1a263448079043a0be249ac4990e8924ce0a9802c925b1274081492988a618ba3e0c03f0759143608f87c089f313e4286862e924b11241ce44af8db61cd425785a891b700f446d491f8f66175248bcccf093a245c080491b999e1274082891780121b4a42dc49d109b021c082483b8a3a0ee23f3c5d50f661d523ecc09102191f5e1108cf48fa303ac07782be89e713cc29084d08f9f088403c47cd80a201ea3e0c09101811efe29181d28f7b01443f747b980a201d2351c06d0d451e6e1c4879a8f63196c3f347a983d234120eec06903b9078e03481e28a3f196c28f439987120e620f2c06903c9078603481e08d5301a466d439d87120e721cdc389073519ae32b866a8cd3195c334466d8cae19b2232c65d08c9196632c86a8820f019c08340ff80ce03fa082c0670209040e033810287730e2c1dc47958a7632fa080c06702010a061358280850b09ac142407380ca01ca1dbc38b076d1e3e13a883a8e7b216c20d884c8db31cf436c473b8e7a1cea390c73d0e411c4639e87108e0b1cf438247358f9e1cd2367c7cf0d9d1c263e78708811b1e3c04647758f1e1dd23b8c78f0ee11e4e3dc87948f171f443de47858fa21e4a3b0c78b0fb11d7e3d887d68da31f0436847538f821d4a369c7cd0da51b363e686cc8ebb1f343d4475b8f9a1e12309c7bf0c250fd63af83f48eb31d741fa47358eb60fd2379c76107e91b4e3ac83f485431cd4150408d8de60232006c6d300191b3e367800c8db31b6400646d58daa0032368c6d100191b36366800c922b0e241eb84d9006a22ee20a88ba827f198c09f422d8cc208b2488c2e31a791f4e1c687d2921b158c68f49078cc63462480c66119f123de3318cf2821f01b4087410b80da042a088c06d0221044e036811291e30f5c67743c3871e0f0a1dec38f077901ee035807a8d5b198435642ff84ea0bfa357c6610d5d0436036810c88830e4422046758cbe19d21d3c38d074d1ace33086b2813709e404d429b84e60a6a298c6630a6123ae3318cc28a6b198c29a452d8cc614b2473c63f1975205e3318cbc8a5f198c29745338cc614ca1dfc38f077d13461c984d0874b0e341d243ad871a0eb21d5c38d07550ea61c683a882af09dc0ab407580d601d2236c66508d91886310881691c7175c26388df8f5e1e263d88788835714ac0d548db857e03bc14580be91af086415f47b38f161eca280c4f10a0218ba469c6a70bad233e11085e0919300f40c648c58b06175a45dc39b116b1d1c2d346e98e7a1ba2458c07f16f51cc6150861319b21cc20c9c1c5057d062e0c98015031501de035804f044601da42dc85b0846109465a46fd8f9e1bf2456c57f0afa132c29a48a9871a01041d443eb98e61a3c63c42fb84ea0bea1f2c03907da0fac1f28449097a0e643bfc77f0f621d22452c683199521e634a85a88e2f21e438b4239908e21cc11c886a85f309d417c48a184f60312419c8330836108c5d447bd8f7a184a44dcc2305d2312a449c01d0319223e1748b54911712e4440c77b0ecd1e7e3cf87cf0ecd1bd63e086f48df71bec43cc7cd0e85218e2cb85950c5d01e6035807890bf063c14582be90b7213465484291945213620f841d195d21060148408907719fc17c4837872618ba419c083173120ae1b78228903b33c43ce481b8886))) (q (ReplayFast.packedGroup 6 0xba42c4891a9103220425d4e13844236a2450c8a10861384632480ba9c1f08746d04e0d88521a9c24c88e29127003c4494e0b803a14640e94e09884a37ba3f3c4250fce37ba703c5d50f6b1c843da43f1899614b21f7c0e702950cae349832a80130fbc00483f11c060ba43818e058e3e078a701c2e902360412700c095025a04326ffc28f031135ee2c48d7a9bfb142427b862e91c701d467a8129041a238a6fdc13d0f7124a61fc89289bf3107c2068cd90e7e368a6fbc52703a5210603684a905e621026c1c5851b0537d6148862e9be7019c2c281f305d20fd437987010e3e04140038db89be3333c678810303ba04a46574dbd806a0f546de4def80920ee26f6c3991bd71dfc25b4de989fe16ea63cc12f0f710df61be8c7881d30b1c074466b859219aa6a6c0531a99354e06180910c920b6c6a980c09bcf0dc40894d7b8d4e174a6aac1b91a5734ac3364d25871e1022503c051077d1e1633687850f892106420811093e7003c6aa49f19a4a0a121b4c111021a0da417c49e9804e063a4eec64d0d350c7618e8321062228524c3c9f1060e260c1818986860f27c4183830d13e527664f489dd0a822762500c1ff1b4927de20a840d175927c64c289f1063227e22d6c5ad140e27dc1818a008b5b16b44fc830f13e516b6184831b13e104e60348d7a81b3035c09c40d581b2035401645a58b4a0fa42d64c7d87b231f26f2c70f02c5378e5c5808115d937861cd8ce199c205b26efc0dd005937765b88af901022eb26edcb4509c62f126ecc04b084e01ca63ec3d707a231f26e8c325061a28aa4ebcdd113ad19a631b8668937715244dd49e98ab61514524455d8a8615642ae89e89baf198c33085de9bab00f405f4dd3811e02fa6c3c03d018603041398d869ba337446e9855d0a9e27926e9cdd113d6155c52c4dd18ab2157c2a989e293af275c6e88a430aaa292a6e8c5510ab629124ebc9db13ba15344eb4dcf8b06107c3694dcd893a12ea6e5c499083a1cd26b9c0691ae5372602583b898f7044463d810c9b8f1a9c2634dc585c2073a6e1c38104c50ede02583b6897b216c05a830f09790e7624e839c8f071dfc25e473b8e761e0a6e0c3990efe12e26dfc12f00e936f620683989b770a2405f4db98b0a078a2e1c049076d16ee2dd83fb0b8536de0d3852e834300b43f981a1057d36d633d867d0811355e01f83db1aad36ce007801d032136c61128daf826a01e26d6c499081e1bca6d5c6790d3532ce31b866c97d332cc03f8be89b53014467a4da7819a03a605680e8859b107421882cd098536962c785be950b126425d46d78a3a15862b086d70ea90e8e5bd83a3072a2a141f14da38bee10c2395c79d0b511c5638a872a9adb35b43ec4c7b86d21e3a542cb6318f62de42068389078a01fc5758a8515062d3c5be80691b4e10c43b38da51a6a368a6d3ca83150a33fc5c285f7170d369624c8b7e9b4733fc5c24929880616f222dc45b1251368607a80ed057d367e1fa8ceb096d367632f85789a7f170c2de867b1a7d366e0e18cef83fe099a674c4fd19bd0e8e1d183e116ed32be10680789673053436748a18da61d923abc087093a2f52388c1f1082217f42c284db0b4e3664257c7110f4d0e8e1f183c516f612bc007802f007e01041d18b63160e2d3c59c814d170206d40348b7900920e2c450807f15d61f5c3ab48a19702079c0f88b8319be2e142f98ce8895f2e041f18caf08ae0eb426984af078a2d8c5a78b8300d2142c59c814d036a00cc5bc80490716115c5bd80f111421d442518cee91431c243678169010a2282657ccaf1701365e3c781129a33142c0ff83ad189616f2657cb7b095e0f8c1e28d1916c62c1c5a78b83195e17cc677cb8500fe33bc5754caf96f20124018806907162dec6cb81ff167205340da807f15d633bc3abcb8509461d443ab87090d9e1ba4657816299df01ac6774d99829a059a677c58f19de347a68cc4af078a2dec0f38b631706365c2f98b8500fe34645754d9796f633a6674840f16f933a65bc8049083601fc5758d1919d136563a987689a33163c11080771a3216f26c6c7d7009e3642257c3e3078a2dec2578457075a134c22b8b81082217f46c68b79169e106c2c285a71b1f1f543b684309b1b10440f38a8516c62a0c5bc8b4f01e20e2c20d804900d216140f88b3900fe2bac6c6804f003636440608b85023e128c5be8b210ea222c624e8734895f2e046c78b7b169e01a42c28d9511622c1c5bd8c7b0bfa01142088b6315d62de41c584310ece1d943a784a3170a1f3c2578129025e2dfc5908c73810e31ca63dc41b083a31ea6cac4110bfa2d3c02281e700fe07c45428b6315062bac5bc8b39009e106c6c88ce89b271da42184d918f9e08843f58383038209726c7cd8f16f512be5bc8b7d071612ba6c7cb8100fe36362fe841116c62bac5bc87d708360124674cb8509461d3c3b284308e2f00ec38b841519d1362e37684c107311a1e34384089b13163c2f14d87811e0afa6c2c91f0de5326664c81049b0717fc48a4d8188ae0f841d34d7f99c2059a6bec02d01720642676c1ed19d934d62128d349af716140f685a71af31f543794d778b0a1b4a3acc7530eb135d623483be9ae7161439a4d6788ae359a6b8c58503da077a334c2c90cd122ee26c88ba9adf1c5c1cd47bf87be1efa6b6c3690221) (q (ReplayFast.packedGroup 6 0x39746c287430a3623c44a68baa827327647168ecd175a2da44ec8db1152a2a4403b8cbb13ee2e64083801d027208345aa81ed1762180c6b88e8b09a62cfc0e2814e82733b345cc89f7175a2da45d48423006a0e2403c812f164e054459f84e302722d520a8cecd00f204bc5938b9913ee2eb45b48107003a2ea42118db1152a2a4403b8cbb13b200d40e28bad13ee0e245aa85851cba1d0c1cd84d3029f063c104818c820f36c454a8a9100ee32ec1608035151e2a4c1c4807519ea2ea45aa8129025e083421180690b0a07b459384a11cba35cc4ad87450e861d440038151029e1c141cd85c3020e138423082ea93b33b345b48bad175627645aa4edd88b20a540624edb8b0617522d2c7f50b493a862f68ea09db31fac03a4ed799b21dfc76ac49d0892046425c4ed38516030a768c20f0b1205344ad4e6389be07a47314ecd87aa3b32767c7350f553b360418b7116d63b3420e8b6c9d9b3b343008b749d9b10341c48b6d09323b326bbc0691aed3b3623187671ae62d32765c125051e030a764c695023612ea763c673057d118e20e843084130a1c10442eb88c60baa762c125051212040614ec386c20e123a3c361045116ae20a839b0e8e16aa760c583084a1cd275fc3650d653af610685e49be3046c6f84ebb8a560f0a75cc58503da16a26b1c0691ac536b60338dac9d6f160c2d44eb5831e009c0634eb3804e0642758c08315013abe3dd87c28e2f1c5c751491f8a361a942f3481d903a33d2119c51d04651e6e1a1818e846713642f78583082a0e6c45a879b0e9608cc48f481d8bfe083440e8b549b5b12746d64e939d2610c23eac74b0faa16926b8c58519ae22d43ce800319e235c2639c06718e53ab62508c989d43138c7504eab8076138c0fb88b49d5309cc13b818e9d4f00ec66d4ea585ce0792751c58503e22fc240ec4d90b0a07b440e800311693a862c188b49d3f127408d8df299db17f42f68c6c903b33b440e8d709d3b0d9c1144e9b804e062274cc2250f9907e60fc887899af07b466b4e958b0a366425785aa994f0f2c653413989423a5409c4e9787962e62745c1f70b0a3a2a74ac1f70942019c2c2814d1cba1c1c4ad823b1b313a4e6d68764832706f40c94e91922e1d92747c09502253a2e745881d17e13a3604881231ba939760338e5c9d17138c0fb85a69c6b1ee471a8da89d130f545d583c917313a1e1eb8baa86c7087403c836304c5352e0c38d4a9d0b062c43382669193004c4644e8384e609dc0c84e8183820a2c0c54e7f851e049473ec38106a939ee1fc84030b7d32f601e8cbd031636cc0c881bb038239c413b8cba997b09cc1458cbd057239e602788d69cef01443dc813311ad39d6331866500a20f0a739c12f021d399e0ff84ff038636740c582731ccd39c610e813500f539be66c86fb0739399e7338e6d84320874735ccbb1cd30e0c0e382669ccf33d403c8261009a04d40df40df844236c42c785e301be189c6654e6589be398e0a68d7a9cc3198c1e1483b829a20ea72fc41f0be610c272ec4a10da5358e24c85891ac5396e0e08e4e995b107c20d8cac9843127424c8c209cb309cc13a83529caf09e413a81109cab0244091803d051e031a682c4a91a09394e1fc84030b812ff60248bfc9a2b03c468a4e51802e00ac0c44e4f850e062a684c6531a1139361a6812105fd392e30b86230a29392617f834a99771fac65d40df8442163c46787d70bc60984131807901be0dc416e8cc881c3199407082be9b3b198c6ce4e47824a1f440a548d38852234a722ce390735388e28e85f10d4e297a701c38304cd373e32585149aff0a3c0c54d7b807635fa48dc11b123513c61f084f0990300d4640491780ce245a397c8c10e5d0c762148d7a860f0c741834dad8822373a6d3c2c71b4d368e20e8dac9a6b01a469a4d83883e368a1dbc427076d002e24e8e028013002c00449d983da360a2aec55d13b1304e0198c12981b07fc606408d84e20232492c039124937262138dc89b0300fc6c04cb3859232ca6b3c03f1acd216e08c885a8f6314fc3d848b5882a22d41cd4595867a388a279c59509e5244632289109c871eac2eb4e418b12078a064c0c9031538fe39f839a9b771e742d544c589321312079c0f31b7534c669885de9bff00f46ff4e3d8a0a1f4a71dc41b079e37ba71cc73f086138de09082f10262042a71ac36d045138ce27f818c9c630f1c6734e2f88523612716c0510f7d20de1c888368e2300cc3884cdd99ba3662715c38b0932108c3694711836a1c4265ac03f1969333620c8ccc9aff35fc1cd43b787960eda714c4991ac522ee1c488ba89470f442514337866e33ca64cc06705d2162464c4e278122042a499c38f00aa24ca288c51508321442397c6b30ede0d941a8422b880e01ac397822a9c4b1c3c36a4e2385aa38863278d089c3f01fc575466b8c6e19aa70ec36f0d65386e1b382fe9a230d9c2f14bd38c8634423abc0370ead07866788ccf03c207741f9800702090a7616b865302fe0a7246fc2db0535221616d86491a11208e20383fd03fe16fa0ecc8851045075e0eb81d917a5176616f87368987176446f84c28d5305343544e19825e0484085807905e208a270bc051005937c624e82e91c06001c6f8432b86ea0caa70ac0510f720efc094845f0989055e0ab802c9b97103c6e5491b80ce) (ReplayFast.packedGroup 6 0x29e2225c951150e01fc5368f2b055a0a8c15882af1e3a01a4206838900a236a41ef87d71536083454f8aa71e2e3d442f985890de61ecc4698aaa84d32a6c03f8a6d1ea210745398f5314ea2a8c7958f3115060ab415182b1055e3c744a88a87006a0f54534840d071209a40788a970236370449684430252161c3e7803d154e112c53c492d9ea629d417480690712046c6e0892d08861c041fa80f10b12161c553800f0fad2546784807f154629cc31382af055a0a8c31682b1007e2a5c5368f2b081e385c7988f4b15163c745418f1b029a0e2c20d80691ea629d424e82e909563d544a881e29eab01ac2c08d1e9ea709d413c812f023e042a798c1251ea53c265518f2b00fe3c22795c08314fd3c2653689171e96010453c4917855a0a8c15882af1e3a05340348a97081e245c7a3812f15363c6c3e787b9083a3d445538a8b0b120e2c7988078922f2a5c20782ad05460ac41578f1d00d209d41398a75093a0464784838104020d3406f868d154e107c2c484bb0ef21b4c48b838b02521ee45454f09952e29d408c809d04ea09cc54181271e5507866678f0903c13d4e13a8273070208041a54f5189322a5a7a7c1ff038613fc0c5457d87be148c2be427784ee09cc01e818e9c2f01ac13b8279071e385a7a6c27504e60e040fe834a9e97359453c4f49883213f41ee83a89e8f09d413c812f0242042a2bdc4fd0af53d1620c84fd0b713d0e4598303118d3d062d985169acb07fc13b82730a1606424fac27f03de27d24d5c27704e635923aec51b0a5f08842c785e082af26ac18789a08087010c0ab44cd899a14ba38ac75d0ef10a0638a82809e5310547944d818832360279fc03f08ae0f841d54f3d83de2fc279dc50b083232d2720c693097535fe0e18d7e889707bc206858900d200d41748e410e361c7c39986f31b7a112c1cd4d218e863482760c40f1b961d9c231444b89ca135c22543999d820e6279cc86704bd11863a784610af1346620c8d189e6f3ccc6258bfe9b07103c6c1479f8822360c3cf8ecc8af70f842bd44a38092128a79ac41909fa3ccc2278efe9e6710641f084fd07490c763d9831c81a307bc799408d81a20232799c2e91c813b3620b8ecc9c13001c0f245618a3a17a41e881b509b615847044f31841a256a3abc41700d21d5a797c2d103713cb60f98e8a9e5709fc17489949e5310445c5478d8e0a1e32703c5891c0e20ea793cf27167521b6436815f10ed3c9e0f88b509c8305347204f2583e23662791c58516bd3c8638b8b5e9d4300ec7504f1f94ee29d415f4f1d94fa29ec15f4ead810e045c7564dcf87260fdc20085bf1b9e16f278dca7b03de2a0a6b7c03b1ade20ea4b0c069029a16244b04f19881a104c5d34f17883e10745e04f158c0e2f3a670cea709be3382789c60708613ba60978ee89e23358c3b24f0f9a1238842dd4d0f8c3e343a786c125051e0d2a785c55d1496291c2a489da81ff03fc081800707e6078a784c07112593c1e1a180c49d0b07040dd82be834b07fc74241a18342069415f4e85838613fc7428de89e0b0a9c152822e9e07190c34f4f018122047c08846a38d460432082c105000e078a77fc2010b761a6469f4efd8d262a1277dc451088112fe34984be9df3024408f80be9aff13fc6bf4ef79252129c3a04ef581e2030a779c42d094204ac6e34ebd8a363af2776c3650bc51f6610d8eec8b0f09e42c3412382461f62778c6630cbe15f2777c27304ee0622776c21f057d3bae0da8d9890bf00f4754801d009a217a1f7c27307dd32ae1ea83cb19553ba6090814a91b7047c46d4e8b8d223a2a72dc1fd1cb5345608f80911a293b9e0cc8d5585a23552772c77915093b8e27185aa9dc30e043fe4edf86a230641a54edb88561b4a766c68f1d153b063a486f7016d2fae5f58cd89d6f19842f24eab893212da74bc4e309b22d1246dc09111b51f5627187d519cd3a3666985e29a930f7c6a44e8b8bd63ada6bfc1fd1afd3a1e221850c9c5f0e047174e7f83fa39fa2d4c5830bda16a272ecd05022538d60948dd89c5f07f41334e198a06193c0c54d858fa2361a6b8c0e700c527661478e8c91770ba40f0444b893a112a40ec02711b5184e1af83310f1d023604686128e5319cc1724659884639722c3c2730189127e2c3849f0da517be2aa89b68b871ca432c44e1883e3b6a230c51b1c750fbe16a82be85d7117424a42c18bfa22ea119c067094238ba104c05103a636a40d38e34829f0a240614107820e3b344fb8bad04122da45d7814f164e04bc3dc8e96829f17bc74b80511752357c0a742099d9a041c7438e2d1d2d07e61f78062827310a472e41079d9a0e244fb8bad16d204e40fc8107175e160c2f78eab167e00f458682eb174d07e67668ba8820f003c40e8bab1c5a041c5cc41399d9a2da45d689f702722ebc2c185ef1752082410682c1164e118400d804f1c322e9c5bd81f90f3a1d7411944619d9a2eb45b48139175e27dc5d48209041a0b046df8b2685d733643a18d6316a90b0621485ef0b060e2403384a10e6a1eac119c8d31761082603c8ecd16d22eb401a8139175e27dc5d484291b522e641198bab0b0617bc7558b3f152a2a441c48135026604bc0c98b2700ce128472e8ec10e861d441cd8def09a6146c104804f19f508263f581518ce615e20a7c42900a2160c1c480670942)))) (q (q (ReplayFast.packedGroup 6 0x3b8c671874b061e31a213bc2af055a0a8c158827714f23a840f88f1c84ef29fc2c38a7f086e29ec1ea80350bda107c2c1841507121fcc15782ad05460ac45368a830fde22d40e184d31d5209dc0078a731b7e2a6c7568f1e8fe7112c53f46218d1a206a225ca910896010c54584371c2e01443eb8da914f6010455386211e2e083453c85ed07ba07c448a8268889710dc22583cf001e106c1c5804308220abc15682a305621f5c6df8aa71e3e2a6c2f6858300ce1284450444b88360e2c021838d04e6112c21b806b0fe6011453c83cf152e28fc53a8f53025e3d1c54d8a730f9e2a0c24c8aa704fe17b44578e92947f00cc20d838b00861044139827900ce127453d81f10b0a05343ab8bd50e8a1b4c53987210ef236e417480fb150604946a784b88897112c54f8a7b152e28fc24c8a9a947f010c2c28069079a17f420d838b0822228251dca25147628fa66bc14100e929b65368a7a97df1f5c21b4a6d83e62a0a48ac51b1c0d1fbe2c18a87122a2a7a310c62107b609a22cbc4db19ad14062218d9e886f01fc53643fb9e562a421d3c7ef001e0f745f783fb0b2e0e9c1d484370a0103f607e8db89c3f17843574d2b96ca07b45a84d078a2a14441d34cc196462e3408c8b0898fb3ac454a49bd98fa26f2646c119163d297668381f714b92bfe08387c694bb07b459a4a59880a0ffc0164a578afe33242bb4a5580ea1f1a524c2bb1cf1291e5b781b5166d0eb620c83ac8a9f013c03a45438a9e150a522cec316c527165b1811b163d26d603a8226934b015475d4939938a1b0435a89c282a7054c0c649179272245a168c1971e5e0b4431a8d2a931701fc57349819302017c4d743139316269418989b4948706fc2bf49c787aa2eaa1f5c9c707d62e0a4e3c6930d22325a4e2c9c1138a1aec4e349e783fe09824dece8919060f3c64649bb94863c2c2ae85470abe279a4bdc9bd137625ec2a0897c9377156c4dd49bd92fe26fc2a289bc87df0d8433181a707dd290e785855d14ba152c4f547958be63c522a7c7950a9e29242a68a4693c7134c66089e294832ddc0f98b50927324e457f811b161d24e608b89388ab3387c5bd45439482150c52a855914ad150e2a3854314b129065228a410a82290a2a7c54f0aa62972660c5550a9a21724f1c86112a6154449f49e193c2330452c89e314ad3d8e027821900f53d866f18b649ebf352c6844e9388223a4a712c45f0f1932fe0a68e251b31132e3478a8483530ef41df84cb035218bc65f84a90b2e34927aec4df036a35ea7a5c3db0745171e2e38dee99cb05e450c46818d021ab2634c5851c0905b61c484131ac505960358ce4800705b40018164985731a47a58c2a98d306d40d78c689eb7138c26d8c9497f716245fd4f598c52188c2554eeb80663baa771c03b1dc5279630b86230a2d278e2a289e493c327847ac89e30a76279a7acc5550a9229524f0c55b0a8215344f04f5785660a940e782649e4b15ac09f45578aae057c5a2468794c20be404884a90d0d1e9e08287a699af3c942578cd69e9300fc7a4478d873a1e342624f55844a01ea710c4a9094e140250cc2d71c410c9e13982d7057d0c8e0bc888486430c9c18583230642269a193cf55132a0c9c50c4f5586260c444cf4a1586460c4c50a4a35860a0c7c18b8a189413289451a8a0914713d460d78f4b836e2d12512c6a5144935960208d649b9f0e346e746598716196276ac4131da916a620885a89dbb00f476e4ced88263b5a302c60519d93cc6207846286fb07f41be4e779cea39da69ac38b1a691aa60f486a89da313dc7684d6d812235b2142c64105090bbe1ae82ee929b01444a64d7d83fe37a2492c4131249238e21488e283af01a40eb468780da1a1a5eac06917a905ae01c816a92b701a44ad44c38852130a3acc03d1af91d562c4875909450c76251851d063a1d5278dc03f01e2115c2864f0980ee36c465d44e18bda138276fc39b0efe12ea768c1550a4e1f9a750c3d51d413b0e0418b7a9cc71fbc0078f489bb706c42098e629943177c69888a498b71a3c34a8b869467289451d8a32983309cc16b87ea954730641a84a6986aa19fc17f4a6794ce326c650860918ad299e5338c550bf6316a533c6030bfe327a2eac5e90a3a160c21285d48f371e6c0c64a3b941228d451bca09146d289651d8a351412289251dc6bb0d7e1adc51d4a378d8a299a504c6c70d7a2822512c6bb0d6a28da504c6c314c926ae12c82dd1d852686152837906ce3b7a26ccddb09b2137c5a345db8bb6069c2664987888634da267c1a3099e14c24a8c1e91da10a1616380ad05090c1e4c3830712a22654182899692a30c5c18589a0925b00f41478190922f2df4583811916411f9e2c884d088e311c424383be8e0b33d41b6807485df19dc17740dd887a037404d41058e0a1c84082462b86be1a2a313c4430fa5161e02185990c4e187413a8273070207f434d834c889701040e189aa84d301440e9404392a218ac157827304f22a8c03f8a6d00d63cac134809d0896161c1c7805103a6010c3eb8f4f0c41161e22582ad05460ac41578aa31e563c744a88a8707aa01fc536862b04ea09cc545858714f23d3c0ff8a9f0a62037c55385890a3a17cc5048a2503aa1f9a2c3c2691e5601fc53689171545112e13489511e5601fc5368aa304e6112c1f18f4f122e) (q (ReplayFast.packedGroup 6 0x1fc57e80750fae04bc5e18b61179e0b04599413382660b6e5d8815180fe2bf2099cd37003e33d41068c8916ea01d40998bb1161e161c32982db02a22b7c55d87171579054600f8cf504320e4c1c787d70a6a1c1446b81bf02a10b6e00f8cf504320e4c1c787d70a6a00ac00b81c31b3a063c2bc82db11ad194e69b8c890b0e2dd41c9838d0ca6145c556801f00ea070c67a821902661c1446b83831cd2060c394cda10e51194e00f8cf5043201d409987050c2a194c32288d7037e0e0c6d082e49a6f32245ba840107ee30345a58c8916ea007c3eb8bcf19122dd400f8cf5041a1f5c1c7873d00ea04bc0998bb1081a161c1c38b6116662ab45e1814d0b12235c2508e6903ce256a655c40107ee08046ef4c8981062ec2587c38d071e32ac1e78c88953f045c20980390979269e0f88e94933b2c9c5868119174d1bee4ce899b0d82267a0abc15706060c6c4d3400b8016392a345c4ff177a142c5c8838909a6002c5898bb5124a1d0c2098a9f16b6358c5e384490e9233ac37d84990d16080c5508da507f22eac76a84b9165a045478f810d025e2a1a37dc4991a6d1a2e1018b9116261a5c5ad86fb176a24943a1874919d62ef43ad859302da2f1c587868b07f23692587c4990892104c35286831daa12e459681151ce6043c57b81290856131a37dcb1317220b9c1798b2d0df62ed254fc4ff17022ed42858b910826002c5898449023a134c492874919d612fc5e443699e3e0da24e3c08316dd002e28584ff17222a845da841301e200d454f84d31792271c797839b16de1d0c3a48ccf19d6002c22184511bfa2c3c34b8e7e961f2ed45c08693161d002e5da803d0a1a2cb424e8e410182030c042828f1702002c5ad4e41822a04947208b809e5f13fc0418baa8d571aac6c44f2b82da2d6a78fc279013237f2747c12d1d1d2c3e5de8a8388262a0a555cf1917522e9c5558b0c8c5b1074789443b8c0e2dd2008c43b030e060400b80110a1613fc2d885b30c9618b458783e3091e12346da869f1c5e37ae33187c71b521ee40d387eb02820b92692c4131bd92c3e21d800f0a1613fc1f18a7388ea0f0a21dca730876349428583d7171529ce21d802f0a161a345398b8b174e2ea478c8aab88922a0e24c8dec94e73494555803d005e142c27f85af09a62c3c5848a7308260e6c541874316161d743a784a3162d1d7667d89070bbd10ee692818109ee142c27f85b30c9610ec03f808315da2d94130822104ce36dc48a89ba887734941ec8deb081e1664021803d005e1a34269839b0e861ccc3a787691cbe3c7c5e0843b00fe020c71d8af50eba2db278fc3d9081e107424c8f131bda112458c4deb9a4a00bc28584d317662e3420e83d3081a0e6c39987691e262eea692c03d0a1613fc34684d31bd52a0e008800f0b5e16c45418d249bd72ed45898b91177a126420984491bd6249221dca9d173a00442d785b10876349433e8dfc8f07104c3c189249ddf003c23383be95072a0c1df4a8780fe2bda316ca870c5a09d2555c181002e004400785af0b6216cc4608409114a237c1b8836f1eaa097c3e34a9784ce1f1a4efc2b30a6234c221dc011001e0efc21d8d508c5b08c431682a3055e0744777803d153e29cc54381b708ba2a5c55584490c12277a541c6650cfa2a0a756c0c51d5a221278ec34918093c5628a81ff0a1d3c2e1c4840d0e8932366468b6a9a3735143f0463b8c6a19b2192c2c7015218ec1928d1a9537096454d4e93883e3a4a672c34519c93c1e16e825b07093b8e6a683c29a8318dc6a04edf85aa0ce41c24cfb8bbe069c2f14a5d946229341848a268c23133c29883930059068e15f8e8519f6068c0c444ed992e3d6c61a44e989d2184427647a994ba2d743d48b469db70c3c4c14ec38cca198c1de4ebb8a3625323f0c0b10fc13ad62d785b108113ab678380c08b4f16140f885a69d530c6c459400384f6000a73cc2031259385e1e588d49bbf35bc2df4da7891a23526b7c6970d3220da6a7c4990d1e12da14dc64f053512f6043849d089233643a18749199e1bdc67584bc98d30acc15281d097df104c2df85bd0d1a134c76f4beb893210a46cf40939da2024c3174a6d893229b2553c389081e22822d2c4170d1e16942654a9b85ba06740e44a8b8a0a0f843e946fb90b61bec4924a83887637f202ac0550a56074a445c40f111610c253dc17d0aed21e62c281f310f129e62698d6e94eb33d4026826106c63a12536c0651db525de4bb824f049a26a24bbc97d04a225da51fc36f19a51be616786351b4e1be414c491585be19d246fc365114922d6147803d1d69113621a80ad089903a614286f901d122be1a38d228fdf192446f40e381c6377a348c681118216fa2d5c5370b8a17c435388c1149e297c2a3854b14c61ac44f7458784ea1fcc54344378b7207fc28a43e580d21624212874484eb09d418ec04315210b0625087548563163c2ef42ad8be20c7213bc1f3086d09d6548841514fe09dc55383d514f601a42c2858714f209d454182ad0d222aaa156ca7f082a0f5453d80690b0a161c53c8275006a29b41608a9f038616ac2698ea9001e2fba13ac389055e0ab415182b104ea09cc0fe8f4d070204540928121069a2a5c5398f1f0d1a0f922c3ca7b0b0a0f5401a84e303e222d43008aaa87cb0f945f54437829a138c2c2841519ce) (ReplayFast.packedGroup 6 0xe341c78c4f06ea31c25f9cc4317e604ca7b7c67f1e053da674a88e89ec31af44af4f1588020fdc2b885b89d53221c12888909883313462081e918612cce0058b33071a3d82655c401193b0fdc2dc4c8388020fdc2b885bc988f04cc00b80290292051c05f8917104220b435d88249887002c52ac01f028229525f9c85d109e1b144324bd383d6310a566c2e315992cce00f8cf4961f0dbc17643c1854e0f02564c393071e239409f884e957b25242a6893685c704cc17186090a95277e2008393071e277a2a5c38d00162d92171c53705c60e4c1c78947027e14c442e82a71906278c59988e90a3b052402d87fa85c7152c1718bd3026614dc564854b05c619c428d800b08020e3455e86090a822afc28e88ed127e34c42f082dd070a06745878acf82fa072a55ec1330a6e2b242a582e30ce2146c005893b12a623a416e8acf157a0abc0e84acf826610041fb838d0b7e255c0be86b51c96072c4af82b3033a387a564c4011bae2b2255ec5b310f6192c200838d071e35bc41b8acf135619fc3ae895f1122311c4634671957a3aa44a942e38a6e320c17182df11d21514427454b8a6e04cc5f9865f1a3a30e464182e30ce232ac64e854b0a8a1b1442b85b310c9152e42e854b1b9f12344824c9d8a7214fc42e4bf396662f4e29d853912a52cce1b9800b02662f4c59942e385c6320a599c537071a0e444a98ddf127e182474a85b3157e2b045994bd386e614dc2cc8133071a0e4433386c70d7a377c49d895f0b66198433c8dcf1bfa2b2e0218aca95af198433c8836957702b45f9456383ea2cea28ec38d071e316428e8c4e886f191428a430587c6214a005c231060a10dc2c3838f072614b420083f7001616f42dc8563159a2aec49d853b0a7e254c31e885c957714e455d85410c7a24fa566c38d1721158e20083f704620c1421b8587001616f42dc8393071e14b41c68947126e2e4455d854d0c7a2522005c40107ee04cc182843717a616fc6e78ac90ac60e446fe8acf00152b261c783930a5a0e345648ad3159a2b5a005c305026610dc5e98dcf00160c4601580171a3a24440c4400b88020fdc0998305086e2f4c2df867f071e0e4c2968563071a3d4c0058e951a7e32744b488d10a8231d41888147105932761c686bb193a232c12c8c47112934fe4a486bb129d32761c686bb0b9621842a28c9c801704cc182843717a63d4c20083f70b7e19fc6e7838f072614b41c68953128e257c46386bd11d2311c44882591ca2217443385490015311e0ea85d1188d2f4e1c783930a5a0e3478a85b30c8a377c69f825b1ed22f4c5f18abb12a6251c754c54910b92f8e64e8c43042a2f8a5e9c891112a1b0444c4437860a0e3421b8bd3172134fe20083f70b7e095c6ef44378802375c1fb8393071a0e3c68e8c3919060a9c17186710a6220dc65585df0cf210da655c3f707260e341c88e510a2a34fa641c40107ee34ec33a86450b7130e6151861d0ce92f4e200856307ee2f4c28d85e10bbe320c2a285410a7224fc61c886099072f4c28d85630802177c2f083f712a614ec2a4893b10ba30e612a8acf1b492f4e09983050ac60e345e9860717152f4e200813307ee0e4c1c6838f128e04fc29889e319f624ec5678a011bbe392c4804acf8cf234ba2b1c305026610041c6856315a62b3c6eb8ad6959f0e341c78ac90cc62b3628e85f1128d233e1d98c828ac708c4467430584620c142b188cf8b0e32aa2b1c38d15110c160998401071a0c143308acd1bae2b5c2fb895f0d4e2b3a182c38d171610041fb8c0d02660e341828b7717a616e42b18f6f12ae377c47488851d51158e1c684010bee2e5461c8ddf0ac6233c7b24c39871a3dba5e9c38d02660c145bb840107ee303459d82310b0e16cc61c85f7172a2f4c7b7cf691ecb01fc5764bd3871a2ddc59d81e708023db47b2827f16123dbc2f1833704aa2f4c427815f11c13dbe00b80290cf230140628145018d3db60998d23110a3dae33c8e949ecb04cc7b288a29873079c099893b187223a47b589530d7a257c33c8d5b1a462f4c4594f6b910a190c45988370cfe2f4a61cc25b0b2a21740af88b2860b08c42c3840107ee30341c885bd0b7e1d0433f8f6d187221ec4638305061623a42ca88b2987310041fb85bf072216f43a08679181a0e342fb8c390562158c7b58b3b03de2d4261cc40107ee16fc2de8c0d071a0e3c61c8c47190e07bc7b583cf0ade21d27b6c38d16ed3dae20083f7072216f47a986790e81377e6ef895712a61b0c4744f69803e095c67a4f679a6e20825e9c133060621bc46386bf0d8e23445e988ca9ecb1afc36388bf17a622da7adc6791eab3a544af86bd12a53d4e441887b0d7621f274ace950d7e1b1c4b44f4d8d76227a797cf2f0d7e1b144b54f2f92be1ae44ab4f1f80c21fea74ac8f50d7623b2720c0611005377e6ef88ef0d8223b26efc6c70d8a258a69bcd370d821b14412814711d934de4148963028e1b1c4774b339b9e19e46fe4b0f88020fdc6ef4adf85d203fa55dc53707260e3456f88590aa2156c49b8abb12912b7e1c9838d0a82151429c88611576215a55ec5410a8a218255dc6451e29235e0cf85348fb7193c0c746539276215c2ad893e8583198c15b82bb0cc2089c2f34133871a2e5c0998bb1081a2c3c6448b75071a0e1c00f838f17922e9420d83e30fb6))) (q (q (ReplayFast.packedGroup 6 0x5c01489231d5a2aea226c393071a1e02198c00b07260e3419889110c8a2194287856f092220da198c15912820cc445c863f0906248c2488803050a1cb43b88477089a24c2198c34302f238444328249891a20da121c2ef00160e34015801710fe0cc412189410322063468e81c312ae09242ce8c568487056443f813307260e441c7831112222434322853710ca252c79782cb0486066432d885103722334389826d06b2124423b8c1b1006033c49847818c8a145a198c2ef10fe002c19d42ef8506002c09986a105de1afc1a383490056005c321833103220cfe43d833b871a194a177c28300161a841a383490056005c321833103221a6c33c838d110622fc17789450b3a1e5a198c393071a143c28b85711ca10bbe321800b0d3619e44af4283865a204c0998283067e20a2141c28310160cc44128649065a204c00581331b5620b435f882085070cc4412832d1026002c099840107ee0e3400b8391005209ec161833b0fba02fc3c288290d42190c180845d0d3636ac40c88410cfe20b432080ad05320d2c40786bf1812300c5f6872703ce105c24e828309760bbc3c085850f491e16196881302660cfe362882086770cc4248882486630cb440981330d8e2082196c331028e0cb40058133071a1a841f5882886630cb40a0814700520ffc086833106ca005c0a4838d06760e1416a80bf19810cee0a3802907fe0504086832d06620bec191814900160e3419d85a1071a0cfc12d8b230f0a20bc02d87de8f0b03e43f4805b10950cfe1c6886f106221ac07c807117b50cee196814900160e344d582570b421f9402d884686630cb400586a1028e00a41ff8141021a005c0a4832d001604cc1c683eb12ae20a44b589170d7603042418962865f254c4af86b512ad0cb6005813307fe00a41c08ab9065a0ce419f832f068204445208149071a33044148f6710161f7462984830c0620640568c08865b051c1968017005234e41c0800b07fe0e34014833b066204443d4433b865a2ae41c0800b02660d4c19d887f0d6e1dbc441433b871a2022196c38100160ffc1c68029065a0cec08887850f531ea4404cd2b17251ea61c68cc110111e1619d833d070204cc00b8029051e1ea43c28ac181e2120c0604ab980160ffc1c68029158221ec0a38ac3065a0444329828f15712b0e0a48017005202fc1ff8029157205040864ac187fe00a419c833f065e04445208ab990422ade1c68cc09483005c0148149017d1f6e01580170c961f6a4f1c05b100523e620087b186c23bb23cbc161186d1e462cd88768f0b21fc43e86c110f5194e7938b928c57005c0148d388b4329045c9455790ca242c4a085571171158e49d85a112ad152e4f1865289d30e4c1c6802b002e144c287829103110c8e00f8cd68017310c00542df85be10041ff85d90c560e12171c0751bc5091635d893e8477193422e40c5916622dc35d88be801708ec12282030646002c47c80c505c608ec12282030a960c8c099840107ee0e341c785b904522abc0d78c3285c708ec122820306463d442a542458a960314191824510e508ee2a580c5064606b4005838d047621cc17184e90ac63102274c02b002e38ca171c0c50a9608ec43982e3071a2f4c63a423b801608143c28183080232743c2854b018a0c8c171859902660e4c1c785b311c223a411d85f9156e221c0ac84e90f221e5c3d888e5034e33142988f690ad223542488ab88f0b0c8c0d6800b0056005c69480c5064606b41718133071a23bc560878518ea1a4c64a4ac18016081255cc0610fd92ade09988851eda377a455c05b0fd921b6436815b02ba22aa557c133071e377c48688e512330ecc23b88dc90ab0f3c628422991aa15bc6ef40c585c6002c099838d06e603141148c5510aa24644898ddf0d8a15bc4854919871a31441c6838f079e313a489cddf0ade241242ac0c5195520de720890a84730dac6994229849a0c8a062c2e3001604cc1c680c515a62b4462a8d6f06ea31d2062c323001604cc1c680c510aa09cc3278229047220dc33c83731ea908e65608375158908a61398373035a0e341a28d6f0cc60adc15d866115820ac412182290471215619181ad00161e1442a88f9871a244c6b78ac1035e2ae242ac32300160e3447c800b02660dd41c68b64818b04cc005865f06460e3406282731ade215447cc24d189921561ba8b64818b123419181ad0f0a120c099800b0cbe2abc1c680170052124406288f910aa35bc489cabf035e2ada47cc38d06ea31445fa8c27079e09fc4534855989a06bc61847858056005c27f818e8647002c0998acd16662fcc6438f7309060c8c32f8aaf0f0a21542ba856b11f224641d9847712250c8e321865f04e635bc41b8679064621a435f885c86470c8c64147858cbe2abc3398643071a1e142ba856b19060cdc5638ac3106e19e41588bf918ee31342fc8905128e0ecc23b892a97f30e341ba8c5118b217dc7a14ac3957e0dd45614ac7833a080c0e44aaf871a0e3c5638d6f18e11e1632f838d002e00a442484910fc60314056878506ea2fd23c2c38d17f22abc6b744e78f0a139a7b9cc87188604cc7b98f54990f310c4278acd02660e341c788e91ee63a5447a85750ad6235415888e50b9611dc64383b311b93dce5f98a3f16652fce6218acd02662fcc78a8dde9ee325a435c896298e3) (ReplayFast.packedGroup 6 0x211a136c2ef02ba002c2418491091a23643f688d5072e23844888061109d02b60ae80ad04da0a0c0a287ed091a0a8602e88d4850702b40ae826d0906236400588130966124440988d9002e00a41c787ed018202ac607848d1c2d02b613681d7090602b41c08a54815b051c0148017029203041ff8141021a245c3f7882d101620643ee82fb015a203c1878b0684db04cc15082ef04da1b040a0802907fe051c0868381065e20e47b382fb0506231a150c13314aa377a14cc11500520ffc086835f05420bfc34288831086227c038829885430d7c17b4299846e2ba2148c80700b621a2136c1d702ba10041fb88ed12d20d9413682911dbe21f44a985bf0b3e092c5b8429182ba23b40a3815d11da0e040eb8969104a0504171883d05f6232c141c0f9062a2c82136c15d11da09b41c08147104a075c4b4815d11da2904171891684db057452a88ec8493016c3ff41d782661a940eb832f04731aec35b896283af04cc241824903ae002c24684911216200c1cb8941122208e20ebc1330d6e0166241800b091a124448287fb00b224440eb424992461adc48e415d86e604cc0ae8dde8487066c28f415d82ba090c488886509220922121c15d00162504246890b072e120c491415d82ba120c12181330d8a002c02c8dce848704cc362837307260e441c789110c8a24342488f2f123a21743fd894708ee214431c82cb0cb6066449588c7086a033c13683590612306c15087270eea0a6423288b30766244c68e423b921e25141cb89268453201c02e890e82bb04cc1b98dde80b324ec1cb891c801704cc114823b02ba190c1218059022a002c20083f7071a1a8434d88411981090e19a815d00b2045400583ff071a00a414182430222330400b802915810a0e099822904773cbc114832d026623d447786b711d108a602c8115002e08a4014815d0476122c06383108477016408a8229002e00a405f83328453057402c811507fe0e4c1c880290c922144088822884730184432422982ba016408a80170052124424180c1156d057619681331bbe016411c815d11960d0c014811507fe04441c68cd5107a03e45598ad70c9e08a20aec15d06860cc419d828304e6193c56b415d865a04cc6ef832d11da0d0c0ae800b02660a4456b864b0c9e238411d85550a762b2219dc33b06690d0e0148059022a0ffc11c8111071a0d0c19a8cc0868704cc196838711da23d435a834311dd0e1e099832d1d2a3d84099832d1d2a254a114c115071a0e44114864d0c56117211cc059022a0cb40058133002e00a411c8e9507620e1c33f824313ba031c1418952876304cc1968f690473016408a82e304710576099815d08fd0b8e1ff802905c50e1e7b886c30d7a25aa0aec53702ba08ec1a1c33b0052016408a83ff0016090c0888ab68677002c1968133071a1a841a2828f0676194c35e8872867f16146bc8eb8867709cc3278ad7071a0d141478653110508ee11d833580b20454315423b80b20cb4005838d07220a0c45182c90c6e1a841808cb30f8a345c3f0823b11b10a461c68ad511d2180c2c3428382660e341c886bd0476016414882830667016408a831187fe00a455b82e38ede0442148c38d16110a0e49380b1117d090e327867f066a1a720aec059022a002c1c683910d42090c326845d0c560d14147815c8487002c0998059065a04541ff838d002e00a44a98e951b563354327810d018e3302114c115002e00a4063838d022a0ffc01481111981075e030885c82bb194c43e405985060cb400581330056005c121805911de1a841a3834902ba06240c8864b12221a6c7b588e882bb0cb402c88ef00161a841a4833b10e50166196800b02660e3402c815d0a262384276868f193623a429c8551159105761c6813300160164323849307d60cb4243844d11c208a4427815f02ba075a114c56b0aea239448c88d483af21cc1a188a280b304cc346832d1bbe04cc0058493071a0fac346832d070e0e44474847711ba08a41a1829106660a3c248887308ba230c24687ed0b3e236462288d5192e30241da83b100b212c425680a303ad08a619688e900160e3401580170452299c0fe8311032108a6099802b002e0b8c11488d50aea063a171c02b002e2abc1d9818f0ad62392121c283001604cc1c6801f04860fac19f8343090e13a40fe8c53027a0b8a274c38d0266002c32384930d8a0e4c1c7844d127622cc23b892b02be2174246853d120a04fc2744647986e1a3c61a453d891a15ac48284e98766251a249c38d071e32143478c7e867f04cc362800b067e0e34099800b07d61b14346832d0056005c249879b09d2244c6ef885d09223c7a249c38d0266002c362802b002e121c48881911a3a070c404887a890f04cc346847f865a377a121c283065a002c099802b002e090c23f86a1068e0d2424381910c963d6c34d448780161a841a48133071a194c43e86c710f511fe1218331865a0bbe6ef813284870a0c1778243066211fc1a1888488ff0cc41c6801700520e3c45c848708fe1ac42b585751296242c248848308ee200c7568923126202b41d98c0088ff002c2268941071a005c0148647124611fc40187131d5a02b460484db0cde301a23fc393071a0e3c337849308fe04fc4858931129614f446744879172002c226894110ca057c2488713090e20da389c803071a)) (q (ReplayFast.packedGroup 6 0x9d4232823702660724116423787260e44141854b0cc606e43258d0a845b02b4005846504ea04cc5a287db15ae25a414081b91a7e172c5e341c9849e06b42ad8635168a1f6c56b81b91dce34fa0dcc393071e0a04296415d815a1004099815d037223e40e481d584b23a320e4c1c906461dca0e4c0ad11f20b741c283410802375c1c9838f0bc6178433c819f027e159c12081c8837302b4116832f0372075413681d705de06e40ea8667015a08b411b8f5306823394783835f0966311a11bc23716e50756333832f015a08b412d82591ea6184c0eb82ef16be075446386bb11a1075e7a68890837302b40eb825b0372184c12c832f045a0e041768891112a227c446863d0b96070c188c2c517090bb6197822d05da0bbe17784e912bd0bbe2e785d1128d06e6005887d0c7a15d42b881b885db2e1416281c308ca232c0ea8b5e858b2d240f78b5e83af075c136c36105d9075e00f8cf50f8d06e643b839710e905e62c3823107f50576056815d086621a20aec13310ba1aec43084910fc6123402e8852815b09b41fb8401015a05e419c85bf02ba12b20bcc0ad05aa057439b81d6815b05e416281b90266377c056814913c50b7e31b851e858b02b443242838ce221644a3855b1291081e1af82f8837306e4180820702f2057412685d903ad081e0ae81b90602081c322865f07260e441c683eb0c5e0b7c136420782f200ac00b818f08020fdc2dc81b90602057410381790056005c0c7840107ee16e42898283168d06e60bc82c51ca206e2162c2ef03710a062008017004a007c014838f19f618442ef424d8502217412688e88503093c128884e837305e420083f7037216e421b856f015a0cb20dcc17902ba0e341c7844d03720f8c4de83050aae0a0448241b9889a02b40dc428191f6229c127815f0b3630b20dcc17910ca255c45c8941049e0b1431f815f050206e2177c17902ba0e4c1c6802b002e063c32280ad10ca255c1278b630406143c2b7890b06361f1a0bcc0ad02f10a6609f8298847308e44a982998472251c29d893a84830e4c0158017072206447418df484732af429c8541127d05e6120838f07260a640eb8cc51296255c11c825111de0d84125887f033a057420083f7071a0bbc4b1854107c62a6c2b9815902f216e44a088b91966132431987c90f260c4427542ef871a0e3c2ba83e284830e3c1c9829903ae33144ab823904a223bc125887f02ba0e34485800b137a090478a8133020e180c6ee4241871a0e3c4de8a7b153508e611c8957053206740ae8401071a0e3c17785df0482242c2178c5d07963142177c29906de05741c683eb080208e46eb819d04da0b7465d822684830e4c1c782408473057414c8393071e23ac4a589570472172c587896a84730a641c9838f11d6252c4ab815d04720bbc4b1854106ba31b42b9890b085e319a1aec23912ae0a64125825110fe23bc0be8a9a8473255c14c819d02ba08e4128874711dd08e614c8393071e23ac4a58957128214e420083f70b7206740ae838d18c231646378c6d0a26138c74e8c2f119a05e445c83cb121615d44b18239105625aa11cc23906ba19dc2e1866885330a640eb42ef8ae20bba14cc29906ca09b214cc0ad05310cbe1c9838f11ad0b8e0cf82418ada14c211ecea9047a0904474429984da007c67a815d08020a644b1832f0bc21aca14cc1331132255c12086a50cce051c0a08d3705c620fc14c8071119a03e45eb44b1855212c228fc2c913e219aa259c3ff0052044c09d811089630ae40e844ad95fe002a18dc38d071e041c42a8c4e83af02b40eb896a82bb12b41c9838f02ba14dc09f831b096612c42a080ad12c513b61c78e8889670c6c1c78393095a057429b813f05de12c429c80ad128112c6056894a863702b44ab42ef88020fdc1c9838d086e19140be85bf0a1d057625684ed02ba144c12d826c82bb12b420083f709da16e400f82ef02ba096467a84b285df0e345c9415d895a0c6c276815d0aea0bba0aec40107ee16e40ae838f11d223542178ca6863710041fb84ed0b722f14256851f09da12c44ab893b04aa22441c78393027e10042f0801f19ea0e345f1825b11d23a5c0bc81fd11660c6c5c044b188020e3c1c984ad027e147c12a85e109da14f449b84b1111114f61c78393095a04fc2cd894b0962226228fc4ed08020fdc2dc8bc50a27144c43f879110f5144e2b1859f0b3a2502276c4ad08020fdc1c9838d071e057405681d711de25ac12d825906ca16fc276813f0a1e178430b86ae89db10041c681c30ace279470f44e98b9a253a182c38d071e26f418244ad815a12b2265cb770d2a2e32259caf900fe2eb221bc393071a10da0dcc5370372066402f894b0ad2242a258c5cd178d12b6432805b00be200c247890a868735941a1449f882e353a249c41710f10f961c583e48917105c265431f863e2852243c6bf146d0b4e169863a88ff106467444658c862452116c36504590fae13a8abe815b1a3405643b580d21d521d9cccf1be105ae0f8816a876301a44a8439980720e621c3c03b19c10d662098dc0809f013c42f43438082346219dcef111590cd6214849e866703c4762433180fe2be2196c32d10c90cbe1c9838f1e490cb602f890a8623041c11342fb82be251217bc1fd17010b2e02d805f0fe108ee246823a850721b442b884902c2) (ReplayFast.packedGroup 6 0xc8e2f685f717990c6e1188587151233fc5ca43198462161c54e8cff17810c161188587179e2ab467f42fb8402370a177c49905a906e611081b919fd0bb61c586d30e9e171a171c12510010b5620c84fd1e8a261c1d242d1987e3cca165c04b022e0a9e36a83f31c090a8e01b8b38822f045c0438067029a0ba436886ff10990a867698d86853303c474341c982360722091c661012239746ad88511caa10e4091429186e2362207fc6fd0e3203fa142c58d0e69000613f8000850714843f3428180ce22c2138c5cd03de20ea137c3d319b509b610086971b4909ae38c8ea28017002c75a40db8016036a0d0c00b0341038e00580e281ab002c06a424f80163d7a0b2c00b02c9093600586868497002c6a54249801636d2123c00b0eb109160058cc68483002c204416f801605ba016c00b0059058600585c11b6a058211ec2031bd108ee39986071b2508e64948c7a846f07bc49e423599e21d3c5f88ebd1b9102ce01d80b2845b12644454105820a3c2a114c3c719d9089622484b883af002474f41c98b121274174810507c906e63318eb683373cec0d2418d83fe3d3c6be81c3031a088479c41978c3612aa0c9ce79016e37fa0c6c58f1e9e08842f186791afe348a0b0c18d0316055432a862e82bb047c713415b825e2e9c5d484a9094e125c20183f915222a545d88c791732108c0ae8baf0d4e057c0b0854f00ea01340c98b690bf2056c5aa41938e8208742de8eff0b7206fc15f82571a461ca20b0c20d175e2ec45d684170bd623143d58d3516a9057e097807882bb04bc03c812f0f9e2da45d48c791732108c1c58bb1174e125c5aa806902ba2eb420b868f0c060cfa0aec4a9044a332c09787cf094e100c1fc8a91152a1d041588cdf0b72148403a862f009a193c34c8205032627ca0adc42307162a4454a80690b12083c46987ab0e321cd43548413167e2e2c02084f081fb09bc13886cc816f067c2b38906816710542c2814d19ce1d2c3a1871f0da603f43664001816e000405941339c4e250c254820681a70b5c0bf8d08818b0d8415382d505ba27cc4da40ad94fe32ec3e3405993ae241c4dd402b818e122405f4029833a1782012c3d50796328a00fc2351a8a239a00bc3191a35002e06280d311d202b4015805901a6254c0ae8537001604cc0628017004a007c014838f0d7a257c56b82a3055e09d43088231049a056c567823882bb14dc1c9838f0c3a192c14c823681a701640158537001604cc06280ad07260e3c3048e9504ea2b5c11b864b027e08e202cc02b0a6e002c0568643091a30e43588ad709da0c140dc89050a8a23f2015c00b018a057401588e100b2120c46c83971b4d016606281c90056228c135815d11c201640058133015a100474a88ed0cf2335432b82c903ae20d446c839711aa11d446e80d31966230466587c306ae0dbc4ef8d311836221c2b68197109d00ae0ae80590392002c09980ad0d8e094413a82290cf2335456b81d70c62190c49088b7127e20f41cb826b05860d6c4848475125e1974069815f045a25240cd889506de00ac11d816110fa0cdc12a88cb0606346c5b18349104900ae0ce802b002e064412a801f136908ee056800b04ea2b5c321823d0475066e0cd85cd1a5908f649f80ad0cf20fdc1b782550d5e21f466f859d168d08ee0568cd5001609d456b8643107a007c03a8bdd00e228fc44a422d87260e3c171415f80b204cc36380ad039205741148cd50016094413a8ad70c8620f449f88b7003e01d40628393071e1f6c430815f168a15e4662889504ca01c45ee422982661afc00580c51d2a120c11d415d80b2002c09980c5015a192c114827515ae3a54248891102ba1afc1484229815a192c0628393071a0934128824b10e605f47a04059818a23a4056813300b2254c35e895f19aa20e41ad8679039222cc1618cb30f961dbc66586dd118e0dbc181823d06ed075e056840107ee0e341c8864d08ba277434f8d430c55072609980c5015a09cc3278ad7039223a44af86bd00b2254a0e4c0ad0c9e09cc56b8133018a3a54248848d03921afc11441c98922031415087ec8333193c31741958cf23c0a0aec8ab109d056e123825110f5031652a80c5015a05740ad8433124d056e0ae8231001609d40a380ad08020fdc1c683910c9a117456b862b09020cf42ca815b121d0576099815d0d760e0405686a1002e051c06280ad07fe00a40ca8921103212447b780c10222245a0cac00b028e02b420083f7071a0e44241864d08ba120431589090b2a3034276415d8016051c06280ad08020fdc1c68391123a193422e84810c56241419e859502b713b460686a0818b031428e815c818b05740628491091a0b2a062c15d018a052412440c5815a0574127800b04ea072429b80c50266110c31a86bb02b608b432788670b2a0b5456b82d11aaa075c0ca819906c234fc0a386631b0908b621988be82b702b409986bb02ba093c00582750392031429b843319661f1468b82850292201a062c13307260e340ac8595045a0904325851715ae16cc062815b1ea508b60ac8393071a22dc0af815b127e21f43258f408393057412780ad001609d40998465039205642ca822d0c96090445b815f127d09060ac859502661aec21982fb018908b60ac8393071a2b5c28a80c502be09144a241c9815a05740d6824f0016))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec08d8dcc802b163c07982310b0e143c00380fb19fa041410082fb1cd20f3c0198a710fb20054571812101ed005617d82011cd2163c2878a710fb22bcc2e2847f0636086c10f838104ce106c29b8229093a2b8409287d1011e052c09480e106322bf400a8443090636f454187430d1a1d6c51284c6802b030c0608293002a044c2b985710929044e2dd892905061a5c6b04105800e03cc1188587020a044c2c7850f14e212f2089c10501f6163c07982310b0e143c00385370b8a0f3c67e835d15d60c6c579803315ce05340f7808d15c2047c18c8499033637b408984431cd23c3c77a419b8d262bf2089c58f0a1e2bcc2e2853706321264048811f15d62b9c0f7814d14e201b46f6844301e2030c6a98afd04f6338c26981130b720fe47008d6d022206fc6ad85790bc60fbc51d41138b6e0924691408d806609fc046410581f6163c07982310b0e143c003838b020a012467e8ae715d62b8c03480b51b022b82082c2310b0e143c2e283cf19fa2b9c1ae8aeb15c60c6c579803303de2bd4174811b00d2106c24e81050b1616345378a6b0a6e0d6422384450f161e640898efd15f9044e3bc877d0e9e22ec3998e3b04860e6a07dc58f01e608c42c3850f000e2bc2079c1131a06163c3e383fb1b6201dc6eb87d11976066c144837f024a030c7748443054e0b2c04183cf163e2cdc5a68b6b16ca0d740338033029a12746f68c8106b236f4346808501f61d2c1aa80f30e3e079c0078d5f03b90b2e7a28d1f08a61a5c25542a7824a0dfc1448b27174e2cfc24e80331b020ccc3398b8b17623c641e58ded0d1a0d3c3b78a3283371f1c6d8811303360dbc17c815c83371f1c1fd80771b62163c6eb8cbb14c2081423f819b01062d8c1e78b1f06ba2cdc5a68b6b03de0ba424e811b076627ec4fe8779091a27fc25d86c116e9066e1028b7b16d210bc5938b3f16aa06bc17489cd13fa0b7412889f88227066c2c787c707f636c403b8dd719760b540cd83fb0f8e36c4097858f1bae01d400d8113040a356c17c82a70562185c2b2829f05960bbc0418b63079e2cdc4fa8b4c85df020c58241138216044c09084a9094e08143a082a685971f1c0cd812f07f601dc6d8858f1bae32ec16582d586fe03d477442cb961a1f1c03a801b0b1e375c1fd820516f611fc15384fb09de0a7c72e8d5b0562159459f8b5517160f2c4fa42a78b7624a46cb408d823a1124046428580d202d20cdc58f0716066c0418b05166e2c7c5a68b6b006e01240338087029a103c11486cd16ca1de41f082ef16d906ce35e89c283372da43e3858f07162c345938b3f16aa2e9c024803300ce021c0a681e9093a1b3436887790dfe1c6c1ce812900f208345f88ed507d22e2c1f082d4800f01bc00384ff03361f1c0ff81a51afa070c71789291192047c63d419b800e01bc3e381ff1afa070c7178261147e0ac428d807f00de1f1c7a7827b1afa1a346cd83730336109c5c58b7b164e2e9c44783cb02360ca46f7874f0e71001e03f8006816b00dc0a682e903de045c04382a6800f001c02584270b1e3404118820107020bec2c3847f041a087c10d8b8b036602d45868125152a2c9c5d387d1093a0f2c0a5812900e62ea437786f10ea61e241dc84c70a361a942ef41b3840239a4118858705f6048454a87d901ef38042548ef6816b3c645938ba707963b5a046ccd907321d2c02d8de4800f340403780071716360454a82310b0e2dec16584bd164d001e5d38b7b1a023c640038b3f016a2ea424c811f01ee0f2c04e803b151e2a4c118842700ca14dc1c585990b8a03c45aa814d03de2ec43498a830886111c2228d53018609ec67184d309ae02343838163035a016c0d985790a3637bc3a882850f761edc3e1860f0cda25ca046c04b084e01941c5874f0da61b341db858d011902d65bd8b2716aa046c17481ef03c21de4593811b17523bf45d84007967e00ec586811d089209fc1e58cd907321d2c3a4805b0e1e1bdc05a800702c607bc5aa4513911e2c9a25ec58f1e8a13f41f08513025a04c40df8a43097a15ea289c4fd08323ccc1f083a900260054141864d187e19fc72e450f9bae33fa165c06707162cfc5868b5515e200dc04382e9029a07bc16544f182362c9a276cefd0e760caa275c6fd0e322b7a274c8df0bc5133e1018393004e24b20aec12f02b912f62928ec6847b1274018841308920f2c25e8cd916f61d2411e8ceb1951064e267819289a3049407943f387e6301466644b39eb20902256c5e11a62089a1fbc3f71149065e12481970d3d126e0368d6b04811136742804e886f01ac1248d230d3e1864321843718d204fc66985de886f063c26789e0886725f44bc854d12fd058621f809a82ab01ac2c78d1f199a10e4020850b083217040b08249096231a40aa8c3e885f07ac0fa8c2488133d4463281b5185110067a88a4687ff2cfc0f48b5482ab05542688529064e06421fbc2b3120e34c21f9c58f0406302a1f5c49719f10dde0788376872f03c44ec4393851e04946ea439191521204666431995ea0c645de438f824a22d21c6c40f1d550dde22b8eca86df12a467c42f3893a3b22087c12105e6043a1aec40d081e2e321a4c01313d10d063a88dee867f0f84454433d881a304a142c49b05090ce66b483a4865f134c1d6426b84d61d9a18dc31b15d90cb6208840f176d) (q (ReplayFast.packedGroup 6 0x2e2c01a8ba7152a07fc0968007075e0f8c4de82310b0e2dec054803d17621a4c08b8b2714c2223c5138a2b01e225c402d89d11d0a18f40478a291dba1aec34f8679145904b610f837b04c5045e5d48299150502a678c8ba7161a336408e84490e9233ac25f8bb08073001c00680a90202271c2cc804300ee36c463e8cbb0552106c1d780f7137a0d7408b812d04060dfc143803905de063e0928f0d11b629a2096c101138e166402180771b6232ec154841b031e04b446d808316d62dd44e28b1f093a013a096c101022e0d744e3841b05de00e6041803916d5045e0418b64820307fc06f40f787220032054c007075e00343e384f9137a166402180a906fa0e0417d8e2f043e086c0d6807f14e22bb457987d9020203dc5704101806a012466c82290e9a2b8c07dc6e9024204b40fc40f7807a0a3c09287d11ba502a600687c709f20d7400383af137a106c03f8af715da2bcc575803501522b8407d803d15e62bb41ae8af515fa126434982991bd902a62248cd9023a1d2467584bf15f901c639f862c80732dd411d8cd8805f112401c8358801b001c1d7802f1b6201dc038800d01ee07344de83e307f631f465d837f015210244e98b6904a2276a054c08300e203dc003802f1b6201dc00681cd07f631f465d80a905de0b545b28101166d02a61bf81250fa202a2080c03707162c7c5a68b6f00ce021c0a68bfd067903de0068071000e0ebc1f189bd039a081407b8b7b0812273c2178b6881ef020c102818f039a2cdc5238b4d03de273a05ac18f148e2cdc5b78b4d16ca0d7407b400d80e200bc03b8db1000e02d40068125039a0fec63e8cbb0fa20dfc054c28905ca120c061400d805e02d42c7806b1a3e125c20c807100ee36c4003838b039a0fec0cd8409152a32ec08b837f16d22c345938b55167e028c1ff8067010e0124018814d0daa1b340068cbf0e1e1b8438084d302c6018c13d80a901ce0404172812900ea003c24683a8833701c400382ef0336020c20d838b079e01240188b1f166e2dbc5a68067010e0534366876516d6103c7898b74833701c405a83fb005e01dc6d8858f1d62045e0978075001e106465d849b06fe0ea41d684891dd102d620c8071005e36c400380b5040a045c530819b16f607342048b69085e144c4e6419b80e2063c0178db1083202d408b8a6100e2081400381cd0106100459b8b4d163e07bc17489cc822f047c126815c820b0dd412940b580e2001c01783fb022e2cfc5bd80070812012410283fb039a163c0358d1f07162da41ff8b0d16aa2a54422827f016a272c0828b26822f045c0c7c08316c5045e1778205039a163c0358d1f092e0e2c024808300622a0459b8a47169a09fc08b81ef163e272c082cd6b053e193c7294071805e01dc6d88007075e08842978d890a62188c665402f8f8e001c1d78071137a04140cd820107020bec0928a97041a087c10d81cf1b8a0b5c0a580c306aa0d2c09484430d2e0bfc77c802f031e2bc45c58dd91e32362a0c7c3af137a063c67e419b80e2001c0cd8b7b19fa0ebc4de81a197162eac5aa84df036a07bc0a68f191af5066e0038071075e26f403f8cfd15da2bdc5738aeb06ba06d407b4105800e01c4082820107020bec54b820d043637141d789bd19fa063c5788b0d17562e2c0628f191d4e04843a1814b0dd638d20c7c41b06ba01fc0198aed15ee2bf411d826e82cf393473e4105800e0ebc03889bd020a2dec5c58b0d007233f45d58b5504fe137c0da81ef1e323782082c007075e01c44de835d19fa01fc5768aeb15c22bdc573827f036a07bc1c340718462161c003841900e232d427a810504020e0417d812504da2a5c10d81cf1b8a0aac16b845b01850416003841900e232d4269803f020a2dec22b80f10a1a044e67e8bab16aa2bc45d38b27006606d40f7814d05d2046c0b381e10e0d04160038419075e01c41188d59078a0e8c078803f08ae143420d807f15ee2bcc07dcaf515c6126408d804f15f901c620c807104020bec1368cdf043e001c1d7858f01f501c6003810500e2028e1e88baa80e32dec1c58cfd17562c345aa8af1009206d4019827f00d207bc0a6842702c62ea45d387070e1a1c3c24c811d19e21d6c3668ceb0dce018c0518c1d07d208d479e86a500e2131a082c3cf000e0e2c67e807f15d62b8457b8ae7009206d4019827f00d207bc0a681630e0e1c3438786cd19d61b9c57a8af300c61264207811d014612e207dcccb0eb903de0f78e64818b2c9c5c58ba7079233b2027c40f0d26220478940159bb62d52003c01509fe163c0038e671b6201dc6eb83fb19760aa40e2833f01e603141e7808316ca2dac02788db025e0bbc03a8cd913e61d0c3f78460809f2d8c65d81c505522c7c54f8b05007a0a2c0278729031e01d409d881c818b005419f8b8b002a001c73383fb0b1e375c6d8807709e62e9c27f8cbb038a03cc5bd8f1901ee04bc03c8075018a006c4f9889305b20a340f3814b1cba04541738b69175213b45d840f789fe32ec0e280f301ee00f4077828b009e063c03a80271baa04ec39440f7974e245c593823d161903ce1018e4e800f005427f80070b1e1f1c11881ff181a06946cd8d7d1e9e070c2c38e6912520ff4205803d1afe0dec309868d1a4623246ce8261034219e474782b10a362bc420d83cf1bde1d445758af315c6) (ReplayFast.packedGroup 6 0xc1c23483bf00fe0f145f08bdf17a23b5c5ec40d9801a07fc09680d9001a07fc740803d19a20ff42c78dd70462161c0138d4d12660afc3e88229827a305a06cc00d03fe16ec0d580d90227087c3bb8d8881b300340ff8e81007a014c66883fd1c26163c6eb82310b0e009c109893301b2044c24082a083c710cc0f1855b0bdd078e4df8551137106ae01e8eb303c5009e01e801b004e023c742818905160afc3ec81aa842700f44998212833700340ff819a84270afc6a684690fa203920f1c03d1baa36cc063847300560efa0f0cb19023a2eea098c58f1bae078c1148130824707842d6831f14360c2c51140538462161c0068053024608a41094235944a28ec50484870d8228f2114c1ff054a068414d822582fe16ea109c58f1bae07d4098c1ff0b7624a4433819104cd048e2c78dd70462161c0068ed10132078c2848d0502620034118858703c60264036858f1bae048c108c1c11a9a0912091c58f001a08c42c38dd70132048c0ff82310b0e08161338261070604ec0a1821b1a9a305c15f41e38132163c6eb81ff0b7624a40c581910263087c0988d5d1b110646742878f1d1d02662c78dd703fe004c0138095013206240c88dfd03823a143ec86aa824700342c78dd70462161c0ff8ed103c6142468283691c0204446ad82f519f6343c7428e0280a7163c6eb82310b0e00340ff8ed10122047c02981e3043e04c428481231b1107d60ff850902fe349c13341e3847216ea0d0c21f034107861b98a350b59014e048803d0462161c0ff8103018e02fc0158473077e00740298e85031106866c4836504bd066e10f8d8906ca098a089c58f1bae038410f829081c303846a683be820702440368295051634146b68c7b1a9a092c2dd40ff87ae3362073c3d7153d031623d83c2816b1a642e040ad80a229cc134402f823a00ba046c14d03de0232050c40f1509022e11087cd19aa3622006c0ad167e003405680071731003604587c7015a0034548858f0a4634c46eb81ac811738b400640899a0a354200accd31b11003604487c7011202b420481cd001a2e2c045841916d2163c0b2801500ee2d5454880510e0a2a5465d837f0f7204a46d4820d164e125c5d380a11aae2672050c1e9006625dc0928b0d073a1c0c667870f0e3e1de46cc8bf109a60fa4050401595220052045c0ad16d22dec0fa87c70f7236c40978b55164e0ba41028a611399022600680ad171602240f380ad0b1e08c42c38dd70832337c24d8b2709a62e9c5d48e1315e2011c215812b025a044c5bd826d05f60e0417f820d04362a5c03981cf05ae1bb41a586fd024a0e745864089801a02b45c58419175606d40198ba7175212647098af1008e10ac05a8b270256022410082fb19be08342698b5519ba01ca044c0ad164e2bc40238065175606d40198a8f15262e9c5bd811b16aa044c0a682e90012137426a81e1020603fc38387030dfe1bb40b1871f0da201cc13e81e30112022c10882130b1a1cc2050c3db014102d61188587002b0f6c00a40a1883216e431083a4802b10642c78dd700da126c68f85b907520e94007864d03a6149c682400d815a2e9c5d583d7001a00545b4400d9e3202b45d58c130e9a1ba43a1874b0e1e0f5c0da84df00760e541c48e1315e20194023806301ce02d40f38b55001a05345bd81690d9a0bec1c0827b010a028410d8267161a073c09280c3017e11bc0078333077d02d6609874b0e1e137c7758b54815b02b467e80ad000e2cf47098083166d02b60568871015a066c709808316d502b60cd80c500a201dc3eb80ad1c5a271a056c08316da10743dc812f163e127473a80510e0a02b4094853707b206845b280b5067a39bc3a182ef0eb60ccc70a41a181062db420e87b9025e2c7c094841907b6359c5038e251609053e092814e818b1f1c0cd81a10b1e375c2cc804300fe031457b8811043e06b63df8053035906860d081f980fe2bd20d0c19b1cc606841ec8a8683bb0b1c6a041a1883a066c7318419081e1664021807f15ee2bf478987670ef60f6c6b381a115c22bac0e2c11d1df906fe24e811b009d06b66a681bf0ce615f20d0ce630832163c6eb820104da337c6b484f50a0e113c7778d068337001c0cd81a1034b020c5b341a1800e2e6c5ce8499083a163c11085e30d4a01e4094812f01be0bec2638b53164a079c5bc8787023613aa0cdc007031f01fc577411796b21da479840fb882603ea082c473077d03ee492877f044903de2248782818b2b945768af515fa00ec26f840d07a638fc31640a98c1610ea051c9070bc902065cc8aef01022d9a04ec41d08422f9a01ccdd714e900360d08b3e800f02a4006810107f601dc6d88c7d19760aa401c800701462da45d581b701ee0274101837f050e03140c78b0c818b2e2c01a8049174e3364062874d1dd21ba46b8409d8072003407b8b8b000e0ebc1f18bab015204045b481b716aa2e9c05183fb00ee36c463e8cbb055205645bd81eb01f6027414588db164e2984447811b0766274450b87390ec60cac16f8a2881f72dec0db8ba7161a336454f874b164e1c940978079041a2ec430481048153001c1d7800d0f8e13e44de82310b0e00e45788bab152a012c054837d07020bec71787d9035a03ec58680eb807a0a3c09280eb1ba503ee5c58035174e336406280fb0e9902a601c800d09f2))) (q (ReplayFast.packedGroup 6 0x9e6a68d75057d00560058125002a002c006828f040616c40d540158b1e375c005800d051e080c72c8355004e007c00a402780160034101828f06aa0d4c1af80be80470c1c5bd4015802600f4063802b1baa015467b8189003a0412005c1430b1e003404c8509002a00a401383fb0016349c00f8023001a00a401380990a12002c693858f002a0fec00f80131cf602f4088891703b22912009c0131d35002e00a8d03001a0fec2c78dd70132142476880b90b62002c04481968173009c05c87ef002a1f1c6d480df026202b205cc0150b1e02e405ec7c700a201d409781608173005401480b8803f31a416e801e81730c1c52240298b1e375c00680990a120054768859902ea06142da831d011200a46818d510172042401640b98b1e375c21f80dd013637f44d282a9056a1a0c78480b8805302642c785b5002a00a41e08d031aa202f4274805106c2089a05ec099005200541e0858f0b6a35442748361028226d2014c01502120264006817d0306166418e858f1bae03c40a580c3090200a4070408980da022204cc0d7002a02f463487230962003404c83fb0b1e007c16b87c7148a014403a878f025e049c0ab830681cf024c5bd40d7802a02f4634872301320fec2c7801f05ae1f1c522805100ea04bc093891702c2043205ec015017a039c00a83fb0b1e035c07a819481cf039c00a8141017906566eb8029057e068c23e89a481cf039c0a1c0150331039e00a858f029600a40738cd519f6178c11580150132163c6eb800d028624a40c588c90fde348c33f8111122e25dc0f189c718c9050e76885b7066e089c6a88195032d039e00a809901ce1fbc0a182350f8e36a42ee80ac81cf166404c858f0b7210641fc80e7001a00540a580291bae27cc08180e1091a37aa070c1030a560efc070847705c902ee05d87c68347015407040e79cae039a0cccdfb0f8d05be0098eb282af01ac2db815702dd06560978e730216129c33e827903320d220bbc0dd0059044e0898dd1142e0c5450f417180523a620b0cd5b1a2229820abc16102c9050e5c381e103c62f2209dc3d907aa327a098c5dd0469044e4d789a3061e2662073c04315962b7455a8ab116f6039c56d410d82ae26544cf8309132d042602887c682070f0c23a81d281bf32245ba40db88b2030a06cc6651cc1032e73a82c08133005404c80bd8f721f1a05dc077197502e611385e2813304f4013c58f004e00a400a8e990f8d023e0298b7a804f00540138273001a0a2c3e3858f1bae003404c808f057e088c29585e0813301ac01e89330fd6084a00fc4b1003e0742014c37106da178a013c00d01e23754061801b08de12041df401f999200a200ac00d03fe0054013801f0342044c1124027802a00340ff80df03ea009a049cba7023a2c32013c1ff047616ea00fc015001a163c6eb82310b0e07fc01380f10516353400f809902fe024c06c8260813308c42c3858f1bae00341458d4d01e207fc013803d19a20ff4123893302e20afc60b80938276099a00fc2310b0e163c6eb800d002a0a2c6a680f103fe009c01e801f16f63b4408180c114c211c402980930496036c411881f101a19e436f889a812708c42c3858f1bae00341458d4d03fe009c01e8cd107fa00b40b881e31755014e2788ba6802b00340ff812d001a07fc00f858f1bae08c42c3809301720054093806d013208441024015801a07fc06f8b7b0462161c02980150175014e0ff80df00a600563c780150195014e0ff858f104639ec05e81d900a6245a05ecdd71ab629840848cfb0422380c35140bb83fe39ec05e80bb122d032e0ff8022817b07fc73d81d914c202ee04c810c8173024c00681ff01be007c5bd82310b0e16ec098818b0f1e049c00ac3070ee60052049c00d03fe163c6eb82310b0e009c05f80f1012607047428d4d0451024e01e82310b0e06241338261003a0e0c09d80d880a70264088401f8b1e375c1188587001a07fc029801f0a12032c093803d028602e405e817702fe02ec14581a11a9a093c52c8823012619e467d8229057d050e00681ff025a003402980cb024e00f42c78dd70462161c0ff8027032a0e0c09d81431a9a305c3ec81a2832b00340ff82310b0e163c6eb80530196049c013801f1c26099c10888230032054206dc4511bf9036660b87d881970364006801f0a12384c0ff80cb02fe349c54b40d9801a00f400f80d902ee07fc11885870b1e375c0bf81a1004e0a2c6a6802d1c26085c0a840d582fe099a065c00d03fe04b4029801f01b2245c00685091c26163c6eb82310b0e07fc27c815914c2036c48a819502e6060474289ab0196362466989011046189406a865104720c84189898301d225b211ccb8717021bec303896f01d226ca0cac1ff032a008e2d880111a5e09240118188832b06540ecc321131e3b6c4c24195970e2e04303897b04c226fc2ee893881b7245c1188587060e2e1c54b817303023a1448881d901b603540a540d9801a163c6eb81ff025a02fe01e82310b0e009c05f802b00aa1f4200fc053001a07fc2dd82fd1c2603640938917047608e41ab821f06f636241838195170e007c3038b80803f26344c989bf133626dc4d482c9003d08ee3278d270536070454b423980a60364093800d03fe16ec17e8cd10816384c2c78dd70462161c27c8db303163a1466985e304b2) (q (ReplayFast.packedGroup 6 0x1c1318e1d046a0b6a006c5bb0a1200543e3400b8176003400885bb0016187c76180d90036038c0698207028e05040a484810216030c48b81d90ab1038e15582b7070a0aec003822f04c1002e2dd84f70022003400380e30e46208c1bd800a81c71f1c008838306f635342dd84f7000e09846db81028023004400ec65f0cc20072008c011017707fc3e340998d661ab415286170ce9008623b848d077d00463e385bb0a1213dc00680071046099c0e086b101a6002c15a8011046a344c1314011970e048c1b38262801b00443e382030b76001c284850b1cfe0e044de800d0d660084358817f046a0d5409080ba80430e0454b401180221f1c330865f0702007611a8aac80231f1c0088593040616ec2848d47080e13dc28580071cfe0e04006800b00561ff40c382871b6e08bc6a683c3087a24ca008c7c7040616fc1fe85bb0a1213dc28580071cfe0e04006800b152d00361c085bb054a19d4006825f053a02641a6823505e20072006c2a5056a0e041b38d1306a208d4090801c801705cc0e088171d0a06040718ee2800f003400880210016001c0c680888203103c78940f380d20a8a070c41703ad035e20b8e9e81ab047c09940b5884a02d2065c41705e5031e206826e813b0abc04e40b980da06a205bc5ed1d2502d61c583b481470f5c7ae409d85722922045c667127102062168bfa80b30274651842b17c90156247814a8043001c005801f831e2e62008c011001a007c20c8101000e002c006801f09f2020200fc00b0b32001c06a801100b2028c0068055011611942c783e30042007c4eb40a38b62035a045c58f03fe00e6110803880b3001c0058081001a07fc02a8007001600442c783e3173e016404587b103a9016602a800b0022028c6698059016e09642f240598016001c0088055001a2e7c1f181ff08ca032c02c40978c32188c34f408b831634744eb4055801a015466684f90832001c00580110116080c602867d018d022e006805509f20384003800b0102003427c8599000e002c06a80110b1e31a40aa8cd3055602e202ac00700160044070808b001a163c05a8055040616dc0bd8b9f086e020202ac0b5000e002c00880e1001a2e9402a80970c7a00a41f18c691416280c66986bd141901562cc80070016035400880b501c2163c2588c6919a602e4170800b07c6003400886990c7a163c2ef813f032618a402a40b58016038400683e30052022c0ff81bb000e004431e8b9f0a8604fc31486190c461a7c0c9845d0b1e00340ff8dd719a2102c2cc8007001603540968da1174a125422f8b990c0e28c452586bd0169038607980e1000e002c008800d08320204080c06b04920fca079c08b000e002c07983e313ae2e7a079c08b000e002c008800d1a3a34ec321818b01e616dc5d2801901f7092434f40e199de003206ec76f06ce1792045c00b000e004404585b10102035e2c7816507ee1d72045c0110b66022c0968cd28117002c04540bf984202fa06ac04315b1032e10d826081470acc1b283610145031e0b28080817b2e6c5858119164902d65ce8b9917361264166409796f22d9c0f58b528117163c3ae40118022002c0038089834a2e6202ac46d05d500a61e288a913790086652808318bd004600684f9001607fc2c785bb0eba142400389bd07c61dbc5cf801500220e040a3802102fe01644dd81a704c100860898b78802326f45cf83e30022099c0bf834d16f1005648a80968023048c52e817f0aba097c0d380588017002c008858f0a4634c466982b08023002c2c7800d09fe35f42918e2d095a06f46a4400b801600541fd8011004239d41bf8f0880431f1c00ac0110702002a008c00d0016080c00a858f0b7a004406f800d0a12002c0088203002a0fec0148ed10b1e008434b80191bae3544317843f0f8e01446fd817104963922014c00d0016080c768858f00da354406584a709520fec6828dfd0169008600a800d0016080c6d24011801a002c00a8ed10b1e08c427c826d19a2280404585871bae37f4284808908ce0044010840500323bec00ec02901750046768858f1bae3344284808904da37f450082031aa2328421f843900220eec12282668023163c6eb8dfd08ce004410183bf003a031c05e85e3043e015417f82870695031e1a38145031218f424a40bf806a2fba05ec20319a61dbc11f81a0817705445f48b8b182a33b461140979222099a00ac0150b1e025c669817103361f1a04bc58f002a375c00585b10d2e1a641fc800d04063b4467d809707f618bc23380bb096231a41938db3077e12040b7844081770fe446488930175025e2c780150bc633ec6eb800b0b621a5c34c83f9001a3b441188e5b043e161c6a682bf0c5e11ac04b80bb877e120422040b998d212c40e88cc9033a179a00ac00d0016163c6eb801504e60a1c05c87b1070202ea05cc00b001a080c00a80bd01721dbc0cc83508173347405c40bd801a002c10185bb01aa005205cc23501bd0056005801507f6163c6eb80b906f20dfc05d40b9801600341018355002a0662014c13b1761005600680290382002c10185bb02e60604118858709a6163c6eb801508320ff408083811cfa045409080990bc60154246823517d205446108c1501f6324a04cc381069a0dac342802a80ab087c3ec8d4d01c60efa015c38102cd00a60068e2f0015) (ReplayFast.packedGroup 6 0x4c65bd8389011e04cc78c8130826730842508c1e8263162403484290de60fd438f8ceb1dfa307c0688c3a825b0f8c4de8a4f19863afc4608a5c824710a417d808b16aa2e9c10680690b12126407dcecf11a503a60388029007602ec02886a716aa2e9c2c4849911c501c60388029007602ec07480fb16d217c45d58e67174e2dec214841309320e245cc8b55167e0f2c0a681ef01fb16244ad8d350b9a0d0207dc03b0be2161c01480bb152a2da45d582011cda0bea074c071071200ec2f88587005202ec5d58b69085239dc7338da91cd208340f3808b174e2d544b08b3e81b339dc1008e6880e300a45c540578eca118a014c083005200ec2fb86a70176001c019805716ca00a4019803b0bee1a9c05d800701b2015e1c4840d07aa01c423187670eca13046de839b09ca135c0858959149e0cd4247848d08ea25d45318a5300ae195c169843501d1036605d803b0d4e17dc01480fb0b32010c00380d90cc21acc6618ebf0d5a387409a8e710c2e188c1318da90036079c5c48e5d16ee2d440458b8d03922c8a06cc95d12b22d445c680d90b1208347608da91a1903ee019803b0bee1a9c00382fb0116083470e895d12b203641ea807108c6293c3b38765091e1234240847509820cd44ba8a6314a2294c1cd80570cae0b4c31a843509ae03a607e8eae81b310a45c680fb16a100a601480d9166e02ec01d85f70d4e001c59d840d006a0f542318767098236f41cd84d301d2042e3598e1d1b5d03a6527848f091a11d44ba8a5300b6033c4f780e9144228642dd825b04690366014803b0bee03645b2840d07aa118c3b384c11b7a110c5b585f7081a118c3b3877b16c637e477e8b051a2a271206cc0bb03fe399c05d803b0bee1a9c003808b01b200d41ea84630ece1db426087610736134c2dd868d1182025c3658a4f06e60f8c1318db7015903662148b77171a2d445c883d9055a06fc5c48c79164500a601d85f700522cec1c4840d07aa118c59a8f11168100a601d85f70b32010c0148b65081a00d41ea84630ece13041cd84d316d637e406c8b04805302ec003838105f6042c7338e1d0cbe39d401483e30211044e3488a1281f7162407d403b8222020c003803b175d04460038bae82170bec10e821906fa32ea01dc0bb0216001c0888b95007605641ea8bb916be2e1416286931506112458b80f102262cc409780d5823e03540a54113881a046c77e83b30ef104460038b9516e60f5401a841d17722d245c286931cce2a0c5e38443089206fc58b8d151661042e05d8587000e022c0858b95007601c45b9800704020bec10c821d155239ac5e3410b8176022c003810b16e6001c08883d30c5a1d9c2608bb9169200d466c839b162e134c06c41119692399c5e3410b800e2e52069c58901a61aa205dc0bb0f8d040e03f8afa81a71ed42eb40c79426099c0818a3880e30f4c03880c68177022c11885870016001c05d8b8b071233f45d38af1175e2ea424c810b16f6034c5aa410b95e2011c5c5803b000e0e24100838105f62a5c0ce8baf15e210b40328b55045e05342c487350e8a1e1c36c8ef3010a38dc59340bb9eca21c40fc80070175040e18b8a19144103ee6e58e42817701fc1ea8afb1b0602ec3b240d3885a05342c4821503de256a05dc16d131502a600380d300561f1a008c011015202ec632402b883208041c085bb0d2216fc28382350b2619d468e82a50055034e00580d281ef1ad450840e3949a28c435c8a4e81a71f1c0038201070216ec72586ad046a191400a40c9999a302c33d8c04817f283c35e8a04817717e465b4053922e034a005c00b0f8d004e23383bc8017001c005801303fe13fc0e18e691b363864717826118220322009c1ff0016001c0098ccd1816193433d85910d3e38bc17d81bb045e0adc61f40138026002c02982db011607fc4948007118202fc1c085590c2602ea05fc1ff011624a400388c104c603642ac8cf301773c0405d8b55175e2eac5d48b2705d217c43538a2e817702ec78b8f65017e1d941ea8430817f3c5c03f8ae715f62bcc48d8ae280a7002c003868d05b6042c7b2807f07aa2bec5798df915c1004e285808b0a1207fc00585b10b5e001c071861307021a7c2ac82db0cfa004c78080fb1716014c05f40138016142407183810d3e19f430f80070a1607fc16d837b0706184c04584d30d1a0a6c00980fb1716040c1f68ba701ee2c32009c115122e04440c8801281f73c5c08940e38a1216c416d801901c603ea05fc68b174e0f5c05f4103800e142c16d808b0d1a044c5c5803502061a2a089c50b09a602ec3458f65006a0f4c72240e3800e07fc16d826304ce06ec117836702fe3c341a581210a16022c346800702263c5c07141138d1a042e5c58bab006a040e1eb8aaa81c7142c26980bb0d160f6421887670ef6130408180e2821328c452586bd149d04166db89e0820700d41cd40e399822e3c0508b8c81b303c426740d3937e06cc4d440bb8c0e17dc5e3400b801635f43e3408b9e320d745c5400b80161f1a006c08b137d002e16d800b001a07fc2dd80070a12245475f80d3175607fc2dd850b07c6001c01480bb0be22eba069c00b001a07fc2dd850b000e142448a8ebf003e1a2c1f18607079a02ee5258a4f0d6a2932006c0bb001902a62f8860918cd004630680a90bee31b2006c7c7001a)))) (q (q (ReplayFast.packedGroup 6 0x2e4408480fb018a2e22089cb5102222e542c4841f00d22ddc2078b930b42132c07085a916461e7463c8b891c562e3a088c0691512103c0038e1319fe2e4c5c48b8f172226f42c2838b083612642fe88a0818b07fc0288e77197a36a41c181c101de0a2c47b82e5018a09a2082c58703fa04147b28a8916a201a473f83811b1a3c345ca867f022216245c481091722070c6bf8e190d35044663c8e1b1b5104160fe85871eca2a245a88d8d00d22e542c480fb1722399c5cb832302162e241c583cf0209042e0288e0d171d03ee20f85f307b204245c48c79198203ea084c3d90be60e2c082cec1171d03ee2078c790f722e3c59181291d223cc207bc7671a6a2d42074c49d165500ee353803a81c706c42cb40db8842107457a40d38822106c1e38e391c61033e6bb879d1d7103362c18aa681930dfc1bc82be818f0efc7058176817f0a4c06d402f893200ba054c3c5013b146c1344099878a3cc204bcd7315cd01ee1c58d7280c30e7c26684b31b6d017609288048057105c5d3402988de281a011c34b004500662698626802b0f741044011801a00940038391002a1a9c00c88c100560044014402b804a006400388c1002a1a9c1c8800d083200ac5d585f100c2298c5d58097000e17c43538b3f036a27bc40b8a5f1c46151c5cc83db149d00ae01282310fe6006400388c1002a1a9c1c8800d08320c0434b820107022eac2f8806105f6099c02e819d138603ec54a899d039e034c7824019800e006400880250722003401586b31d7e026415982a503961024063402b800e006400880150d4e00941c8800d0051006600a802507220034003802b16f6006475f8099013900665d386a70d26006453240538b22164c168404384621fcc27e8f3507c2198c32f85768053073420489ee803317c45d540158222003600385990086003400a802900f601c43e386a7004a13f400388c108320324799801906021a5c242846f090616f478e897514a6298c1a289c3019e014a03dc00d00f60094014800d138e1a9c00388c1002a10641c881cd13de018453185490aaa157c52f8a5b149e0f6c1f840618d4e0182029c1dd144100a62cc8043004a014c00a800d017e1a9c0038029004a10641c88061039a29140548ebf14ca27bc3498c2a815303343e340298b32010c0128419000e02a463e8061019a0dfc1bc814100510336003810b0469031e4ea89eb0d8627b205fc00d00f7001c038c08316e500a62a78cba802b0034003860d0bee2dca006c0290b32010c00a86a70bee003403d8007004a01c427e80c907223ccc1f08f3f003211542418c050afe2ffc2ac829f0cfe096c5108a2f060628e203dc0530049003600a86a70bee001c014800d1182009403d8a63012e0e4405f8141028e05242ca89c9138625d451080cd03ba0c343098a2e817f1a9c2fb807b14c60e54003859914720b3c05f8a5b018e297c6db881704c9031e31984c90a76139a05fc5f70d4e08c420c80070a0e16cc13380c7102e2e047a585aa80f7106431e846504ce16cc05f400d804a1064003800d1d7e1a4404c81ff0139003653280250832001c1c88061046a0e0c0a08147029227240068975019a0c945108d091a7a1f0414b40618132124424680bf12ea293c488806113dd00560148007002a040c03d80c9804a13f400380971e660f8423784830aee15fc50388d680f700942cc804300a73d1400cc4fd1e660f842418c4b0cc615da00ac0e90052005400c85b3000e230401285990086106404b8103017e2f1c02983830282096c73b8f630a662782029c419017e001c0648255102e150c65a8481075a003c03d812f027a014a064c10504c902fe241848d07490276003809c8033001c0748029002a00640a0825700f2040a00cc00701d200a400a81ff0032027611a86b31c3a3d5a00cc007013211dc24680e30206281c1e78ba2802b00942cc8043000e0054064841900320c44081824906c61a7c30a8643013a0e0c05f4015883216ec2858507002a0c4450780f7022503a600380250c0e2f1c08184fd005216640218aa91e660f842378483189615dc503857f1e8a067c05dc0970a69027604e8cba80e31a044608f44805302ec0128007040216640218029072201c427e8e691e6a0f8415e82b70cbe295a038c3010832080434883810d4e0bec133819d005618f407d869700ba26846e280711dd208ba038c2fb07020804133819d039e0b5c70d834a80bb298c51c813d028a22bc4e4897514421be402e8a5109020422014c025000e00a429b807080530bec1c0820104ce0674012800701761664021802b0d1a0e4407d80291552034c08140bf817e044a014c071005203a45dc40fb9ab20ccc0e740e9881e2a14675876b07b2118a05dc5f70c0e009400380718b32010c5548f35178d00a658b8bb902322cc2012c029175202ec038808b00522e3c5d98007178217dc78b838918f22d6401280690b1237e445083eb1621034e097838105f63d8c7078ee880e300a45d48029000e022c5d98b2b1e2e2e3c5e08067093a17dc1c48b590b120f54450403b841e034a014c071005200ec0458ba7171612641c48b55012701a42fc84290b12083c07d407180522da40748071005200ec35380bb000e2e2c1c4812316f604b45aa8e6716f601a42c4813102b6022c5cc8ba719f238ac34980931dc9) (q (ReplayFast.packedGroup 6 0x107c2e283db140e117c1348da9043201443828e75004e1ee40948c790706013c5308917024e028423780b10d4202f408686951832260205ecbbf165e1e3458a40b188323ccc47b83a481432dfc583878d1641025e7ac8d1e809f0f6c01f84571aae0eac47b8505041639a200fc01f009e17b420f807f15d61a54573849301c21e8c5718ceb15ea028408a811d0ff22b82027c07f15f22bd40068afc803f013c00f801113160f6c2f6807f15ee0f6457e840f1b061d944818d6315e9013e00f801113160f740278cfd151614140e181fd112611bc1df404f80fe2bd401981f1029a013c5708afd0f3e017c76687a10f461c2c6758163091602c424f404f809e2bf404b8ae2803f007c008898b07b601a42c480bd00fe2bdc1ec8af512063b0205ec5f70be62f22027c09100b9007e02183308023013c00f8011017a03a406a83cf071617b42c180691d822ef45bf84a308f2124a074cb9f16f20f645ce85ed1e621d9c36d849316a502f600f85870022013c2f68583017a0e2c20f840f01d203e40778bbd1656128c140875081df0f3c1c5840f1d8204240338b2c81d30f3c1c5840f00d23b045de8a9d016a01ec07440bd8b0e007c008804f0bda2e7c1ec8a8d00f62e7479887670ef62d4c592806702260ddc05e848b1749013e02783cf003e0e2c00880ef020a17b42c183e111fe03ea082c38b0bda160c0348ec116fe07cc3cf8bc281df013c1e7801f0716161c00885ed0b0603bc07c8b1d00ce03ee7608b5881f329f403d40ef879e0e2c2c185ed00d23b0454e807b1656127405b404f803e00442c38b53173a0f842f6841f01de2de434a849301c207cc3ce87a3164a33c4675812f071a013c2218e3d167903be54680ef167a010428281c303fa224c72d81531db103be546807b164a2e745d28097829a07c424c841f0d1e3b34353879d0f4633c43ad8ceb1b72131c07c80a080f70e040978ee91ec63684738801b1c6d0046008807b012e03561e7840f02122d6a04bc3cf0716025c1e7840f0211025e2c48069177a3b042fb8bc8802301ec5d08b9d00222e9203dc07b07c203541e7838b0b8a103c04b84191b023ccc27e833f088611541d4829f001e39c43598dbf01b6049c48b8a61135a20544d88999134617dc2e4830f17d62f0a06ac043012f2efc5ae83cf071601a42c483231d8101ee5d08b9d001a2e92027c589195e2fc200fc04f00fe007c1e7838b00c32b9c2f6858300d23b0457a404f809e103c0c783cf00fe042457b404f87c2063c1e7807f15f23604799833f008633f4570845515d60a7c13f8a1d0bee054201cc0a9012e161c01c804f019639dc5e0841d0f7204a46d4821918f201440358b5f166201ec0708b17170a03bc1448125018611bc50383c307ba0182065cbc117463c8c1e7838b16be01a476085fd178e1804182404f809e2f043dc812918f22f2c598807b1aae2c5a03dc41d0f1a117c1ed8a06809f013c55483431795013e5e0804f083a2e8c1e78bcb16622d7c03d8bc701962e140df8bce81972d2403d8bc7029a00cc02483cf0716103c06a81290196019c37e86cf073a021402e8b1681ab0e045e38b49155201241e7838b081e3d8c17d821d1c8e2c5c04380f301971d9c3168bce809f2e8c5e583cf025e3d8c5548499083a01ec5e380cb170a057c10e80d5162e047402740d58fa20352027c04f179d032e0978f63070208047748dc51c1e097203dc00d060901de20e84c48073161c70987cf025e03ec082810b07b200e45ce8a9d16b22cac20d8d8d01c207f45bf4039821617f43e7812f1c26103c20e84991e621d9c3b2877b0db600e40fe807701962d3c03d8b7880ef2c742498b2080731f3c09780771c26364401c8a8d14ee160432c410b83721f3c0978e13173e2cb45ad8aa10836038417b8d8c820b161c07d87cf025e04a43eb801b1b6201dc7098105021604445a1871116b1044603385fd07b23cc43b3877b0dfa032c1ce811302222d3a089c5fd07b23cc43b2840f0b0a1c447158b3c822329f458187d105c5042e58d8711163904162c380fb03721f3c09787d7008a003c00d8e13168a04065cf8b2d16b62a841c5841b01c23c243ab8b8109a22c4a07dc1b9000e2f141ec87cf025e04a43eb801b1b6201dc709800717422cbc552841b1b422f3408081bf0ece2e0c37e82e3073a2c5204bc07f012d036e5c3800d16fd025e05481030b0e025c57b800715f203441f08aef01b618040a840db879e0e2c57a849901b6001c57c840f11fe22842c28ae6812f001c57c85fd07b2103c06d8af509323cc43b380fb15de0e2c04b40fb800e2be42fe83d907b62bd479887650932036c0038af9081e2b9c4818d7681a30f6c7618523074e34c40d640998f7204a41ce878d0e02117c3b58099140d002624e858900d203440f7871f00121bca07bc0dd07be3b0a06ec5230f7e06b400d821f01ba34c42f284031bcd03860f980e08153161c07d81051eca2e3c207849901522e241e780f71b062e5a084c4a31b2a397a054c499083e2cec2078da9041a2d442c4814d0212042c5c9826b0151042e63c8b2316a236a41068e7701b239a45bb81e70012256a054cb51083e2cec5c986530bda381c054843082132d442c48b910be6042c5cb41058b0e2e547b2811116a103ee2c381051eca2a245a8806902222e542c481131cce) (ReplayFast.packedGroup 6 0x2eaa027c009152901160048af0805f14fc031402d8b0a1402006c4a10019007e25785a6802b1264049400981060022008c7431249003e2c28d771b750036095816a80130024006839515fe00945ba4009801a0024003803507aa10342c3801104421f5c7098079025204d4097801f0372003c5528ba1177e2cbc20d84991cde2c5400a839b0e861d3c3ad86591c76131c2c0891e802b0134269844d09b1003e1108079025e384c1ea800f11e217f439987691e622e745ac8b2b083601a42c2849d154d003e0dc822100f204bc3eb8045001e006c709810102162d12008c009000e00341ea838900fe21c457c8af515ce01a42c28ec10c022bf2004c00d0b0e0044016806b00120e540128bce801301dc00483d5081a0e2400a8c79005e01a42c4804f00c21d0c66c8057007300e407883811dd101863a784a300c1015e0848b12809f2e7c5ce85f31d8100562068015005e013c5958b25165a126405a404f8b12107c1ea840d0712127414087671b06013c05a8bc8809f397c5cf402f81aa2d4a00ac41f07aa10341c48015009e1d9c3b284c100c23364609802f0b120a04038402f9cea2cd40628b02801301dc1ca8e67004a00240448c7907aa10341c48039005e01a42c4805702da372c6d18ec10e861d4438f8cd9160e2c2c58082711c75015e5a18b7f011a2c42017cb4f16b200bc5814009872a009473380570012022617d821d043208047348aad1975002620f83d5081a0e240048b2b163a2c9458d8b21093201a42c4814d03de03f44504009872a009420f83d5081a0e24033849d01122d842c48d3507ca1d443908e3b00123b042e680db0b12127408d82e91c123262004cb4300122dfa02bce6707aa103402b4089967a2d4c0048b7880ef0e540128bba80d72edc5e58aa507aa2d740358b2f177e05b43a18cd900f600e458a406b97962d742c4841f07aa10341c482810ece360c5e640619e562ef202bce771b520f7c73481c70ce608340f3857f169629e45b0402d8022003403f8af9072a00940a84011801a0044016806b00ae032c5dc4057801a0f541c485870b0617b402b806100ee3b0479880690ece130466c807101f200e45814077953a2cac03d8b5916fe00e42498b110f421ccc66c40578bda107c00683d5081a161c54c8b571766015c594807b16fa07cc6c78e8b1775015e2f6858307aa10341c4813900ad01ae01a83d510e201fc081806115c601ac570803d023e02440788af501820e4c24c844318b63492035cdf915f901861ea806a805b004400683890b0e00b40308bb916be31e473b8f171662070406b8e2f170901866d4820d07aa0e242c185ed00c201ac63c8071965601c458e406b8bda107c033849d019901862f68583081a0e240308c790e862ecc59488f104663aec5da406198f22ecc09c8b28805b00341ea838900fe040c0308870802300342c3802d002201ac5a48ba301a618045e7406b87aa0e242c185ed00ee17b41ea83891d42339c0fd81f10e861ccc3b48b4f16ae29f403d8dad1e622caa016c00d07aa00b46d4820d00d63c845a4406b9b5208341ea83890b0617b4035807796822cd45a1807180d23b02035cce70e2e1ccc08b8b56805b0034008ccfd00fe040c75081f115cd0036006801116d5009e39482be80431624013400d801a00444388587003f001c5db832d1c261f3c0dc8b9b025e2ed45d9838b08360f3c5948b570bfa019c2508585114100360088b8d0022008400f802d176600345dd402d865a2edc6568b9b17722ecc1c583cf0b0617b45ab8bbb00d2118c35388a10eda12843d98b29118a04bc657401f804200442c3806b176e39dc63c8da90552355c00f802c80d701440358bb918f236a45ab820d00e22d04020807707b602f4063407787ba281c2378e3c80e317b420f871103e22ed470383dd013900860088870802b1e545de800d179100460088015004206941c583cf000e2dc45a680690b0a2db403b8ec0804300445b2809b002a0044044807107160f3c0108b1f00ce127404c80b716e102665b68b1f093a019c1e7841b081e04245b78f331b02110c050822d09720bb43bc402180e202240108b710b0617b45b683cf0716103c760810916de0f8447f4021883204bc1e7840f02122dbc1f084fd0752003c03a4015802a00445b240158022026c00a80a90f7a1ee4097800701be00841778b1f16da107404c40a980a233d40788f1b08ae0f6c50384690f7a001c73a85870446037c010814f16c61a4c054402180ee181c6354015802a0082050cc8d160900860508c790b3218140288e750b0e037c34780a91b5238741ed8269140e36dc0d384690c32188c064869b004208d205ec03f07b6115c13488f7075502a64e286a11bf62702050cc7916e2014473a806b0b0e0f6c1348a0708ce028468f8f591b6e33d2050c4190b26312c19c409b80221f1a04bc95d1182255203bc60101bd00e60978cf90d120572013c21511a5007e6d483db04d211bc0584011815200e400f80110b0e009c04d83db140e117c134851b0b8a31e46d487b9041a04a404b80a109c21eac3d786fd0f1201dc588839d165502863dc812918f2107c05e40979b5231e403580d91b6e176c04b409b88ae39dc07a814e809f103c6c18e5f179100b6028806b140e0f0c1ee8db70a32176c3148f590482026c1d0802c804f))) (q (q (ReplayFast.packedGroup 6 0x28424c80651c521de400b806b0046110c2248d150131008e032803d085a03042c480a10932367a00bcf1b199a035440d4013800a003601e8057018e17a4050800d017a1a9c3478097018e1a3c050803d0d4e17a42c180ef093210b403286f300261ecc3b085d30a761b22002c03d000a005c010c2150181005e063807d00c2070c01e858301de028424c842d00ca3b840658695001e02f435088d3112e3b3a007c5eb0179001668081c313cd000606280c102b2028424c803d085a0034032806f042a16240a6800101960484007800503ce07a40f8801700c2031c1c0872f017a1a9c01180210f561ebc38c87350f12079444e88bd00360b9c78281291c4e2a8a011c04f02f217c40128f3700ad00162c48215085a256c002802a802f09ec0a6803d0b1208540508499085a003403281e703d201841c08e7d0e5e008c34682e7017a0794353871d0e3e33ac3c486f3096e2a1400d88f30c82005a015c1210b120854050842d001a01bc0ef808112b61c6409487ab00561f1c1c0814b092202f435686a711a623cc3638966801f00040658121029a00f42c4821501420034032806f07ce03bc0458f1b013200dc023800f0082077c040871b02521b440158085014a38dc3e386af0402264435380bc808309ec0238037029a162410a800d00ca079c0f4804100c202941c086d100461c6c752400f8116011c78d8099006e03bc1f3800101960534050803d001e12d402581e900c2010c02b81b5017a1a9c2f880210f561eb43d7870901e61b943af8169013e01fc031404b9e36026401b814d0b12085403781df0e361c2c0b187c7008606d402b400f808e0484006800f008302840f381e900c2010c3978057017a1a9c2f889c2801f3c6c04c8037024205342c4821500de077c040871b02521c2c0b187c70702080402f8055131100060a6803d0b120564050842d00ca0c0400782370e361c8437a870b00ee01ac78d8099006e09fc0b1804101de06d402b805b1e66110c0004041807a08dc38e8ceb0142071405e403d801a0322017cecd017900b619f80711b02026402180cb050a030200dc4991b8d00662f588d2801f07bc038400d800e031c680800d005a003c00c80b5018a0284215802f0082115c1ed803f075603c46b3812506ee017405f801b1bee1442017c0a10032031409580b5013203341ce8ccf0ef2122c05e402d805e00340168019016a0024062807901a60e2c025803d0083032c07080c0807b0ddc02e8071010a03040198bd4801f0034225801901a200b401e84571e7e2a2c05a800900f2134c05e807101a60e2c34780c103e2003a01ec00d08960344017c02d003202d420b8099018a028403c80cd02560e2c01e8c728033001c0638d01001a112c027802f00f2037402b80bd0bf6028405a868f07b60024060858501b601c400c8041022a048424580e90195010678d800700821a8406a882680331a3c24c842b00ca004c00c8d9e808301041ed808f07f2129403683a8811f07f41c08e0101f100be00380c7016a028424c800d1e36026420b804b084e0e2c03280bd0d1e03042c28d731aee023c6cf86e30ea21de41e283e10916372402b80ab015e00bc009408f8d1e126420b804b084e0e2c03285851aee367c3bc84430916029c0578bd500e22a2c3e9805709a6004a041c5851aee1caa03fc5530d9101b6036844f08aa11bc43182411082388405c80d880b3001c04e402d80de109c02c400d9a0201ac1c48007014227dc063842b005a0314250800d0196023c6f980c0801b00b406280a10856013c00380c713ee003402380b5017a1a3c03f80710182138c01a83890166017c4d3407f8462161c075403d8b0a0302016c0a10856001c06389f707120034078806500fe032c05a84990d2a02f4016807103f600f402b85fb07ae1f5201ec007018e08c42c380f700f20f2c13b80c0805b001c063803d0a1a00b4060407f8122001c06389f70462161c078839300e203040f88585029a028c02b80f700f20f2c67387431c5602d2008c011018d01de1c484131269004e53680fa801b001c035800d018d00464788056801b0264050807d001a10ac20a838900ae23c43a180b5093203f2006c275085610541c48065001a2dac224849916ea1a3c6cf858501050036215800d082a0e2405a849919b203f43a1400d882a0e241e283cb00f2148c76180f7035a004c698858110c619bc2bb84d30a0600345368010801b10ac044807f001a01da07ecd77018103ee3ce80fa81bf180c06f40eb870207f407580f881f71a3c2fd85a281f3098c133821f1d0903663ae8ccb01b20acc48340f589b607c477540ef8012031a074c7f50925039e65c8c8881b7136c01981b5134d02ce0f880b280f73d1c03d40178586005a06cc403194102e676180b88167019c059401786b6005a06bc0e1019500ae254810e8003035400080ca8013002401540238012008a047c009011d035600480e681a7002461040cd80122672065c00916f503260048bae818f00245d640c580122c9a060c00916a902f60048bb0816f002463340b580122e9a054c009196102860048ba8813b0024647409b8012322a04cc0091619024e0048c90811b002463140898012307a041c009187901fe0048c4880f300245cc4077801230ea038c009167d01ae0048b8a80c300245b440578012) (ReplayFast.packedGroup 5 0x445ba4045940e0002021c0010022041a020c94d000100f67168000807700445b84039802202da01bc01116c900d60088b6a80630044046402f99ea0002016c12f000100ae0088060805301440004027836e1b5c251402381a602a425080888033046c00c401d882e008a00cc1f300310046000801d018a00ac05080110132021c018807908461284024838b00ce009c06380c10b0a02d400480cd01c21d5c14083f50e8a31cc06580710f561c0436c81291c5e216c3e781c303b603242ea80568023030403c801d018a1284211801100ce009c0638585005a01c405a80290002009c06381f10462161c3ce870701ea015c0dc802f019100b61bb80d7016900461c58027018e01ac7948035079603046bb8d21000201ac1e58035004e031c79480490716007406282310b0e02cc6bb80710f3a1d0c0088965038606e4221838f0192032c79680bc8057000400e80c5004e384c05084a1018e03242c18051017a1a9c2f588e2804f02f406080070142007406280c9004a009c03c838b00920ab40168056804f00046d483db015a009c0584029816a0024715401d800200740978c79014202f402b80790f9e030415680c8804f00042408028803b000400e804f00f50076000802701aa032c00e82310b0e06e405a80bd019201c40508693005603bc0638efd0bd6160c0fd87f68057000402780bd0462161c0dc812f1ec631e401284fd1e66014c1f08f45090602ec2bb40278072000200ec0010386007410e837b04c90076000812f1ec608c42c3801d1cd200ac013401d8002070c1188587037204bc7b18c79003a0134076809501ca11dc23a833a803b00040e18e2f1cce1a841188587025e3d8c01b8183003a0e0c013c04f057d007600e8026806f0004118858703721acc73381c31c5e1a840978f631b3a0afc1c18673046a02f2015c001009a04dc03a401f89b6007c07a40238d1e020a00cc2e90031005620983890029008624c83b10181006e03c87b9000100662c28493093a1e9a00bc6030bf20164049400180020112009c4290bf200ea006c5ff01c5002e3fa8eb88003000405a400581960ddc0384001807a0284000812b085a011c002802100e5001601e80a1000204ac21686f10f12006c05e4001818a028401e800100e20014106800b018e03bc0068057002e01ac5458443017a127c38a8012802f00f42c1820d01421264216806507121bcc3d980bd0027160c00c400d801614dc006400b80de05e400540059a02004c060800500ae028401e802300d605b43a18017072e03fc04c40178026008c03583890116032c00b86930179008e0278342802f00f400980c10b12)) (q (ReplayFast.packedGroup 4 0x2840648003018200541c8806a8007001c0014001816a031c347802b0c0603bc05080c1000a01a42c28eb900021e740168e2b00350016077802b018e0284060860300162a12001c02b017a028406480c1002601c2000c0cd002e000c01e80c900060f7c0208009016a0004022845f0a360284014849900090026001800119120f7c022845f008200d40238031093200e428d8029000b1a9c00284c28003002400080370086009402340018012000c7a480010076003c01c40098012000c7a48025191100260048011004d0026001800101cd0016106802e8007000c0218057018e02d4035800901823c6c062802b0bfe007c00c80048007000c0068d5700f1005e03c80038042000c00b8f3b00d5005e05e80c1018e02d43478417002e008c0f68036802f0e2c20b868f004600dc04d80170846126400e402387160ebc78d802b004620cc00880ce80430e54021800d804a02f2001c02b00060e2c1d7800d004e001c39e80c90116028403880210169009e021809c801b000c2cc804300d5000e01580a100e202d40d7800d1b02031c00881f708ae3cfc07884d3017a2fdc2d287a1022a1c2c00180c2801b01c402b8033005600fc22b80270192001c07780c7001a0302013c3d1005615842fa80c7065e009a008c01101bd00063de8000808f) (ReplayFast.packedGroup 0 0x17a02d400080070056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25471 : (runProg 6 (evenMask 217) (s25471,get4 s25471 0) p25471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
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
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h4 h6 h8 h68 h70 h80 h85 h103 h108 h112 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u80 Z2468 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2474 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2479 80) 108) 112)
  have u128 := (R u112 (R u108 (R u80 Z2480 80) 108) 112)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25471 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4114,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1136,Z5452,Z1136,Z1136⟩,⟨(R u101 Z1899 101),Z7248,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2873⟩,⟨⟨(R u8 Z363 8),Z4366,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1329,(R (R Z6056 u6 6) u70 70),Z1329,Z1329⟩,⟨(R u112 (R u108 Z2260 108) 112),(R Z7736 u111 111),(R u112 (R u108 Z2260 108) 112),(R u112 (R u108 Z2260 108) 112)⟩,(R u121 Z3142 121)⟩,⟨⟨Z640,(R Z4574 u120 120),Z640,Z640⟩,⟨Z1500,(R (R Z6903 u6 6) u70 70),Z1500,Z1500⟩,Z2581,Z3446⟩,⟨⟨Z925,Z5086,Z925,Z925⟩,⟨(R u80 Z1646 80),(R (R Z6988 u6 6) u70 70),(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2700,Z3747⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4176 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1184,(R Z5649 u120 120),Z1184,Z1184⟩,⟨(R u37 Z1962 37),(R (R Z7372 u104 104) u111 111),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2938 121)⟩,⟨⟨Z462,Z4426,Z462,Z462⟩,⟨(R u27 Z1377 27),(R (R Z6088 u6 6) u70 70),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2291 37),(R Z7767 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u80 Z700 80),Z4612,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1517,(R (R Z6921 u6 6) u70 70),Z1517,Z1517⟩,Z2621,Z3525⟩,⟨⟨(R u91 Z973 91),Z5127,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1751,(R (R Z7006 u6 6) u70 70),Z1751,Z1751⟩,Z2771,Z3813⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4250,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1211 8),Z5774,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2112,(R Z7578 u85 85),Z2112,Z2112⟩,(R u57 Z2956 57)⟩,⟨⟨Z507,Z4470,Z507,Z507⟩,⟨Z1394,Z6456,Z1394,Z1394⟩,Z2401,Z3275⟩,⟨⟨(R u112 (R u80 Z813 80) 112),Z4688,(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨Z1541,(R (R (R Z6953 u6 6) u70 70) u110 110),Z1541,Z1541⟩,Z2652,Z3619⟩,⟨⟨Z1026,(R Z5188 u120 120),Z1026,Z1026⟩,⟨(R Z1814 u103 103),(R (R (R Z7029 u6 6) u70 70) u111 111),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2804,Z3854⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4304,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5869 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2181,Z7658,Z2181,Z2181⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z557 91),Z4532,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1428 91),(R (R Z6884 u6 6) u70 70),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2558,Z3351⟩,⟨⟨Z901,Z4722,Z901,Z901⟩,⟨(R u91 Z1584 91),(R (R (R (R Z6970 u6 6) u70 70) u85 85) u128 128),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2670,Z3668⟩,⟨⟨Z1066,Z5403,Z1066,Z1066⟩,⟨(R u108 Z1858 108),(R Z7122 u110 110),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R (R Z2855 u103 103) u120 120),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4132,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1145 u70 70) u85 85),Z5468,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R (R u101 Z1904 101) u103 103),Z7254,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,Z2877⟩,⟨⟨(R u1 Z417 1),Z4400,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1345,(R (R Z6064 u6 6) u70 70),Z1345,Z1345⟩,⟨(R u108 Z2264 108),(R Z7740 u128 128),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z656,Z4580,Z656,Z656⟩,⟨Z1504,(R (R Z6907 u6 6) u70 70),Z1504,Z1504⟩,Z2585,Z3489⟩,⟨⟨Z930,Z5092,Z930,Z930⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6992 u6 6) u70 70),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u37 Z2716 37),Z3754⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4184,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1196 u85 85),Z5669,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1972 37),(R Z7504 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2942 121)⟩,⟨⟨Z471,Z4446,Z471,Z471⟩,⟨(R u91 Z1381 91),(R (R Z6096 u6 6) u70 70),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2322 101),(R Z7774 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3233⟩,⟨⟨Z724,Z4626,Z724,Z724⟩,⟨Z1523,(R (R (R Z6926 u6 6) u70 70) u110 110),Z1523,Z1523⟩,Z2633,Z3564⟩,⟨⟨(R u91 Z982 91),(R Z5144 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1761,(R (R (R (R Z7011 u6 6) u70 70) u104 104) u111 111),Z1761,Z1761⟩,Z2777,Z3818⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4264,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1216,Z5780,Z1216,Z1216⟩,⟨Z2135,(R (R (R Z7606 u85 85) u104 104) u110 110),Z2135,Z2135⟩,(R u121 Z2976 121)⟩,⟨⟨Z511,Z4502,Z511,Z511⟩,⟨(R u27 Z1398 27),Z6536,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u57 Z2490 57),(R Z3285 u48 48)⟩,⟨⟨(R u112 (R u80 Z822 80) 112),Z4700,(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,⟨Z1546,(R (R Z6957 u6 6) u70 70),Z1546,Z1546⟩,Z2656,Z3637⟩,⟨⟨(R Z1036 u68 68),(R Z5309 u120 120),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1821,(R (R (R Z7033 u6 6) u70 70) u128 128),Z1821,Z1821⟩,Z2808,Z3862⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4312,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1254,(R (R Z5879 u6 6) u70 70),Z1254,Z1254⟩,⟨(R u108 Z2205 108),(R Z7674 u110 110),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3074⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4540 u120 120),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1455,(R (R Z6889 u6 6) u70 70),Z1455,Z1455⟩,Z2564,Z3359⟩,⟨⟨Z907,Z4728,Z907,Z907⟩,⟨(R u91 Z1591 91),(R (R (R Z6974 u6 6) u70 70) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2681,Z3691⟩,⟨⟨Z1096,Z5409,Z1096,Z1096⟩,⟨(R u37 Z1876 37),(R (R Z7162 u110 110) u128 128),(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2860,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4146,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1160,(R Z5504 u120 120),Z1160,Z1160⟩,⟨(R u37 Z1908 37),Z7263,(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z437 65),(R Z4408 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1351,(R (R (R Z6070 u6 6) u70 70) u104 104),Z1351,Z1351⟩,⟨(R u112 (R u108 Z2268 108) 112),(R Z7746 u104 104),(R u112 (R u108 Z2268 108) 112),(R u112 (R u108 Z2268 108) 112)⟩,Z3173⟩,⟨⟨Z669,Z4590,Z669,Z669⟩,⟨Z1508,(R (R (R Z6912 u6 6) u70 70) u111 111),Z1508,Z1508⟩,Z2589,Z3496⟩,⟨⟨Z934,Z5101,Z934,Z934⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6997 u6 6) u70 70),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u101 Z2732 101),Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4196,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1201,(R Z5713 u120 120),Z1201,Z1201⟩,⟨(R Z2032 u48 48),Z7512,(R Z2032 u48 48),(R Z2032 u48 48)⟩,Z2946⟩,⟨⟨Z478,(R Z4454 u120 120),Z478,Z478⟩,⟨(R u91 Z1385 91),(R Z6202 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2346,(R (R (R Z7803 u104 104) u110 110) u111 111),Z2346,Z2346⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u80 Z753 80),Z4644,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1530,(R (R Z6930 u6 6) u70 70),Z1530,Z1530⟩,Z2644,Z3574⟩,⟨⟨Z1002,Z5156,Z1002,Z1002⟩,⟨Z1770,(R (R (R (R Z7015 u6 6) u70 70) u104 104) u128 128),Z1770,Z1770⟩,Z2796,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4274,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1221 8),(R Z5813 u120 120),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u108 Z2147 108),(R Z7644 u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u27 Z528 27),Z4512,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1403 27),Z6554,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2537,Z3321⟩,⟨⟨(R u1 Z849 1),(R Z4710 u120 120),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1550,(R (R (R Z6961 u6 6) u70 70) u85 85),Z1550,Z1550⟩,Z2660,Z3644⟩,⟨⟨(R Z1040 u68 68),Z5353,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u4 Z1828 4),Z7042,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2824,Z3875⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4326,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6032 u6 6) u70 70),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2252 108),Z7688,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4550,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1476,(R (R (R Z6893 u6 6) u70 70) u104 104),Z1476,Z1476⟩,Z2570,Z3386⟩,⟨⟨Z911,Z4992,Z911,Z911⟩,⟨(R u91 Z1598 91),(R (R Z6979 u6 6) u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2688,Z3713⟩,⟨⟨Z1102,Z5431,Z1102,Z1102⟩,⟨(R u37 Z1883 37),Z7186,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2864,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4156,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1180,Z5596,Z1180,Z1180⟩,⟨(R u101 Z1937 101),(R Z7320 u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z450 65),Z4416,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,(R (R (R Z6080 u6 6) u70 70) u110 110),Z1355,Z1355⟩,⟨(R u37 Z2278 37),(R Z7759 u111 111),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3202⟩,⟨⟨Z678,Z4604,Z678,Z678⟩,⟨Z1512,(R (R (R Z6916 u6 6) u70 70) u128 128),Z1512,Z1512⟩,Z2593,Z3519⟩,⟨⟨(R u27 Z945 27),Z5117,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1734,(R (R (R Z7001 u6 6) u70 70) u104 104),Z1734,Z1734⟩,Z2753,Z3786⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4240 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1206,(R Z5749 u120 120),Z1206,Z1206⟩,⟨(R u121 Z2096 121),Z7529,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2952 57)⟩,⟨⟨Z491,Z4464,Z491,Z491⟩,⟨(R u91 Z1390 91),Z6364,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2351 u48 48),(R Z7815 u104 104),(R Z2351 u48 48),(R Z2351 u48 48)⟩,Z3268⟩,⟨⟨(R Z776 u111 111),(R Z4678 u120 120),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1537,(R (R Z6948 u6 6) u70 70),Z1537,Z1537⟩,Z2648,Z3598⟩,⟨⟨Z1011,Z5180,Z1011,Z1011⟩,⟨Z1788,(R (R (R Z7025 u6 6) u70 70) u110 110),Z1788,Z1788⟩,(R Z2800 u120 120),Z3830⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4296,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1232,(R Z5857 u120 120),Z1232,Z1232⟩,⟨(R u108 Z2159 108),Z7650,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z546 91),Z4520,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1423 91),(R Z6570 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2553,Z3327⟩,⟨⟨Z883,(R Z4717 u120 120),Z883,Z883⟩,⟨(R u27 Z1554 27),(R (R (R (R Z6966 u6 6) u70 70) u85 85) u111 111),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2664,Z3661⟩,⟨⟨Z1051,Z5377,Z1051,Z1051⟩,⟨(R u4 Z1837 4),Z7057,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2831,Z3891⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u103 103),(R Z4354 u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6046 u6 6) u70 70),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u112 (R u108 Z2256 108) 112),(R Z7696 u128 128),(R u112 (R u108 Z2256 108) 112),(R u112 (R u108 Z2256 108) 112)⟩,(R u121 Z3132 121)⟩,⟨⟨Z621,Z4556,Z621,Z621⟩,⟨(R Z1495 u85 85),(R (R Z6898 u6 6) u70 70),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2577,Z3433⟩,⟨⟨Z920,Z5082,Z920,Z920⟩,⟨(R u80 Z1635 80),(R (R Z6983 u6 6) u70 70),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R Z2695 u120 120),Z3742⟩,⟨⟨Z1110,Z5443,Z1110,Z1110⟩,⟨(R u101 Z1891 101),Z7238,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2868,(R Z4106 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4116,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1139,Z5454,Z1139,Z1139⟩,⟨(R u101 Z1901 101),(R Z7251 u110 110),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2874⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z4368,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨Z1330,(R (R Z6058 u6 6) u70 70),Z1330,Z1330⟩,⟨(R u112 (R u108 Z2261 108) 112),Z7737,(R u112 (R u108 Z2261 108) 112),(R u112 (R u108 Z2261 108) 112)⟩,(R u121 Z3143 121)⟩,⟨⟨Z642,(R Z4575 u120 120),Z642,Z642⟩,⟨Z1501,(R (R (R Z6904 u6 6) u70 70) u85 85),Z1501,Z1501⟩,Z2582,Z3447⟩,⟨⟨Z927,Z5089,Z927,Z927⟩,⟨(R u80 Z1649 80),(R (R Z6989 u6 6) u70 70),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u37 Z2703 37),Z3749⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4178,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1193,Z5661,Z1193,Z1193⟩,⟨(R u37 Z1969 37),(R (R Z7376 u104 104) u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2939 121)⟩,⟨⟨Z463,Z4428,Z463,Z463⟩,⟨(R u91 Z1378 91),(R (R Z6090 u6 6) u70 70),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2294 37),(R (R Z7771 u104 104) u111 111),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z703,Z4616,Z703,Z703⟩,⟨Z1518,(R (R Z6922 u6 6) u70 70),Z1518,Z1518⟩,Z2626,Z3539⟩,⟨⟨(R u91 Z977 91),Z5128,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1754,(R (R Z7007 u6 6) u70 70),Z1754,Z1754⟩,Z2774,Z3814⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4252,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1212,(R Z5775 u120 120),Z1212,Z1212⟩,⟨Z2117,(R Z7593 u85 85),Z2117,Z2117⟩,(R u121 Z2973 121)⟩,⟨⟨Z508,Z4472,Z508,Z508⟩,⟨(R u27 Z1395 27),Z6494,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2403 u48 48),Z3277⟩,⟨⟨(R u80 Z815 80),Z4690,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1543,(R (R (R Z6954 u6 6) u70 70) u111 111),Z1543,Z1543⟩,Z2653,Z3632⟩,⟨⟨Z1028,(R Z5189 u120 120),Z1028,Z1028⟩,⟨(R Z1817 u103 103),(R (R (R (R Z7030 u6 6) u70 70) u111 111) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2805 u120 120),Z3858⟩⟩,⟨⟨⟨(R u4 Z165 4),Z4306,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5870 u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2188,(R (R Z7662 u104 104) u111 111),Z2188,Z2188⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z558 91),Z4534,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1429 91),(R (R Z6885 u6 6) u70 70),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2560,Z3352⟩,⟨⟨Z904,Z4724,Z904,Z904⟩,⟨(R u91 Z1585 91),(R (R Z6971 u6 6) u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2675,Z3670⟩,⟨⟨Z1067,(R Z5404 u120 120),Z1067,Z1067⟩,⟨(R (R Z1867 u68 68) u104 104),Z7133,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,(R (R Z2856 u103 103) u120 120),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4140,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1146 u70 70) u85 85),Z5470,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1905,Z7255,Z1905,Z1905⟩,Z2878⟩,⟨⟨(R u1 Z424 1),Z4402,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1347,(R (R Z6066 u6 6) u70 70),Z1347,Z1347⟩,⟨(R u108 Z2265 108),(R (R Z7743 u104 104) u111 111),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3155⟩,⟨⟨Z665,Z4584,Z665,Z665⟩,⟨Z1505,(R (R Z6908 u6 6) u70 70),Z1505,Z1505⟩,Z2586,Z3491⟩,⟨⟨Z931,Z5093,Z931,Z931⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6993 u6 6) u70 70) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u37 Z2719 37),Z3756⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4186,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1197 u85 85),Z5670,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1973 37),(R Z7506 u110 110),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2943 121)⟩,⟨⟨Z472,Z4448,Z472,Z472⟩,⟨(R u91 Z1382 91),(R (R (R Z6098 u6 6) u70 70) u128 128),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2325 u110 110) u111 111),(R (R Z7775 u104 104) u128 128),(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,Z3252⟩,⟨⟨Z739,(R Z4636 u120 120),Z739,Z739⟩,⟨Z1524,(R (R (R Z6927 u6 6) u70 70) u111 111),Z1524,Z1524⟩,Z2639,Z3568⟩,⟨⟨Z985,Z5146,Z985,Z985⟩,⟨Z1762,(R (R (R Z7012 u6 6) u70 70) u104 104),Z1762,Z1762⟩,Z2778,Z3820⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4268,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1217 8),(R Z5783 u120 120),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2140 u44 44),(R (R (R Z7611 u85 85) u104 104) u128 128),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2977 121)⟩,⟨⟨Z512,Z4504,Z512,Z512⟩,⟨(R u27 Z1399 27),(R Z6538 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u121 Z2516 121),(R Z3288 u48 48)⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4704,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1547,(R (R (R Z6958 u6 6) u70 70) u128 128),Z1547,Z1547⟩,Z2657,Z3639⟩,⟨⟨Z1037,Z5314,Z1037,Z1037⟩,⟨(R u4 Z1822 4),(R (R Z7034 u6 6) u70 70),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2811,Z3864⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4316,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6029 u6 6) u70 70),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2211,Z7682,Z2211,Z2211⟩,(R Z3075 u44 44)⟩,⟨⟨(R u80 Z592 80),Z4542,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1461,(R (R Z6890 u6 6) u70 70),Z1461,Z1461⟩,Z2565,Z3382⟩,⟨⟨Z908,Z4732,Z908,Z908⟩,⟨(R u91 Z1592 91),(R (R (R Z6976 u6 6) u70 70) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2682,Z3692⟩,⟨⟨Z1097,(R Z5412 u120 120),Z1097,Z1097⟩,⟨(R u37 Z1878 37),Z7177,(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2861,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4148,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1162,(R Z5505 u120 120),Z1162,Z1162⟩,⟨(R u37 Z1910 37),(R (R Z7267 u104 104) u111 111),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z441 65),Z4410,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1352,(R (R (R Z6071 u6 6) u70 70) u104 104),Z1352,Z1352⟩,⟨(R u108 Z2269 108),(R (R Z7747 u104 104) u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3174⟩,⟨⟨Z670,Z4592,Z670,Z670⟩,⟨Z1509,(R (R Z6913 u6 6) u70 70),Z1509,Z1509⟩,Z2590,Z3508⟩,⟨⟨Z935,(R Z5111 u120 120),Z935,Z935⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6998 u6 6) u70 70),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u101 Z2734 101),Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4210,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1202,Z5716,Z1202,Z1202⟩,⟨Z2064,Z7522,Z2064,Z2064⟩,(R u57 Z2948 57)⟩,⟨⟨Z482,(R Z4456 u120 120),Z482,Z482⟩,⟨(R u91 Z1387 91),Z6254,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2348,(R (R (R Z7807 u104 104) u110 110) u128 128),Z2348,Z2348⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u80 Z755 80),Z4646,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1532,(R (R (R Z6931 u6 6) u70 70) u128 128),Z1532,Z1532⟩,Z2645,Z3575⟩,⟨⟨(R u4 Z1003 4),(R Z5161 u120 120),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1773,(R (R (R (R Z7022 u6 6) u70 70) u110 110) u111 111),Z1773,Z1773⟩,Z2797,Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4276,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1223,(R Z5834 u120 120),Z1223,Z1223⟩,⟨Z2152,(R Z7646 u110 110),Z2152,Z2152⟩,(R u121 Z2981 121)⟩,⟨⟨(R u27 Z531 27),Z4514,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1404 27),Z6556,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2541,Z3323⟩,⟨⟨(R u65 Z859 65),(R Z4712 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1551,(R (R (R Z6962 u6 6) u70 70) u85 85),Z1551,Z1551⟩,Z2661,Z3645⟩,⟨⟨(R Z1041 u68 68),Z5363,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1830,Z7043,Z1830,Z1830⟩,Z2827,Z3880⟩⟩,⟨⟨⟨Z326,Z4328,Z326,Z326⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6034 u6 6) u70 70),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2253 108),(R Z7691 u110 110),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u108 Z3098 108)⟩,⟨⟨(R u108 Z607 108),Z4551,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1483,(R (R (R Z6895 u6 6) u70 70) u110 110),Z1483,Z1483⟩,Z2571,Z3408⟩,⟨⟨Z913,(R Z5051 u120 120),Z913,Z913⟩,⟨Z1606,(R (R Z6980 u6 6) u70 70),Z1606,Z1606⟩,Z2689,Z3716⟩,⟨⟨Z1104,Z5432,Z1104,Z1104⟩,⟨(R u37 Z1885 37),Z7205,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2865,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1181,Z5606,Z1181,Z1181⟩,⟨(R u37 Z1959 37),(R Z7321 u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z455,Z4418,Z455,Z455⟩,⟨Z1356,(R (R (R Z6082 u6 6) u70 70) u111 111),Z1356,Z1356⟩,⟨(R u37 Z2284 37),Z7763,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z681,(R Z4606 u120 120),Z681,Z681⟩,⟨Z1513,(R (R Z6918 u6 6) u70 70),Z1513,Z1513⟩,Z2594,Z3521⟩,⟨⟨(R u27 Z954 27),(R Z5123 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1735,(R (R (R Z7003 u6 6) u70 70) u110 110),Z1735,Z1735⟩,Z2764,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4242,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1208,Z5750,Z1208,Z1208⟩,⟨(R u121 Z2102 121),(R (R Z7540 u104 104) u110 110),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2953 57)⟩,⟨⟨Z497,Z4466,Z497,Z497⟩,⟨(R u91 Z1391 91),(R Z6400 u128 128),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2353 u48 48),Z3269⟩,⟨⟨(R u80 Z806 80),(R Z4680 u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1538,(R (R Z6949 u6 6) u70 70),Z1538,Z1538⟩,Z2649,Z3604⟩,⟨⟨Z1016,(R Z5183 u120 120),Z1016,Z1016⟩,⟨Z1801,(R (R (R (R Z7026 u6 6) u70 70) u110 110) u128 128),Z1801,Z1801⟩,(R Z2801 u120 120),Z3833⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),(R Z4298 u120 120),(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨Z1238,(R Z5859 u120 120),Z1238,Z1238⟩,⟨Z2163,(R Z7651 u128 128),Z2163,Z2163⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z550 91),Z4522,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),(R (R Z6606 u104 104) u110 110),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2554,Z3331⟩,⟨⟨Z894,(R Z4718 u120 120),Z894,Z894⟩,⟨(R u27 Z1559 27),(R (R (R Z6967 u6 6) u70 70) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2665,Z3663⟩,⟨⟨Z1053,(R Z5378 u120 120),Z1053,Z1053⟩,⟨(R u108 Z1846 108),Z7058,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2845,Z3934⟩⟩,⟨⟨⟨(R Z352 u103 103),(R Z4356 u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1307,(R (R (R Z6050 u6 6) u70 70) u85 85),Z1307,Z1307⟩,⟨(R u108 Z2257 108),(R Z7700 u111 111),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z624,Z4568,Z624,Z624⟩,⟨Z1496,(R (R Z6899 u6 6) u70 70),Z1496,Z1496⟩,Z2578,Z3441⟩,⟨⟨Z921,Z5083,Z921,Z921⟩,⟨(R u80 Z1640 80),(R (R (R Z6984 u6 6) u70 70) u104 104),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R Z2696 u120 120),Z3743⟩,⟨⟨Z1113,Z5444,Z1113,Z1113⟩,⟨(R u101 Z1892 101),Z7239,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2870,(R Z4108 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4118,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1142 u70 70) u85 85),(R Z5460 u120 120),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u101 Z1902 101),(R Z7252 u111 111),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2875⟩,⟨⟨Z406,Z4378,Z406,Z406⟩,⟨Z1331,(R (R Z6060 u6 6) u70 70),Z1331,Z1331⟩,⟨(R u112 (R u108 Z2262 108) 112),Z7738,(R u112 (R u108 Z2262 108) 112),(R u112 (R u108 Z2262 108) 112)⟩,(R u121 Z3144 121)⟩,⟨⟨Z643,(R Z4576 u120 120),Z643,Z643⟩,⟨Z1502,(R (R Z6905 u6 6) u70 70),Z1502,Z1502⟩,Z2583,Z3449⟩,⟨⟨Z928,Z5090,Z928,Z928⟩,⟨(R Z1654 u128 128),(R (R Z6990 u6 6) u70 70),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u37 Z2710 37),Z3750⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4180,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1194,Z5667,Z1194,Z1194⟩,⟨(R u37 Z1970 37),(R (R Z7493 u85 85) u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2940 121)⟩,⟨⟨Z465,Z4430,Z465,Z465⟩,⟨(R u91 Z1379 91),(R (R Z6092 u6 6) u70 70),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2296 37),(R Z7772 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3211⟩,⟨⟨(R u80 Z709 80),Z4618,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1519,(R (R Z6923 u6 6) u70 70),Z1519,Z1519⟩,Z2627,Z3550⟩,⟨⟨(R u91 Z979 91),Z5129,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1759,(R (R (R Z7008 u6 6) u70 70) u128 128),Z1759,Z1759⟩,Z2775,Z3816⟩⟩,⟨⟨⟨Z88,Z4253,Z88,Z88⟩,⟨(R u8 Z1213 8),Z5776,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2122,(R Z7594 u85 85),Z2122,Z2122⟩,(R u121 Z2974 121)⟩,⟨⟨Z509,(R Z4498 u120 120),Z509,Z509⟩,⟨(R u27 Z1396 27),Z6496,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R Z2404 u48 48),Z3279⟩,⟨⟨(R u112 (R u80 Z816 80) 112),Z4692,(R u112 (R u80 Z816 80) 112),(R u112 (R u80 Z816 80) 112)⟩,⟨Z1544,(R (R Z6955 u6 6) u70 70),Z1544,Z1544⟩,Z2654,Z3633⟩,⟨⟨Z1030,Z5190,Z1030,Z1030⟩,⟨Z1818,(R (R Z7031 u6 6) u70 70),Z1818,Z1818⟩,Z2806,Z3859⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4308,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5871 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2194 u44 44),(R Z7663 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z560,Z4536,Z560,Z560⟩,⟨Z1446,(R (R Z6887 u6 6) u70 70),Z1446,Z1446⟩,Z2561,Z3353⟩,⟨⟨Z905,Z4726,Z905,Z905⟩,⟨(R u91 Z1586 91),(R (R Z6972 u6 6) u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2676,Z3689⟩,⟨⟨Z1068,Z5405,Z1068,Z1068⟩,⟨(R u37 Z1873 37),(R Z7137 u104 104),(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R (R Z2857 u103 103) u120 120),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4142,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1148,Z5472,Z1148,Z1148⟩,⟨(R u37 Z1906 37),(R Z7257 u104 104),(R u37 Z1906 37),(R u37 Z1906 37)⟩,Z2879⟩,⟨⟨Z429,Z4404,Z429,Z429⟩,⟨Z1348,(R (R Z6068 u6 6) u70 70),Z1348,Z1348⟩,⟨(R u112 (R u108 Z2266 108) 112),(R Z7744 u104 104),(R u112 (R u108 Z2266 108) 112),(R u112 (R u108 Z2266 108) 112)⟩,Z3158⟩,⟨⟨Z666,Z4586,Z666,Z666⟩,⟨Z1506,(R (R (R Z6909 u6 6) u70 70) u104 104),Z1506,Z1506⟩,Z2587,Z3493⟩,⟨⟨Z932,(R Z5098 u120 120),Z932,Z932⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z6995 u6 6) u70 70) u110 110),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u37 Z2720 37),Z3757⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4188,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1198 u85 85),Z5671,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1974 37),Z7509,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2944 121)⟩,⟨⟨Z475,Z4450,Z475,Z475⟩,⟨(R u91 Z1383 91),(R (R (R Z6100 u6 6) u70 70) u128 128),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2335,(R Z7785 u110 110),Z2335,Z2335⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u80 Z751 80),Z4638,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1527,(R (R Z6928 u6 6) u70 70),Z1527,Z1527⟩,Z2641,Z3569⟩,⟨⟨Z989,(R Z5153 u120 120),Z989,Z989⟩,⟨Z1763,(R (R (R Z7013 u6 6) u70 70) u104 104),Z1763,Z1763⟩,Z2779,Z3821⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4270,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1218 8),(R Z5784 u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2141 u44 44),Z7633,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u27 Z518 27),Z4508,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1400 27),(R Z6540 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u121 Z2525 121),Z3317⟩,⟨⟨(R u1 Z836 1),Z4706,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1548,(R (R (R Z6959 u6 6) u70 70) u85 85),Z1548,Z1548⟩,Z2658,Z3641⟩,⟨⟨(R Z1038 u68 68),Z5315,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1824,(R (R (R Z7035 u6 6) u70 70) u128 128),Z1824,Z1824⟩,Z2813,Z3866⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4320,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6030 u6 6) u70 70),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2222 u111 111),Z7683,(R Z2222 u111 111),(R Z2222 u111 111)⟩,(R Z3076 u44 44)⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4544,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1467,(R (R Z6891 u6 6) u70 70),Z1467,Z1467⟩,Z2567,Z3384⟩,⟨⟨Z909,Z4906,Z909,Z909⟩,⟨(R u91 Z1596 91),(R (R (R Z6977 u6 6) u70 70) u111 111),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2683,Z3694⟩,⟨⟨Z1099,(R Z5413 u120 120),Z1099,Z1099⟩,⟨(R u37 Z1879 37),Z7178,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2862,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4149,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1164,Z5587,Z1164,Z1164⟩,⟨(R u37 Z1911 37),(R (R Z7271 u104 104) u128 128),(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z443 65),Z4412,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1353,(R (R (R Z6072 u6 6) u70 70) u104 104),Z1353,Z1353⟩,⟨(R u108 Z2273 108),(R Z7755 u110 110),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3178⟩,⟨⟨Z671,Z4598,Z671,Z671⟩,⟨Z1510,(R (R Z6914 u6 6) u70 70),Z1510,Z1510⟩,Z2591,Z3512⟩,⟨⟨Z936,Z5115,Z936,Z936⟩,⟨Z1712,(R (R Z6999 u6 6) u70 70),Z1712,Z1712⟩,(R u101 Z2738 101),Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4212,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1203,(R Z5747 u120 120),Z1203,Z1203⟩,⟨(R u57 Z2067 57),(R Z7525 u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2949 57)⟩,⟨⟨Z484,Z4458,Z484,Z484⟩,⟨(R u91 Z1388 91),(R Z6262 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2349,(R (R Z7810 u104 104) u111 111),Z2349,Z2349⟩,Z3265⟩,⟨⟨(R u80 Z758 80),Z4674,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1533,(R (R (R Z6946 u6 6) u70 70) u85 85),Z1533,Z1533⟩,Z2646,Z3578⟩,⟨⟨(R u4 Z1005 4),Z5163,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1774,(R (R (R Z7023 u6 6) u70 70) u110 110),Z1774,Z1774⟩,Z2798,Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4280,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1228,(R Z5853 u120 120),Z1228,Z1228⟩,⟨(R u108 Z2157 108),Z7648,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z541 91),Z4516,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1421 91),Z6558,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2545,Z3325⟩,⟨⟨(R u65 Z866 65),(R Z4715 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1552,(R (R (R (R Z6963 u6 6) u70 70) u85 85) u104 104),Z1552,Z1552⟩,Z2662,Z3649⟩,⟨⟨Z1044,(R Z5369 u120 120),Z1044,Z1044⟩,⟨(R u4 Z1831 4),Z7051,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2829,Z3881⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z4332,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6038 u6 6) u70 70),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u112 (R u108 Z2254 108) 112),Z7693,(R u112 (R u108 Z2254 108) 112),(R u112 (R u108 Z2254 108) 112)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4552,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1489,(R (R (R Z6896 u6 6) u70 70) u111 111),Z1489,Z1489⟩,Z2573,Z3415⟩,⟨⟨Z916,(R Z5053 u120 120),Z916,Z916⟩,⟨Z1621,(R (R (R Z6981 u6 6) u70 70) u128 128),Z1621,Z1621⟩,Z2693,Z3722⟩,⟨⟨Z1106,Z5433,Z1106,Z1106⟩,⟨(R u37 Z1888 37),Z7228,(R u37 Z1888 37),(R u37 Z1888 37)⟩,Z2866,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4166,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1182,(R Z5613 u120 120),Z1182,Z1182⟩,⟨(R u37 Z1960 37),Z7358,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2934 121)⟩,⟨⟨Z459,Z4419,Z459,Z459⟩,⟨Z1357,(R (R (R Z6084 u6 6) u70 70) u111 111),Z1357,Z1357⟩,⟨(R u37 Z2285 37),Z7764,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3206 u128 128)⟩,⟨⟨Z690,(R Z4608 u120 120),Z690,Z690⟩,⟨Z1514,(R (R (R Z6919 u6 6) u70 70) u85 85),Z1514,Z1514⟩,Z2600,Z3522⟩,⟨⟨(R u91 Z967 91),Z5124,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1737,(R (R (R Z7004 u6 6) u70 70) u111 111),Z1737,Z1737⟩,Z2766,Z3810⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4244,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1209 8),Z5751,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u121 Z2106 121),(R (R Z7570 u85 85) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2954 57)⟩,⟨⟨Z504,Z4467,Z504,Z504⟩,⟨(R u91 Z1392 91),(R (R Z6448 u85 85) u128 128),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2354,Z3271⟩,⟨⟨(R u112 (R u80 Z807 80) 112),Z4682,(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,⟨Z1539,(R (R Z6950 u6 6) u70 70),Z1539,Z1539⟩,Z2650,Z3613⟩,⟨⟨Z1019,Z5184,Z1019,Z1019⟩,⟨(R Z1812 u103 103),(R (R (R Z7027 u6 6) u70 70) u111 111),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R Z2802 u120 120),Z3835⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),(R Z4300 u120 120),(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨(R Z1248 u72 72),(R Z5863 u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2168 u110 110),(R Z7652 u104 104),(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z554 91),Z4524,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),(R Z6614 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2556,Z3339⟩,⟨⟨Z896,(R Z4719 u120 120),Z896,Z896⟩,⟨(R u27 Z1566 27),(R (R (R Z6968 u6 6) u70 70) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2666,Z3665⟩,⟨⟨Z1063,Z5379,Z1063,Z1063⟩,⟨Z1847,Z7083,Z1847,Z1847⟩,Z2850,Z4052⟩⟩,⟨⟨⟨(R u8 (R u4 Z359 4) 8),Z4360,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨Z1318,(R (R (R Z6052 u6 6) u70 70) u85 85),Z1318,Z1318⟩,⟨(R u108 Z2258 108),(R Z7733 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z637,Z4572,Z637,Z637⟩,⟨(R Z1498 u85 85),(R (R (R Z6900 u6 6) u70 70) u128 128),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2579,Z3443⟩,⟨⟨Z922,(R Z5084 u120 120),Z922,Z922⟩,⟨Z1643,(R (R (R Z6986 u6 6) u70 70) u110 110),Z1643,Z1643⟩,(R Z2698 u120 120),Z3745⟩,⟨⟨Z1132,(R Z5450 u120 120),Z1132,Z1132⟩,⟨(R u101 Z1893 101),(R Z7240 u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2871,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4120,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1143 u85 85),Z5462,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1903 101),Z7253,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2876⟩,⟨⟨(R u1 Z411 1),Z4380,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1344,(R (R Z6062 u6 6) u70 70),Z1344,Z1344⟩,⟨(R u108 Z2263 108),Z7739,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z644,Z4578,Z644,Z644⟩,⟨Z1503,(R (R Z6906 u6 6) u70 70),Z1503,Z1503⟩,Z2584,Z3488⟩,⟨⟨Z929,Z5091,Z929,Z929⟩,⟨Z1659,(R (R (R Z6991 u6 6) u70 70) u128 128),Z1659,Z1659⟩,(R u37 Z2714 37),Z3752⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4183,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1195 u85 85),(R Z5668 u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1971 37),Z7502,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2941 121)⟩,⟨⟨Z466,Z4432,Z466,Z466⟩,⟨(R u91 Z1380 91),(R (R Z6094 u6 6) u70 70),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2320 101),(R Z7773 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3219⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4620,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1520,(R (R (R Z6924 u6 6) u70 70) u104 104),Z1520,Z1520⟩,Z2632,Z3563⟩,⟨⟨(R u91 Z980 91),Z5136,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1760,(R (R (R (R Z7010 u6 6) u70 70) u104 104) u110 110),Z1760,Z1760⟩,Z2776,Z3817⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4256,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u8 Z1215 8),(R Z5779 u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2134,(R Z7595 u85 85),Z2134,Z2134⟩,(R u121 Z2975 121)⟩,⟨⟨Z510,(R Z4500 u120 120),Z510,Z510⟩,⟨(R u27 Z1397 27),Z6534,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2406 u48 48),Z3282⟩,⟨⟨(R u112 (R u80 Z819 80) 112),(R Z4696 u120 120),(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨Z1545,(R (R Z6956 u6 6) u70 70),Z1545,Z1545⟩,Z2655,Z3635⟩,⟨⟨Z1033,Z5192,Z1033,Z1033⟩,⟨Z1819,(R (R Z7032 u6 6) u70 70),Z1819,Z1819⟩,Z2807,Z3861⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4310,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5872,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2198 108),(R Z7665 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3052⟩,⟨⟨Z565,(R Z4538 u120 120),Z565,Z565⟩,⟨Z1447,(R (R (R Z6888 u6 6) u70 70) u85 85),Z1447,Z1447⟩,Z2562,Z3357⟩,⟨⟨Z906,Z4727,Z906,Z906⟩,⟨(R u91 Z1590 91),(R (R Z6973 u6 6) u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2677,Z3690⟩,⟨⟨Z1095,(R Z5408 u120 120),Z1095,Z1095⟩,⟨(R u37 Z1874 37),(R Z7140 u111 111),(R u37 Z1874 37),(R u37 Z1874 37)⟩,(R Z2858 u103 103),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4144,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1152,(R Z5503 u120 120),Z1152,Z1152⟩,⟨(R u37 Z1907 37),(R Z7259 u110 110),(R u37 Z1907 37),(R u37 Z1907 37)⟩,Z2882⟩,⟨⟨(R u65 Z434 65),(R Z4406 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R (R (R Z6069 u6 6) u70 70) u104 104),Z1350,Z1350⟩,⟨(R u112 (R u108 Z2267 108) 112),(R Z7745 u104 104),(R u112 (R u108 Z2267 108) 112),(R u112 (R u108 Z2267 108) 112)⟩,Z3172⟩,⟨⟨Z668,Z4588,Z668,Z668⟩,⟨Z1507,(R (R (R Z6911 u6 6) u70 70) u110 110),Z1507,Z1507⟩,Z2588,Z3495⟩,⟨⟨Z933,Z5100,Z933,Z933⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6996 u6 6) u70 70) u111 111),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u101 Z2729 101),Z3763⟩⟩,⟨⟨⟨Z35,Z4192,Z35,Z35⟩,⟨(R Z1200 u85 85),(R Z5704 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u8 Z2030 8),Z7510,(R u8 Z2030 8),(R u8 Z2030 8)⟩,(R u121 Z2945 121)⟩,⟨⟨Z477,(R Z4453 u120 120),Z477,Z477⟩,⟨(R u91 Z1384 91),Z6194,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2339,(R Z7789 u111 111),Z2339,Z2339⟩,(R Z3259 u128 128)⟩,⟨⟨(R u80 Z752 80),Z4640,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1528,(R (R Z6929 u6 6) u70 70),Z1528,Z1528⟩,Z2642,Z3572⟩,⟨⟨(R u4 Z1001 4),Z5155,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1765,(R (R (R Z7014 u6 6) u70 70) u104 104),Z1765,Z1765⟩,Z2784,Z3822⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4272,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1220 8),(R Z5785 u120 120),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u108 Z2145 108),Z7643,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u27 Z522 27),Z4510,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1401 27),(R Z6552 u111 111),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u121 Z2529 121),Z3319⟩,⟨⟨(R u1 Z842 1),Z4708,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1549,(R (R (R Z6960 u6 6) u70 70) u85 85),Z1549,Z1549⟩,Z2659,Z3642⟩,⟨⟨(R Z1039 u68 68),Z5317,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u4 Z1825 4),(R (R (R Z7036 u6 6) u70 70) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2815,Z3868⟩⟩,⟨⟨⟨Z300,Z4324,Z300,Z300⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6031 u6 6) u70 70),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u112 (R u108 Z2250 108) 112),Z7685,(R u112 (R u108 Z2250 108) 112),(R u112 (R u108 Z2250 108) 112)⟩,(R u108 Z3092 108)⟩,⟨⟨(R u80 Z603 80),Z4548,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1469,(R (R Z6892 u6 6) u70 70),Z1469,Z1469⟩,Z2568,Z3385⟩,⟨⟨Z910,(R Z4917 u120 120),Z910,Z910⟩,⟨(R u91 Z1597 91),(R (R Z6978 u6 6) u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2687,Z3708⟩,⟨⟨Z1100,(R Z5414 u120 120),Z1100,Z1100⟩,⟨(R u37 Z1882 37),(R Z7180 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2863,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4150,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1173,Z5588,Z1173,Z1173⟩,⟨(R u37 Z1913 37),(R Z7285 u111 111),(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z447 65),Z4415,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,(R (R (R Z6078 u6 6) u70 70) u110 110),Z1354,Z1354⟩,⟨Z2276,(R Z7756 u110 110),Z2276,Z2276⟩,Z3193⟩,⟨⟨Z677,Z4602,Z677,Z677⟩,⟨Z1511,(R (R Z6915 u6 6) u70 70),Z1511,Z1511⟩,Z2592,Z3517⟩,⟨⟨(R u27 Z941 27),Z5116,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1726,(R (R (R Z7000 u6 6) u70 70) u128 128),Z1726,Z1726⟩,(R u101 Z2740 101),Z3784⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4238 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1204 8),(R Z5748 u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u121 Z2093 121),Z7528,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2950 57)⟩,⟨⟨Z485,Z4460,Z485,Z485⟩,⟨(R u91 Z1389 91),Z6362,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2350 u48 48),(R Z7813 u104 104),(R Z2350 u48 48),(R Z2350 u48 48)⟩,Z3266⟩,⟨⟨Z761,Z4676,Z761,Z761⟩,⟨Z1535,(R (R Z6947 u6 6) u70 70),Z1535,Z1535⟩,Z2647,Z3589⟩,⟨⟨(R u4 Z1008 4),(R Z5179 u120 120),(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1787,(R (R (R Z7024 u6 6) u70 70) u110 110),Z1787,Z1787⟩,Z2799,Z3826⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z4292,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,⟨Z1229,Z5854,Z1229,Z1229⟩,⟨(R u108 Z2158 108),Z7649,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z544 91),Z4518,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1422 91),Z6564,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2551,Z3326⟩,⟨⟨(R Z878 u85 85),(R Z4716 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1553,(R (R (R (R Z6965 u6 6) u70 70) u85 85) u110 110),Z1553,Z1553⟩,Z2663,Z3651⟩,⟨⟨Z1047,Z5376,Z1047,Z1047⟩,⟨(R u4 Z1834 4),Z7056,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2830,Z3890⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z4348,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6040 u6 6) u70 70),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u112 (R u108 Z2255 108) 112),Z7695,(R u112 (R u108 Z2255 108) 112),(R u112 (R u108 Z2255 108) 112)⟩,(R u57 Z3118 57)⟩,⟨⟨Z618,Z4554,Z618,Z618⟩,⟨(R Z1494 u85 85),(R (R Z6897 u6 6) u70 70),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2574,Z3417⟩,⟨⟨Z918,Z5077,Z918,Z918⟩,⟨(R Z1627 u16 16),(R (R Z6982 u6 6) u70 70),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R Z2694 u120 120),Z3724⟩,⟨⟨Z1108,Z5441,Z1108,Z1108⟩,⟨(R u101 Z1890 101),(R Z7230 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2867,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4174 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1183,Z5615,Z1183,Z1183⟩,⟨(R u37 Z1961 37),(R (R Z7371 u104 104) u110 110),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2935 121)⟩,⟨⟨Z460,Z4420,Z460,Z460⟩,⟨Z1358,(R (R Z6086 u6 6) u70 70),Z1358,Z1358⟩,⟨(R u37 Z2290 37),(R Z7765 u128 128),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u80 Z698 80),Z4610,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1515,(R (R Z6920 u6 6) u70 70),Z1515,Z1515⟩,Z2616,Z3524⟩,⟨⟨(R u91 Z971 91),Z5125,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1749,(R (R Z7005 u6 6) u70 70),Z1749,Z1749⟩,Z2768,Z3811⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4248,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1210,Z5752,Z1210,Z1210⟩,⟨(R u121 Z2109 121),(R (R Z7573 u85 85) u111 111),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2955 57)⟩,⟨⟨Z506,Z4468,Z506,Z506⟩,⟨(R u91 Z1393 91),Z6454,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2355 u48 48),Z3273⟩,⟨⟨(R u112 (R u80 Z810 80) 112),Z4684,(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,⟨Z1540,(R (R (R Z6951 u6 6) u70 70) u104 104),Z1540,Z1540⟩,Z2651,Z3615⟩,⟨⟨Z1022,(R Z5187 u120 120),Z1022,Z1022⟩,⟨(R Z1813 u103 103),(R (R (R Z7028 u6 6) u70 70) u111 111),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2803 u120 120),Z3840⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z4302,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨(R Z1249 u120 120),(R Z5865 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2170,Z7656,Z2170,Z2170⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z555 91),Z4530,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1427 91),(R Z6708 u128 128),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2557,Z3341⟩,⟨⟨Z898,(R Z4720 u120 120),Z898,Z898⟩,⟨(R u91 Z1580 91),(R (R (R Z6969 u6 6) u70 70) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2667,Z3666⟩,⟨⟨Z1065,(R Z5386 u120 120),Z1065,Z1065⟩,⟨(R u108 Z1852 108),Z7118,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R (R Z2853 u103 103) u120 120),Z4056⟩⟩,⟨⟨⟨(R u8 (R u4 Z360 4) 8),Z4364,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨Z1324,(R (R Z6054 u6 6) u70 70),Z1324,Z1324⟩,⟨(R u108 Z2259 108),(R Z7735 u110 110),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z639,(R Z4573 u120 120),Z639,Z639⟩,⟨(R Z1499 u85 85),(R (R Z6901 u6 6) u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2580,Z3445⟩,⟨⟨Z924,Z5085,Z924,Z924⟩,⟨(R u80 Z1644 80),(R (R (R Z6987 u6 6) u70 70) u111 111),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R Z2699 u120 120),Z3746⟩,⟨⟨Z1134,Z5451,Z1134,Z1134⟩,⟨(R u101 Z1898 101),Z7244,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2872,Z4112⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25471 ok25471)
