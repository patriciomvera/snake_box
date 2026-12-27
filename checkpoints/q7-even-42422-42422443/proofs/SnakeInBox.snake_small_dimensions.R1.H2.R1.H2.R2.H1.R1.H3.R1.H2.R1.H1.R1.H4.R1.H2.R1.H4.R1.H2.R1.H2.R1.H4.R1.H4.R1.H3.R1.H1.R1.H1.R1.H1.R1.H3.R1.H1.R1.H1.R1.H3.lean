import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s35122 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 1135039059170656302) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035269) (lf 8191246158425383026700) (lf 128107132035269) (lf 128107132035269)) (node (lf 138554573168868) (lf 9445615755937240875034) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 221195) (lf 125354526933016) (lf 221195) (lf 221195)) (node (lf 131403519221927) (lf 5239505895649074839560) (lf 131403519221927) (lf 131403519221927)) (node (lf 118211594469526) (lf 107761669537806) (lf 118211594469526) (lf 118211594469526)) (node (lf 16443416757) (lf 7674638258362913259556) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537319477275) (lf 16107700288) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622837) (lf 103363220307976) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 130852219371546) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023611969) (lf 122059079008326) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 106113677910169) (lf 8265006121918684200988) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325087) (lf 84671790792716) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041038983332) (lf 140750642741316) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375405) (lf 8781541999571487998020) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3178861) (lf 1335443) (lf 1335443)) (node (lf 128104447385737) (lf 131954818678848) (lf 128104447385737) (lf 128104447385737)) (node (lf 1827015) (lf 8707863078881247084556) (lf 1827015) (lf 1827015)) (node (lf 132507192107241) (lf 8781388857392947822624) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745353871) (lf 94569274638376) (lf 11745353871) (lf 11745353871)) (node (lf 1369129474381430828) (lf 78074452492296) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6241869907) (lf 8781442890692871716878) (lf 6241869907) (lf 6241869907)) (node (lf 8389615675) (lf 8781532974780047196196) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230797) (lf 136353669906516) (lf 121506572230797) (lf 121506572230797)) (node (lf 137451571470490) (lf 8707655911099364409352) (lf 137451571470490) (lf 137451571470490)) (node (lf 141302345474257) (lf 96768029491236) (lf 141302345474257) (lf 141302345474257)) (node (lf 9482770506747171569856) (lf 127558247841886) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 124255955353763) (lf 1144046257217454108) (lf 124255955353763) (lf 124255955353763)) (node (lf 106115691421873) (lf 8191048000041778364428) (lf 106115691421873) (lf 106115691421873)) (node (lf 1071984270166769830) (lf 129757136912476) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3522871) (lf 9445777908613570691140) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1006706695) (lf 3539315) (lf 1006706695) (lf 1006706695)) (node (lf 59927477755949) (lf 1117010368754810966) (lf 59927477755949) (lf 59927477755949)) (node (lf 16175079633) (lf 120955809267726) (lf 16175079633) (lf 16175079633)) (node (lf 141303419117745) (lf 8560136014899087638560) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671546503) (lf 116559775957036) (lf 10671546503) (lf 10671546503)) (node (lf 1080969475564880044) (lf 107761266884616) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12839366271999406669852) (lf 8117504219226196017166) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224768221) (lf 8560280132286187012132) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 52228882915343) (lf 136354877866086) (lf 52228882915343) (lf 52228882915343)) (node (lf 33538661785629) (lf 8191246156226359771144) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 1802332) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 8781532981377116962864) (lf 3244301) (lf 3244301))) (node (node (lf 125906229436579) (lf 1026930677478359080) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602264933595480224) (lf 8707601870102859120652) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136905372803301) (lf 6493992588950267789338) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211591) (lf 8191345275000580702288) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188963496369373188) (lf 3309953) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130303739076749) (lf 9150593983432754987092) (lf 130303739076749) (lf 130303739076749)) (node (lf 7852433477) (lf 7674566188674247294990) (lf 7852433477) (lf 7852433477)) (node (lf 8389599349) (lf 9445732852826087604256) (lf 8389599349) (lf 8389599349))) (node (node (lf 101165808427144) (lf 102266661453876) (lf 101165808427144) (lf 101165808427144)) (node (lf 1564839) (lf 8707556831907562078216) (lf 1564839) (lf 1564839)) (node (lf 12913288357932669026390) (lf 9445777878926756741134) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 9445872510601273245884) (lf 130853695766576) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140627843104910) (lf 7896161310237346398232) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7084401006900703232156) (lf 8781713103371979554824) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307497681061) (lf 107764756545596) (lf 130307497681061) (lf 130307497681061)) (node (lf 3277083) (lf 8781695110963702595632) (lf 3277083) (lf 3277083))) (node (node (lf 6912598055) (lf 1080980470344876076) (lf 6912598055) (lf 6912598055)) (node (lf 1026937276696404100) (lf 7674638245168773726220) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449960547) (lf 130852219371546) (lf 7449960547) (lf 7449960547)) (node (lf 3342673) (lf 8707908158857985982556) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548869) (lf 3391845) (lf 548869) (lf 548869)) (node (lf 89464347826477860678582308) (lf 131954818580532) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1044949476249747652) (lf 9445624755439914237964) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 138554371768492) (lf 8191345245313766752282) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1206988891270258698) (lf 116558702215196) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 855780697969049742) (lf 6493884492663606050824) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5839167513) (lf 122055320911886) (lf 5839167513) (lf 5839167513)) (node (lf 8121032761) (lf 8781442902787499622436) (lf 8121032761) (lf 8121032761))) (node (node (lf 51131384569883) (lf 14228717652) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416524441) (lf 120955406614536) (lf 12416524441) (lf 12416524441)) (node (lf 6510321697) (lf 96767761055776) (lf 6510321697) (lf 6510321697)) (node (lf 14167680482238421467232) (lf 140750776959046) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 123705863938201) (lf 1035937875927810076) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325151) (lf 96766418878476) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616135) (lf 127556637229126) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457327) (lf 8560226106682844512324) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160329) (lf 9298167925027583557696) (lf 128105521160329) (lf 128105521160329)) (node (lf 1826959) (lf 9445777877827245113356) (lf 1826959) (lf 1826959)) (node (lf 132507192074417) (lf 108862389141536) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161240211) (lf 123156577386536) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 7674485120582419595272) (lf 106114751783085) (lf 106114751783085)) (node (lf 8255168603) (lf 8781496933888400261134) (lf 8255168603) (lf 8255168603)) (node (lf 17114816699) (lf 8191246171619522560036) (lf 17114816699) (lf 17114816699))) (node (node (lf 121508719763613) (lf 136353804124246) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026797) (lf 8117414143935113560072) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564942032) (lf 114360215797796) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162371) (lf 129757942218856) (lf 3162371) (lf 3162371))) (node (node (lf 55528357404707) (lf 963880282023968798) (lf 55528357404707) (lf 55528357404707)) (node (lf 141300197744801) (lf 7231844329804901122060) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731273498665) (lf 129757271130206) (lf 57731273498665) (lf 57731273498665)) (node (lf 3350935) (lf 8191345269503022563398) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 1144037464077221984) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704933395) (lf 130851414065166) (lf 5704933395) (lf 5704933395)) (node (lf 9445818464107209818288) (lf 8707745996286051516448) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1253401) (lf 126455380754476) (lf 1253401) (lf 1253401)) (node (lf 1387172460931514421) (lf 122054918258696) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 139103322218709) (lf 9445669792535699652622) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719069) (lf 8781650068370359042084) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521357615255) (lf 138555109113976) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187757) (lf 8117504215927661133832) (lf 106115557187757) (lf 106115557187757)) (node (lf 59930430971941) (lf 1949806) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162383) (lf 8560181059691454447664) (lf 3162383) (lf 3162383))) (node (node (lf 125905424130181) (lf 9371954888128416448552) (lf 125905424130181) (lf 125905424130181)) (node (lf 680003) (lf 103363488743436) (lf 680003) (lf 680003)) (node (lf 136904835899561) (lf 8191093043734633545754) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342663) (lf 8781650092559614853200) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188972293469052932) (lf 1144019866924638272) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1062946280693858444) (lf 1117024663345496150) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098999269653364932) (lf 6493992582353198022670) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566517) (lf 107763145932836) (lf 8389566517) (lf 8389566517))) (node (node (lf 50029859676187) (lf 16107601972) (lf 50029859676187) (lf 50029859676187)) (node (lf 3825639465) (lf 6493992579054663139336) (lf 3825639465) (lf 3825639465)) (node (lf 123710025162911) (lf 87971265249306) (lf 123710025162911) (lf 123710025162911)) (node (lf 14093889002893577273406) (lf 127555966140476) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 18144022470681) (lf 1080981568514342936) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592315) (lf 5903597691702104670220) (lf 4362592315) (lf 4362592315)) (node (lf 130307766132901) (lf 122058407919676) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490079) (lf 8781532987974186729532) (lf 3490079) (lf 3490079))) (node (node (lf 11745419399) (lf 1117024660526923820) (lf 11745419399) (lf 11745419399)) (node (lf 1468220762288046086) (lf 8707655913298387664908) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 68726792478821) (lf 8191147086930162090010) (lf 68726792478821) (lf 68726792478821)) (node (lf 3277145) (lf 9445777922907221852254) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548871) (lf 3424615) (lf 548871) (lf 548871)) (node (lf 97318121824393) (lf 1080969476167958586) (lf 97318121824393) (lf 97318121824393)) (node (lf 1044949476249747592) (lf 8707800028486463782924) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 61030076833839) (lf 8560289133987883630618) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11543879812) (lf 138548935098396) (lf 11543879812) (lf 11543879812)) (node (lf 8781505959783715618958) (lf 8117197971152999383048) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120967253) (lf 140747018862606) (lf 8120967253) (lf 8120967253)) (node (lf 140754200461544) (lf 8560136017098110894116) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 51131384569869) (lf 15436677222) (lf 51131384569869) (lf 51131384569869)) (node (lf 1414164371881811994) (lf 130851011411976) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 8657838161) (lf 114359947362336) (lf 8657838161) (lf 8657838161)) (node (lf 14167680481138641207360) (lf 129756331606096) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 1008894837821505688) (lf 1080987066340999196) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 35738221944865) (lf 114358605185036) (lf 35738221944865) (lf 35738221944865)) (node (lf 13208364209916567371814) (lf 120960238452816) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3309873) (lf 8707854102468317904964) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 8560118005452542083208) (lf 1135039060378615872) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 22549364817) (lf 87970459942926) (lf 22549364817) (lf 22549364817)) (node (lf 132507057856721) (lf 129753110380576) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838675991) (lf 136350717116456) (lf 5838675991) (lf 5838675991)) (node (lf 132504104607919) (lf 8707502788712033533960) (lf 132504104607919) (lf 132504104607919)) (node (lf 68725987057755) (lf 8560172033800502018062) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889492573) (lf 9445624768634053771300) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 990895282651873420) (lf 136354475212896) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570860085) (lf 7305793433487435923464) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564843680) (lf 129753378816036) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3318163) (lf 140753461313646) (lf 3318163) (lf 3318163))) (node (node (lf 88255274414894044227608610) (lf 9150539910550412492830) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197728417) (lf 90169349013516) (lf 141300197728417) (lf 141300197728417)) (node (lf 1621353597059760168) (lf 130857453863016) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3547567) (lf 9445723866517553774662) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511141) (lf 131956832010342) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134419) (lf 6493947546356924235790) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 8191291205416773091360) (lf 2056437) (lf 2056437))) (node (node (lf 10330428900450345598984) (lf 13423198254) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1098981675520925860) (lf 140746616209416) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 138553499295956) (lf 8781641049076476379150) (lf 138553499295956) (lf 138553499295956)) (node (lf 139104664527069) (lf 103365904662576) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88521357582479) (lf 1080958478769815576) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021045) (lf 8781641045777941495816) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280644) (lf 108863462883376) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293455) (lf 8191345257408394657840) (lf 3293455) (lf 3293455))) (node (node (lf 6641602578041397330052) (lf 900825490133614636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1459221260487139394) (lf 120955675049996) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9150666052579048063176) (lf 96767358402586) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260747) (lf 9445777915210640457808) (lf 3260747) (lf 3260747)))) (node (node (node (lf 756688309476966532) (lf 131956428505155) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1433647) (lf 1144046261780856928) (lf 1433647) (lf 1433647)) (node (lf 134155184283844) (lf 7674584203072756809742) (lf 134155184283844) (lf 134155184283844)) (node (lf 16712114405) (lf 122056797306916) (lf 16712114405) (lf 16712114405))) (node (node (lf 102815008792731) (lf 116560715481146) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120705081) (lf 7674584199774221926408) (lf 8120705081) (lf 8120705081)) (node (lf 6510338141) (lf 103364428267546) (lf 6510338141) (lf 6510338141)) (node (lf 1153061709118423230) (lf 120959433146436) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 53330676293663) (lf 1117024659184746520) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341791) (lf 7305550241306580729868) (lf 4228341791) (lf 4228341791)) (node (lf 134706081079493) (lf 140750105870396) (lf 134706081079493) (lf 134706081079493)) (node (lf 3326241) (lf 8781541995173441486908) (lf 3326241) (lf 3326241))) (node (node (lf 1384489) (lf 1080969475362652206) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 8560136003903971360780) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639370194860933164) (lf 8117414153830718210074) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3244381)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 97318121808009) (lf 9150539925943575281722) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712327) (lf 8707854071681992327180) (lf 1712327) (lf 1712327)) (node (lf 1648378493627318318) (lf 90170691190816) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1215988393071165446) (lf 123155906297886) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 35737416622125) (lf 78074452492296) (lf 35737416622125) (lf 35737416622125)) (node (lf 1549304248956272724) (lf 8117360104038119899150) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 140754200363192) (lf 7674728330355460833316) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 88521223397517) (lf 17047289982) (lf 88521223397517) (lf 88521223397517)) (node (lf 138001528627387) (lf 7674638242969750470664) (lf 138001528627387) (lf 138001528627387)) (node (lf 123710025212113) (lf 129753110380576) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224686305) (lf 127558113624156) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1008911880453062808) (lf 1080989265364287516) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 70922862469153) (lf 129751768203276) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608413863) (lf 130855843250256) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359031) (lf 8707863109667572662340) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350181) (lf 131955624050772) (lf 33538393350181) (lf 33538393350181)) (node (lf 22549364817) (lf 103363622961166) (lf 22549364817) (lf 22549364817)) (node (lf 132507057660081) (lf 7305703374689027883040) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893319) (lf 98967589650476) (lf 10268893319) (lf 10268893319)) (node (lf 132504104607913) (lf 90169080578056) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332555767837) (lf 8117459183229922230286) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329235005) (lf 8707800041680603316260) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 52229017165851) (lf 16107995236) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221977629) (lf 8560172030501967134728) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504023779) (lf 1540156) (lf 15504023779) (lf 15504023779)) (node (lf 3227913) (lf 8117450194722365145136) (lf 3227913) (lf 3227913))) (node (node (lf 95119098552483) (lf 1144046257351671838) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197630113) (lf 7305649320498383061004) (lf 141300197630113) (lf 141300197630113)) (node (lf 136905372803303) (lf 140753461313646) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260741) (lf 9445732873716808532038) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 130304812916909) (lf 139654084493438) (lf 130304812916909) (lf 130304812916909)) (node (lf 5704933445) (lf 8707556835206096961550) (lf 5704933445) (lf 5704933445)) (node (lf 2056403) (lf 8781641058972081029152) (lf 2056403) (lf 2056403))) (node (node (lf 87971199107208) (lf 126455514972206) (lf 87971199107208) (lf 87971199107208)) (node (lf 1396149973103722518) (lf 7231817306008113594376) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 138553297895580) (lf 8781650056275731136526) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445872513900345131196) (lf 120958090969136) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122606218076303) (lf 1026930676404617240) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557138589) (lf 8781650052977196253192) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307766132963) (lf 127555160834096) (lf 130307766132963) (lf 130307766132963)) (node (lf 3424531) (lf 8560289146082511536176) (lf 3424531) (lf 3424531))) (node (node (lf 8412526040113556504708) (lf 1035937877001551916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 130851279847436) (lf 125908377215173) (lf 125908377215173)) (node (lf 9150666052579047833768) (lf 114359544709146) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211601) (lf 8560289170271767347292) (lf 3211601) (lf 3211601)))) (node (node (node (lf 900812294652502150) (lf 95667712540696) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61026049777679) (lf 1117024664419237990) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839052823) (lf 8707601871202370748430) (lf 5839052823) (lf 5839052823)) (node (lf 16980549845) (lf 140748495257636) (lf 16980549845) (lf 16980549845))) (node (node (lf 102265051635858) (lf 138550948364346) (lf 102265051635858) (lf 102265051635858)) (node (lf 94300641436780481642561560) (lf 8707601867903835865096) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 6510338129) (lf 120956614574106) (lf 6510338129) (lf 6510338129)) (node (lf 70927023841401) (lf 130855037943876) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10625756967207516225564) (lf 8486258964412544385052) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575599) (lf 8559928838321111941132) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041039229092) (lf 122058944790596) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375401) (lf 8781695117560772362300) (lf 3375401) (lf 3375401))) (node (node (lf 31339370061861) (lf 8265096203806836424750) (lf 31339370061861) (lf 31339370061861)) (node (lf 110514274869385) (lf 8560172032700990390284) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091621) (lf 8191237158922709663770) (lf 139104396091621) (lf 139104396091621)) (lf 3162463))))) (node (node (node (node (node (lf 90117) (lf 3342687) (lf 90117) (lf 90117)) (node (lf 57727112224777) (lf 1144046258425413678) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 8560181039900245147660) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135039063399366828) (lf 7674737332057157451802) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1155085) (lf 126454038577176) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 76974940848136) (lf 105015240155279) (lf 105015240155279)) (node (lf 122060220711062) (lf 108861181181966) (lf 122060220711062) (lf 122060220711062)) (node (lf 2039929) (lf 8117360116132747804708) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521691) (lf 136352327729216) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526441) (lf 107761266884616) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329633) (lf 140747824168986) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889590849) (lf 127556637229126) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 123705863954585) (lf 9371810766343270563868) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325179) (lf 87970325725196) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 114362497499206) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 9445624786226239815748) (lf 3391789) (lf 3391789)))) (node (node (node (lf 89070240841860) (lf 3195245) (lf 89070240841860) (lf 89070240841860)) (node (lf 101716705222793) (lf 1117002671636545600) (lf 101716705222793) (lf 101716705222793)) (node (lf 1958087) (lf 8781650055176219508748) (lf 1958087) (lf 1958087)) (node (lf 141303419363565) (lf 96767761055776) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 95668115988614) (lf 95668786282536) (lf 95668115988614) (lf 95668115988614)) (node (lf 1369129474381430824) (lf 6493893499862860808200) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8255152219) (lf 7231970431693979353102) (lf 8255152219) (lf 8255152219)) (node (lf 8523833435) (lf 9445615761434799013924) (lf 8523833435) (lf 8523833435))) (node (node (lf 121508719730843) (lf 138552693194836) (lf 121508719730843) (lf 121508719730843)) (node (lf 137451705688218) (lf 8781442887394336833544) (lf 137451705688218) (lf 137451705688218)) (node (lf 123709890896033) (lf 103365099356196) (lf 123709890896033) (lf 123709890896033)) (node (lf 9482770506746634698944) (lf 129757271130206) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1351717) (lf 7822176178857304195102) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 8559982881516640485388) (lf 106115691421857) (lf 106115691421857)) (node (lf 1071983720075411622) (lf 130856648556636) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3326265) (lf 9445804930211334963268) (lf 3326265) (lf 3326265)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 131956429357152) (lf 59926672416781) (lf 59926672416781)) (node (lf 132506252353737) (lf 122055320911886) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107210014928) (lf 7674728328156437577760) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14429708439) (lf 117659287601196) (lf 14429708439) (lf 14429708439)) (node (lf 1080969475564880040) (lf 108860778528776) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12839492374438441861148) (lf 8560226076996030562318) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067180253) (lf 8707854084876131860516) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 52228882882575) (lf 16644964472) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570810909) (lf 8560181037701221892104) (lf 68723570810909) (lf 68723570810909)) (node (lf 59930162520133) (lf 1818718) (lf 59930162520133) (lf 59930162520133)) (node (lf 3260685) (lf 7674737344151785357360) (lf 3260685) (lf 3260685))) (node (node (lf 95119098552453) (lf 1035937876733116456) (lf 95119098552453) (lf 95119098552453)) (node (lf 9445602263833815416992) (lf 8781388846397831544844) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132506789388489) (lf 6936714446720102334490) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227975) (lf 8560280156475442823248) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188972292462395396) (lf 15033172035) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130304812884109) (lf 1117024663211278420) (lf 130304812884109) (lf 130304812884109)) (node (lf 12544308438262509879364) (lf 8560009904213916385294) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121131109) (lf 8707908125872637149216) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269787) (lf 105565196386356) (lf 1269787) (lf 1269787)) (node (lf 1564823) (lf 6051252706886319079432) (lf 1564823) (lf 1564823)) (node (lf 12913153249393756520478) (lf 8781713106670514438158) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 2089087) (lf 107764756545596) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843072142) (lf 8265096191712208519192) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808194401697948) (lf 9445804897225986129928) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 125909316706469) (lf 108864268189756) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391773) (lf 7305793462074738245692) (lf 3391773) (lf 3391773))) (node (node (lf 15503532199) (lf 8265105209906579554348) (lf 15503532199) (lf 15503532199)) (node (lf 125358554259588) (lf 8117360102938608271372) (lf 125358554259588) (lf 125358554259588)) (node (lf 8255299691) (lf 140747824168986) (lf 8255299691) (lf 8255299691)) (node (lf 3424597) (lf 9445777921807710224476) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 90119) (lf 3457381) (lf 90119) (lf 90119)) (node (lf 89464347826477860678582280) (lf 1135017069340753972) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 936859236700815496) (lf 8117504218126684389388) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1135039063399366828) (lf 8560280126788628873242) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9887652997285959254020) (lf 123155772080156) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176731410598) (lf 6936606350433440595976) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120967255) (lf 127552879132686) (lf 8120967255) (lf 8120967255)) (node (lf 13872528070710125199416) (lf 7231970443788607258660) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 33537319477261) (lf 14362935382) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622825) (lf 122054918258696) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313297) (lf 103364830920736) (lf 70925010313297) (lf 70925010313297)) (node (lf 14167680482238421467200) (lf 120960238452816) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 123708011454621) (lf 131954818383900) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 103363488743436) (lf 1581121) (lf 1581121)) (node (lf 57731273252903) (lf 129755660517446) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506479) (lf 8781587035567761784900) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (node (lf 6789194545579406164104) (lf 9371954901322555981888) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1958031) (lf 9445795892225754628108) (lf 1958031) (lf 1958031)) (node (lf 141303419363505) (lf 120957017227296) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 115459056910483) (lf 125355600674856) (lf 115459056910483) (lf 115459056910483)) (node (lf 132503030849709) (lf 8117206978352254140424) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376087579) (lf 7674728318260832927758) (lf 6376087579) (lf 6376087579)) (node (lf 139654890217658) (lf 8560181053094384680996) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 121508719730829) (lf 125359358771296) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311931) (lf 8191201120230085984264) (lf 68723839311931) (lf 68723839311931)) (node (lf 1013431976714698912) (lf 120957285662756) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195139) (lf 130857453863016) (lf 3195139) (lf 3195139))) (node (node (lf 29140078370853) (lf 1008916278297755678) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557171377) (lf 7305631306099873546252) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500754985) (lf 130856782774366) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375425) (lf 8560280150977884684358) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (node (lf 59927477723149) (lf 1035953272043389028) (lf 59927477723149) (lf 59927477723149)) (node (lf 5839151123) (lf 140747018862606) (lf 5839151123) (lf 5839151123)) (node (lf 9445818464106941382832) (lf 8781532972581023940640) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1677910025) (lf 16107536428) (lf 1677910025) (lf 1677910025)) (node (lf 103916265447589) (lf 127552476479496) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709890928797) (lf 8191345238716696985614) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224653533) (lf 9445732855025110859812) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88521357615247) (lf 139654620758136) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187741) (lf 8707800026287440527368) (lf 106115557187741) (lf 106115557187741)) (node (lf 57731139018789) (lf 2097280) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211535) (lf 8707755012281399296048) (lf 3211535) (lf 3211535))) (node (node (lf 99517413499013) (lf 1080989266169593896) (lf 99517413499013) (lf 99517413499013)) (node (lf 811075) (lf 107761535320076) (lf 811075) (lf 811075)) (node (lf 128108474212521) (lf 8707601877799440515098) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162443) (lf 9445732879214366670928) (lf 3162443) (lf 3162443)))) (node (node (node (lf 110511187370119) (lf 123158724870211) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062952877965025420) (lf 9150621011627589025888) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 120960574963908) (lf 6936714440123032567822) (lf 120960574963908) (lf 120960574963908)) (node (lf 7852564565) (lf 108862657576996) (lf 7852564565) (lf 7852564565))) (node (node (lf 85232590831888008332066826) (lf 138550545711156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639541) (lf 6936714436824497684488) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862815) (lf 90170288537626) (lf 140202833862815) (lf 140202833862815)) (node (lf 14093884496544365527102) (lf 130854501072956) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 35736342749213) (lf 9150548914451132366872) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592303) (lf 6051171644292049518604) (lf 4362592303) (lf 4362592303)) (node (lf 134705812644037) (lf 127555966140476) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178785) (lf 9445615774628938547260) (lf 3178785) (lf 3178785))) (node (node (lf 15503581351) (lf 1135039059036438572) (lf 15503581351) (lf 15503581351)) (node (lf 1468229558381068294) (lf 8781442889593360089100) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 59930565189677) (lf 8560081968405024210970) (lf 59930565189677) (lf 59930565189677)) (node (lf 3391835) (lf 9445795937305731367006) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 548883) (lf 548883)) (node (lf 128104984289447) (lf 131954818629690) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044949476249731208) (lf 9445669791436188024844) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438324271) (lf 8707863086577828479002) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11544002701) (lf 95668115193886) (lf 11544002701) (lf 11544002701)) (node (lf 1071961176664227982) (lf 8190984947447971807240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510256153) (lf 7231916388498450808846) (lf 6510256153) (lf 6510256153)) (node (lf 1153058410180968632) (lf 8707709969688055742500) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10478164998020239958042) (lf 1966280) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1414197357364871227) (lf 140746616209416) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 6510223393) (lf 120957017227296) (lf 6510223393) (lf 6510223393)) (node (lf 141304358904033) (lf 130855843250256) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8265006124671624773784) (lf 9298167905236374257692) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567473) (lf 120955675049996) (lf 70922862567473) (lf 70922862567473)) (node (lf 13208337187768711561254) (lf 122059750096976) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 3326257) (lf 8781641078763290329156) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 8560118009301034123400) (lf 1144046259633373248) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 22549364817) (lf 90169483231246) (lf 22549364817) (lf 22549364817)) (node (lf 132507057856689) (lf 130852622024736) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5838725143) (lf 138549740404776) (lf 5838725143) (lf 5838725143)) (node (lf 106114751766697) (lf 9445372551661757775880) (lf 106114751766697) (lf 106114751766697)) (node (lf 51133398294557) (lf 8707745986390446866446) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889492541) (lf 8117504231320823922724) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 990895282853224588) (lf 138553498501216) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 33539064438813) (lf 7674728314962298044424) (lf 33539064438813) (lf 33539064438813)) (node (lf 1153045214430625952) (lf 130852890460196) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3383707) (lf 7231970450385677025328) (lf 3383707) (lf 3383707))) (node (node (lf 88255274378863047984037892) (lf 8412724190796216795166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115288670369) (lf 6493992581253686394892) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621361843598311464) (lf 140753058660456) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3178821) (lf 8560289158177139441734) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 97318390243469) (lf 1117019164847833190) (lf 97318390243469) (lf 97318390243469)) (node (lf 117661972979858) (lf 7231817309306648477710) (lf 117661972979858) (lf 117661972979858)) (node (lf 2007267) (lf 8707800039481580060704) (lf 2007267) (lf 2007267))) (node (node (lf 88520954929289) (lf 116559910174766) (lf 88520954929289) (lf 88520954929289)) (node (lf 134153036562613) (lf 6051225685288554807304) (lf 134153036562613) (lf 134153036562613)) (node (lf 123160135106716) (lf 9445723835731228196878) (lf 123160135106716) (lf 123160135106716)) (node (lf 139104664395965) (lf 107763951239216) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 105014166282383) (lf 900818891721572376) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399599773) (lf 9445723832432693313544) (lf 103916399599773) (lf 103916399599773)) (node (lf 107598678076773038304280612) (lf 114361021104176) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326223) (lf 8560280138883256778800) (lf 3326223) (lf 3326223))) (node (node (lf 8412526040113757855906) (lf 9371810775139363586092) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1459212463387459588) (lf 122055186694156) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9150666052579048063144) (lf 103364428267546) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293515) (lf 8781713142954398154832) (lf 3293515) (lf 3293515)))) (node (node (node (lf 900803497552822404) (lf 86871619387416) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941189316623) (lf 9372063005305799114848) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 8117306060842591354894) (lf 1761367) (lf 1761367)) (node (lf 16712114389) (lf 127554355527716) (lf 16712114389) (lf 16712114389))) (node (node (lf 837756402579759250) (lf 123157785346106) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825541145) (lf 8117306057544056471560) (lf 3825541145) (lf 3825541145)) (node (lf 53332690051153) (lf 107762474844186) (lf 53332690051153) (lf 53332690051153)) (node (lf 1153061708313116862) (lf 122058944790596) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 53328528777241) (lf 9371657643955939688476) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228243487) (lf 7674485122781442850828) (lf 4228243487) (lf 4228243487)) (node (lf 134706081079461) (lf 108864805060676) (lf 134706081079461) (lf 134706081079461)) (node (lf 3195173) (lf 8560280145480326545468) (lf 3195173) (lf 3195173))) (node (node (lf 26940786663461) (lf 954873083842953262) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575462789254) (lf 7674728317161321299980) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1639378441399517228) (lf 8560136011600552755226) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3277149)))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (node (lf 128104984289445) (lf 1144046259230720058) (lf 128104984289445) (lf 128104984289445)) (node (lf 1827025) (lf 8781641047976964751372) (lf 1827025) (lf 1827025)) (node (lf 1648386740300103726) (lf 7231862355198526914592) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 1215997189164187654) (lf 125354929586206) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 35737416622121) (lf 5682236760618164142088) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549291054145634328) (lf 8191147080333092323342) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8523849851) (lf 8117450188125295378468) (lf 8523849851) (lf 8523849851))) (node (node (lf 103914654638235) (lf 123159530176596) (lf 103914654638235) (lf 103914654638235)) (node (lf 138001394393243) (lf 8117360100739585015816) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345490653) (lf 130852622024736) (lf 141302345490653) (lf 141302345490653)) (node (lf 141303956250849) (lf 129757136912476) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1335331) (lf 9150611967044938924060) (lf 1335331) (lf 1335331)) (node (lf 96716463925156082222497824) (lf 130851279847436) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1071984270166999238) (lf 140751448047696) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3408183) (lf 8781650085962545086532) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 1008923977697722454) (lf 26941055082509) (lf 26941055082509)) (node (lf 22549364817) (lf 107761669537806) (lf 22549364817) (lf 22549364817)) (node (lf 141303419314385) (lf 8781442900588476366880) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14429659287) (lf 102266124582956) (lf 14429659287) (lf 14429659287)) (node (lf 864788446912544936) (lf 1114120) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 68725987057693) (lf 8191246159524894654478) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 8781587017975575740452) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18144022421519) (lf 136354743648356) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723839311925) (lf 8707745983091911983112) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789603) (lf 1605700) (lf 15369789603) (lf 15369789603)) (node (lf 3326217) (lf 8191237171017337569328) (lf 3326217) (lf 3326217))) (node (node (lf 125905424130211) (lf 7822257249148155150376) (lf 125905424130211) (lf 125905424130211)) (node (lf 7121298999747529801888) (lf 7674584201973245181964) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 132506789404873) (lf 7231844337501482516506) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293509) (lf 8707908146763358076998) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304007577741) (lf 8265105231896812109908) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132995625029) (lf 6051252710184853962766) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859795) (lf 9445723845626832846880) (lf 1859795) (lf 1859795))) (node (node (lf 101165808427158) (lf 16107552814) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564857) (lf 7305604282303086018568) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 9445732842930482954254) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 122057602613296) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7010483411371519295630) (lf 131954818351128) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472885) (lf 9445732839631948070920) (lf 139101174472885) (lf 139101174472885)) (node (lf 128108474425541) (lf 129754184122416) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424537) (lf 8707863098672456384560) (lf 3424537) (lf 3424537))) (node (node (lf 8412526040113757855876) (lf 131954818514988) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125358554284229) (lf 140746884644876) (lf 125358554284229) (lf 125358554284229)) (node (lf 9150666052578913616040) (lf 122056126218266) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3244369) (lf 8707863122861712195676) (lf 3244369) (lf 3244369)))) (node (node (node (lf 900812294652502148) (lf 13423018008) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61027123585039) (lf 1135043461646352504) (lf 61027123585039) (lf 61027123585039)) (node (lf 12617996332616565440534) (lf 8781388847497343172622) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980549813) (lf 6936768495413189017636) (lf 16980549813) (lf 16980549813))) (node (node (lf 102265185853586) (lf 13423345728) (lf 102265185853586) (lf 102265185853586)) (node (lf 12953526453) (lf 8781388844198808289288) (lf 12953526453) (lf 12953526453)) (node (lf 8657838175) (lf 122056126218266) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841345) (lf 140750642741316) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10625756967207516225560) (lf 1080956280014962716) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575583) (lf 8707502790911056789516) (lf 12953575583) (lf 12953575583)) (node (lf 8707908163813707907236) (lf 127556503011396) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3408169) (lf 7674737355146901635140) (lf 3408169) (lf 3408169))) (node (node (lf 26940786647049) (lf 1080981569990737966) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035271) (lf 8781532961585907662860) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057823917) (lf 8560172040397571784730) (lf 132507057823917) (lf 132507057823917)) (lf 3211615))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 57727649128457) (lf 1080969475765305396) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 8707754992490189996044) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957302001836) (lf 8117504225823265783834) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1206980094170578948) (lf 16107372568) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131404458762415) (lf 6051162634893771505672) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510272597) (lf 114358739402766) (lf 6510272597) (lf 6510272597)) (node (lf 8121131113) (lf 8191147092427720228900) (lf 8121131113) (lf 8121131113))) (node (node (lf 33537051025421) (lf 138551351017536) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526425) (lf 108860778528776) (lf 12953526425) (lf 12953526425)) (node (lf 6510321745) (lf 90170691190816) (lf 6510321745) (lf 6510321745)) (node (lf 70926889394241) (lf 129755660517446) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 123708011454623) (lf 954873082634993692) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819226783) (lf 90169349013516) (lf 12819226783) (lf 12819226783)) (node (lf 61029942616163) (lf 120959567364166) (lf 61029942616163) (lf 61029942616163)) (node (lf 3440941) (lf 8117504248913009967172) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 128105521225897) (lf 1135017070146060352) (lf 128105521225897) (lf 128105521225897)) (node (lf 1630351) (lf 9445732841830971326476) (lf 1630351) (lf 1630351)) (node (lf 132507192107185) (lf 103364830920736) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1234031379621265427) (lf 105564391079976) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 1369129474381414440) (lf 6936615357632695353352) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6241869851) (lf 8117414147233648443406) (lf 6241869851) (lf 6241869851)) (node (lf 17114833147) (lf 7674737337554715590692) (lf 17114833147) (lf 17114833147))) (node (node (lf 103914654638221) (lf 123159664394326) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548349) (lf 7231970428395444469768) (lf 1548349) (lf 1548349)) (node (lf 141302345474209) (lf 107763145932836) (lf 141302345474209) (lf 141302345474209)) (node (lf 9482770504547611443392) (lf 130856782774366) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 55528088969251) (lf 8264898036627138740254) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115691323553) (lf 87970325725196) (lf 106115691323553) (lf 106115691323553)) (node (lf 1908841) (lf 140752253354076) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 8560226107782356140102) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543626759) (lf 3408249) (lf 1543626759) (lf 1543626759)) (node (lf 33538124849165) (lf 1117015866312949856) (lf 33538124849165) (lf 33538124849165)) (node (lf 131956429430984) (lf 127552879132686) (lf 131956429430984) (lf 131956429430984)) (node (lf 9445818464107210014896) (lf 8191237162221244547104) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14429642887) (lf 123156845821996) (lf 14429642887) (lf 14429642887)) (node (lf 1080969475564863656) (lf 114358336749576) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12839492372788973043740) (lf 8707800029585975410702) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067180221) (lf 8781641061171104284708) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 52231030431759) (lf 16913399932) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570745373) (lf 8707754990291166740488) (lf 68723570745373) (lf 68723570745373)) (node (lf 64328745951333) (lf 1900648) (lf 64328745951333) (lf 64328745951333)) (node (lf 3293453) (lf 8117459201921619902512) (lf 3293453) (lf 3293453))) (node (node (lf 125905692598437) (lf 131954818482216) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 9445471633052583362572) (lf 565315) (lf 565315)) (node (lf 132506789388457) (lf 7231862351899992031258) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260743) (lf 9445723872015111913552) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740061028098481635332) (lf 1966091) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 846773498580074636) (lf 9150593984532266614870) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510330785989) (lf 8707583856803861233678) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131061) (lf 96768029491236) (lf 8121131061) (lf 8121131061))) (node (node (lf 17044376608787) (lf 13423247412) (lf 17044376608787) (lf 17044376608787)) (node (lf 1368215) (lf 6936696422425988169736) (lf 1368215) (lf 1368215)) (node (lf 12913288357932669026334) (lf 9445795893325266255886) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 70927023726687) (lf 108864268189756) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8191210140077751713934) (lf 9150539907251877609496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401632412) (lf 78074720927756) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134706081112293) (lf 114361826410556) (lf 134706081112293) (lf 134706081112293)) (node (lf 3490077) (lf 8117450201319434911804) (lf 3490077) (lf 3490077))) (node (node (lf 11745419427) (lf 1080987067414741036) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 8191147079233580695564) (lf 1630279) (lf 1630279)) (node (lf 13355992209000642732130) (lf 7231916395095520575514) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3424599) (lf 8707908159957497610334) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (node (lf 97318121824421) (lf 1144024268595511348) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560226109437932765320) (lf 8191291194421656813580) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 8781641055673546145818) (lf 1957999) (lf 1957999))) (node (node (lf 94568470126724) (lf 16107405340) (lf 94568470126724) (lf 94568470126724)) (node (lf 1071953480082833550) (lf 7231754255613330292744) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6510272537) (lf 129751902421006) (lf 6510272537) (lf 6510272537)) (node (lf 141303956283625) (lf 7305757420083579682852) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129505521677) (lf 15034024032) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622809) (lf 127552476479496) (lf 16711622809) (lf 16711622809)) (node (lf 53332555735073) (lf 107762877497376) (lf 53332555735073) (lf 53332555735073)) (node (lf 14167680482238421270592) (lf 122059750096976) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 123708011454617) (lf 1117002669220626460) (lf 123708011454617) (lf 123708011454617)) (node (lf 70922862583857) (lf 107761535320076) (lf 70922862583857) (lf 70922862583857)) (node (lf 61029808365639) (lf 130855172161606) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178801) (lf 8191345268403510935620) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 8560118009301034123428) (lf 1080990367291850816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071978771065127054) (lf 9445804899425009385484) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507191877809) (lf 122056528871456) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 8190993954647226564616) (lf 106114751783081) (lf 106114751783081)) (node (lf 104576584825608357357961242) (lf 8117450176030667472910) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 8707755005684329529380) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489084556) (lf 126458870415456) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 33539064504365) (lf 8560136001704948105224) (lf 33539064504365) (lf 33539064504365)) (node (lf 1153045214564941984) (lf 122056797306916) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227907) (lf 140753058660456) (lf 3227907) (lf 3227907))) (node (node (lf 55528357437477) (lf 131954818400286) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557105825) (lf 8191075021639542636556) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500738601) (lf 140752387571806) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440961) (lf 8707854103567829532742) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865974057410596) (lf 131956697792612) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 14430150867) (lf 6051225688587089690638) (lf 14430150867) (lf 14430150867)) (node (lf 958563) (lf 7674737335355692335136) (lf 958563) (lf 958563))) (node (node (lf 2214797321) (lf 136350985551916) (lf 2214797321) (lf 2214797321)) (node (lf 134702859460773) (lf 129751499767816) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103322218653) (lf 8560280120191559106574) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224653501) (lf 8781695104366632828964) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 105014166282395) (lf 139654889193596) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472891) (lf 8191345235418162102280) (lf 139101174472891) (lf 139101174472891)) (node (lf 64328745918533) (lf 103365904662576) (lf 64328745918533) (lf 64328745918533)) (node (lf 3244303) (lf 8781541988576371720240) (lf 3244303) (lf 3244303))) (node (node (lf 125906229502117) (lf 1080990365681238056) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 108861046964236) (lf 1613893) (lf 1613893)) (node (lf 132506789159081) (lf 8781388854094412939290) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195211) (lf 8707908152260916215888) (lf 3195211) (lf 3195211)))) (node (node (node (lf 110511187370117) (lf 16107765827) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062952877763625100) (lf 1117024664016584800) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134155184283858) (lf 7231862345302922264590) (lf 134155184283858) (lf 134155184283858)) (node (lf 7852564533) (lf 114360215797796) (lf 7852564533) (lf 7852564533))) (node (node (lf 85232590957988797898440714) (lf 105565599039546) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362543145) (lf 7231862342004387381256) (lf 4362543145) (lf 4362543145)) (node (lf 1144037465621446814) (lf 1261594) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1153061709118554334) (lf 108864805060676) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 53328528793629) (lf 9150593950447406153752) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592287) (lf 78074720927756) (lf 4362592287) (lf 4362592287)) (node (lf 134705812644005) (lf 129754989428796) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211553) (lf 8117459208518689669180) (lf 3211553) (lf 3211553))) (node (node (lf 15503515783) (lf 7822284274044454305838) (lf 15503515783) (lf 15503515783)) (node (lf 15503794375) (lf 7231970430594467725324) (lf 15503794375) (lf 15503794375)) (node (lf 68726792429613) (lf 8707655920994969059354) (lf 68726792429613) (lf 68726792429613)) (node (lf 3178845) (lf 8781713156148537688168) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539303) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 1135017069743407162) (lf 128104447402121) (lf 128104447402121)) (node (lf 876635) (lf 8191345237617185357836) (lf 876635) (lf 876635)) (node (lf 69826438291503) (lf 9445732849527552720922) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 94568470126724) (lf 13423067166) (lf 94568470126724) (lf 94568470126724)) (node (lf 1450033) (lf 8559919828922833928200) (lf 1450033) (lf 1450033)) (node (lf 8120868889) (lf 7305703364793423233038) (lf 8120868889) (lf 8120868889)) (node (lf 140754200461496) (lf 8781496945983028166692) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 85837127663781805736280076) (lf 16644636792) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11585104751533025091610) (lf 7231916385199915925512) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8657838113) (lf 122056528871456) (lf 8657838113) (lf 8657838113)) (node (lf 141304224751841) (lf 140751448047696) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1008911880453079196) (lf 9371954881531346681884) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 70922862567457) (lf 122055186694156) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608643271) (lf 127557308317776) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375413) (lf 9445723865418042146884) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034107016) (lf 1008922878186094676) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 2752593) (lf 1163278) (lf 2752593) (lf 2752593)) (node (lf 141303419347153) (lf 140748226822176) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893331) (lf 139649252048936) (lf 10268893331) (lf 10268893331)) (node (lf 132503030833321) (lf 84671522357256) (lf 132503030833321) (lf 132503030833321)) (node (lf 68725718605853) (lf 8781532962685419290638) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889361469) (lf 8191291207615796346916) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1302559) (lf 139653010145376) (lf 1302559) (lf 1302559)) (node (lf 68723570860061) (lf 8117450172732132589576) (lf 68723570860061) (lf 68723570860061)) (node (lf 6913040483) (lf 140748495257636) (lf 6913040483) (lf 6913040483)) (node (lf 3178761) (lf 8707709976285125509168) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414894044026257412) (lf 9371954882630858309662) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197695665) (lf 6936714439023520940044) (lf 141300197695665) (lf 141300197695665)) (node (lf 1621361843598295080) (lf 130857722298476) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3195205) (lf 8707863110767084290118) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 136355549610104) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 7674539167076483022862) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 8191345248612301635616) (lf 2007251) (lf 2007251))) (node (node (lf 101715631349897) (lf 123156980039726) (lf 101715631349897) (lf 101715631349897)) (node (lf 134152768102564) (lf 84671522357256) (lf 134152768102564) (lf 134152768102564)) (node (lf 1135030266232471708) (lf 8560289127390813863950) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104127525053) (lf 108863462883376) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 87421577519247) (lf 963880281621315608) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021037) (lf 8560289124092278980616) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598382910851810972958756) (lf 120958090969136) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3358995) (lf 8707854091473201627184) (lf 3358995) (lf 3358995))) (node (node (lf 8412490009117514285188) (lf 963880282963492908) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1459221259480481796) (lf 127552744914956) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8855486620552901755048) (lf 107762474844186) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342667) (lf 9445795929609149972560) (lf 3342667) (lf 3342667)))) (node (node (node (lf 900812293645844612) (lf 92369177608216) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 34637904994319) (lf 1080990369707769956) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839151175) (lf 8191093037137563779086) (lf 5839151175) (lf 5839151175)) (node (lf 16712114357) (lf 129753378816036) (lf 16712114357) (lf 16712114357))) (node (node (lf 86871888846994) (lf 16107651130) (lf 86871888846994) (lf 86871888846994)) (node (lf 8120639529) (lf 8191093033839028895752) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329693) (lf 108861986488346) (lf 70925010329693) (lf 70925010329693)) (node (lf 1148555359906676926) (lf 127556503011396) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10625612834976808796184) (lf 900812294920142876) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341855) (lf 8117206980551277395980) (lf 8523341855) (lf 8523341855)) (node (lf 130307497435301) (lf 114362363281476) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227941) (lf 8781641074365243818044) (lf 3227941) (lf 3227941))) (node (node (lf 22542605918217) (lf 1008916279371497518) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 8117450174931155845132) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429788191944845590572) (lf 8781496940485470027802) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293533)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 963880284305670208) (lf 101716168319113) (lf 101716168319113)) (node (lf 1958097) (lf 9445723834631716569100) (lf 1958097) (lf 1958097)) (node (lf 1648386740300070958) (lf 8560027928508030550048) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1215997190170861578) (lf 16107421726) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 35737416605737) (lf 5903597689503081414664) (lf 35737416605737) (lf 35737416605737)) (node (lf 1549304248956256280) (lf 8560081961807954444302) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8389615723) (lf 8191237164420267802660) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506840682651) (lf 125358553464916) (lf 121506840682651) (lf 121506840682651)) (node (lf 104466222637210) (lf 8191147077034557440008) (lf 104466222637210) (lf 104466222637210)) (node (lf 123710025212065) (lf 140748226822176) (lf 123710025212065) (lf 123710025212065)) (node (lf 141303419248833) (lf 130856648556636) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 11208532131) (lf 9150620974244193681436) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268288241696) (lf 140746884644876) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1071984270166999206) (lf 122060555403356) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3424567) (lf 9445732872617296904260) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3424627) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 1035945575461994582) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101206729) (lf 108861181181966) (lf 15101206729) (lf 15101206729)) (node (lf 141303419314353) (lf 7231970441589584003104) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671546515) (lf 105564659515436) (lf 10671546515) (lf 10671546515)) (node (lf 8855301943827497320616) (lf 96766150443016) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 68725718556701) (lf 8781541969884674048014) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419772) (lf 9445669804630327558180) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 34636831121423) (lf 138553766936676) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738221912093) (lf 8781532959386884407304) (lf 35738221912093) (lf 35738221912093)) (node (lf 15504007331) (lf 1622086) (lf 15504007331) (lf 15504007331)) (node (lf 3178765) (lf 8560172052492199690288) (lf 3178765) (lf 3178765))) (node (node (lf 99517413499043) (lf 900825489865179176) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602264933595545776) (lf 8117306059743079727116) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835915977) (lf 8560009910810986151962) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342661) (lf 8781695123058330501190) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 1080981572540874836) (lf 103915460010125) (lf 103915460010125)) (node (lf 6241820741) (lf 87970459942926) (lf 6241820741) (lf 6241820741)) (node (lf 137455329886418) (lf 8560289137286418513952) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 101165338640520) (lf 136351119769646) (lf 101165338640520) (lf 101165338640520)) (node (lf 1515687) (lf 8191047997842755108872) (lf 1515687) (lf 1515687)) (node (lf 53332690001951) (lf 8707908115977032499214) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513899808129212) (lf 127555160834096) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191075032088930599054) (lf 1117002668952191000) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557073053) (lf 8707908112678497615880) (lf 106115557073053) (lf 106115557073053)) (node (lf 128108474425509) (lf 130853695766576) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162395) (lf 8781650074967428808752) (lf 3162395) (lf 3162395))) (node (node (lf 3154452519) (lf 1117002670294368300) (lf 3154452519) (lf 3154452519)) (node (lf 116561655931012) (lf 7231916387398939181068) (lf 116561655931012) (lf 116561655931012)) (node (lf 7449976939) (lf 127553684439066) (lf 7449976939) (lf 7449976939)) (node (lf 3260753) (lf 8781650099156684619868) (lf 3260753) (lf 3260753)))) (node (node (node (lf 106507) (lf 116558433779736) (lf 106507) (lf 106507)) (node (lf 11142328850567662002214) (lf 1144050660901109880) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 122060220809414) (lf 96766553096206) (lf 122060220809414) (lf 122060220809414)) (node (lf 16443547861) (lf 7231916400593078714404) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286173) (lf 123158187999296) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 9445471630853560107016) (lf 12416622761) (lf 12416622761)) (node (lf 6510338081) (lf 127553684439066) (lf 6510338081) (lf 6510338081)) (node (lf 70927023808609) (lf 114362497499206) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10625756967207516209176) (lf 9150341751067296202780) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114341567) (lf 8781289767206029213708) (lf 17114341567) (lf 17114341567)) (node (lf 9003056068993060733092) (lf 129755526299716) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424553) (lf 8191246189211708604484) (lf 3424553) (lf 3424553))) (node (node (lf 57727649128485) (lf 1080987067548958766) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614601) (lf 9445615748240659480588) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091565) (lf 8707745992987516633114) (lf 139104396091565) (lf 139104396091565)) (lf 3244383))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (node (lf 57728185999369) (lf 9371810779537410097204) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 8781541968785162420236) (lf 128107132035209) (lf 128107132035209)) (node (lf 138554573168812) (lf 8191291202118238208026) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 1206988890263601156) (lf 13423050780) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131403519221903) (lf 76974940848136) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120885333) (lf 120955809267726) (lf 8120885333) (lf 8120885333)) (node (lf 8658034793) (lf 8707655926492527198244) (lf 8658034793) (lf 8658034793))) (node (node (lf 51129237069837) (lf 139650862661696) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711688377) (lf 114358336749576) (lf 16711688377) (lf 16711688377)) (node (lf 8657838173) (lf 1310752) (lf 8657838173) (lf 8657838173)) (node (lf 70926620958785) (lf 130855172161606) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 106113677893785) (lf 1008916278163537948) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325167) (lf 1146892) (lf 17114325167) (lf 17114325167)) (node (lf 57731273482311) (lf 122059079008326) (lf 57731273482311) (lf 57731273482311)) (node (lf 3440943) (lf 8191291225207982391364) (lf 3440943) (lf 3440943)))) (node (node (node (lf 872488965) (lf 3260781) (lf 872488965) (lf 872488965)) (node (lf 128104984289417) (lf 1080987068756918336) (lf 128104984289417) (lf 128104984289417)) (node (lf 1958111) (lf 8781695091172493295628) (lf 1958111) (lf 1958111)) (node (lf 141303419363561) (lf 107762877497376) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10403111059) (lf 13423149096) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 7231763262812585050120) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376087635) (lf 8560136005003482988558) (lf 6376087635) (lf 6376087635)) (node (lf 16980598971) (lf 8117459195324550135844) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682637) (lf 16107880534) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026805) (lf 7305757404690416893960) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345375905) (lf 108862657576996) (lf 141302345375905) (lf 141302345375905)) (node (lf 9482761497348356702400) (lf 140752387571806) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 29140078338083) (lf 8265006123018195828766) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197744817) (lf 6493974566855176880140) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500755045) (lf 127558247841886) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522875) (lf 8707800060372300988486) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723173) (lf 1135030264822464608) (lf 59927477723173) (lf 59927477723173)) (node (lf 6107603027) (lf 129751902421006) (lf 6107603027) (lf 6107603027)) (node (lf 8892402629997261095088) (lf 8560172043696106668064) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7895918115861830975622) (lf 125355869110316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286629) (lf 120955406614536) (lf 33538930286629) (lf 33538930286629)) (node (lf 12839492374438441811996) (lf 8781587005880947834894) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067049149) (lf 8707863092075386617892) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86441664369572614550798358) (lf 17047617662) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557187765) (lf 9445624753240890982408) (lf 106115557187765) (lf 106115557187765)) (node (lf 59930430971973) (lf 1933420) (lf 59930430971973) (lf 59930430971973)) (node (lf 3326221) (lf 8191246178216592326704) (lf 3326221) (lf 3326221))) (node (node (lf 125906229469349) (lf 1117002670025932840) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 96766418878476) (lf 581699) (lf 581699)) (node (lf 136904835899593) (lf 8117306067439661121562) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293511) (lf 8560289163674697580624) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188972293469052934) (lf 1966147) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1062952877965025444) (lf 9371954913417183887446) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 134705007206597) (lf 90169483231246) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566549) (lf 103365099356196) (lf 8389566549) (lf 8389566549))) (node (node (lf 32437673631771) (lf 123157382692916) (lf 32437673631771) (lf 32437673631771)) (node (lf 104465954029718) (lf 90169080578056) (lf 104465954029718) (lf 104465954029718)) (node (lf 12913288357382577635358) (lf 9445804900524521013262) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 69827243663455) (lf 120958896275516) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1318945) (lf 8265105198911463276568) (lf 1318945) (lf 1318945)) (node (lf 9298023808193998979228) (lf 5682236762817187397644) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307766132933) (lf 120958896275516) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440927) (lf 8560172059089269456956) (lf 3440927) (lf 3440927))) (node (node (lf 15503515811) (lf 1080990365949673516) (lf 15503515811) (lf 15503515811)) (node (lf 1468229559387742274) (lf 8560081960708442816524) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1941613) (lf 7674638252865355120666) (lf 1941613) (lf 1941613)) (node (lf 3227993) (lf 8781695136252470034526) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286727) (lf 3408231) (lf 286727) (lf 286727)) (node (lf 92919941079177) (lf 1144046258828066868) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044945627757707400) (lf 8560226075896518934540) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826438324327) (lf 9445723842328297963546) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10470137988) (lf 136349911810076) (lf 10470137988) (lf 10470137988)) (node (lf 1071961176731410574) (lf 7674476113383164837896) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8120885273) (lf 130851414065166) (lf 8120885273) (lf 8120885273)) (node (lf 141303956185273) (lf 8117414159328276348964) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384602653) (lf 15302459492) (lf 51131384602653) (lf 51131384602653)) (node (lf 9150449853405299277976) (lf 129751499767816) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010313249) (lf 108862389141536) (lf 70925010313249) (lf 70925010313249)) (node (lf 14167680482238152835136) (lf 127557308317776) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 864779649745649816) (lf 1135017067730141212) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862583841) (lf 108861046964236) (lf 70922862583841) (lf 70922862583841)) (node (lf 61029808136231) (lf 140750776959046) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211569) (lf 8560280149878373056580) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3211631) (lf 4630618117) (lf 4630618117)) (node (lf 8560081976655523119240) (lf 1117024661869101120) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1712209) (lf 84671925010446) (lf 1712209) (lf 1712209)) (node (lf 141303419347177) (lf 127554087092256) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080579607) (lf 16107503656) (lf 2080579607) (lf 2080579607)) (node (lf 132503030849705) (lf 8559928836122088685576) (lf 132503030849705) (lf 132503030849705)) (node (lf 1810525) (lf 8191237152325639897102) (lf 1810525) (lf 1810525)) (node (lf 68727732019293) (lf 8781541981979301953572) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 990895282853224602) (lf 16107962464) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 33539064504349) (lf 8781496930589865377800) (lf 33539064504349) (lf 33539064504349)) (node (lf 9445746397716005126304) (lf 127554355527716) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3252619) (lf 130857722298476) (lf 3252619) (lf 3252619))) (node (node (lf 55528894308389) (lf 1117002669354844190) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197728433) (lf 8560009903114404757516) (lf 141300197728433) (lf 141300197728433)) (node (lf 1621361843598311524) (lf 129757942218856) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3522881) (lf 8781641079862801956934) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865974057410572) (lf 1117018065336205412) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14295916691) (lf 84671925010446) (lf 14295916691) (lf 14295916691)) (node (lf 1666398940121808978) (lf 8707755003485306273824) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 3825410057) (lf 105564793733166) (lf 3825410057) (lf 3825410057)) (node (lf 103366442524836) (lf 130851011411976) (lf 103366442524836) (lf 103366442524836)) (node (lf 139103053717661) (lf 8707854072781503954958) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224522429) (lf 9445777891021384646692) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122606352326811) (lf 900805697581842456) (lf 122606352326811) (lf 122606352326811)) (node (lf 103916399665309) (lf 8560280116893024223240) (lf 103916399665309) (lf 103916399665309)) (node (lf 59930162274341) (lf 107763951239216) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260687) (lf 8560226095687728234544) (lf 3260687) (lf 3260687))) (node (node (lf 125906229436549) (lf 1117024660258488360) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042021381) (lf 114358605185036) (lf 55531042021381) (lf 55531042021381)) (node (lf 136904835670185) (lf 9445471640749164757018) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244363) (lf 8781695128555888640080) (lf 3244363) (lf 3244363)))) (node (node (node (lf 110512261243017) (lf 1008923970718318603) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709976289488437388) (lf 1135039062526099552) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134154714497220) (lf 7305649321597894688782) (lf 134154714497220) (lf 134154714497220)) (node (lf 16980582645) (lf 120957285662756) (lf 16980582645) (lf 16980582645))) (node (node (lf 87421711769747) (lf 13423296570) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543129) (lf 7305649318299359805448) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 96767358402586) (lf 1843297) (lf 1843297)) (node (lf 1153061709118554302) (lf 114362363281476) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 53328528793625) (lf 1080990364607496216) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523358271) (lf 7231763265011608305676) (lf 8523358271) (lf 8523358271)) (node (lf 128108474179749) (lf 130854501072956) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277089) (lf 8560181066288524214332) (lf 3277089) (lf 3277089))) (node (node (lf 8486285992611741450374) (lf 8265006131814288850990) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512007) (lf 7305757406889440149516) (lf 13490512007) (lf 13490512007)) (node (lf 1639378441399517284) (lf 7231970438291049119770) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195229)))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 1106053) (lf 1106053)) (node (lf 101716705222821) (lf 8412670162993851039802) (lf 101716705222821) (lf 101716705222821)) (node (lf 1486246157188874250) (lf 8560280119092047478796) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 1648386740300103782) (lf 9445795899922336022554) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1171471) (lf 116558836432926) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 9445363544462503018504) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120967193) (lf 7674638246268285353998) (lf 8120967193) (lf 8120967193)) (node (lf 136905574121656) (lf 7305793448880598712356) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10478164998020038606860) (lf 16913072252) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 105016045559963) (lf 7305703361494888349704) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010214945) (lf 127554087092256) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224751809) (lf 122060555403356) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1008911880453079192) (lf 8486529180390187106332) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862534689) (lf 127552744914956) (lf 70922862534689) (lf 70922862534689)) (node (lf 131407277777095) (lf 129756331606096) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506485) (lf 8560289157077627813956) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 1035944475950366804) (lf 1417261) (lf 1417261)) (node (lf 22549364817) (lf 96766553096206) (lf 22549364817) (lf 22549364817)) (node (lf 141303419347121) (lf 7231916398394055458848) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671562903) (lf 95669054717996) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607917) (lf 87970057289736) (lf 132504104607917) (lf 132504104607917)) (node (lf 68725987057749) (lf 7674737325460087685134) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 8560226089090658467876) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18144022454287) (lf 126459138850916) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738221977645) (lf 8191237149027105013768) (lf 35738221977645) (lf 35738221977645)) (node (lf 7181492323) (lf 1441840) (lf 7181492323) (lf 7181492323)) (node (lf 3211529) (lf 7305793455477668479024) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414894044227608580) (lf 1080990365010149406) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197695649) (lf 7231862344203410636812) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608659625) (lf 140753327095916) (lf 128108608659625) (lf 128108608659625)) (node (lf 3227973) (lf 8781650087062056714310) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 3473789) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511117) (lf 138554572865660) (lf 103915728511117) (lf 103915728511117)) (node (lf 6241820755) (lf 8559982882616152113166) (lf 6241820755) (lf 6241820755)) (node (lf 2056419) (lf 8560280130087163756576) (lf 2056419) (lf 2056419))) (node (node (lf 828750302635278472) (lf 125356003328046) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 134153036538020) (lf 6493947543058389352456) (lf 134153036538020) (lf 134153036538020)) (node (lf 138553499295900) (lf 8707863079980758712334) (lf 138553499295900) (lf 138553499295900)) (node (lf 9445872513900345131228) (lf 114361021104176) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 105014032031887) (lf 1008916277895102488) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138605) (lf 8707863076682223829000) (lf 106115557138605) (lf 106115557138605)) (node (lf 107598678076773038304034852) (lf 122057602613296) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391763) (lf 8781641067768174051376) (lf 3391763) (lf 3391763))) (node (node (lf 8412526037914533249156) (lf 1008916279237279788) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940565910645915652) (lf 129751768203276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9150634525732254580904) (lf 108861986488346) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178833) (lf 9445804936808404729936) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7379454317793297612932) (lf 94568200896536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026184060943) (lf 1117024664285020260) (lf 61026184060943) (lf 61026184060943)) (node (lf 6376054855) (lf 8560027918612425900046) (lf 6376054855) (lf 6376054855)) (node (lf 16980549861) (lf 130852890460196) (lf 16980549861) (lf 16980549861))) (node (node (lf 102265185861787) (lf 136351925076026) (lf 102265185861787) (lf 102265185861787)) (node (lf 8120639513) (lf 8560027915313891016712) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051105) (lf 114359544709146) (lf 53332690051105) (lf 53332690051105)) (node (lf 2105473) (lf 129755526299716) (lf 2105473) (lf 2105473))) (node (node (lf 10625756950164884652056) (lf 8412471988117571960860) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575611) (lf 8190993956846249820172) (lf 12953575611) (lf 12953575611)) (node (lf 134705543946405) (lf 120959433146436) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309861) (lf 8707908141265799938108) (lf 3309861) (lf 3309861))) (node (node (lf 57727112241161) (lf 131954818531374) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 8191237151226128269324) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639378441399468076) (lf 7674728324857902694426) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3342685)))) (node (node (node (node (lf 1335431) (lf 3457387) (lf 1335431) (lf 1335431)) (node (lf 128105521160357) (lf 1008916280579457088) (lf 128105521160357) (lf 128105521160357)) (node (lf 1712271) (lf 8560289126291302236172) (lf 1712271) (lf 1712271)) (node (lf 1144046262788341934) (lf 8707601881097975398432) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 9961448981879698046982) (lf 136350046027806) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1369121227842879528) (lf 6051171642093026263048) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6376104027) (lf 8707655914397899292686) (lf 6376104027) (lf 6376104027)) (node (lf 8389615707) (lf 8707745998485074772004) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386186381) (lf 16107864148) (lf 103914386186381) (lf 103914386186381)) (node (lf 137451705696443) (lf 8560081958509419560968) (lf 137451705696443) (lf 137451705696443)) (node (lf 141302345490593) (lf 1343524) (lf 141302345490593) (lf 141302345490593)) (node (lf 9482770506747171700928) (lf 140752253354076) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 15235063971) (lf 1117024659453181980) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268019740704) (lf 7305604284502109274124) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1044962122311188646) (lf 127558113624156) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3473719) (lf 8781695121958818873412) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1105927) (lf 3473779) (lf 1105927) (lf 1105927)) (node (lf 33538393350157) (lf 131955758268502) (lf 33538393350157) (lf 33538393350157)) (node (lf 16174948553) (lf 114358739402766) (lf 16174948553) (lf 16174948553)) (node (lf 132506789224625) (lf 7305757417884556427296) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14429642899) (lf 13423181868) (lf 14429642899) (lf 14429642899)) (node (lf 1080961229026328744) (lf 103363220307976) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12839492374438441861204) (lf 9445624756539425865742) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658288700) (lf 8191345250811324891172) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52229017165839) (lf 16108011622) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311901) (lf 8117459179931387346952) (lf 68723839311901) (lf 68723839311901)) (node (lf 126459139874978) (lf 1704016) (lf 126459139874978) (lf 126459139874978)) (node (lf 3195149) (lf 8707746005082144538672) (lf 3195149) (lf 3195149))) (node (node (lf 125905692565667) (lf 1008916278968844328) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933595545760) (lf 8191093036038052151308) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108608430249) (lf 90170288537626) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162439) (lf 9445804931310846591046) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061028098481635332) (lf 3277185) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884133) (lf 9150548947436481200212) (lf 130304812884133) (lf 130304812884133)) (node (lf 7852499029) (lf 7231844330904412749838) (lf 7852499029) (lf 7852499029)) (node (lf 2007157) (lf 8707863089876363362336) (lf 2007157) (lf 2007157))) (node (node (lf 828750302635278472) (lf 139649654702126) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515671) (lf 8559982879317617229832) (lf 1515671) (lf 1515671)) (node (lf 69825364451359) (lf 8781695092272004923406) (lf 69825364451359) (lf 69825364451359)) (node (lf 9335178535360133824700) (lf 129754184122416) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140627843104918) (lf 1135017067461705752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905971869) (lf 8781695088973470040072) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307497681093) (lf 140749300564016) (lf 130307497681093) (lf 130307497681093)) (node (lf 3195163) (lf 8707908134668730171440) (lf 3195163) (lf 3195163))) (node (node (lf 6912548903) (lf 1144024268058640428) (lf 6912548903) (lf 6912548903)) (node (lf 125357748953220) (lf 7305703363693911605260) (lf 125357748953220) (lf 125357748953220)) (node (lf 8255283307) (lf 129752707727386) (lf 8255283307) (lf 8255283307)) (node (lf 3293521) (lf 9445732885811436437596) (lf 3293521) (lf 3293521)))) (node (node (node (lf 122891) (lf 123155503644696) (lf 122891) (lf 122891)) (node (lf 97318524477583) (lf 1144052859924365436) (lf 97318524477583) (lf 97318524477583)) (node (lf 122060220809366) (lf 103363622961166) (lf 122060220809366) (lf 122060220809366)) (node (lf 16443547829) (lf 7305703376888051138596) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888236557) (lf 125357211287616) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 96766150443016) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329681) (lf 129752707727386) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023808577) (lf 120959567364166) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 88521357631641) (lf 1080959578549895196) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325103) (lf 9445372553860781031436) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 130855037943876) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457321) (lf 8560181070686570725444) (lf 3457321) (lf 3457321))) (node (node (lf 31338833158153) (lf 9150593962542034059310) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 8117459182130410602508) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590573) (lf 8781532969282489057306) (lf 139104127590573) (lf 139104127590573)) (lf 3277151))))))
set_option maxRecDepth 524288 in
private def p35122 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x459e2c185d4a2b301f48ac516580a20b9a8b1c5dd0c354036873806105e64032147c28f041145861ea915fa0a217c28aec1272211456e2448060a2b3009c8ac473b8f521cea8acc0850e8f1d1c3d487e10869455e1248e6680f7089c03cc079002e01ea8aac04321cd454e066850902f9076e021913083a7076c00d81d282ab05541735151805e1cba8a7c3b70be908a611482e68f430b643d887a08ebf21343af514d8bb6176429c85a28d1b1a34393514b881617528a4c0350442076a5e4c2431791451e1028066a28b1cdc39fc84d0e7d450e066914181b2221289fc3991ae144f601e83de9ed73d943588f6a8fe71fcc41887b8a27744ec60a8109174144ee08281111c1144e635d85f2a26f40cc150513582162e52899c73f109a1cdc898c0cd00c144be48388fd0dfa240a0bac76f02e944b606d82dd051544ae1c882a08f271ea43c95129889a1972893c205203120ee41d864ea24b007c0ea5123803e07423b4c8050ed144860808cf6a23f00bc2a3872ea23b142426050d9816e436288dc13909fa03340bb51198982208e3f787d88e73208c42687d880d3210c39c806780d20004033511788ba42523f2c8490fc94456026803300e9444e3f087718f521dc2888c6b51f59443e1c88178a21b00d406a821d00f5442e353831ea21300cc047510789fa4416066817ca20713d426151018f521d1a3b7c8310edd1fbe42687ee8f3b1e7416c48119022212442e50ff8a2610ea87ec50b087543ee28b843aa1f319e436c50f7821e130a87ac03b0ade0f7a879c511087543c6093808ea1df009c04350ed88760a94875c7910fbd207640e83d4a1d304a40cc50e7804e018a3b0c8310ec12ea62898ba8a1cb07f481b50e3a1be021a870c25105750ede41487f487530ea41db82e6a1bf3fec2f950dd8a0a144c72a4fcb8a0a32b23c8c8010f213f1686e8fc509f214147ef4fc5a1ba3f142788fcaa1bb13ec28885071f81436e00c8094a1b301d4039830901b5435e0a8815305cd43560ef8feea1a7143421d4829900220a2868c03d07c1433e05f847e8de30e0c37850cd85fe0b4a865c12908d9432603087498e92212c39a50c785be0b6c0b250c58a3a135a861c0412183021c39f884d0e6e01823eac7d5082d42fe1e2802f08660f4c85ec7b50fb142ee01790b9810e42de21990b58e8e1ea43f050b380c642c64218738a15f194434a50ad88aa1342855c74b2153213441150a7861a405a852c0b701b5428e0738314a1430b6c06d509f86161a4a84ec4ab028203aa84dc18b0781426684680868f6b21343da50978f7e208284ac3c5211f00bc8478084a127173c8215091878a021c847c3d3211b1d1c3d487bca1171f0c421874ca1131fe442587d68f5f1ebc3d888588f4b216c3d25087820e33ca842c5590cb9420e185906ea103172434941618cee0582806c20905b240343bc507f8ada075a823c14705b2411c3b3507d822235aa83dc6a50dd941e609c8c2ea0ef0d6c17d90758cf60b4a839c14119d11dfe41b877e908f2124423507185f60b4a0b0c5f90db105760ae82e302c11db639f884d0ed933c667881071acd20e633d86da902720dc40947ad8cea0c0434947338e6620e4327459f8a72167a378c6a90de11e66399879905b11df63d688490ef9203642d880c8eb71d6c42487aca0df19bc349506d821a33a2835c67f05a941a608380ff1a25419e76f8249178d0c4e35083129ff31aa47fc428f901a216c3bc428d851a0b841475065816a0372831c19d03dd1b860a6814905cd1b7637086510db941863538320a0bf02ec226847ea0bb19c44b247ab8cae15e22c0c6790dbd14f61b5839f05b240343d541e783ce14f42ce457b8ca2196423643c38af6194c2c040e188ba310206cc0e105be03621e0c3c305b60f0282dc6cb0e4e134482cc30b0ce61a5a53dc2db05c208c2517ca2f14f61bec53e5057824e415601d808e876b0c2411943a7876a0e9c173481d8f7616c4398c7311039414e13080390121414641287b790861eda827c3030466413617083bca0970c1c34c504980760f7a823c8490f39411601d8090a0870c2c34c496b92d60b8c37950418b6a11c6411884d103111ae235865508e111a6328865908d125b612980908f1320dc3c4496b88fe1964376423583c61682117c22f05ba08d24b2c30b0d2d258e4b1896512d612144b6503f861a1a624b3c30d0d2d258e4b08967090e258a4b0c48b0922258281ec1eb207714e42ce50398ce21a4281bc02d0476021c81ac29f20671cfc426878ea0630f142a3802b07a91cbe04387410e5e1edc1ea502f8a8e17c2816c743205720c43f95029878a153c1ea5027878a153c01883d4a04b00a41018062a0470c0c11550218f761dde4008776a03f012480ec2772029021e03e8086a03707ec80cc04300c5405e3378694a02b01fc04d5013806207f42a581b2a023007c00d900f844e01d23dfc84b0f7d403642d8798a0170de41495009843201d2803c04901354016110807493b316244ec50038e7a400642587489fff034c173475d90961d727fec75f109a1d2a7fdc82910021d123bac8430ee93fe61c18322839306ec0e480229fe302ec24084211fe13fde182818701b53fd60f585a294f329e42d489ce9fe7078c2ce4ff1817611fa109c22504260b9a7f7c5350b21070e0dc81c30045) (ReplayFast.packedGroup 6 0x105a943d1dd24c21d4c3fb50d9a1b201ca942c48507d14a0e09b8ff0a4d30104934511d88ba4472940c54f24ad49fe061848284530854114527d8cee15e293dc0ff095604e427187fb0ffa1d7c3e180eb001a0fa2914d229011549e61bf831ea4ef013488b5275891205da939c035009a4022938c4510901477627b91dca347076c0218477234549be39b873f212949b63d3864e82af04e425580ea82ab055c0aa50d584aa074a147c1df051e4352899c04122651d8625281370ec203aa935c01f03ad49a609f84fd24c2499e0bb876f0e9d499639a900124c1498e02c82e6a4c304fc04c525f87020c7a92ec0d910f5496e024813701fe496604c90030109495e2ee85f0a4ab0e0488552538aea4802928c2032031037e17f80dea49f033488f524d805e151c925d2290109492627a84be8b2f165c2ea524784c200e404a524584b6024a2ccc59907e5490e11d8086a48309dc919520d8cea483291fc567219d489e9139006a38b00d48e2523d8cea0b4a91dc477245d48e623b8589147948de181822ca46b021c47281ab114d48ce0a0809c906f108c41b52318a4a135a4f3c58913cd48be2c483e6a45b00bc11d854b2457021c914d08d07a9489e3a5873f010d29f63438a7ca44b19fc16b522383a207542b982d2a44318dc3658606a43f1ab425f521d806e15d412a821907c6074c0ea8681003e01c406a82d2a4371cc42da521988ee0fa290bc79f0ff5485630286090d96192a909c1f100c5017e8cf874900bd48460cf920f8b2a14fa906c3010d29482e01081d4a41315d489e5145847607ec8a29154a40f0c04169517fa2fe0182902c237010d480e40788010aa5480612a91e2a28b451487751d3a3a643ba8ffc141013147f623b890aa3f71f0439f808aa38300dc8e051f9809a05fc0a9815123ef212c03851f58d9618028f9c3f90aea433a41bc053006e0fe48e090cf07ba01d42af85670422167441b4bc984aa2f228f8c2fd0d020b4a8f7c25b208947b639e808aa3d700f42ba83e2a3d31c9c39291e78d4a1bd2842c3830d521bd22b2c5652109202e2a9880b0f95204e40982d8a3cb1ab426251e38c4a18128f0c6210c0945fe8bf83d2a3bf1a048664bc9806a189410c82bf050a0b141408fff1791477624f84c09fff03547ff51ad893e46b20d3c1a70e51476e8808084a3b3475c1e951d18a9647428ebc7bf0f6547562a583d4a3a700bc8aa81ad07a947461ea85890f661efc1f54837906e0fca8e7c4e3239b1ffc3e245b38b6606b42d751cb8f7e1cd28e4c6330ace18128e3c03904a602328e2c22100e1470e22780aaa3830fe40298072818302f40608022a37f400404c47618ec21d3c04c51bd89a611541e951bb829a03e48dcc31f221646de32c91b58ca211bc26c51b3a15246c635885f6a35f007403951ad89e213028d5c54107bd46a61ee91a78cfa15e28d2c6b10be5468e39a87bf07d146868b28070a33f010480e519d8772063a8cdc3b9032d466640d880ea32f089c1615195805e464e22e83d2a32317cc8c7c41509854636069884aa31700dc02983f900e946263ae84a5231203aa076c75d094a03b48c4c0130eb1461e2c483eaa30b18648b5c8330f8d445e01a9116a23f01040305117843201c284ec3a522d542560138084a11f00bc1e9500d88ee21227f8c04101312f268b5807092c3010480a4861810e000480a485f8d520e0c18f485b82821f8c429c00d013121462ee82770c35213611b82c49097084411182e6909301241f4484380821cf4420d001202920fe40788090d7d20f6013900c903b0f1440e483b80fa423a41bc44d1fe120c61208bc8905b01f488b481f878a447a402c07d21291cbe1e2872e8fc7020484e47b1892e25821e9c3c507a50f5e1e283d687a30f141e843d5878a0f52076c08101d90f9e1e383e687d70f1c1f540eb810203aa04ec07f0139027e03f809e813301fc04c43e9878e0fa2042c07d0109022603e8088811701f404547a78f621e9a3e6c8490f991e76424879c8eaf21243ab47a990921f8a17cc7a905f11d4e3d487528f3f21343cf4015909a00523b9c84d0ee51d9640287648bcb20dc2f2480b906e202a40dc853107512b642984ac8e57214c395480990a62142400c85310111e0e42987828ec7214c3b140a590b602923fcc80110c11fae418885e8fd320c43f4472d90861cb23f3c84310351f4e42187e68f87210c3e1475990961d62394c84b0e511f46425882c8f9f212c3fc464f9082193a3e6c83d0c9d1f2e41f864e8bcb207c2f244ad8fd612b220bc7d1082d1e8e3e784168f3f1f3420b479b8fa6105a3acc7cb082d0be63d182f885b31e7c16c47558f360b62052c75501491d5e3ac80a48e571d5c05240158e560052396c72d00291ca63948014a3070464047500780fe401a867c03707bd420622890ce86170c2c840505d8b9241728c0c45509a51ffe41887fea2ff1ed439b517d807a119c8bdc57707c529f63728a7ca2f31a1c4a146e184460844370517788ee105c1f487cd109a1f028bac27f20c545ce13f82e69067200441951718ab615ac32e516f88220f7a8b6c6e50c3545ae1d991648137012403f83c70e6e1d2c3e0806100c6026404d83e901620dcc0ee900c8e5f00bc124854f0e5d45a603f87370e96018404c80c9026a06428b2c04f22c90a161d282850585)) (q (ReplayFast.packedGroup 6 0x43a61d690e8a7e3049412b808ca7df048488453ed826e05e43b5900101394fae00680ea8293029c0a480f4a7d3049404653e7841e06740e853e584320b122b9c5730ac2197221cc4f308710f8601b83e0a7c7104c20c840ea7c30bfc06e53df83be4f7629a8592a55f00ac3ec87d70fb61ed43df90b1255e0f529edc513019a4e6a9ecc5dd0bc6202a9ebc85d0dd14f5698e9366a7a715a413091e0859b07540e9819f059a19729e8c26301254f3e1c882a4a52b403402492950f914f360218477239e0fa29e5c4a5020603aa9e4c02b07a54f1e20290cea78b010499581ad21cd4f0e02183eaa78307ec03153bf8486021a9dec3d3230303f48c053bb81fa02123f9c3d30fe612fa9dcc0d9019a21ea9dbc5690c05476e26191db0fed4ed633c846ca743144c06693a108751fc63f893b38f6e0f429d8c6cd0c054d361d5821705894b0628d92c0a4c74d340444599804e4e6a02cc0590b31015e02b9262a75f048426953ad8c7e176a9d5c03b07c54ea6015924ea74f1f7421952058e7e48129d2c0411fe21d249b753a381fe42ba9d0d2c700cd4e7e18283bea73b2004422539b80824e669778060a72f005c93553958b5a16a44a050c18082009c8605393911e12444455391a61e0faa92fc0f924be03d29c7c02103ad4e362808432a71749ac03843298652238a9c4c03707c54e1e2778432a70b05047f85383848a022a9c0c127012513ae26486790dad0e2627583890de531de9c08c6d18ee151c63c5381a702152c2a78cdca70332cc2a48cb0a6ff04ac04a537d8902108423f537b80de1734208537991d2240419388f4a6ef00f41f15375808246fc03153739e52092c7744be997822fa2346c6c90d1926be09483649357090411e8e66935302dc0b240b9935626bc24589a8816b02e405a8022a6e342f4219536f805601829b6c02f010d432602090c920294dae09486cf09a94da60fe89ca90b71d74800885aa6cf151c1ea53658c46181a9b1d08d0115492e017924aa6c30124881535f817e008a9aec5ab12293cd634082d49cf7092c1248e7a97832f0479a82451d0d2f0611f823b1d25290611c8bc091872314461848b11992576020809e92ab2554520895709162572520c48f091a29124aaca3b12aa125c520535b8536077429e53598092027a9abc4f908714d5610281fd15f14d4e121823d04822ed2848c7a5109d3ff6017909094cb01240208b1694bf00a452dc04100c5284e0209102935b4004803498b9426262c07389ac92c73ff43f147b192c61ec452d848d0912298252dca5f092629923d8c4950f62123c52d5351938a29342d68a54a69f17743ac52d3a5a610da9a6d02d09814d2e22e84bea6931f649a05347893e1e7a88ec4a5020644729a2c04907d54d0e99590eea683141421953278e7e40049938084a67f00bc97b533d806615c299dc6e509c94ce6095825701254cde00c808e84630c2411850dfa1be022a99ac11d01e94cce7ff91f6a6631fcc262532f875a063a996c27f1ffd46ee8dd80f4a657009c02089610132439c0308373015e0a5c0ee883ca6531d143a88087264f000404c532580860fa2991c50508ba10cc990d0bd07a542be01780848efb1bcc37682db215d0e7e3be839ea56f005c00f81d8a2a3049c2694a4fa0ba41641f04a4b8e4a1c8c3378964938f00b42a492b693870f148a8439d8df60dbc1ce49c19496271c4e185a71381292e52785ad0b56292a527ca530b52293a98fd031263b1edc3ed8434a20710d496a9014a053127c881428f8e821cfc3db9029051e0f528b7c03d22dd4c6e0168249010d4b3e1e392cea6334b5480353178b124c4298ac04326274c3c8c353118b621cc43e3530fa57e10d2986c10d257a434a985c3890de94c263568606a60f1d6441085f2a60300e44b6428f80861cdc3e0806100c60fac179828e8aa708249808552a60b0474269530384e2401a980c8010ef54bfe96a84328c1718cc01d825b0ace182a97ec51325de44c297dd2f9216a434a97cc02725ef043404252f5804e4b8a979c51325e3076c977d2c708654bb609392448c1702541f184cf0c1546fe8df8734a5d7105c81584bea5d3086c12a82c4a5cb047497252e78ace4782944d1ad093e4a22918c6cb24614b960a78194a5c7021c96ec73f25ba4b863ec8432a5bf119432e52dd80861cf43a087bf2162018424683e8a5b70ee416252d9a37e1f5a96bc13725a34b4421952d58ea61f82969c7590fad4b463eb90011fe14b3e8c385dd252d4b363eb8430a59700a492892c9886a4b1e39d87e0a58b0054961c72b0ea94abe95783eaa5831b2c26850d58aea43528b7c57522dd4afe3e187daa57b42d404252bb9046131a95cc027256f17c47fd8086a56b009c959c435216a021a958c4a50f3d4abe2d49018a55b05ac15052ab853e0274954d0010f19420629d853900460fcc2109080a54f146c26b52a58842417a951c2ff01b545861e2854722c1464e0159192a52719fc94952a187ee43d28d1c02923454a7e23b84e2a04340840d9529d83e20afa94dc0310a9e0f5a94cc04901314a5e3e187a2a52b1d4c9305293839a0b42934c0cd24d148fe202923ea52309dc04e525581f2495407a528f8242023a946c6b10a1e131a354c2e505150e0e35483830ddd4a2e09a8ff08ae3096c048455f8abe15c432e5289a056) (q (ReplayFast.packedGroup 6 0x5084813556f88ee552aab6c5dd2a2155ae05b82e6a257090489555698f7e461aaadc1392ab5559e85e9026aacb4c7481355638bba457aab0c7d90f6a409c5c2555f925e557628090dca8431edca10555b8202443a89cc241227155662529558a60f1774983555982061302aabc3990a0605e2aaac081094a434caa9d34f0fad554609084d8aa9f047c133554d905217d2aa5c1390956138aa88c0812a2155262a7823d0be1551e8549280aa8b042c0bc5543872a05e2836c10b1a2141a6834906d19f1482e00c920aaa830914736553fa05a022aa9ec4a5020e130aa9dc10b2a6554e61d683669c1b052c07b4df59bea04140888e0c9beb37d40838f74aa6f0954a9ac6330ad21812a99cd130222342a8dac14b023a03d407b801d015254bc18f910b23694236045908d07a554c60828cecaa4b549473b552f8506054c051552d894a127c56e552b9ffe01e2a94c4f30a162d6aa93c3ad077235c2a92c2451dd5548e1d982250589548612c951f8daa180aa8ec02f25653986279850b1cc1546e2048074aa330964a285517821a4772a8ace3509fe38b2957c043255d544ea71938caa2312ac3ac550f8c664edaa86c043230d0b2e10b82ca9c0f129424f8e06aa1714342808f16aa13140428b8fdeaa0f11747fe421d843a01c2a82c7d90871540e343849caa0342dc04242cb8596074a168c67f05a153fe32886570af9030e06182e6a9fb152ca6954fb8daa04a486254f98fa21f5aa7bc6e5128d53d601794d2a9e7523c3eb535b87aa42f421c5021806240821cec6fb07390bb6176935a8ec3040c3b040ed810203b28c4c08123111ebe83d87ae938f09244e351d180624742a78c02b2261538612a94e0a01f101c8074e7b848639ea8abc24b22ad4ba631992e8a9df00c48ea54ed80524752808c407202151ee1bd947aa7cf00d49f353df8b524f7a9b5c52526d5457e8af83d4a9d71c5485354e980760f7279ac2ff1e690c2e338830a929b1b94483c94b120e1c0c4a654e7875a0b1242bc2d303a51dfe3bf8856a9cb014c1fe9008a9c742f41ea54e1844e18cc01a856903a648040ea819d033e180c36594e3003e5382a71c3ff0b4648342e954e1a9b601daa6fc5410c11537608e84d6a9b7429c2ed54d987320a82148c3790521535e3ec90fea9ab1b54a5e54d3a63a0f52a68c22100f1533e24f84e2a99b177430c54cb8f9e1392844c49f09e6184c21c908909c951be01a946ea8d7101c03d863f044e51ac22254c9829a0e940ca45398a7216dc7f954c78a3a134aa62c56f21a146068479181215d530e01d8094a9830fe486754bf8806433a9b7c04326dd4a0611e9280a97b048c26c54bba6e24752a5cc11b062e0534079518da97201cc8c68074a97301440278fff109601e2a5bc11b01e952d61318090a96704cc443529f89fa4a7aa23c049288e407a804c035201140de13b9036a9631a5432986710b461752a57c30d0d2952b62c4881ca95700dc202900ea95300bc99154a784ce4112a52d34f2599528e22e91aca2d301048b454a1815e20f2a4fc04124c1527624f84c2a937043441647338e66213c35f526580824994898549980564c8a130c2610c11525e3398690a92b1004a49529d84e24a72a49c56f227952462c48910a91f0f1ca3e548d80864862a45c4010ace0f7a9d3c4c120564e9a9a4c73f2691522601b83f907b9521e101802927f5408681083d4a90b07ec9fd54838c7e1112967c07f00924b3aa40c477147a51fe226847ca8fb127c3ac547b83024e7aa3cc0bb01b51ebe37986f106fa0d921cec69b0f5e0e72a3bc6a10d7d1a2e33185ad05eb0bd4345428986fe0a223d7c7af0d7951d638b8307202d51ce1248e6ca8e304a4a31546f84320752a36c66f0d2151ae0c682c4a8d30e1c37946e98d361ba2a33d2d52465519626c854108aa0f5aa31c6cf09ad51861728292a4df009c020926f00c5517e17e867f038e0b52a2ec54124950c0633a8300a8b70114023879c877f0dec1df439f85da0e7c104430186021a5aa2cc3010cea0b42a2bc79d0f0e09f2a2ac271058541c63409070a8a718dc3668606a8a31b54303544f8f6e1e8aa26c6871261512e3398966a8930124a23d08b230d511648a9443a07e410c03c48038ea6200a1aec35d0781510604e92a9054150fe1c986b50e1950f624f929ea8770434044543980664fa2a1bc29f05da0a82a1ac239225550ce0959422a73b048404a45518aa24e7434545cd80e617340385243805a490aa18c7d9086950be369865ca85b08e49e7542ba33e09dca14d2a9053d508e01c9422a84f00e412e8090a84b0e440879152a847097404a54218fb643fa9fcc04327f1507e17f82cea80f501c80a541d80a601d2a0dc049230d5066026910902fe028a411c8230985505e32c865108dd5056022813b0131504e33a90cca37f46fc03054118082009c21a87d90fae1f6c39f90012162425404c806101fa503e09a80c90325503609b8dfca8171b9448c5409861a41ba892c7011445005e00b9124a80f1d44419861aa4a300a49285185a30a4f0aa02c6e514e5500e02491870f921d4c80a54018a72166a9ffc68712294eee09a873f2776063a9fed1cb00c94fee02093f9886a4b1c03153f7886a4b1c8735155886a4b1c8aa53f58066024280cc0432032472c8c353f3809a088c10890d70145) (ReplayFast.packedGroup 6 0x34fa347d6350a4a019401783c52c7258ec20d96230d1e03f408e808b0e7a2c442ee961cac770194a8e8b06ac731074583960b2c6f109c5855635843618f41dc884d186a086c032863d077258cc2938445058a0b0c1fd840704a209c4293802f161211741e987b30f7a4004880808b01fa04440ca8b27026a4d62b19d5072a3a3642a0ec3ff283958c6017908cac5f558c64755b3823a0662846c45d02224232ad7c25105894ef60888c3880cb4ef4032863d077230d4ad7962b1a7d56be020802f21de1d0485880610e7e1f643db8ffd2b6656baa03c0410bba501ab16c74b0f6a56bab14c45d1e1515b62b6867b03a5589e22e8cd0a77b4ef412480650c7a0ee4b1396291cda58ae11b802f142609c415e81f127f558a611b863d0772086c15e8271142634fab13d3bd04960194b1355d5abaa10d2b13c02f190a10d43ec87b507a611549b58c7ea77b4ef41dc863d0a4a00bc043873d20021d04858804100c2032403181f1032e0b0c4aec13504e22572adfc135032520f6057837304f220f2ad9c49308650a3e017828ea8ab108c63753bd80ca00bc043873f0fb210d461f45cfab661eca032c63d0772149c03285cf18d64c2e39f87b5230131ae02087370e96439c4b081f128a9173e032863d0a4e11141dc930b046e092412582c50436173cadf8c6aa61718f4032841b0a4e11141fd93bd0f8230f4021921918851a3e360863d077206540cc930b016e1c9434780dca77b00bc39f87b5277a022a032c41d0c7a149c22283b900ca08dc16082c50b9e1c9439383870d4a106c37a40e181fa0652032c63d0a4e0ee4017808700ca1cf43a08041200242c4873806103e20324161819704e204d404f4065805e019407083d280cb18f4293844507f630f429383b9005e1ef4880808b01fa0664064873b008601940f88527077203f40ca863d05860e140cc80b700ba0a4cb12c2dd01b9555e07f81392aad588e01784d109ae115407e908cac431174689561f8246135ab0ecb0b2a222b52145c28b1a6d456e992804322b5586e27e956eac1310a4269960909b149d6242927485170a2c69f549d89ee5272b0cc4271b51585e0269004ac2b0ec439156138826244ab08d5c71225583e12192b285170a2c6a3960d84865472b05c4f9217558263678530ac0f144c85d56058bba40bab01c5472bfd58060179366abff00bca5655fd823a03da1a6c377069a442aafdc72f1a5157e64e185e38a9e151c75b415981fe364c0ac8cf68953178c2548758933316b44cc5035a06a4efaafbc02f27a957d609484d4a7b308ec75645e18bc24f6217dc2fb05cd57ce1248e64abe309a445f55ef8442176aaf4c5411385481601794f5086a15043ec920503a9401601a9004abcb08ec73a55898a0242ea9f4c03927d1559eab3918285170a2c69f4ad78a4a1922145c28b170e2b5c6a3958900725766ab28d1eab1300ac99190f11a81559e00c814b023203d256bc28b170e0f142158d472b1257645918ad7007210a4574956716392b5e8c190f115ae561c58d55d98856351cac495e5007210a4af495d8abcb351c21595892bde460caf255efa1e2351c2159589161157ae27c808109565292ac4c033230657ac21483c52b9a14146ed8f252b124b32af6c4a519f557ae019918322ba57ac1e293570fae33e404084ab269e3c72af5d15d08523672af4cae72acf559c9ab55e7a6ae4afc90c55e5878a2b54ac8c50508ba020425284310fb256443cf55e38e7210c2af0c4f908621f643da90271cdd55fe7ff957eabbf10a479155dd878624e2aedcf531e8a16247ab53e984ba4fa2aeccaf52b0a2d62aebc5472a57090435d85f6845308a4a9555d5a9f2458aae9c5890b61574635d81090985573e2148bd2ab9b117428283c526ae1f643da959107a6000c9a355cb82964cd2ae4c7db26ad571e2128408ab8b19fc16955c3a3be0b4c33d84d4ab8313e449755bf8d9e1c9aabec04d006a1094abe421d806a035410e55bd8e7217daaddc379077956e67ff91c485170a2c69f55b787aa56d682885f4ab671efca4655b18ebe055aad7d1931b2156b638e83c0a60f090435d9306ab330df4379428b85165662ad5c54f1a4156a69918f44a5e3144c01592f0ab4f569421a5599ab32341aad2c7d90f6a4f243ed90b10fae1efc992848926dd568e3da9192ab43464c753556d9ce239dcab68dbeab3f002ca3e559d84824f3aaccd59921fd566e0cf853eab332aec3ed90b1084a00ac0ed8d3cab130204ac45597aaca2ae2acac5dd0be5564e22e8ac6a323090435d810f2321564620a87b50fde17a61e885e9097d563ea198abea40714d49018590ab1b1ed49e4428b851634faac5c5dd1e250a2e212828b170d5626252934eab0f020428284a5294956162ee958085170a2c68346a985c61aa2ac1c7bb105217daabec073238a1022810c54f204138762a785471c39557e9b89026a25b162471450a18a9e558a2e6c0a700450a2e02684290b9a43fc14590a10fc21dc4064804d08564424aaf912d01450a2e17182e5016e10ac14580a2aabf03f409a815f02ee0484aae45cd88520f34abe8033009a47142e695790a56557aac0c0310a9e08f48af557f845201c2abec409122610ac323557b80624c8aabcc03322120244abbc12b04cd42f621a90bd29dd55d617282dd01b555ce20490d8aae3)))) (q (q (ReplayFast.packedGroup 6 0x423401795830a82170c1ea90050f6600fc42051bd849634e2635c21b006a5074635508d843618a4635c4b5057e3594772828f84e24d82136cc3500ca0a3cb0e826d1a951a7e0888da484db18fc14a841d04da46f434f83ad0e5e31aa6dcc415097d31ae0178d330bba31ac5798db90d620f4c82885f298d743bc39f8c6a8d3f16942f3802f0dba4234ab1962d0a9e1a7c57551bd8c7e0a548de426d883a18fc113840728d6111403c818901a603540c6919704e209b43dd8829106635242ee916314421bec2f9426d8c7e179c017808307aa15042ea93ad03d6483480b82e706fe0d8c1364db988ba2bca41ed0ef1571165e8138d28851f30d42d280652c3a58fc147963103460a540178ad1008243bc861873d0e8236e480090b112c220f404c428f843618fc14a958b0c1a169456890ef13860a3c2a08d8f07f6165ab1fd61d00ca58fa846d08d2a0e3dd2846c5a50d66423487789170e820a3c1fd87b723263eba846c02f211a2d42b1fc41d043618fc25a82950bce46f436e962d128a1ac477356318c7e086c2039011006a5394802907fa21a01448a6920d20fe1a528dec5a50a46111420c84072c461ab4b18802f0bba17cc86f882501fa1edc8de5631959e43bc1478d8cac5b1acc4a255af88ba3612ac5c63f04360a14203900500f201447ff558384a20eb415d812928de06741498385032a1474216543d810e012439e90bb1ffa1efc942540789f61b94538522b8a9e560c8135021ac3a09248108c351d9b39b41248ecd15cd4086b0e824b00ca086c61a90211aca12d43148d9b158a010411b824b1aca0eb415d8271005e366480a94070e9a58b437290b11b26447c28e80c921d1408655d8ecd84921a3e2d2868e9d83153c4e1469fa87a43ba2f1c511217512d61d695ae85d31edc3ed90f284171504915406585d201941dc802f0416190429386bf07fa178c25a823704924f9416282c100de09c40cc919b01fa04d434f854707aa1ecc80093591cd51a7e0178ec1010912d61dc86410a4e1afc1fe802f096a151c1ea87b30f7a4004880808b01fa06640ca806f026a0b0c13893591a7912d625a86bf07fa149c32083b9005e1a7c03782c304e2021c760c73d0e8240043db9027200e3aaa34fc3b9005e06648cd80fd026a022c39e874120021edc81392991d5512d635f83fd0a4e19041dc802f04324f94161825104e212d434f854707aa1ecc3de90012202022c07e8111032a04d49ac8d628d3f58c46b544b58772190410c82c3005e10746a2854707aa1ef4880808b01fa35042938199032a0e1425a45e384160ba432083b90d3e08dc12493e518cd12d625a841b0d921b0437a89670e49082e03290210c56082c2f18249049639b4017807d078a10d49ea87d90fae3a44766873f0f6a4d3c04283d308aa12cc9b58ec08bc700bca5085e32b15082e810862b05d20194105963f1a7e08641dc8237057609c4017807d078a10d49ea87d90fae1cfc3da9001010a0f541e9809d01fa17ac09a879f032a12cc2928f18ac7f00bc959963f0a8e562eac5915eac7f00bc9598d948417082c642562b8a8e558a810c065204257e41248e6d049200bc9ea8e72abf357e4a50c02f27aa1cbc697502185d20ee49f282372c390ba617490210c8234faa1ec0410e7a1d0480090b10132405441e8060a04301941749021287a151c1dc962b0a4e58fc11b94a115751dfe3bf8198ac7f00bc1ea87bd220258d68778abaac5701941749021287a151c01783d50f7a1cec3d990010772207c11b8b07005e010403181f1057a09c480a54a18a8e00bc1ea87bd0e761ecc800804100c2493403180c901fa07c40c9895d057912d625a84d4a87b0f343bb8d94a043019417483cd0eee32123bfc0b703291dde9f186bf8c82213234fc81f00ca311225ad44b0e4d0ba6032802f04164f5425a82e904921a7c57b42e98416019414a872f05d112d61058065034612d4a8e824b005e4f5403e83c50d3e2d7c59685dd086a1f6439f87b50f3e02141e984b308aa4dac5a7469f805e4f54347c4350cd31f5c3ed900121624caa25ac02f27aa0ee431584b52c562c3225ac1a3052a0ba601780870e8242c439e900127aa2c3402089610132018c0ee837300820264a5080608417019401793d519150196032868f2c6a58fca1e96452c86153cb2083b90c7a089c1628237232e09c42d286f7052a00bc03e83c5204e1eec3d987bd0eee4004880808b01fa12d42578525032a04d478985dd2b6e1d6404f869f001e011c81081b505d219a41a1820b0efe1afa25ac3b90c7a089c16282372c8200bc1e28d990bba12d47855645ac8659041dc863d044e0b1411b919704e200bc21182850502409c3d987bd200244040458efd01fa4d647ff81352339590e69496418c7a101c426563f877258d431e8227058a58f611b951cac5f108c735543da87a58f42a783b92c6a18f411382c5046e00bcb17543dac7a0ee4b1a863d044e0b1411b9197005e108c1428281204e1ecc3de87cf2202022c64180fd1ffe46740cc813509de147c2928c89287a321ab1ec68f186558ee3718722896b01f43dd87b30f7a20a43ac91010bea12d404556358d1e01943978ab8909b149c222468f843618f41dc884d0d1d46663519198a6434c8421a468fac6a149431e868f2c3a101c22256398e9a1f0c806561daa3a) (ReplayFast.packedGroup 6 0x1c2e2dd806508560924760906303e21094ad04287850e01941cf842b0b761c2c13f804d2a5e0abc32095f90852013401783c50492455c73993671ffe1ecc038956d0032052ca5b470b805e3cc4385962b1e591c2e1248e788b7701941cf804d2a5e089c38580a314961cccb0b91c50302465c2dd8a0c94970ee431e91968e670a1c032839f0856089c3858a4b046e092ca9382ba8e170e7c0328733009a1c2c8e24a4d8236063a399c28700ca0e7c215827f149a1ccc6a4802f2ac6153c68f4733844e0134a97823704963b04399952709512936032827f073e0134a97842b050e18f439995b9149700bc73c90a11e611cce12495b91cf10e7e032842b073d163e8f48a4b12ca194437a4585883e01921cfc065083e58741cf8237050e01948318b111e620ee42548585083e3c4a2c2d31f1e5512a610d863d05890e7e032841f073d129e1dc864105810e7e0328287046e0924125839f084a2bf425384a90b1e2c0458294a113bd12a61258ee9161a3c0c7878fc913bd129e032839f084a10a414382370492092c57e83cd081a17742f3802f00fa0f141e18af70a8e0f547388a4d0f761ecc32188290e6251f4254875907723b3425382bb03e220742da85850cc21cca57bce911d6e2bdc7558ecf076255fc9fc4afdaa4e0b0415d863d0c7e07c410d8afd1d7a4554758439f850e019414a82712c06107c01783cd084a10341cf854707aa1eec419858f160a3bf62c494cc8b1f00bc2a383d50f6e1f6c3d987bf086a543477e439f8bba092c12481671dd22c347968f0f1e060ec4aea9155230a23ec2c7836f073d580e032841f050e092ca938065046e1094b01821b058a18f45898f152b4e3c22b01c2491cf239ac7368ae70c7a010c76081f127ed0386070808aa4ef3ffc93b428780ca107c14355ffa91a3c92adbc4251df9568673596031ce549363db87db2b163c92143c065050e1bdc2f3842b249955fe0f882baaafb4abc21a55538d665652a50c54703e257fa926c643079a5844032514b84a20b2a870d4cd1066437e3ef8434a0c7092473b4fc983e24552760c237249a0b1219cc54f2b6d0a1e032842b00ca107c1438065005e0ce41ea95630f6e1f6c21494a11f910ce6760821b00ca0f3419c804d24e655f401a952f01a63c1c2dd91752afd3c1e026952f1ffe09fc8cb8181014528368318ffe93a30134385d52f2659185e3ec90f286730a1c3858ec10436019419c84b5079a150421482870bba54746b286b30be6364c41086e50fa2185c2c1842522950ce614383390e175474789433980ca3b0410d82870a820f3437b84291e0e102c4e889df005e1774a8e8d650d66437c2f98821104e1f443f58d930dca185c2c185d70d0648343be870b067228324efc3ad21c1274637b82ab05060ac40e986f313a248344ef86ff13b93b06032841f00ca10ac76054a1ab1636627e4d0f31f913b061438ec1005e558c2a794a09d833b0473b54a1a56639b2143c065046e257410d841f29420a1c31482bea943019411b895d0436092c1e694a12afa34e4026952f075a4cb415d54a19a9225742ee821b049608dc032802f1e0e10a4aa983d50f761edc41987db294245b413882bb075a3594ac5c4ff0861554e11b821b1e0e019437b8429079a102c2a080172a5e1bcca0594a19e022c2cad38f0c9e0f1094032495d8492347a49ec54f0be123fe3589594882f19fc86643f3882e40ac26240e980a60fca032c065103e03a2032c24b1a7203a449e806511fe30d407494a1005e151c1ea87bd0e761ecc3df90010f7620cc41483ad046e25747838abb043253949f282bb0c5a09c4aa98f0928363cc2aa9c5471a92177476686190d6250262c48efe9e0f0eb42919409032a1ab409a8ecd083a2c4410c94e505763c1c1389358a94300bc2a3958b07a903a60748d44a8130eb4291819506ca587c1c085230efe06548628164a80f148c26b48ff81d2019447f93c5a37e270a83ed07d1b3d46fe2a791be91ff23fc926c3ad22ad24f607e924c91ff52849e282490bce0f341e188ff1cda18b449c48ffa49603f42f383cd0786243c69a940711fe24e4221892b03321c14383893d281224eaa03c5e70c8624e24aec041223e439c06481f1031e257415d53c5849246fe2a38d2ea2c701048df5021893e12fa766c5dd0bdd2caeaa9843490830d4407c44ad8f6a1f5c3ed83d5200242c49e2426d8e6e1d2c99540e980ca30d41368237049203a431f946b095a455c1d682c1058a09c40f8884115ce010487387370e6a1ed480090072b420fec4894841875a148c094877f032a0e1410944ad8c7e08dca35824b0bce086c25a82c5057e35c41d28271095a1b747738b010d62464c48b87b307f640048038ee4895b148c20d841d0de612b44b085eba6161d2a256cb2b280e2cba074c26d049230d44208ecd049200bc03e83c501d239b421a87d90e7e1ed404283d507a617ac3cf84b31a5503a6113824b049208dc2d2802f00fa0f142578d23075a539c15d862904e239b421a958322061f643ef804700921cfc3da8833010a0f541e985eb0f3e111c0748d33299a458c9ee880f0d46137c256484190824082ac1c43525aa0272420c8412b06562e3db87db086a34faac1c02f07a658a4846d3231a8131ae9918f1c9083086c1368237186a092c63591bd075a0aec1388035283a)) (q (ReplayFast.packedGroup 6 0x548c15f82c50a820b3c13883b907aa1ecc3de87b7200244043ed8842a46b55046b24843a00e48d44218d28a46b00bc122923507fe358a65dccd9084632eaa6dc22729b601ea99dc00d2431418e054846e84db418c136933b1ffa564c01780870e8242c439e87bf1ffa56e420c9528a6772aec61a95fb0c6600bcb16854126760f52a99d5332a7604346b3533b805e08dc99d56319a820434683562dabf6587631982370c09418e1369063157600bc043874121621cf43df8ffd2b72575620c8d3ca0c757ec11b906324de15a4506526f846e18cca90860323c61b449378a0d9a72091468f426d9a7e09b4afd8c35141a5754506802f26462b1aaeac02f010e1cfc3ec87410f6e0f542a086330c021b2c8798ad0a73f2c041228ae6a4df086c0e990771d7a0b4a831c63328a13af615e882d85ba5752136cc352bf620b41368d3e895b526c6c8426d8c6612b493790631d7a42d4a99826ca4df08dc319802f15764cec1ea85410c061b2c6a58d070e6643ea256c237284212b4831cab7216a2b1a256c237284200bc99d83d50a824ec425684331d7a42d49374ebd9a264e7c136c02f04d920b675e90632c2e35946c881111059585e017908ca0c73af43198d3f075a00bc9918ac7095a43cc6d293b10a820f5492580fd20c512b601784ad0fb13af669f82370c663af421990f309de51743658d4aa8bb180ca2e84d69d7b08dc01787d70fb640048588ebd15755846335845b0bc1580e0668d18a0c701043d987bd0f6e400439d87db20c557ee0618d46abf309640ed55e9a14e51d40cc55d585b60a4aadcc02f22b554a687787410f6e464c77f4b53aa522d3427f8b52a9cf089c319825929cd54fe01781112a7e568635a902898ab04e462a557faa42442c300556d88ee13ec533c6e514cd558e48a849510f54ec612c93b0a2cf15048b3543d805e50f2a58c3770585430e2228521083a52c48a64a0d9ffa00bc50690c2aa3f1ad426354d78b46174aa2ec0fd28b952de2a09512a84300bc0ed93c58a82534a937c50b1c6909b6925808524de1cfc0d6826ca73f00bc399817308654d8e3de873b226105ce0b6817322c54cee3d987bd20021cec75e5063a23e10cc04c80c909de56fa75eca5b1d574a744b04e918c66181240fc4ab02824cea1d3c6332a3d076e36a8608818700bc0618ebd03b610ac75583a70a8e58ac1ea87bd2202022c2cbc10b1add0e9e1d38d4483b73af440f8ebd03b6418c1d380c3005e165c74894e51ad6042c045873d26c64e7c800804924c24ea620d8f20a73f0e9c6c45363874e3112748c5971d7a0e9c061802f1d22042c04587410f6e409c6974fc9827e4a62748c72f1d21165e7e483a78186076c03282270b2e00d4831863f080e403c03c8051009e0e9c11b91572bd24eb28abc30d01b50e9e15f82c506f20e9c9cf50639a7e030c8de96071d553af606191bc8ce3483434a867103ad2bf607c80f50702058a2ddc4851091165e03281db0186418c57e85bb005e101c2cb906d26c516ee2dd8afd0e5e418c0ed80c3005e021c3a288291d7a244c20395fa9d7b18fc31e8ebb1aca554c75e506da0da359257ecafd20c7030c8ab49c3883e34fa4aec3ab21490b2e2158d328187030c0ed806512ba00d410c82512752270c2a082cb002e074c83193c52012232c038844301b60c0405d88c2a78b207c6ca50638186581c9d480c320c54ea64ae825103b6086401a80c31d56270c2a08017201e34fc0619606a69b021c39f94d692bb030c9e281db12ba57ec0618afdac0e4ea2316c3af0589030e316841f018512a61d784a88c5b08dc0ed802f269a151c1ea87b320021efc0618afd0432539461a8d3d0092401c8c382711a9218b415f534d846e076c03280c32842351410c80350c7e101c807934d00f2013c06d542183b609240618e7312bb18fc2038912818725747558d3f005e528407e80ff021a350467680c3059b50841ea40c383b6086401a8237005e150416581d524163cb421a819d01f20e0406187d906361ed416683d308aa114aa50c02f0e8e021285ad0d3216a4cfa9b3c10d158d076e0ed8aba8d1f02a432e41db8d1e076c20f90310f7a1cec9b38eaaa4ef0eac16141db8d1e107c34792771d56106401780870e8242c406681db218630f29d4c72f00ca386293bcd450d1e2bf420f8eab049600bc93b80850e8242c49b3d3a9186949de11b802f01fa03fc61a8d3919da010493b854107aa1ef439d94f0a4ef086c31f81d3241603e41a382c4a3d31cec88f5185819a458a347c68f1a7d418e40f8fc980ca38ba0b7c0870e7e1f6439e900121863fc40b784328d1f1a3c01793d51a893cb612881231d9f482c07a468f8d1e34fa760c7bf0e793ade31e8af68d1f2aec3478eb725e234f275bc0652b4e38a2347c4250d1d3aae0328d0695fb1cbc68f4af7875e0af2347cd3f157600bc61a868f21863ff4506c49321751a3e61a872f0d1d210e8798e788e671f643eb87db0e7e400485890951fe205a488f470b875e0b022ddc6291225161642190ee873f40044b042878dc644bc37f87011261019603283cd073e01342dd8425083e0a1c10c80352a350a1e1438065083e1cca143c065073e013414380a302a2107c2dd952f0856179c11b884b1d820aec1dc8642850f01941cf804d2a5e09fc93b82870b0a1c2c399c5bb2bf1) (q (ReplayFast.packedGroup 6 0x347c11b8425009a09245ea85492a6a05640518bcd0b122e9401b954103e216c439887df21fd550603895410575436601b90d882b309241388159179954d620f8bce82ab4cb40aa8d2f1a522ec421287758eea349a726c7c32b911dd69598001262505662c490e082ab50bc2ee932d009a10ac0ac81f10446084421282351c9a15242f88821104a20ac3df87750fce4404a9a80a302aa5574ae98b8eaabb00b404581b31326003c8c35535854e0abc4f38d3c9c9b4cb4a9a932d1b29056601b804d00ea0fe4aae85492ae6028c214815924ae20a486f4159972215242ee802d0be2208441587bf2202022c0ac8e51247639320acc1592476360aab9c54904e234fc92b882110521f443ef94cd086216242898e28aabb3654a9acbd52a1300b495954ada95a39a2a17d42f2a1204c47345509826252b61248bcaa85f04c499f932d083e35d46bd94ad0a92495c4159101010e50baa56d2b3176d51ee32c86d8a88b02ec241496b949225ac51d542f82622f2aa0ccee3048a39a2a0bca0d010d4cfe5c6933b805a3492996c04d29561ff60988d3a8e731ce492b45c78fce1f6a075c4770272552c25581010ff61ff43af87c3267603aa098c5c7260204c22e3c5c71a3d45ce019917327e546763728b9ca2e70a9c048510b80e2035406991732831171e2e390f98856352285fc033009a10942048091054e01d2850c04d084a55cc05145c78b8e04c40198ff5046e02422e3c5c71a8d3fd601890a09e0f54445ca4e738a9652b21a5c34b026603d2729c45d172533c699e8b86949b1b945e249d18a6225524b2cbf102022eba2e3d33d02632e1c20f8130861f43e4a0b84d2826304c4afd43059fea39ca154c14b149904c61e683052b8e42fca9b94e7141a34fc31990bf1e0e04c20f7c9d1009a028c0c082c2826342fc18294e703de04c413f8227009a01c400c863329ce0ffca9b952f0852052c4b28e532216196432886070c0211f416b82a90b8e031c18782e6826300bc0418d3919e202840984cf1aa62022c39f87d919e104c68ce919b0a4a04c2678d0f31a95292e1dc8525033116f66788105022233e20f7c227009a01c400d90bf08520c141ff86332a5e028c52582c302a2052c1d9818509060b9c0f785bd005e1ec422a83d30f7a1edc88087db011643cca9381051a0549ee3728934a17f57ec85f9629046e0f3418295352b8d44b601787b5059d42fe2148d3f217e14acb148d07060a0f34aae95c7005e089c45484330fb21cfc3da933f07aa06b469550bfa17e58a411b8305079a571c36a82270c662074298945ca17f2834b14481d84b22072533c6cb0e45259605080fa92bb04346ce470b84b218dc3854305809a299c18284292a5e44b44ae90bf044608441578fff00e6006421290d712ca031c425496588fa195422689651472256c24a8a54a25b0c144ae93f3217f08dc026952f00f24cb47bbc04d0146060415d495d860a25749f982af054e276a749d5cb0296065c2948e5301f61944353908512ca1c7a729c0fb01ea046c18f4305860a2574157891292bb299c061802f1a8e351469f88a729a6244c2d686372889207631b862c860b299c93980c3009a10ac21280a308520c1411b8e531a7e25740f88223042208d440e89111d263ddc7198d329eef00bca7e4e939e063c84289847702aa49ec6ee495d809a028c03c82bf0576257431b947a92bb0134051807912ba0aea729c429005e394ca848513121a10cc85f852b0fb2115439f808501fa042cb048f7729763a4a182cd3f2c0e1094533927308560c140f8881c860b44b402680a3084a299c2158079016e564c06d82dd060a0c342d082bb0bf6270468b512d8852030ca174e539cc6394c70f8e5f09f252ea719c5891a4d0c8e1c08322903b38bc682802f0a9638cc896881cab131b54b0f4a67809a089c03c95892a5e4cb4ac48429084a089c03c80d309060134a9780c30856028c525818103061bcc8cb86331b2e36d46c58da91b6e11dc27c8a66ab13089c061842b2b1209fc6a38633084a4534adc82372c53341cb038d3eab730b14a3a8606ab13089c03c80c3009a028cac98429016e18cc06d8305057608dca17cd971a3256246d443538d8e50ba1a5c0fb01ea0d2c1a982c4aa1351cc78849958a1a54224c9cd0f01fe33d24c0c98113261bec4ca50f989a643e426b5593809a028c1619541816e0c1406d553ba18e063a528ca5514a216ac4e25529a0021f5c21a55038a22540aa75d41b1e5d538602491d0a9bf1dfc06e54db88ba36829e5cd19021635b2420c1d3241621029d6c1411b5149be10b820d05cd48d60a683172bf9214e09b885327953fd61228ee884db09b46a242cfa9be0f52136c02f2bf618cc1368227059e101c20c841d088a01e42ac8237041620ee319860129d64eb22acc633057e3a44303855929d63fd42ec42cf859e48d41e2926f1b2234440869629107549be017926f284342d46a0526fa646344a91ad5fb04da53841678633246a34fc01780870e821edc1ea85410c021b2c01780870e7e1f64b0390f31a3948d65068237284234fa167c26d2bf60b3ca739633046e54d491a802f108609149918d6690874c8c69542cfabf609b461a82cf1a7e00bc04387410f6e0f542a0873f0fb218cca1e86010d96536c1ff90f31b1d0b3ea7094e7044e18cc017823724de) (ReplayFast.packedGroup 6 0x568e8cf95a30e955a3e13b90e48ca7196c329846cacb309242ee965894a71a1c2c48a52a28f1d248a3417582ea1d3a93ec5f924f95a369ea800122055a2e20396898c762132b43c6b10d7635c29ecc24327b146be00c91aeabcb090caf240ad822202b28b5c2431da93bf6a0d916b1df9421e25284f102821d9273dd0871aed007600c801d00e92f0673d8bc0ad0b007c00d8074ad0708ec1218ec2ad035a046be4e539ca62e32addc379070a065a53fd4db1af928be4838a2f2b761bfc53f55bb8df228c253fc70314fd0c0e37c86fd14510ab615683032b755a0612482431cf9598e6be8bdd047a2edaa14d429202946e68dc874caa2f11ac48447f7aa2e043494387f70002440497b529fa9820fe402990812cc5473690c91cd253d59fe0909054acfb048412d94c2acf713e421992bf201959e62a093aaacef4eaca6185ff09b159d69d5860108aa487ab39c02b27b54fb613b851327d959c6131937eacdf53fc300566da0024072b35c5dd227159a60a79334accf11549605363a32600ac0209362accb143486987d90fde42a48c8536584c61b349b25663a982469ca445661820e4252b2fc11f2845473e09b9298a31f463c2fa4797814e09b23b2c477239e2122089c2c902261d943cb45b98b721a4434c865305ba1672b2ec5c120713cce799823f04763a2a799cf33048a39f2b2dc575297d58960828c2e932326844cf86fd13213b461228ed0920b1be448251c3850e24d2077c2e52c4902f605e80ef2385596635890e2acaf4bfc80e56559a2e367c0868b96a4d700d49358076aca7041c0425651808204dc3b0800522c5114622880bf0155593e3398694a61f4c3c9e151f9805a47e2b26c255043615a40e955f58daa57d2b25c00f2025592609293d0ac8f10d496a919eac8b029c145564382324422472c8ef11ca0c9c47d564185260aeab1fc5fb115d58ce2b383f707bd58b628584c6ac531f643eb873f20022182b0fd10300024acab04d11302f1581622e9558ab97033443f55c38ace18028a4c25f0ad24522adcc033296955ce10293f891c7238c476833112094aa6954912aa64f1f6499387d682e7009c3998747086605cc84a416f804e05ba85fc257025d214e42990beaad304dc7f8955da00242fa429d0010eba214aaa0c7d7268154d62468432a3a71cfc3da873b23a554be1fb89b6aa0b144c47e54f184c60252a0bc259043615a4a87835f03a53fee124931b1ff6495aa02c20300cd002e0058011269d29365268bbea7fb092c95941ef821e07ba9f9c4251eee34f2996c3f729254c464ab895b0c7a14c2966c0ad205a131a939d62b2c0a0004ab48820a45f08d4a0081e703a947e612492b2a3ef1c443f5c7eb0fb946e685894f0a2e70484947801901ea03e41c091b89eef3ddc683513ba68e5412898d1ef1581442e8f78da0a14b2aec02184350fb642c48528d1ea17f14349664f77814e2aec69f8f77086a1f6c8588043145a10a469690a5805244c27bbd3011eed428617f95c29eef3ddc69f50978c6e279a7cec6d522593dde5c380a71a0e393455d4e938d5a131a726c02725e512a612884a8835306a43944a2d9c9a52324f3c6cb0c05270e0538aba936f159c1ed498184b2159c1d3496f88ee523437288838f8a1ffc27044e582721392157c54b0b12080c157477580521dd2412d07b14b11ff6a468bd28fcf23fc7ce4775840640623adc3c7093e16be94b948c873740c48eb950c86db1ac476642ef8b12080c2a482afa6224f0a155c04304064ff48c342a7a30e425c2f841ef8d76131a0afcac1014f029c87c4151a0a635f2053c7fd014e49cc1fc8d3d0ffa0134a5589c301a204c62148d4281a350bc6a240b780024862053c0a721f102b60169382814f013405b952f014e00cc8b9910a814f107c3ba95730852029c694942f1a59029e99680b7026200dcab98429014e54d45e740a7809a54bc0538429085634fc05680a327e647e403881ef0302060c7bb823702be50bc6d4863704b217f43798dad055635a2056c58907ca0134a9781670856017414a827f1ffe16848fb8071015a054415382ad055e26dc4f38a2d12de09141b682ef07361d6c06842ab89ae144489d898082bf16242ee85490be2208441288290f7e1f9c3ef922f0b5e122c2184131aae604c42148d75285e35e20acc4cd0c0d05562fe84d6814f0134a9784290856052c051827f1ffe47dc03880a7055a0abc74940b7883e109469e8155265a220cab984290b120f948228033009a10ac0ac80a3055602dc03882b5127d05668228237085609fc2d08158816f415401990a5016e0b7416d815f27de03bc01181a10cb6194c29d846d07c5220e0aa932d006642fc8504155883e10940aa8883171d4366343940491074cb40aa955d1721055668f81550eeb109469e4155aae61dd40aa932d1a7e505c02680a30b120f9411b8131085610d43ef87d70e621efc2d9922f1a7600dc86c9541055601bc2478882a82f0f94996842b04fe16842c4802d086a24fc3ec87df055e1cfc39894170b66351c40e86871a9555ce9968d448eeb1dd42129573171d564e8c487ecaae734fc99687752abb2e5c2149535a85e2e523bacd3f2a6a109499687751a5d54d6a848d3ea85f393491d48c9805a4d32155c2350b4201c416e90a482b324fc15588c882ab4cb4a17841f02aa))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec0de89b114320dc407383350d420c543d3885905a6197c44441bd8b5612ec17f80d703960b841de86f7077606040c696d123be198437782f50b5a202419a8d4d03fa08147478b2922ca00d40de4809a3be0bfcae28a1685eb1bdc25d866105ea211440488f111130cd4a3b46ef934626ec1b880e7066a1a8484894768b57504c06b81cb05fe0b841dd8187031a477c1d4c3a9111516a62d585a9133516ae2d589770b4e25e22d5c5ab0b5a265a051c04d01450ea637788888397072c06b91df07520f040c68187111248349c946ef8922223a2ecc26701290ac6158898c87530bfc1d480da83970bfc0e585d883db13e486e41bd81fa4284a0f80f703da03fc0de80948bb3477c83b84b701fa42846a044b781fa5b54448437d9c161a1c70742b989222522140cd711ad213fc6b241ed85fe26720f5c2ff0395035e17f80dd03d60bfc1698655015619fc06b941f00da01ac06d83a503da06f60de802283d70bfc06d96d10302061c07b41e9821604146dd41cb831a036a0adc19d03a903fe2de96d91715037e4be8d6081af433406b867f05720adc17f941f002e402406e40d7a83e433433a80df01ae07ac7fb91c701fe06340ad40ffa19a19d417f81eb01ae037c25b83a524de03fc00e80dc81ff477cb6880df219a19ec33a867f01ae07ac25b8181074a0bec13f926f07723fdc8e390d10ca2032407981e92012072c07f837d04da17620e5c6ef05020afc12a81ca83d35b44866867f0cea3fdc8ef80df01ae07ac25b818101e60e9417d926f019201440f4801704aa262225bcff7238e056eb2a888681ff26446d940d781be5b4417f81eb1fee42848e3818d01ae029c10c801d02b603d407f88868397471c0e5926f04fe0afc11b81cd21a2261cb698ba317e2042425b498983d6471c2ec937324de0bec15f827f039a43444c3c26d2dae2ce22ecc98b174507ae10d85db0bb207340f582be92cb03a421181e681ff03fc4b28ba281ff03fc6f9810b1b7903fe08280ff1c8126162b485da92eb25d47b58d6c92eb1ad43598f90896f26144c784b7130d0df66fd8f8f02123d9a06fc5a50602037a0adc37b02b5037e17f95c501bd0ac64ba85ab1311072e1be82fa81bf0bfc06e82ff01be0adca0f946f033a0bec1d280da81bf0ac4a0f81cb057e037c0e689388563479c0e582b103d622bc2d5893e83d70de40f582fa82b703e40ad51e781be433433f893a8397507c0e382b91272037ea0f81cb041a037c1d291e681bf072ca0f821901bd072e0e592a2adb316f45c08109172507b617f80dd1ffe0674a3741cba83e0e942a082ff03960adc0f64a79922a16b445341ed85f60674a3780dc8397061c0c083a50a82507cb6882ff13960bec0f5819d03da0afc0e5802301ee26761698655015525f60888d768d3f1a7c5ce45a9933a16a44be49cb939629e453b56d7a18257ec65856d5897a12ec48d56d3982e57ec7c7437786ee0c7a13fc05504fe028ab68c2ff06ee0b4c328831ead9f224444584b7111122464488923097224ca240c3f109015b3601c808ea38310d495f8848947b0f942c484770b42511451e513388424702399c0270e651d96013913289ef04fc27b849f0ec95b2e01690b8ad934c8cb63c00124c140a63589028ad8b1b946b856c3827e458ab5fc049262556c634890390cde1802ab7c12104b6189486d92550c0d557609b955d01314aee09f929089bb1ecc3db90010f7e1f6c94c884909ba10ca8e6c53b0045463e36592c109ae1154b5f449988ee13ec24c41b78a4a1b2c26a41b18a1a4aec8694007836e001c0d84e49a01a475c8134e139c2604fc62c4e1f89fa003625581392ade47343fd800d2b611eae32887aa834314ec0d044e989d249fa70ed14f098d386e3f790a9231d38461e68e1d1c36398a3f8c45d0fe2131a53ad3e308890ce60188338939b04fc09b8e10939729d44e585a7139929d62d685ab14e9386e70d8e1f0a96392270dc5470a92386aa58c31d06fe52c2b5bc2e105b608aa970c00126452016402873f2d6e4b82b60d2ff25315afe07e8804ad7b03f4a6153d580024f52a24d449239d5aee265890cad73150439cc739086d4e6602193989ff7153c7fd56b78b761cf2b5ac44f01f153b652d87370f6a53b235ec6a10d7a42468488314a3cf0bf41734387870e479a833d0671cc9470602983f9006e470403a905f0a7203a294fc037253d498693092d52719406e014901aad6700dc1fc805300ed57ce0fd82051a5d0c0e37f83029da308ec7685175841a45d21d3c259074d543e12195f29cc3143473053b18a3a454299dc02f26754be631b93b0a4e30954a8740bf817e49c2155c029055544ce89992f893ef0a344fb56b1aaba407ab57c02710bf4b7484a44ed90be13b22ddc7bf0b755ab627d84ab12dd0fee1fd9482a69f01fc8008759002249828c4c3c7269d1d86083813723121cf497b8001000a1d8288cc43708aa446288ad1150b8a244a2e3c1fd086a15242e395d2ad570884a0e56a980a64012b53c40521e95a968299644a78300a49e056a3840a4e82b50c03b2c655a7e3b3814694bf07ec52f569d84ee440ab4dc435258e447a258c7d9096210dab4cc02927b55a5e0fd93f8ad2b44249fa94bf0cfa100c01b807500e607140c49693088a11b42e285798cb615e2b49c4450bf64122b48c03b2915) (ReplayFast.packedGroup 6 0x497a075c4fd01d54d6e015935aa81f54a480f4573815215ca9c9c2dd05a64f9a2fcc0350aea15a42fc940f14ea4e4a455c49f11554e4e9c980350aea15a4209540fa72600d42ba8569087a104a455c4f523b51c5e38b88aaa7c3141452153d7aac624229d9cd71047e357a9c9c5f9122547a60f3903b03ad40d6a4691e90f910df6121837d04ee000481a537da1521fbc28586b11b7246923e6c5350f994dc612e94c2a6670b6c16e82df2665173602785cca6bf4ecc3d1534b8ca6469a984c30b0c054bce3a38088822719cc45540e781ce044a96cc031264149be2ba860493cf095c9fa464d805a0914043450f8a1e547a2abc62f13cd15562aa864d0aad492609f92aa9bd312946f4523d84ee3be225bc4bd096e2f5a25ec4b70979486e01b83dca40f142caf191b0a3cf519c21c518f84be180a8b2c02f277d437612f81daa1a329b45378703144d4336292863d0e4d42fe292946286330c641b14285880a0a1285bc687120e252437d8902a14742dc92150a189f2424284cd039292e0f8a848d0b7277d419e01b8405278e0f742ad846506a6135a7b5c0870e7e1f649ab465f88aa197a008d0010bba1d64008901c9ce706543bf8e41a18e0372707c47709f61b944b54e0b83fa39ca24cc687093137ee36a86cf0c8937ce0328d6c9b7b08ec9594dbb8fb208dc8964c19a81e02625d1c6250c0d2866366862f0c05285e16f82db02c5271e11b92b29377171403a49b38056534a4d8c4150bdd269624f86b12491268e0fd80290e01267608f82572985082e01786d528a2180411b820a93370fdc23283da86f70dec0b14997872608e4150461d8dca45b430e84150b06138423980e89323127c975498f8fde4c24261498d84b602524c5c00125b1262601492f28c5313cc24f93a6850b18a4113828500e5261e2ee89c69057090c92b882110564004880901d00024efa03bc05307fe01da4bec23d1a9925e611e897783f650aa4b7d529253124ee3ed93869267162449649298a36463a491c2052855248613b86e50c390cfe24f91ad067e12fa3a4c47709f2138a380c04114b61d2480e436f84ee2084415882906de1f443c987df10a20a843808436923b141485c48f9816a036a47bc405292523c610194ec91d7411485f9054854f177415348df849243ba466c68724361eea460c40107bd22b69b8903091570c1c349489f870a55aa41cc673295d0d7e1af88388ceb19d490340c5818a4d7a44cc44d26f9225e83d860691231aecaca488fa48e15d48f584cf04c1222e113941c91131154b3c4859a08a55dc82a48558256209636a84d68fbb04ac9e8460f803203d21f3c41509e24d2a114c60d0dee1b94412421588ee105427c82150ffe13843079357257e0f9a10ac7dd26ad01ce0398051009e08a2039c07300ea08547ff484f89f625ba32fc5410cbd211e12d86048fab17743ea4809848e3fd23f8c5a504d91e9e35d87f08ddf127c27991da8d4357ec6be467fa152495a330c8d511ba1bf446f45c384ee23421d4c2a10df621421d1c269116d0df613b942886df20843e8882b0f26400413b8851203a0274150943706de002c26f945b0d464f5a1add00104ee214480e809d054250dc34d836f0016137ca2d93d686b30124b364347916222b42d388aa862b049482a42ff89564b4a17dc12504cd0ae6475832711f107ae2888d5e839f440cb4d93f90fae07741799001041202643bc80d786e602bc3cc406d926224cc37c893480d74f840f580d706b20d6c26b806d05fe4a8c83581cf28be035c03583150cc20706028807480d7035c03682fb03d64a8c1d882ff20d607040e7945f074606041ac834706b60ae41be806b07510df68b2807480d701ac2e18897123e24841be88f08b8719fc49888f3125e22641bec5c301ce03dc1be467f890a1244494802301ee1142330c3d908d5197e017909907ad17b630383c28b570924794437197a20d5e76c823b1cdd01b69f080d706ae01b479a82ff06e2083e01a820e897b419c11e8bb0811b00cc04643bb9db208f4737406d83d601b20dec37b06f2028a036c2fb01ae0d5c25e80d706b20d6c15c82fb00da035c1ad890d122e06f42f6865f127506f61dd81bd1b410bee33a80d705fe0bea036c0d705fe01b433a82fb8b561a5217ac28b1e7d01b603681eb05f60eec76c82ff05e9197e248891c85f7035c1ac835b057101b617f80dd01ae4a8c1d1835700de01b432f815b05f5197e06b8357254650e40c683bb037a0d641ad84bd05721356b4184d48b570ec406d44d5983208f45de44bd918a233424888c0897700cc9bf43bb83d60eea25bd5e520cd0eee9f080d706b20d6c26a8f3506ae00d41dd820f841e056a1ddc0d7062a4a8a1b8c0db062b0e8c7ff42f581ae0eb406d42b9896e5b3a0e5cda5020e2e720dec0d706b60d5c30440d785fe072c06b941f041e037206bd07705fe48f40de82b92da223dc17f80d703960b841dd818d2da2124447942b9837a0bfc06b81cb05c20eec0c685ab077a1bdc0c082b9097a199c19a86a11112215442788470f4a0b4c33f82f5062a12444d2868b13650c5606b82ff03960b841dd8181113d0bd61b890a285730bfc06b81cb05c20eec0c68933057206f68ef892305fe035c0e582e10776061c0c691df09aa246c2d582ff01ae072c17083bd0dee0eec0c096d123be)) (q (ReplayFast.packedGroup 6 0x1ce4b915725884e3b82b91cd492e43109c6a1571f9bc2109c6ed571dae36351c6838d41214a5c74b8f8c452a9f029c884954f27e95c7e1e38c8b1bba55542158f2aae3b341c286842f2e2230d2b8dcd412e33347cabd8d3aae13153cb8457179d3a591463a571584ae5c4e08f808ca8bf0e44a16945f02f95c46202890d085214aa88acd2f18f2101488a93c6ae1f32cc0538f3eae1b31e4b228e9eae172624683514f8d7600eca7483df08aa15048a781eeae03047c82a50a5a14a341ab7ec24711215bd67bb8afea1ef1aec87b52a9a03e09dc95451679eee2ac20e7c049039e10d22ddcf77199d0fae9e4901b0b761cd21e7c3cf22ce0facb7a96f9a67a2f52b7ad6f5247e4cf45e556f5a67a5c021f5c3cf22ce0facb7c8d06a6cb1efc90c96f487d7341c9b2825b1a0e18cc1f5970b0076159ca6183e30c0603f422a96fcae172c0c4c48d2487d718cc683842f079a434c20583eb242755ec55c43eb8fb642c4021802b24260faab84d0d30062538a8b3c3cf2e124cf45e843eb8fb21f5c3da87bf07aa459c1f557099a0e2b1c4c48d2aadff10bc7bb56f7a52a3bca51acc5301d632ba287d6f71a490f3e1e78d07146a143cb7c96ff247e2f52b7fcd07079e28d42878bcaadf32e144c48a868a1f143cb79cd3b2b7348fc6a254f1a47e36c2287cd070a1e4d9669789891619143e683850f26ca262455e53659a0e1a0eb7d8aba8a1f348468390d32df200ec2b383e308aa2ae486987d90fde1434aac87db0fa642c43eb87bf019a4f0c033849d0b0607c434185d30c5e143ca78811f19d5143e6918d35021e143a51aca351de248fc78c4a359cde3b6428984330fb642c480d8b08879f5bfcb7997011a0e14341e6842f079e4d94adc853308d6102c22e8a34879f0f3cabd8d2e879f341c86987d70f7e1f643da87ef0a1a1884991845d00020f4490c83cf021e5c1e2138d68ade75bccb7f5705884e3052b79cd0708565bcab81cec51d06503c63956ff9a0e5bfc6a05701aaf62e12b7fd6ff2af63482b7fd57b21a61f5c3df9323000248646998d2d281e10a4619513f872244fab7ec6ad03615bee86992c720355a0eb418cb4adf334943ed90b12def406c5814a09835e2822b7ac427177d5bce6208e9380921f2e930869d884e3c5a1e7c541079e3a4c30045e58fde040c25292b109861a742f287caa563020495845b7806e08642db462d84a218b22dbc25523d615d423286090d8616da1f0c405044e00dc2b781d507c2075c12891deade3142ca8052a38a0a5b2a802d00529a208842b7804f25464e5a258c5dd00fa00b4124931b21c61cf439f84b1231140162029004917f0f7c45f85fb12255bbe36a96ec9cc3398472d56edac7a4ba68969430a017086405382550c6615a497482bf041e402ab75c45d07a15ba62a582450d795b9e2a482a692c7258c8ff56e584e2440ab71c4670ad64eaaadec4350a9256f2875c4ff132e43ac21b493b8f6e24eaaa0d0012a815b8622a93a78a0a4e9a705c0311c155b6608f96d8a4ef18bc8fa4225844a49dab6fc25726fd474e3e091d30f915b761368e26ad3f182c68c461180fe00a41e387d90fae40043df900725324f0c99293f904f2184413d80b303fe1e7ca3e969e8ecf4d042c8c07f0052010c1e387d90fae1f6c80087bf2162401c94c93c3264a018c0f08373016607fc3ce87a10ece20542c885370f3e4d1c2528146ad3f1e74252969e8aa7534c99084352afa4c3c9fc85350cd61f6c0ef90b10aa60bcc9b75535aa6a4c92b6dc5750c05480ea6993210cd6480aaf1c6bb2bc617cab67c04100524fecb4d8435220607d40ff87d72002026405796ceadb31294674562d8fde58b22dbc1d503a6067c340865c8abb157413241e383c616dc2cf56d789de18dc3658607046e135c07e92f2a8bb1b2ca2e82372c4546a68d490cea4b305040839258a25319f489456d58a5624bab69c45507c1288e6aa845d1a9d28765118a1f091628724a4c6fb0dfe25229a8d2d525750bf695e90fa85a323d4446832f11d1071e17e81c705a10a468268290a07b294481e9350a2ef0f1c24f9176ada307f49aa854715d92bee5af81fd15f54d2ea5f934b2435515ea0a9299200e04f4a2b56cf86e6515ab49c3b10e4d25f6123897cad0748f4803436f8bba0dbc2f8568188ba34aab3cc433257e0faa4c5c43513164c82b31c031170959560808cfa9717359485d8b8aab8b33bc6a681091aa955de3fc870caad7047ca784fb39f663f9c7f28f5919aa307c121956384ee489e0179226a0a34a6c8289548a45354945ec4deda84e35325f4c30103ad2f067a58f5b01d637b235ec02f24510da61b486bc948335b45e08a4117d1547e76b8277190908ce16f82e5046542fe09490bea9db098c0ed545384b2514aa38c51b28e148460538abea2eb00bc1ea455d8aba484202ac05522e91c5e3378716a437100c90d54afad2641129f9c16727e552b63b4878aa92735846798105171951eea568d7c8d575a04b3145658d56159291ecc81247a3b4a826c2dd20993cce7998bed17ba08e45db409b804e43bc39f809aa8ef08dc877546fa1162582864c0272191519e1368fa0a8c7078c2d14805900a42baa2fc1f1019201c2a1cc2050e01457e2ee91bf22bd2776092808e93ab275c4ea848b13b9507e32a947aa82711ac229525f8ae6) (q (ReplayFast.packedGroup 6 0xf4c2f3842f09d23bc21e9cd9f12b60f4c4d8d6a7158d0f4e217905307a5256e02195e71b390f4e1e98f90924f029c56748e7814e2d4245fc28b1a9d1fa62f3842f2dfe16ee1458d3a89371aec4d890f687a7025c2dd828a879f06bc5c342cf921a244c3178530835f0f3c68381af084e0b3c1e9929521fe26243eb9001239e2b249f78cfa87a74a5469642cf87a6179c21382cf1a0e126c3f4851308661f5c3e788bf11ce249c66a961b27de315a493c40529d251fc8fe8c42917f341c4ad849a8fd3179c289898908661f5c3e787e91af2586c45f93ef18a522fe0af95788fd32624581449b884e0b3c6838d2f09361fa420294e928fe47f465947e98a2610cc3eb87bf15725234696449b9d3a144c21987d70f7e1f3ca46961b15da4fbc6e243d3884e0b3c68383d32dee4a546d48d07252a1fa46d343d39256341c167842709360f4c4c487e9188e22fc0538acc917f21643f4c6210ace570c9d584cf20a90f4e3f491a307a60a54557842b13a10f4e3f491a307a610ac55380332ce2328c51a81211ba91fa62158cae893734bc49385131966126c45f923f2229126e23b803b019a52343e287e9093611541f185671a6132ce2158c7498b3057c6404aafae1e2cea1e9d57916750b3e68382cf084e01249308d42859f0b3c68395711bb90b3e6838ddd084e24ac018842f25e22abc21582cf0242310c9c687d90f6a0f4c22a93af09b214c43658c46955f00c45578cb2859f00c4217842b02ba310c280938d2a261f643eb85410f6a1f3c62c8621059e47d42989505078241e44d34c59ac3631627f7c42f1fcf0a2c6234cb3885e32cc6234ddd885630ca6ead1091581337628084372226556a659d64515992abe213825b08564cf48f094b7155924ae2158c44924f10ac63648bf88562a7a163c4271ce106be1e78d07058e576449381af1a3e262445f851321fe1f5c80091cf15764fbc8228ddd046e5ae49e348bfa1fe1f5c80091cf117e2c0a0d7cd072bb210bc68f892b214a144c0d74a1f846e4dfc4be41af8bce287c0d78c44943f3ddc42c495b93122aea49dd6f5153124ae68389891582144c21b87df0fc21e443b88033085e30ec7bb9109009a353c07e812b28be3582493cd07124e34cc4c48acf0d524fbc68046a98d5243fa493cd072bb2179c6998989159e35fc62488e7814e21620e7d40f2aca00ac0e748bfa7de3752395c0292d2d0b1e08b8d46835f10144734117879e06bc6838117058e1cac45f933d1582182c56548bf809222fc493923f0a26595c76e4927807659c4047928f01fa2c0457f8ad507224fb245fc0490a26595c7694815a03e4b5487f472b9a0e1ca4b4c8d2f0c163492394cd1f059b268c69b42c7858e35fca788ace858f0174683842f01b2144c066887b10fe102c208856720aa132c9d54117879e06bc683842f079a5cb408b82c700620b3499e840b01b243fc3ec87d70f6a1efc1e9884909122b2c319895a859b00c4a078d070092498455e80332ce2144c87f96790fb21f7c3eb87b50ff240043df83d3200e212422a84870c2a0b349608d56859b357ca82870e858f503c690933d1571045e08b813ba67a2b3a08bcd07079e34cc0249261022e04ec31792d92cce3f9a09dc2cd0a8247d208bc0311a0e012403f84af078e22fc01996712a0a144cb6084332cf204dc09e813b0fb21f5c3f082cd0f6a40043df877107a6401c424845903c212242438fef02fa203c40a87630e561e8408b8729058e069417c48bf879a341c217840b164624ec89f83c111f51aa696a91ce8b970f04a828a1e835f341c0d785cb2e161aa445f8cdd19662ac4202851311cf53a4b5d9108917f10bc7bb88bf04ce04ac8848b0e917f4fd456646a9885e13a462345cb835e34c2274cf77051511ce01894d2835f341c68f84730d96572c12d97292e16144c45f8033155e013421491090b963bd40d78da708ee24bc49384e909061aa405141af8a26098c12d82370bf610ec9d587df08ce51fc265879105ae239c492892b035e11dc6b493cf1eb1172e91f862f0c0235e423b8913124e172ca228070917f08dc217972b08222ce401d88beae571b2c31795c315815ca668382cd0a8247d43178d44ab974fd4ae542cd80620b32ae5cd072e16572c01890ff0fb21ed41ea8acb0a82155aa82d13f1abe0e546a64aaf991648fc640447388e6096c13183c11a0e10bc55785312a0a357c6a68517072a23f2a82d13f2a092abe2148c3493a34cf4557860b154d11ce23989d099bf32d491f8cdeab974114581493b90aa24ec16749d1a7ea2aea239cd07085e017402192f12e62096cae584112e6a00ec84c80d92e561cd43df932508e6322c21489d0ab97010c02e97290ace4eac06c90550996144cae5572984b65ca2b98cd0725e25cc2b9acfa11e7a145c9e0573180ba010c683842f2e621044b9a8f7718895cd621797290c9600eca6183dd099e181ab98c0431a0e10bcb98860b2e673ddc61d5731a08a5ca2b97c00107d211dc696572da5e2341ab95d01b1ab15ca66a793c10a2e3bea9e0d2ef27810b3e36a82632ce20094167571daa82401a1e7c3cf2e3a2e1a766c6b1035a3b3270dc2470d76043c70d571dae3a3512b93c4271e415c7668390a51a82351cb8d97272e39455e8ab914cae4f4f1c20294e908aa1504024850d20aa411407e8237250e) (ReplayFast.packedGroup 6 0x341c0e781571a6e0f9404181cf000e33ac617910908564fd40978d0104c6171c6a3400781060f940e78d0721a61f643f7850d016e0f1caac84551a764eac2a0869d000e34c461995870595001e86987d70f7e1f7c39887910fb21dcc003823d21a61f643f7850d2ab2040c25284c30cce1f7c39883c703fa574c2d8858708ae17920abd0d30fb642c40ab8d2124a22af20abd0d30fb642c4287815719d65bec55a4157a1a61f7c39887d90fde1434aac8455275615040ab93152ba61a0e0fe8ab882af434c3ec81030fb642c43af8683157234ccab98427000a055ca79474999f202dcb028d372a8210d43ef87d70f221efc3e793eb19e633ac617904503fa10a411b829f19f609c424f923b0e914fae25284350fae1f3c3ef87910fb21d7c0199109012203f411b8c352cce09c40518749026a4fac9895667853e07f468f4749885210ac0518dab026a1d22aa0d5411a6d597e619901b1531581605b96052de6529c69d5605816e55046a78cef1ab2129418a90452b8a099c01d85672dc20f8aae5c72b1a3d550621a87db21622aec80d8d1ea9e72b2480d8d2ca94f0c54a534cf999f256446834cf999f252d60249313296a10d29d6d3ad19fd33e602480b7078e33e4aa095cb29e5550602494f32d3a57fc6ad54b58fae4004a5a54f3aa8252d602494f3296957fe6a7923f1ab152d667691ff1a8533e60b38049078e33e455d94b52b97561c881827719dd52d60b3911d0e5610d46758d330fae40049c282c6a23b1d9c6904cf9816e33e488e84350fae40048cf86111a4144769a085911a3d33e60248ac115962af455a8acd094a159c28293412cae1f6456787ef0c4259d205bd11d296a020c1f280b7039e341c2178cf92afa10d456387d72d4a40048e78c40a23b02dc21794b51a0e434cac887d90fde143488e96a52c0a30ba88ec08307ca02dc0e78d0721a64abc3ec87ef223a2ad2ac8c85319d952d604183e5016e073ca5a90bd1a551a76019869ca96b020c1f280b7039e341c21790d30fb24abc3da94ef19d62ae442980331866591434ed4b5025e023a05bc0b71a8113a6ab28d2a89bb137434e40b799da02dc1e395908213005ca8d40b7821213a405b4109816e414c67f93e91ada536c08440b79a8252641f280b72ab60f34235842f2b9600cc99e93f129b635b4084957b1b9504262528109274d572e1e6840b2b5b117448449638092258aaadcda1267a2b1a05bcd37016e3504214955b2af630caaaed57b1a61556ea0794f2816f3504abd80b71a5954a669590bd1b3d53ce2138d48a9e354a49c254b789fe4f029f6c295085e43dc56a8049281e2c4421a87d7200247fcb1b53d3884e3d629e7cb0d217a2b9a909c4271e75437e69d949924251e6655392cb18d91e560fe836b279e3b9a332c1fd285a0dae3c890de8593143424d404b8a92001e0fe93cf0b62001c2da82a5053e162c33282eb05920dac3ca8799009611e41f449bf921e229c10296d0937b10bc1f2822f081a4fb468393d31d162bb41c88205137a2714ad689bea7db39f49288b14a7a749440fe942d16494dfe73792cb16114bc62138edaa5b3268c586528d8a8e5baa1f5d31d07d502de21c87d70f7e02da8fecc9f1562406c63c511588aa14146dc5113884e3bca2f4c50508ba17a287bcaa105162c0a852d4f308713fb6b3d96369b731aec6dc9138946b13bc8b4495b80564c3c9fc81fb12b507be98094330072341c94784351a7234dc0f7810119d907be1c887e10ee2144c0be80cd1575073e1e781cf170e4c046a08d07146a07bc69b80492aba599485241efa602341c6a08a351fda351486987d90fde14342b793ab08aa55640f790a599da41e6b2f8d389fdb28d42f3842f1def34ec75bc28b186937b6771828b18fd378e01593fa9bab029c6204a35946a4f4c6a34815851635f21e9c28b1f21073e1e783d3102a2e1c68381cf1ba9126e24d888903dd37566228f191b625ac4659d3011ab1073e68381cf0ade4ddc22a8cb300923504286955d21a61f643eb87ef200207bc80382711baa5ac46f682530436471c69c80fd133a3adc9468de29bab3404b808d6e996715bc9bb84551a0e310428690d30fb21fbc0f794271871073e61a8d411a9234ec28684370fae400480382710fbe1fe402496b1039e59e430a8abb044234dc12982bb057e0e2c31e8d4b0d621c3262bcd7f25e22b3a5a8d65f187120561e983cf0fd22f545eb8d072a6e20545b28bd92d622f1a40acc1b16ea20545f1486f8c5e14ca3f4d0531a8d13a68298f1a87a70f3c21483d3170d02de05b932287a70f1c68383d30a1a13a443787e92aaa10dc3eb8b51093e002caf34b51a602355cb328d6904ba597c9fa8adc8fd3341c1e984e90fd221bc683850d085e2b3cb888db090df0f1c86987d70f7e21bcaaa948d2602355cb3289d19ad2597c67d486fa1a61f5c3df95fe89d30f4c2748b5113a221bc51ad0531e5121be683850d078e10bcb53856f0a564ddca3f8a3516ae11dc10a886f227527465a884e907a627448298fec93a35a9c4e88b6096a313a468383d3085e01745a8916f1e512d4686987d70f7e28d4a468da8946b15bc9bb8455248e03f43148d4293a315bc9bb8455248e03f43148daa89d310bc82984e8936300aca8944e989d23bda4adc02b27f2077c90143d387a6256c4d88f1887a7)))) (q (q (ReplayFast.packedGroup 6 0x194c8ee859b12663b2234ec5a5085e191cb6a44e99bba2b9c98a8d3288af559c619404b89ba02dc00684350fb21fbc85481af1a0e143424d84572596012c274899d242231fa274d2cb0bce2bfcaa78c7c88af137405b85e7001a115caa78c3288af2b9c02e845689bb003404183e5039e06be08c9054816f020c1f280b71a0e073c0d784dd09d21a743e589b10ecd1f2e04b9703217a3ce4a238f928d3b020c1f280b7039e06bc26e8d071d2613a602493130d3a13a462b933d1b6913a634e90d30fb21ed4024931324c213a44c494ef1afa109c99e8b368d3b434c3eb90010fb21ed40249313012e1a7469994ef2d051a7686987d90f6a0124989926109d253bc88944e98092498434e44dd835e020c1f280b7039e13a43e584dd117e26c66d187752ab522fe1f280b70106073c27484dd1aaa511c6d144dd89d213723e5c4e91a551d9e024926126263afc2138ec489d306bc04183e5016e073c6838049001a434c930931309d226243b387cb027704ec6da47cb87ca341c04181cf09d22624b0c933d2c6d1d9e1f28083039e01249898d4907ca341c04181cf0fbe13a43c892f1007607f4a168d392ad6351a274c04926261a720d7c08307ca02dc0e78d07035e13a4024931324c2347cb848ef3084e3be20d7c0b71a0e06bc6a0800d133a10d43ec90a90fde0b2469c41af81060f9405b81af039d137605b80490f96341a0d7cd0700924c4c0d78e77009635720d7c04924c20b1c02592f0816f02dc0068119086a1f643da876729de347a05bc1af001a046405b92451b4206bc0068119016e4914aae800d023241549228d7c835f003408c905509d206bc05b84dd1a3e55ec006811920aa22fc21a87d921525bf458197151dc522fe006811920aa35fa26ec00d0232415426e957b001a04643b3d0551a751376a4c8d24835f003408c90551a3e1d9c0d788bf09ba409a45fc00d02324154b218b34835f55ec006811920aa06ba3b3c76709d313a46bb47678c1a059c3b340b79a6e572c69b800d00925a7405b800d2c863fb20d7d643160502deb218b10801b33b400680b719ba4c0402e816701060f9422b81ae8d53059c04183e5035e4b2c69040b799ba02dc55d8285814e30d205bc6a9001b341c4d880b7050a179c006842f117e415c69d8127238e576245fcc3720ae22fa4d8c0b71a0e049c8ae828521e2415c0498025046e2aeca788d430a3a4ec4862842722d2115435690a90f6a56549e48d7e850b351c66e825b208a337499e89bf050a059c2178dc913623ddc6e5ca99262a31224d8c25b267a10ac21391e318762a64621854113613726354828499bb003469b4aa59a9e42f469049bf850a059c04183e5079e4c04142816707ca020c1e7800d20a6356a475c02b11e10bd617a8c9e850b02dc00682851a0d19966ab92ed1b510a1669b92ed1a8d003667689bf001a10d43eb87cf20021f7c3c882851a0e02dc8e78aa500961994a1988eb1872586c2148d6891d7341c8e78cdd026304c461a466588ae19944758d22809710d43eb87bf0fbe1cc43c887d90ee608f40254665864a567466e866503fa10a46964cf9840a1a0a552c3e51a0e020c1e79433154a0f9404181ef079d2a96b538d6b188a33742148da6937f003421a87d720020a1467685e71a0e0a5421791cf1ded20562f3842f1bd91d262d283c3052a103411789be801b1fa41f2800d050a020c0d796a31a0d171eb1f9044801b00343a485c7001a0f941428d07016e020c0d7881515c2372c0fe90ff0fbe1e44a168d6d11d704ac8844815850a0f9404181af0076341c05b9671156a2054617804d221210a407e8cfb0a022a946e94815850a341c024944724c25c7a2e3c5c7001a1d268298cfe8b8f0034142808307ca06bc2e387491bfa42f46e5474980660a141f28083035e341c05b9671102a23ac026910901fa33e4552850108521d22552c43b0fbe1f843c88771154933e66f790bd1b852a96a2f8dbe91d7314c85e8c4c902b0124a2392610e92109c6ff90bd1b991d266fc90bd1b9100361428d07016e1d24a1990531ada0404289800d21fe36a43eb9001239e10a462347498e920a146838295016e1aa442c828507ca020c0d780b71a0e00ecb3886651576442407e84291a86144c00646659866199461c47498e920a144758295186a10bc829881491d70f9404181af0ebf347c85e8d3a8e930a143548d068d3b0b1c6994285816e415c14295a71a75143e21a87db2162569c2874285850a179c05b915d27d91796acb8ac08b8f2b6485e8ad28b0f4f3c5814285816e049c14284c1a48e351a142c0b721e200948ae8d1f2d2e2aea131d2c92cbd0986366864a816f3504003c007016e23ac05b800704c233b41318d47078e561c8228237260200ec9f88d491a72347c35d95bd050a3512131d3011a8e098c22bcd1f25962aea165d2111549098e1e395872602059c6a48d1f157610ac3b38c3484c3001c12d9045016f02dc69d4157824a4dc2003c157000e02dca5a8ced1a7610d43ec83c70fde12941308c351a8e10acac38d4884c3491c8f5857501fa11548f2826082af001c05b81571a9e33bc6ac84a50ade4ddc282934108aa1f643f784c101fa508cae2415799da0f1c82981572b0e351a0abc15721f230d20abcced00925a7421a87d7200247fcb914007816e020c1f28cf90e92) (ReplayFast.packedGroup 6 0x5bc85c873f146a341a006c00d022e053c58d8ae9049200b485c84f302a3109c58e414f848654245734117800e2a1a006c3e5001a059c0e792fb02de009cb0782491d050036306800d004e583c88e8d54801b001c5c4872b1709001e0038117001a00e40a8400d822e10bc22b9109058e0fac1e9800d248a459a006c3d3001a053c1f2808308ae0b1c1e78d0722124c549578dcb271a10a46d543d3801a053c1f2808308ae0b1c1e7910900924c4c5678049262600ac4788d32801b115c1f58117000e10ac1e9800d04ae1304623400d87a6001c08b8457001a10ac1f5956f19190f4e0a7800707ca020c22b82c7079e341c1f581172212012493084dd04ae5b7c260802507a623c42138b5689bb0f940418457058e0f3c683814f009249840068117000e44241f5956f07a600c44788acc829f115c0a744c18daa2e8a22bc007024200321f5c08307ca442416383cf029e4c7cacb414f87ca020c16383cf029e0fac08b9109085e3ddc3cc43eb801a25bc09a933701e90b1e08b8007029e00340f7d0f100324ce48dd415184a64e740064117800e00349f78151000e0034090808307ca07bc2609247022e559c22b41ef800e415c6838151000e2af40f786a8822f045c0a88c3684c710ac61b4151800e00349f78007001a0484b66814f04c6045c003800d0242020c21783e502a20b1c1e785a5045e0fac32586cb09ae136495384ef08aa10ec3ef87d70fb61e443df90b109ba26f4ab58025224e2cf4a178b3689bb42f4b97932087d710bc1f285a5081a33e44e242c7aace0faa0a8c14f001a020c21783e502a2559c3a483ce84c7001c1318007001a048416392470983053c21785bb029e045c1f5cc3b2b4e2a62163c007001a4fbc215815084c74fbc006415184c6045e0a783eb058e001c006812102a2491c2f3808307ca1304552811689830f94003800d02a20b1c2608d57024253ec05f44c187d6025c21783e509b610b21f5c2c7000e0fac8ae8d07084e4a546ab43eb858e001c006812102a2491c04183e5029e0fac22bcaa5079d0fae0a78151001a001c2138121248e012421783e524620fac2d2822f081a10d43eb90010f7e026480a9345026a09c42c180f501ee436c378861f0bfa17ec26c949713810fae003800d024205449188427058e179c1f58665000e0484918958b1abd0fae02487d720021efc04c9015268a04d4138858301ee1bc430f86211ab10b1e003800d0242054492385e701060f94163814f07d6457408b94471cee42f477c43eb829e0b1c003800d02420544923842f07ca0fac2d29447045e103445385a5040a2bea1f5c007001a048492385e707d6503c4ad8b1087d73be473489a316050b1e003800d024205449238049084e0fac0a7845722ba341c93082c688af053c1f58151001a001c2138121248e0124163926108ae48c468342c79de642f41634457809216942c3957d1cd252dc77d43eb82a2001c0068121248e0f9404183cf2462457421380492cf62c2c1638f270a224f020a8c00702a24574683804924c25c8405b43d3884e3b1a164d06324a90546003800d02425b340a781511a6235f45668d5b20360fac9774151829e17942878d212aca353a0a7c0072cfe003205fd6690a3a053c07b80bf09d902de0248d372d3a3522046d67b1a85012e1e98cce800f3504025803912da0b240258083085e0f9404696a5000e341c0e790d30fae40043df8c351f92506cb914007800e590c164408d811a02dc0a8804a811b0b2405b804b01060f940468d07039e10d400387d90f6a4a3422b8ed32cca205412e971288af10d43eb9001012e3f249b091132479023602582c9016e001c69d8119011a08dc9f48d390d7610d43ec87ef21521ed42f98369882a17a2164c0b71a76526455d40b7816e1fa402540b7809602dc22b84350fb21fbc68390a905920da222bd643001902de05b84350fb21fbc68390a90592012c1b4d079000d02de0259301016e001cab384350fae1efc61a941b15763524213948d1a85038e24f84f3104610e205bc0b70096003404183e5039e046426040b781060f940e7804b02ae34dc01c84351a8a34e43ec856f0fde42a488a83e28097038c02580b7001a3104ab396fe81c702dc02583691882115c214842b01c63d5ca178f5081c74fd411b800d2212047cab38d0706d2038c025879488af012c9bf8369809602dc006808307ca073cab38c4081c734ac025c04b0ebe003404183e5039e590c07140f1884e326a071d0df009702dc26e804b08ae038c078933d053f029c62340f1801a06bc68390d30fb642c4928803b0ae22c3a071c4570096137401d80b7001a13a4b218d0721a61f643ef87e10fde1e443b887672ad61f2c21493f5221208dc69b80fd009a1434071842f03fa517c152829f1ad20e641388629293a14ac051866706d203c447947cb986e003401d956b2c86341c86987df0f2207f4a168c388ecf553c62344e988ae012c26e800d09d2341c86987df0fb61e448589251159a2af401d956b03fa50b455f44e988ae137405b800d2ace2a6498a802909d255ccb9244e9a4a200a485895730fb610e464d4457809600ec27484568d3b029c63c44e98ae234c222bc00d016e137422b8d0721a61f643f7850d007610bc2748ddd18ce10a49fa910901fa1a742d283e50a5624bc2fd83e308aa)) (q (ReplayFast.packedGroup 6 0x102c319891282bf057c0168cad154e1414a7390b9048a328a0d6c621005a0a5455781ad0492029c7e590b8835b2cd45538b3b09620bd208bcd45022e341c00681ad049213040b98d3b1a8e260491f939e8aaf0a7c58744c1801a045c0d682491a0e0a542179733098248fc726893a8983341c217829f1c9a459a182c42b190106b608b88c91a0d045e0168117035a155ca848245098259ec18244c1846e00342608a2d060b3c84a7d8304898313042d58664898313042158ca68ccb19940538b0c8ccb329ca7d8cd48b5713e421987d90e7e021407e8b0d2462136c053803719be329c6709099075a1b543d7894c8aaf045c77a41ad822e16aca844117801a00b42ab8117130206b497a82451a7106b691f8981273e4aca08bc557001a18cc08b81ad25ea08dca289418835b18cc01692b3046e0914581822729ce06b415f8d7104e24c6487945578cca542222fd509035709246be4117801a045c319845f0aae06ac4c080a7005a4e7c85c86670a222c4a333c5670c6647d22abc00d022e117c1f28666835b18cc1dc86cb0a4a155c96d905d0e4d06ae01692b327f208dc0d681ab2a4624e483588e88ccf029c319842f0816244a22fc02d1902260422f92f5048a31fa22fc567247e4e7c85c851124ee2aca08bc00d022e117c97a8a2d0492577a332c2491a8d1886003947b25e9117e05391f915990bd62158b3c82df092497a4117805a4acc1248c8c801b045c22f81171a42003417a8621022e50f41228d4d005e4c8cb77816e8c430bd408b800d005e001c3108665085252a47a883711ed519969918c988c435bb436a86cb1a9a357c12285e285eb00343978117079a001c21782f5096e50f230fc5252b8117a69918c148bbf4c8c60d4117822e0f3e0038b86822f045c00683cf005e177a08bc00d022e0f3ca1e8ffd096610ac7fe845d2c1617962138cca8967589c214845d2c163f72025d32300950f3e08b800d079e34bc25996ed0daa5474a7a8237047e15048f08e94896700bcb078e7484e710d43eb90010f7e401c9a2827324050f3e006802f1b79045e006802f2c1e01f4a07843525665284a7a93210fb608dc11d823f2162045c2f285e9079e569457943cf8cd60f1c22d84b909660f3a2f4d4f50a82076cad28aea8bcb10bc14591fc822f003401792b3022e00342efd32302dd0f3e2f092d282df001c1b84117885e503c017960f079a4acc11d970d29ea150411f823703b6399a006c00d1a6d03c691e9014801b00342878d1e813748fc698400d8bbe05bc00685e5022e026c00385e9281e0f3c0788a868bd3001c02189a32bce573c5b64117800e08f439584350fb242a492b8541022e4f1c5ea45e5800e2e6a2efc00717950b1e10a82c6879f2a0491f8b7a858f141421987d7078e567caf340f1806e013420290cf1376244a006c42b079e0b1c0068c9318d2327401685df1ed603c22efc23704924b9c64f43cf88560f3a2ddc7ef2a790f3e163800d079e31b4016823b1ed6109c65743cf858e00341e78c33005a08ec7b5960f0b76109c66a45bba47e109c66b43cf879e143e0168dbc879f34bc54f8027029e4b7463c83cf21dd0b1e00682c688bf001c5c442c78856001c5b6414f804e583a006c00d2cf65c9a04dc007172d0036006809b029e0546b3d9112829f48fc202814f1ab6001caf295f0829f34dc202923f000e090caf8409bacf6109c0038bd2801b0b1c006814f013659ec909409b813600b422f92e302a1117e11b92e71dbd026e5748e8701360f3e11b92e6829f053c016931b25ba0546b3d8150829f2ba4a87809a801b0b1c006814f079e117c8a2967b084e2cda22fd67b0a1d0f3e00383cf228a16ec58743cf800e0f3c2dd8af8829f0f3c0a742c788be0b1a2ddc62125ce570c36a8264858f001c163445f800e05bc3958a8682df001c5d8400d88be3c6422f816f001a3bc42dd967b084e3d422ddc007247e1354a848e6e88bf117c2dd967b27a516ee22f816f001a16ec73e802d0a0a42e412495ff1e7d16ee91f8d5b039e3482276c1112b41117e0b7845f09da34ba22fd67b02de003422f84ed0a1f109c74e445fa47e117c287458784e25c72287cd3109db4d2492144e9847600b426ec50b2171117e121840507d6117c2829091005a34d222fc405247e189c121800707a709a44ed416f800e05bc163d67b07a505be0038bd1001a001c0b782c717a9115e1d88264858f001cb3d82c7000e48fc5eb43eb8a1610dc3ec920726fa09d62a096d282df001c5ea84350fae1efc9a288490fbe1fe43ec90a90092440c13a800d0c1a001c282900d08ea2ec411e816f0d624df490391a508be121c2ef87cd0e122174375416f886a1f5c3df900d000e05bc163c42717ed05be003840517b6189c489400d801a05bc16383eb16362c545748b1f16424b9c016823712390fae0b78b09058e05bc9a087d90e7e490c57342c782de001c21a87d70f7e109c8068a9282df0b1c013816f01fa217a0b7c2c7004e003430683eb079e3d5479c8f5325ce08dc0b743eba6824bec3ec87d70fb6164439f900121624d0a1e7c02722aa10d495987d7052e26b2163c60d000e0f941e78167058e2ecc5f1859108720f4e2138be4858f001c1638bbd14be1cd43df900d2e090b1e1f283cf02ce01243068007086a1f5c2c89364839f4d2498d416fa1de) (q (ReplayFast.packedGroup 6 0x3491f8575085e097c130c2610c0905a60868da282a348fc0a8842b02d200342ba82730d5a0f3c242830524dd12161e78623086a1f7c3fc93bd199a329466983930d0e14443884169801a15d40a883cf085609cc35691eb08aa12140b4926e890b0f3c311843525e61f64260962d276509ce1e7860904e60c1611b843525661f5c00087bf243230e408885e484e718240b4c23725e50546215800d086a1f643f7857504be182435691eb08aa109c62082c71885012e025830502a235fa025c169009612141398d5a890b10bc7f3804b809605a41e796ed0d9600342428d5f1dc215a48f082370bc512161e796ef090a1514a8e4485879e00342b4963d23c1012e0258d3a83c304446b0404b83c2356c0b48273085e07841e7802f009507861e7802f001a05a42d281a3090a12cc80087bf200e4d140f0920289670f3c40287b30fae423c21984b91a8109ce2d28272890b05a424e8d5d079e12142598545847e3baa259c4b31ff91216006856904420f3c12f91491432005c2428d071892088421791c50852034c0358fc50a5242ec454829d11f9130611f8ee682d305a469d4305860a35fa0b4c4b102d2351c2608edd04e70f3c017800d034609ca260cd37079e5bb436586ad2dde012421a951d26c253d49c887d90fbe4ecc14c85a70ff21c44277930a82d312c47f78d37079e5bbca8e823f02d23baa258cd3b2c2e0f3a130c2610c1112762158c34890b50841e744638ffa2a0a22fc6d5231d0fa637b853087c31adc2a285ee85f32e040a08b9485eb188c8fa42f1a2fa00f41f1959b25bd0b1e279902085531294ae8429fa956101400f83e100f50a3e23291ea84ff003490e8219051e277a118c5b722dd08062c48347126e16b44a041cf80324e3a0d4c69922f1069e96a938482db2dbc2148bf6828f1444a26400d801a0f3a072c69d15f102ce0828d68801b347c00680b304064552059c00d0a1e00b4072930d0166051c1f2800d005a03949868d07095e47e42d2842f0a0a247421982370fb21cfc04296530aae30d407e80a708222ad44868429029614a413f863707724b6c118818e828f003401680e5261a143c0b680b3ad7e4d04b3d87d90fae1cfc80087bf2ca6401c94c9345109202cc1b9858b04fa52b40a3416d81ca143c131850f186e143c2148ee1058e3b6a072c00d01ca05b40d381a9084e59ec78b41a9839e321a0d3c1a72d7e3c720d3c2a9285e321c0538429169905b6072850f1db103960b6800d053e03940d386252a3259eca8482452e0d069e07286252a3200b4959824502d310ac63f40e58a1e00b403e83c701ca341c0d480492d7e496c9a690ff0fb21f5c3f0873f20021efc0429007253250549a2884906e605a40b5858b08ea09f4a2b878704021a2417c8757034d06a60728d07005a4d3428984330fb21f7c39f8731010a03f40d48927191d06a62178589285e3ddc2d9868719221b2c9538c8881cb059c287802d00fa0f1c21a92b30fb21f7c3eb82450e7e1cc480087bf010a03f417880492d7e4d848e09299268a59ec1b980b30b1609f43c3878b0f3a1da41008689028e16d407281a885e308dc91884350fbe1cc42d282f10d0e16cc2c482f50daa53ec1d687af2a720c0485b42f5965e029c65442f19ae253ec17880a716c650bc5ad42f199b650bc673429f8a1e34da0b6d1f91e360fa417a83cd001a143c01691f90b4a10bc1f2843525661f643ef87d70fb61f8411b82450e7e1cc480087bf0fa635b404280fd053e183422f936123824a649a2827106e604d4059858b04fa1e1c3d4879d04020bc4683816d02d205ac23a8689093a0be42da866d08c50bc61d682c10576063c315904326f6245417888fa88bf47e42ab429f805a003421a91f925661f5c3df87df0e6253ac1228d6d053e117c34385b30b122d840538ce2853f10bc14f916688bf117c053842916c250bc5ab445f99c63394a17947119ad0fa628791f91dbd0bd600684350fb21f5c3da87bf29de0bd41f48b03014e3204806911287d310d43ec87b529de3be421a87d90f6a53bcb5f8c5885eb003421a87d90f6a53bc2878ed28553239c66841ada4863b4a006c00d079d05be92a84c900320f8a0afc529125d045e76688fe801b045c0068295018605bc0af802f0aa505ce0888e6e82df045c017815f0086474cad283e908661234242917e82bf003408b8797005e4c8c5848117001a09b43cb842f07ca0f34205815f26da030c58796ef273d057e1f287410e7e1edc3ec908f08661214249890b10f610a4a2241179a3e351408b802d02be0aa40b7930d005a05cc22f934c82df003468381ad254605bc11b8249048a2aec91f82271ada0eb42c382ba835b341c016800d2a1208dc124824505ea2c2425886331dce0eb40d644b184923c6a22fc24916120bd691f8f1a8553057c08b8ef1055205cc0b7c16f26810aa608b8ef1005a4c3400681170552341c22f941929ce2c0a154d2a31de106b621a93f90fae07c48009303057905be308859082bf045c016800d02be06b461a82f502de4bd411b824525f6341c96e85052ca64e6406491c91ada0eb41548dde85eb05bc78d85672c3a4bd20d6c9c30359073e0538b08835b06b4623923f154106b60e78aab247e47e4667415f822e00b4006815f0a2610cc3ec873f25ee3bc20afcd07035a057c21783e500ba) (ReplayFast.packedGroup 6 0x22e445d83271179083e09f810b041d161e9a092c714bd155e02090248aa7050427992d088b70f14014804100fe13cc21c92d10fb21f6c0a181450f6a42c49e483d514b6116c0ff81f5034a4b122a2cc0f0d0e304a271c137027e33ea179c2f31ac912e609f850109c512ce40e905d0e3d12c612290b8893b285c1df4499ad8e544a242c5170a023ee223fc3912a8900360068d5088bf00ccab5444b83fa49221efcfc31fa254fc7e342f3848a0bca1e7cb7916d62dbc5bb8b7f00620dfe2a594e32b150dce7688c32869f0444a80433f88460bd2182ced11cfe08fc74642f5801a34f216fc23b217108b682f96b3045a0b7c23f42f3822209f216cc477166d0a7e8638196850b589461c427f823a46ea13ec54b0d7909ce86e814b823a052c3004261823a497a058c049000e09846fb8b3301623e1a130c0970fe107762d281dc846309b47c2420f8a06550a104c3df07b600642679254840300b469441dd96e609b4655400592c6216c00291ec83370b5c34086d109b1054609f907282971b44361868f24a904b60828cf6816f012405b41078c02197c26840c599861a1c66440bf818a120a05bd63923fd02c60139258814b13c419f40559f8a010e294890c803f08ec7364015960e57cc7a782031d01003669f8007816e005400f8c35001a02fc052856f079e02dc0038027008610bc8ac8435261e4acc07e87db0b06092c69c90b100aa452c0308f7721ae032499740a5816e005424e8d45016e4c546a4401f879e02dc003814f1a6d001e05b8007002b1d1c0968434800f003405f80070ade169400f83cf016e009c021800d017e00f403e81a3078e45548ac8435261e4acc0f887d90fae1f6c0ef823703aa1efc858819b264a018400a82f30162112c10487790ef602943c181050499001e0038106803f052c6a3800d017e15bc00f83cf016e003497a823f1a82437469c400782a2003405f8007085e083c1f2916e82a308c4107414b879e02dc01380bf000e003414a842f07ca45bc0ee401f816e09841e7801f04e601f461a8d49085217748528d42803f02fc006801f029605446a3414b84e6041e1f280bf000e0034217916f016e36d498a8dae803f0f3c00f8111020e03f405b92fb1a0e009c05f800d0402356c61b8cef1a9a15d40a5825f27f2023604680f48403080400680bf0ade0f3c00f810701fa02dc97d8d07004e455495981f1046e482c61a8ced029603d2100c3cf016e009c1004273816e1274130c747025a4d02118c0bf016e0f3c973823725e9007e00f80b6841f10ac6234201aae635120eecdaf2ae6356a0a8c255239104ce2ba845e825b0f3c8778027008600340d187d70fb6400485890072532439c030829703ba02bc1b9932b05e60b6498a878904f902fe69d80b7017e02dc1e784b1261613bcad28432817f1cdc3e087d92a6a4dba05bc007157502360f8920a803f5abc1e74007800e003400f829f0119001e1f283cf000e02dc09981511a0e41f409680fd1ad659ec0828da7017e33f20a8c10b1ad504ce09696bf04e504c610c89de800f001c05bc12d009204c400680b7003d001e00383cf237a4bca098cd07025a351402492612d7e5c8a096c285003d02de10c96e513bd02361e78007003e012e0618d3a803f34dc00f808d016d007e21a83cf000e090c3ec873f010e0004af38130800f001c6a340179f1e04447b3400787ca0034003860d0096007c0538017085e04b41188c3b2d7e35ea096c0a7079e1e5cb5f8c3480970034025923f0aea005c003860d079e10bcadc931300024acc11b92148097005c69d8d37079e5bbc01792b3047e34e200bc0070c1a003401a83e5002e086412a801f245e012c86a85750602003410c82011a89012e1f2800d000e183400b801f014e0f3c02587971af5012eb5f8c3b0096310200bc4b1247e35146a0800d079e005c2588007262600049598237247e15d4088860d085e098469c404ba5c24c4a00fc255014e086401a85690c66593493881d5041e15b483b819f057a168c14985d305b619d497c8694802f005c003801f2b71005e00b8d3a803f0f3c989843500024af200bd4a1079d001e0258d47001a10bc1f2801f247e08c400380fd001a086400f82550aea005c107920b24a600d41e781691a0e4874999807113be0eb47ff837f113e52e41b28195086a1ab427787d91b4616ec6804007801a007c91f842f07ca08c400682550432007c01a925307ca48fc91790d50aea482c05380071a0e09fc624400786020f3c00381671b6216a4099812d069e10d407d8c49026a4c9a00fc15105ea003410c8035085e0f946bf900b2a36007c0068219006a48141e742f585ea0034900854104aa1894a2883cf1792341c08594f51ac10bd600683cf1792341c0868e931ba905460a880a7079e31244028d7e82a30034900854102a2029c1e7924b190105465e48d07079e201402492612225012e0258d4702a209ce6a4808d884e0232131c529028d0546006923f23d615d40a882631aba00341e781510aea47ac91f826304e615146248429079e36ac7b580012bcd09ce2ba90dc84c7115417a842b086a1f6c3e984271256310c24c8c4a82a305441318d5c82a300341e7815104e615141828d0725e603f46fa848519a204446544485a3d6052c0518e0d0af649e2182d2f3021a042c7ba427382a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39c089879d0daa18ac6af800d067e1ff48f987a91e11046e33787490d31039e10f811303ba003408d833f20f6067c83b834d095e059c37e84cd030a22344a188e911ea24e4168889d0cc60bac073421f8226077436886d5001a046c058833f051a41ec2b485ff0ac209849c9859d0cd641dc465894711b623a449f88f50c2a0cb477541dd8226003408d833f0f95067e19f811320f6003408d866a829741ec335411b8236052c1109017241a1c1a0a5d0830e21046e01a85690bfe0c2c83787ad0fa90036089879d0da21b0c058833f051a41ec0ee8569001a00f490491eb08ca133c26495e90dfa357c08d90770cba0bc40cf85bf03ad046e31181990efe087c06e400d83ba044c3ce86d501620cfc146800d0c563c540038f09023651d446d8943247a052c85d8bda829712442c5411b8daa35c46af8569051a188c10f9075055a15749bc86d502964182006c1130f3a1b5419f907b023608dc0069077069a51d437e84cd030a57f41688664801b046c0ee81130f3a1b54058833f051a41ec3358675001a188c10f9016801b044c05885690f3a1b546a6800d0aba09cc8309378823707742b481130f3a1b5419f907b023641dc1a687490dfa13341688d69128e1b946b741dd82261e7436a86c301620cfc146907b2c2600f42ba91eb0f2a133c26486fd1abe077483b904d209e47a417841dd8c4606640e3c0ef0769046e3a4866a8213046c07b40b182260cfc084964d016241dc12a85690daa086c2b68350816304242b4821b0226095419f80b1007a47ac996815b0e92194ca6b40b18226042412a821b2c9a0cfc83b82bd105a41d419f811304aa04242b4964d20ee071c10d920b0ada402c2d286c5282e210405887470e92174c4c2859507e2504c32e40b1800e02c460941cb804e00bc59941c7821209542b4833f022641ec3a48620816316940ee80b10461042612a8605022617e41af82550b76044c0e582610daa0d7c0848d7104aa0cfc37c85e50c22071c194461184aa4f941af833f057a104c3c3435f84aa49ba084c25506be184408496128c23044c1af82550bf216ee2dd96128b171a7c990435f8226095419f907b0df219aa1a8c2bd105a215a130c6d50d86098483043379442295437f8a588397095493781ca855b232c19b89008397072c38b82550226162c1af8109055a3c52084c219100a0422156c58b0766095419f907b0c2207c4156835111b621944338947086a184c3eb87591e3e127c793461183a619ec42b435f84aa17e41af85bb874a0ecc3c5458b84aa4f9478a858b086a1f6439f8b13212a2f6a1afc5410b75072e38b8255075a4f94089833f0df23c542f28799039607c421a87db162642c46c0869f14b6312a1a8cc2d19ce3e8c5b1802f27f5072e36281d324160d441af80f9039618423ccc54104aa0eb49f28d810d3e534a38bc1130f320cfc38b87cba0f61f323ccc113067e41ec12a86210df3420c75e906e8c433f1429486208dd7142c27f8f8c82271bac0894623915e240414d88da82271e740898127248d044e3e587990f3a2054089833f0c461fa4acc86f88c471e6419f95990f3a412c30382371092188c3fe484980a600d44248071030e063426b4849838a1802311c4130c452056268818b09b120161d2805300d6445a3ccc7990c0e08dc3fecf151df654745ed47e99e12001c78a47998f32199a3ead12304391e2e10c878a8f9b14a437e47cb8aea18023d4c0071fae3f44a238cc88f3b3f140af4799a07218023cbc27711b51a4e37986ed05b619443494795a92e47aa2ddc58b0b751e2e03591a08f1328bc5288db28dfb24bc4a186fd128d05ce122817283df04640f747878b4a40f23c1d5f315f51aa681c86a88eaf1d5c90d477b8c1a28f2008c07f002108a626d8228897b179c25e4779867e48523b4c6f712e91d9e1dc90cc8ebf01fc3ea4757a2ba5a520c4c18900f1059606081648e93483480b821f03a51d1e604826d1f051cae08891da8e3f1b0c1784711806a1eb48379397061a01c2383d39704391bee1c98ee4863b0c7415c41cf820a33d2079c1cf01e5042601a810881ff03fc77246f98812188a198c393066103fe76a823f179903ce07980fe8607246437c830322491be65248a470df22912378cc0304da3dfa375c5690c01199614086650fb22e2c39f8bed2926022235ec15118aa3182069c0d3195e391409b8df881a7054462f813918a501ae069806b27ce3ffa354c7ad2086074a34fc02b005e2a0a34ed12f050e470c383894a89eb3e1427a8f868d331eb484f81d28b5716ac69f85171a0d1a3e457868f11951a56180871e8397072c681468f852e236a344c943128e1be44a2466d94e229bc37d8a268b5716ac6cd45bb8b76366a335c66b12010cde19b88e88cd7250c37f894680af015c0114667928a250c38189008b171a7c6b843298652162a198ca11140a0cc451846658876359232fc90712922414481462ba7662f6a312ca79121d0f7e15c83de8c47245c48a86f912310f7e6b88287120d0ca61ef832d06510f7e470833711d90cae60783df1f110ae647182b906560cec470462194e229b437f8a268c2325ec4cc899e8b7716ec9258d808bcb519c61445bb984a2ff460e935b152d16de92a86028b5726547304553a1b64cd222dc55308b516a629581ed1219164637b85288b17) (ReplayFast.packedGroup 6 0x3b4a078c11301621bdc00680f1033e592437284ff086e1f7c3fc8c7f287e321a0cfc6e509fe09dcb24819f086e1f7c3eb87f92002467c80e92330002069487593231652590c6f841a5834a50fc6e3964315e5069657596431b85067e13b86e5033e43ac13b8f6523ce10e46f787d72c8640048cf8b24833f13fc74d8e8b08721faca1f40f1802e31f400b86f7001a02c40898e6509fe0cfc07884370fae1f3c40f814515fe590c6e84145886e1f643da87db00620f1403f804125a24f24a6993fb028a050c0ff81f5034a1cb422492c281e313fc79c84390fae40043e7881f1bca590c58a804101e1044e05886f7001a005c19f8113191e0cfc8ae819f09fe39dc21b87db2162297c588419f99423a240cf8b22822702c437b800d002e0cfc6ae8d33022600c46354113ac923da491e90ea8163044c5e980170dee00340588113067e06b476d8c890dee0cfc13b8e710476490c85187450f22265c15082810e0a1b541468a00839744dc9b641ad9eba3b2461181158a22428a089c0b10dee003400b833f09fe06b40e581dd022a044a105ca712b32289a08ac4ff214612bc0b38277000e082c85e90eb086e1f7c3eb883320021f3c490916d233e40749198537150e011c2c9880f0ec604541188bf117de0ffc30e423182520a344bf420b89fe428c5e541dd802e2e240e58017016213fc01690b9046e514476841cb867e005c37b800d016206b46908b8518ce13fc21b87d720021f6439f8277203a2184000823728a218149e28f32835b39dc27f81ad21462f620d6cf4117d6082c768960a81631bdc0068017016239c476d8bd309d23c5a089d0a316d902c60d68113006213fc05882df02974c8c5e840b1835a044c01880170dee00340a586e509fe0cfc5e39501217203f411b8ed10f5e02c20d6c6f7001a319c00b86f7001a044c0a584ff035a10dc3eb9001203a00045d884ff217252a41b841ad9d0652a45d9414b867e052c018833f0bbe00c427f82df26463d5a0cfc4ff00824f046ae414b978604eea548ec482271bac37b800d086e1f6439f8e69002e06b45e540179a7e005c6a186f7067e096c44b924502324bb427f811309fe31242f3813b25a205046804017970e005c69f40e7867e366200bc0e70b4a09b4779833f002e546437b800d09fe072c27f819f0dca052c01684ff283242e20cfcb3d1d423da401484b081cf0cfc00b86f7001a039c0ee819f1ce23c8401782e923a9067e27f802f2a32067ca9290b883bb0cfc37b800d002e039c0f0951903ba35a473882452a39077619f81dd0dca104c52c41ddaa4a5472073cef301ce546427f81cb8396067c0ee41e18dda41ecb3741dd805a12c47b441cb9d42067e37281dc81cf039c59b8caf1f2e521c74e40e789fe546407386e5033e00b42588b251946521c7b3419f89fe052e7458aed004e10d4a8090b90fbe0d1419e957681cf2cf465a8ea1290e3e7a00bc19f179e067c00b86f7001a052c7c38fc11d6a039ca738d651f8a1ad4088845d2599039e0cf86f7001a052c75a8fc11f0e3f1c07382f28297067c0a580e71aca072c78541dd83ba251a0e5c02f04e5052e0cf86f7001a3e1474c80e7029635920cfc0170dee003419f819f03ba072c5fb8bbf006217a20e5d4f717f62f0cabd8c1a833f005c37b800d067e039c0ee81cb1ad2067c0178f170a160d3a0cfc6eb1f1a3a740f0819e839753dc0e594a91eea3b14122960a83bb1bdcacc86ed20f651a48cb86510cce427c16141cb9f263a847b4814b8c9a40b427640e7802e1bdca7380e6813f050440f8803013d005e0a58bcf03961fc400b41cb9dde052e00b85a50dee003419f814b039600c413681dd26462a420eecbd317a2116c5b641cb878a072c1368b6b150a2efc5de807f005644ec990961129a5072e1368bc282971bdc006833f0dd6052c0e584370fb21f7c3eb87ef0ff21f3c11881dd17da2fd45fb86b5093e1b941638709090e13820eec4370fb21cfc0169419010d072e7cd8f691f262cf45fd8ea10d6a044401486ee82972f2c19f86f7001a1bac7348259005a540407e87af0dd61bdc77c8ef302271b94058c52914e1005e37b800d01ce02c41c5814b0dee0cfc089801703ba1bdc697843b0fb21f7c3ed873f0f6a1fe485881cb079e2ed45428bc3177e2ef40158a5b29a61b9435a85ad0e11072e9b690af22ea08dc2a086030d5a1c340e581111d7e1b9476241cb9ad21b9474a40178dee044c00b84370fb21fbc1188261033f00b4a8040b18dee039c00680b1029735940a581cb033e2c1a139c1110d6a22aa0e5cf8517e613d47c386b5093e072c395414b865634bc1228c0e81631bdc19f80b10296199a0eec03104e610dc3ec87b523aa077454a4273806252ec13640178dee044c21b87d90fb61cfc3f790b104620984016864d002e2c9452d8ca284c30f3c5fc94871519005e00b864d04062c92118ce8b1d3a3a6c2768bb6843f0b7416d8293058502c619f86f70d26003408980b10dee51b2058c6f70161067e73688eb1909039e073819f075a0cfc83d862083bb34bc13683cf183e116c60b419f875a0964073833f0df1044e5a986eb09fe142c6658ebf11d63f62073c33f01ce5664825868881cf199c19f86931f8a02c6294866c801b414c0738113001a00d405882211e2a001c78483ff00ee429c4c240b18162)) (q (ReplayFast.packedGroup 6 0x6f6a609133291105be0b785ff208905be01d83e3099214a20afc33f0dee051483d94f703f2001c19f86f7028a02c40af85910da21324348948922f23ef20afc1f9067e1bdc0a281070162164436884c90d2247ac8bc822f1ec21e0c45741458162570c19f86f703d206f4344411f8aea47ac83881d2820f041c27f80b10dee0cfc08f86e502be159c0a28a7103c2164436884cd099226840b791eb20c20b5c69c8a1b065e283a0afc11f0dca057a0f4c6f72b61066e37b8a712b3241ec0cd415f8dee0cfc0af907b128d057e19f86f702be251c0ded5990ccd057e3498946823f02c48f784ff067e001c0af85a5023e08dc12a81e903f216440de84c92a5e301a0f4c15f03c3570c058415f82be095411b80b123de13fc19f8b9b037b10dc3ec873f010e00b4699419b8d2643420afc0b123de041c37b833f023e057c0cd86d10d2245e20cdc33f016213fc08391ef0dee49bc294922913c9057e30185752452232a0a2d07b2b85047e00380b1067e047c2c8815f0ace180c264814482bf0cfc795411f8162041c27f91c9023d0516a978d8c823f02c437b833f112e001c8f78f79184e3ef441b8b5f004e1bf43ca84b11a5d041ea8c80b38dee13fc0af40b18162364c08f80b30dee005c07381070a2e0b7a083c11f002e1bdc2978517125d039e0588f0d0162047c0738d691de62f4c085819a81cf02c408f80e70daa041c87d87d90e7e1ed41638b94820f02c477940b38162364c059810704b602c408f81450242024a0a2d33d2a3235a41ca96550a2e001c87d87e10ee205e40a28add168204dc2128aac828b33ec6c392d7084a310a059c0b11b26041c05880170dee02cc08f81bd1ad244d4058811f1af2066c5ca411f8162005c68a40b3820e02c400b80b3023e35a40a281e1021604045d041e19ad20e5428b819b174207a45bb80a703c22a4a0f4c517026e582487d41e188661f843b89104833700bc17e4145872a145c5fb81e905fa43ec01387e1166e1dc405380d32a89047ea8c810681672eb47228ce90a2200bca8c80b32a01041e00b86f70b5614bc49740e781622e5405880e71af200bc4ae82fc81cf005c0588bad1ca23954a548e448163005c37b827305d202c408f80e7020e0f0437b95051aca0cfc0cd8d990dca051476b419b8dee0cfc44b8d990dca28ca083c6f70521039e175811f01620ba42818273002e1bdc19f80e70dca066c0f08d65078254141058145020e2f820a2c6f714661bcc8428144820f08dc37b950507820fa419f810684171bdc19f8897146507861f49588833709cc174811f01ce2f3c3728ed703363762083ca2b20f6041a0cdc5032aae12ac09c94cb0ed5047e05882e90a0609cc00b86f7067e047c6b2839503c23664372820f067e096c44b8d65041604848e390db033603d450b83bf1306274c1a08a068417359419f91210d7a0574118820a83c309cc00b81e1041f3ddcadb41e1867e09cc17482eb002e047c6b28d990dca0e5437b820f0b4a0af412a81e104c10af619f889704c30c2c1304231912e05644b9420f84da2f3a105c6bd02ba082cacc89a684171af40ae89b4823f1bdc19f850301ce1b942988259023d02c61748503002e1bdc29780b104620ba413980170dee14bc105825b0dee0cfc44b850324f6039a105c2eb05d209cc0588d65072a082c605810b041e029c5a490af0e861dbc883420f9816042c66090af0eda083a105d49b179d02c613982e9002e1bdc29780b1067e039c372850304160e6476b411f8dee082c538838b20f651a48689309057902c612c82e90a0609cc17980e70dca4f4407e811f016236444c78cf70ff61392185c13f187d0bce17582e904e612b45e742eb84e635d2174c01704e6344216fc53110aa08c2168c7df0fae20cc3e7861c858f00bc9b690af046e03f4a328602855b251ca3488da852314c442a4273802e1bdc29881f884c326e424e8a3284630f04a828a2683f313fc49741f5846e4db20f9c10b212906f6298958882a70cfc6bf4017802e350a0a2d07b05b60cc494986008227087407840b19c0e12ac7024017802e1bdc19f80b12b3241ec05184250efa102c52a8a570e062882058d4f70161028e379946902a6028a078c1bd077902c619f8d48802f02c478680b1002e051407881130dca547c37b833f2c9235941c981f328d20a4451941f3940656644f841458162051464241ad8c9a40cc4cb4145816203c40898145035a07745e741cb847e072a0eec2770dca439411d9243206e489c3a2873d03f207cc3c8883320020a84490861b25220e3429b85930286204a0d6c6f7001a39b20a2c0b11ddd044e00b80b11dad03c607380b1802e1bdc19f800d016203c4089915d2c9235a40a28edb072606b463a8aad047207ec1b582a4835b591c58541459f363d747648cd916b200c4a42411381e232240a2833f002e1bdc00680f1022609dc0d2c28d11b5051600b86f7001a03c479d8e852af63d42089cf9b1d9255ec7ee40f181621bdc00684ff022603c48ae9649028a069463f8393086e1f7c3c88c6704720a940fd8aa0834b59248ae812709fe09dc0cf84370fbe1f5c3c89001252248cc09a81a5072643ac1508ad3046e154a0d2d15d1601067e97f919e828b005c61b80170dee003405880f10226067c8ae84ff086e1f5c3e7881f1cca051457f419f802e) (q (ReplayFast.packedGroup 6 0x1304135833f04620e345ca83e7185a30a4a17842518110f9e29283e6871b394c23595c7147108c613584c102720cfc1c682310a4a1b2c2668c2316ee5a7400090ad26411336365852529ba13e421987d720022e6c5b29241170108c613584c1067e13346118c1504622dda266c26b09820cfc266438d871a30a2266cb9b172613e499180012cae2db2260c26b172112b600395a887cf571c197426b87ce09ac69f84ad0982187c77944c1800e10947c144ad827209ac1f38d3f0922109411543e784d634fc1f3842507690f9e0178007264610946c2426b827209ac1f38d5f0922353a1f3c26b1a7e0f9c7798d3f027209ac25683e7827200bc1f38491001a36f476544ad89f24d5c85187d90e7e12b491880fd02520224258c23f1ac112b60068ea289231494a2e43e7827213e4b058433046e1f6489686d50d964eca135cd3f04d634fc1f38ef3005e4c8c78b43e79a7634fc09c83e71f8a00348518d3487cf00bc27c960b264610cc11b87d90f6a45d42a086030d9a1302163c73f0f6a0b1a1c6cc13001a42f45e2436384ee27da1a4c23b2ac50cd68eb941a85ff1f243a9935885131ce41448628859300ac9324289846e5af209cc1391a6d09ae6a794a91aa9099e0038d5081c71aec07141a78f2220cc800804482730e3409c8d4682c714041f341399a7e0a2c19a826b1a860d2424881a704ce058c0ae889d027203644428273819a30c209cca9d02722a6a133c28b1922149487b802b264211548a841a7834e352a115c0071e11069e19a83491a8634fc2488267024e08aca11826b0a4a0b24256842304e6591c21a81a71bc109ce03f83c516222b542ee84f905fd08ae19a83491a8634fc24882670456559473c42678516058c139422b9a860cd469f8349024e1494115936b0d9e0ec422a94dd0e463fe41b18f350512064a115c5251356099c11544ad88160cba248ceb71a860cd469f8349000e124428083e71a7a12762118d48892345746834469800e0dd6ab28e6a869334fc6a1828b06ea2d946a18d3f069211a41ba84f9086e1f5c8008b83293e2a1a234cd3f0516350c234837516d911a669f83491a8609ac1ba8469006a0d04b558ba507762f52234c29103f20e16003956517710dee0038b70869334fc1a4960d17b50d2669f83350c3e350a144c135131508ae27c89e482c70a2c9478039251e048400c809301f203d450b816305ca08ac13383490512188a0b1c16306f65adc1c24077844201da22dc4231b3111362ee9050870b0e1431142c9824e14949d794dd0d920b221ccd15d17210cd613583991afa0e6419a8da0877b001c7d690bd08923f8219ac28b0732311c19a8d43077a0e64b648d1887d3001cabd8eac87cf4d4421d43359a860ef4145839904d60fa42268c4727d235b4279849f078a01fc21a92d30fb21fbc22e93a707ce029448f8335120211a41bb88f4889b0ef41cc955c88930ffc23594db12110fa61de839929522e621e7c05122990efe22e91d920190ef66cb8399871a0e646a043bba7aa49820afc3c502be4aea1dac0071ae505960b28196873334fcae68d42871b09ac69d4375805e42821afc35f00210dc60038d8a86df1494497426b84d6351a1b5c39102f509ae17a830b1a7e09ac19840038006002489d434fa2324eaa139c15102ba2272135c26b04e621641a7435f90a2137c948435198e61524666434f884a09cc1358d3f1a860d3c1fb904929d2150422a842309f20d4431480fd298608dc39c8c8f16220d6e2c38e7686a3321c1dd836f1e390d3e139822f115e57cc3418b0c84e709ac01d8d3f1a861094139905503be4a3c06c815d110a22740a884f926ae24bc3eb84cb0f9e247c2448c5d2a96313a139c42504d64cb469f8d4304e6049ca61823709f210dc3ed90b10fae400455d8d45040a43b4033838b1a9630d406485252b7e3fc2139c26b1a7e350c27c84370fb242a43f7815704e634e21a2c3452a5509ce6a08273068b22246dc42739a8254ac69c426b9a7e09cc1354341800e2f32139c2730663001c69e420f884630cc1078d3284d709ac1988a8322862e0a198cd3f029e2aea135c26b173a34fc135814f162509ae69f8d430662149485f84f9106209ac4f243319a7e0cc42778b87086e1f6439f82432c690cc669f8d43170e10d43ec873f048643bc58484f3125d0cbe27c8a428047014c227844d12ca008a194c52502520ec4194936b28960662196d01f1fa5016e02d8022828b1a940a2432b806e53a432991a8865314943679692862f3e9423b896914d2125452e414d8caa15e2084c14d062e0422185d4892982108c89942fd8a924da20f1d317247507062cf81e303810bce2e894630bb50bae40194ce85d309a44f442df847a090c5dd42bda35620aa148d1bf2bb909ce1fc891284c30ffcb544231a6460004b4e420f86fa07c413b8243105615042ea8583299a20bc41a873f0ea62182105c23d0e7107e61ff891283d31d1441987910e7a32bc1ad8f9a83c3001c78041df8a5607b449740458486177413b882b06fa4074428901f252250dc30c81df27be01141ba8812833750d46b4416f85524a14262415f8ea61d7a0a2c6df0b0245ea083c2552db502ce37284fb033502c637b8145067e41eca7b80070dee02c40a281f902de057c08384ff067e02cc26491eb2a5e3abc60390a31e99) (ReplayFast.packedGroup 6 0x1bc19f804d002e028c37b802f2952178ca6982370a82180c08d80c507fe57ba062c6f7071a1a1c78c40a39a9210a426d80a3018a05b45b5957b16e903165e580b1972643f43eb900125c24072051c0a30162045474d40b189d23492051d4a906ae178a026c04d04ce354c026c34d022602c4026821d00de48fc06886f70f2a10a419f80a306a619ac09980f0816301bc062811308520344058834d247e10a401b86f7000e0d4c2888ea922ba426485183188227031419f8348818b01bc06886f7069a09d41b180c5026635941c98c3f009a044c48040c580de0d3491f8363006e034437b909904ea0cfc062804d0852028c37e86890cd61b54826818d246e01c2062c037213203144a1436384ea034437b8c8506a710a43ce4275812e0cfc1468274869b01bc19f80d1002e10a41748349800e0a3446d84f519050ba603780d1002e10a419f828d190a09d63cb8d98841f511c75241f9824a3e2c9168eba824b3e247d28d2f06923f3a037c06f1ab60494185806f024a00dc06886f704ea083c0fc915d01a209d403782e9180a045475642e9800e09d20fcc1f901a209d40378125006e1bdc107c20f0522250c00386871f7507e6068827500de0494174831503f10ba6068827500de001c6028ead09d23eb213acd9700df0494185827501a2049401b86f700de23dc84c82e88633001c4a18687180509d6068812500de1bdc47b8037213209d218bc0071dfd0bf6210852885d3001c4a186871e05083e202820e84eb09d44a14291a07e48348219039271509d63438f0e841f08842b794c50bb6483441c926a80df0494a53806e83d7578c20a8823086101be0378bc7041e01bc06886f703d6348412496ca841f354c037c12501a201bc1078275052210941fc82e9047a4d4c5b58129253e108c833851d06c50ba6a6085410846144439c8bd88523083c1a0806e84eb083c03780d1024a09d4148842507f22dac211842106c50a460038bb884eb083c03780d1024a09d4212823d05222dd428884370fb21f7c85487911066108c60d827707525652148c3f907d509d611e820f00de03440928275080a08f40038bff180643f42a491b30fb109d6107806f01a2049400383eb17fd083e03780d1024a04540d4842507f2083c94f41a9800e349a037c12505fa101401b80d10dee426403791791a5d01be09280d105fa10140d4806f0dee0a446ca41a9824a0bf4202803701a21bdc0d483f904ea426416f831902520c5c1a68d2f0d0e0ba218bc6f721320f8c0a694c708fa0c5c343897114c612245344317862e3f1a1a6c405006e1bdc84c83d91b2a1a1c2a48a7686330b7c6b2826f0d6625444f489eb092e12544f284c913c109d637b8eb31f861a1c13a909312850bf616f83d280e704a401b83dd08ca433c2ad906722e20d4c0c6831900e50a4634382748353034416f81251a52141c0d484051b2a07f43438290835306a45c842918a9216d423891b084eb07f417e9039139d06a6358802d2486438c3a28743082a20a481584bf04ea46c2092c1a9024a356a0d4c1251afa049469f80d1069a06a49f48d6d0726457437b93e90dba35b44a2890103f21ad41308fe1209645e20fcc6f70dba35b40039111128906a60928d3f01a20d348ae86f7035211240fc932308ba00c448f8d2f292e45e20fcc3bd1d8506a600383e91f5904961a680d1024a34fc8ae86f727d21b744a2845b09ca1acc02982611ee608740d441259a7e03441a681f9052207e48ae86f7190210a47e2852908d2049488444698dee1da436e8a6e8523025c1da8423034b48f40d241f9852207e4234445b800e1bdc36e84e5128a1acc7b6434d869a356c1a68d4f08b60d345c48d3f006a0f9c110941d04cd116e1a68ed31a7e03441a6845b17661444aaf445b9a7e034425e85e2871b08dc3548942869b351c69d834d170d0d8e5df8bc309fe09dc168c2d1086d0d3669f80d10486178a115c5110d0e47dc87940458e7a40043a288330f22011422d40f7869a03da068cd3f071a0c2c11580d11a7e0d8c1c6830b09d913d613b8d8c89db001c28f915d125e141477f44e5ad0e2512266c00718790e36068842107190fce13b8f1c871b0d8c8ae8d3f076a11ac00395af123d0d8e69f80d106c6001c2108f0886c734fc19f838d037a0d8c133438d86c634fc1c680d108420fca260cf3d29523d4a1f9c00717be3cdc017892909590d8e19f8363037a0bd21b1c0d1084234fc1a08d3f000e0e3419f80d108520d8c61e800707e610d413b9629046e08fc11d8d630d9a4edc7354363800e0cfc2048c3d06c60fce0038f81005e4c8c4948fae871b0e3469b43e7abee35621c6cd3f01a20f9c69f80d1071a10841a0438d81a234fc1c68421000e10a461e438d8662108c6a4824307190f9e2108370871b09dcb0f4359808a3eba135c3590f6508561e2845d07e505be35d83c7094a4ac43ac87c10fda05ba068c139042a414c8ae8d3f01a20c2cb8d40d182720cfc69f838d247e09ac69e80d11a850e3609c8d3f042a4574829971a865f001c6034215842a34fc19f81bd066109ae0038d8c846350042cd865307c508b6172822c842b08c41358139067e13041c68b8d172a0f145cd9357173a1f5c9188525023a0cbc5c083ff2a2208545c7438d84d61304118846b1ca628e41ff8340846309ac5c4826b1796)))) (q (q (ReplayFast.packedGroup 6 0xe941d9805680fb01f45c380270a0a032ca8040d79ce2482479140cb822234e203ec07d01962e1c013930d18ba0104013930d01ae284c12882f527ee09c471a81f1075e0aea06bd1f91c31032e03e833101962d94217832507ca1834257807f00822e6412c84350fae400480a827104f61c2c2998ba50a1a49844299415118a218c486824f0f0a1e043f287a5062223cc1c189350c2a184c49692d307e2128423d8924819701f401380cb261a30c2065c42f00fa035c01384af261a032c12c8117086a4fec3eb81f1200220744b0853304e20aec71a904b028d045e013930d1c5d032e03e80ca81af0c2c06592fb18c9032e01380afa7b638c203ec0d701962e1c61a802702ce010403e8d45086a284c9fb969b0fb21f5c13c827b040e1cfc8009661013202bc823407d8082009c03e85dd0bce0eb40b3860d09e644ec21c90b92a021f643eb823701fa42a48008961013209c413c827b026a050c08b86f71a8a0f849fb969b03e2081c0648af703261c4c1e483cb05da1e8443486e70c9d045e26d84af085e190c29482fa8197035c19881f716da0cc499683f7075a059c08b804117b62ec431e802922064fecb4d8a2104f207fc065853c822f43f43ec90a9176200a408b93fa83ef0fdc99681f723f2319a0fbc5a523f207dc0fc8e790c7a147c9f041f9804e137433490fc83ef1774738807d095e10bc89d81f910da18f429440d786262e1c61a8027064a01046a28435256a521c9fd969b0fae09340fb820720021e044b080d701310cb668f94871a890c6679494871ce90c4e6a3830b8ace096474841a9ad3206a217dc4f310e244ea0fcc4f3087221ac0fc42f5895e58c4b7842e98d6a0e5411542df885e0cfa13ac49d066103b62ee84a5086e52943ec87d707960f243f780ed09860c4c35b827485a310d4963940484eb1abc9364267893e4d3a0fcd3470fb107aea8692bf086107a694090ab252106b68df83c31135049635d854f253604943dd84152a99069e37b862702710496998929a81ff069c65c40d181a20bd2078c3f901d22264a4440d18616005a043d0ab2cd501be35d850503d5007e35986b51ea9005e69b8d3b01e201bc69f801f002e01161308330802f0cfc69f80f1002e031432386cb2dd9007e0788045003e45745c6401f803e10940228c81008a005c00f80f101a2108c91e808701fe0ffc3178ef91cd23bec0fc81ad1de653ec77140ff9df239a4b478ef4810f005c00f804501e2457406884231afa1aac043864881a335d4022c01f01e21094022806fa2ba2e1a022c045003e03c400b833f01a201bc31780ff07fe319c73b8e7904ee178c11f8e6729f607e473840ff8a1e0112037c04501e2457403740d1867e01140788017018a191c29286cb29ba143c6338e771b7e09dc494958301470504738406f896e5472022c01f084a007c078801708460114037862f1e2a39b4789951f01a206b4a7d8d6480df32147878e6d2d1e3c4a00fc01f01fd01368b694f92b15007e00f80f122ba0d0400f839901e1007e0378017003e10a4145862f1a7e001c092401f80de03c400b801f009a001c051862f29f60496735800721463c2427f8f008147005c078806f003e028c026ce6d009a0cfc31794fb1e263c54068c0d1190901363978f10803f049403780f1002e007c6b2833f1e260134a8f80450c5e06b478a406f81e201bc00b90bf018901be03780ff876a3bba037c0f122ba2e1c078915d002e0314292806f05161b2c092801f2c4501be037800701fe5472037c33f00dd021e37b915d267e021c85c84210e7a40043a288331052099c008959510a24a4426f81e884cf13e47cd4125800e0c14a8e40a3800e00bc9ec92b2808b4574051936d0e8a20a40928045198a331c9408c70808b4574051936d008a365a092d36d0e821edc8ba936d0e7a4004026854f1f4e0cb466240a385be028c60840f181e20b4477840f1824a03c469f96a52e3503c669f812504ce03c419f905304ea3104168cd3f024a03c4829971884eb0a3413a97191de109d6b8c83f311a20ffca9440f19a760494133803304ea098407842759a8234fc092827527d210d43ec90a91a8e34e4aeb8d4484eb34fcb8c952884cf34fc1da81251a7e099c8299719062d099e69f8317024a099c9f48d3f000e10d43ec87ef21521ed46c58d6306d244e2133cd3f000e0dd46c5420f8872127c00887d6824b049469d41f989fe0b420d3cfad277e1cf4800874510661e441ac8fac824b35040928b8682db090c05880868267400c9484125a95234fa08dc27717b104565e1827716d5044e294891a81e3442417d809081a3077478640c5867e192a058c745034e1cf2051c2df04763ae2037c06f18e23aec1078d2e80df01bc6638cb71c16330a037c1252d1e07e2026cea518e2558c75d4017867e01340de80a300de0cfc0688017085202c48ae851d1dae03140788bc6818b0a3406240f1a616185a058c0a3144611ac48f40a38146013419f81bc814701bc19f80d1002e10a417480a322ba147414680b1018b48f428889fc8163147405890f30fb21cfc3da918116d902c628e87970a2210cc3ec930b17b1028e06882e900de005c214833f0146414c0589719188102c6235828d034a236c48f845d07e5028e06882e900de005c214833f1a92028c0d280b116c9028e69d82e901a2) (ReplayFast.packedGroup 6 0x51b420989150b5a169c4538911084208d215cd30b28610a1635493fe815f4b449d280af1fe1099e19f8f1c84971094198421388d656b2104c02b0f6e1ed43ed938722d107de632956518b5056e106815a815300ac05441a98012045ea4c8d40819756ec14940af892656343a54059868606d2004cd3715760b7c0044057884a30d2004c331084a01640048057076a0c5c0038c3d20ae341c01d96df015e04848e381a8815f001c67a8d630202001c67a8513015d015e02c800900ae34ea057c0cd026e499c94140578076015c88590f10196036408b9301007643c40578c308197032c9808d472cfa0334289939b00524b5c675411780765b7c878860b07ee43d4b718d6d2c0653a416b83f712a6108418889570992132c4af8343129d032e01d90f10196045c01d90f102424c042108d050052345c68a820302a24dd208bc03b21e25a7a065c98d1c61015e210805703ee032c01d811704a6471c9ce80fd041210d43f087711886446c61742098082498421a87d720024a0c67d4117822e02ba065c03b21e2032c129939d19d210d43eb900118624e1468a41f7807643c41fb90f501b207dc01d90f1085e144c0669310822f0104930811727b507de8248541007643c468d803b2dbe43c421a8d0b1a0a1f64123867e80af10840fb80571882542c21b87d72002527c6ce4207805234ca065c0cb186107de822823704a607dc66896cf1d8907de21a87d92152495c196835080af38ac0d783f7209215ac2ad94e921ea179c01d831500ae359a02cc2df00b107ce2128340832720b434b405980b234ea0b9cba908750166198842500b105a636a812909b10166198842100b103de9ed8d1a80b3016419840a9a7b6341a02cc00900b230d45c38d41015203dc21a87331a2903de07b81691ad103de01393fc815302a40b98041004e10bc21a92b327ee440c3ec87d7046e07c4138873f20020aec84a8ff105720ebc07e81350a6203dc26b41738082498401392b30496342a054c0a902d305a42d28027086a4acc8fc866882d30eb42f3842f02d21494a0840a981524cb401392b323f2092c69140a98152179c21781698c86010401392b327ee440c11b929c815314941dc941080b301640b480a917320c4401396032736311a0b4c0a91e362e640b9826707ee04a41d681f705f608dc91a90bf0de6064c36384370fae400417d816903e613ac1ee83db0032170407a818327ad07ce52482e919c6335c3728ce4832704a40a49235042642fc1fb83ad2a7226bca5e920d0636119c23291710cba16542eb4173885e42fc321826702d3009c959823705ea311a054c0a913021b5412c81690aea18220b4c32d1869050ea6a831b08ca157c0ed40a986162f4412c842f086a1f643eb873f2002425407e80a90a5607b40ef86370f5e24d40a18d9d0dca05a472c41439fbe396ca4f8cd28153096421783ad020e050c7e2852901520ba43ca8cd11996333486c8cd2820f42143d786cd06c902a61d6814305d901666a38b8700b2041c21780a92dae0a0421a87d90e7e07cca8a4107885e041c0b996d7050210d43ec873f2a6242520b9c0272a0210dc07e87d90fae1f6c39f9001216243bc11b8a0d23d615d414280410132447c52d8609026a03240f884c9023e064a083c11d041202a621b87d90e7e43bc11b8a0d241215d430483ed0e3d01665c38059086a1f6439f85bd21290166013842f00b23f1431b80a90ace271c74840a9804e10d495987d9046e1cfc84a80fd02e647ac2ba81070b6e02a49da4059804e540421b820701fa1f64319873f28ee0162104c4ef260a537423286c324aa00842af820908ca119c32e83ed0a7d0c4627c85131cbd0bee21b87d7200233fc6d49385188d0bd621b87d72002009c0209015253a4fea176c42f0a520ba46398cd11996333466982030d0e1b945398a4921262722174c0411832166215cc1511fe1081e0139501086e42e407e87d7046e40040b98c410aea009c02093fb013207c409a8ece82e705cc103426789f236a2127c4f91fc9081e6528e8f290e3dca0fcc22b1a6907de21d87d90e7e43bc5cc41b1819a3422004c0091a6d01f6800807c8013002455d407d827e01f4133414384b21b3431b869506cd01f6844809c801334ec13a8331084a0022037c69d1a950166b198567003216da004c33100fa0164037831504ae5c04a6180fd028630c486987d7185e1294aaa800b00124bf20a1cc310a1a311cb5080af185e15d4252834e80df01f402c806e81db30c428690d30fb21fbc854849b187102be0668c3305a23112037c03b208a47bc11b808f01fa311c0378c3880b30cc403e8059015e0c5412b9701298603f4076956919d903b60768ce8815f0cc403e80af00b103b6020807f086a440c3ec827b0fde141415480ec815f411411b84350fb242a44488d3880b301640578257298603f40a183f72d424cb4a7484550082346494384210361050e0578257298603f402c9701028656440658ce923d61294b7041439a32214c67f40af82865a8499680591cea00a405741b1ad323b1a0a1c0591a8e00ec4c680fd065a47ac22a8d0703621ab408386371a7235141748d4a822f00a469640cb9a0a521c68b4059807612bc0d78315208a47bc1298d6d06320fdc82494e90ad6156c02bc2d70af644a423686df0642016422782b90342)) (q (ReplayFast.packedGroup 6 0x15614a842f067e0a34183862f00a90c1e14a85db0d1e188c18384572c9d0bde46b88dd11b20c4c43c866305ee14d42a84319852a0a3446d8939128624fc2d382a484e7036413988748627235c46e85a711b10a96645811b80824fdc08d429783460a54146842f03e2081414b88d711b61554325880710021bdc406884527be1a2c46c88dd03ce2fa214bc205052e322c08ad2b502350296af98295051a228c1528b75022a0294645431183ce3fcc2ce81d703aa0b74340825f05a50c26217852b03da22a217dc04d1a750bd69ce845085a30a54af9822f115d0a96020969d019f2f0c2c38c1a814b2da445793410a0a0b443ec88a9019e1fbc28f871d0e321c6c3898b77114a22cc45888b50d0a1254052839c851750ac0fd8b8484cf0484307928e809b013413a42098a1a140466541cb8846312208bc4f30a16336a07bd69d00024c82026cabb022e03dc217802b009a10d414a87d905164c848548455054a099c0e581212aa2024c35682372b29072e08b842f009a0a5407b81cb05160a942ee84350fae591c1e683c518ba313ca888c8908420822133d565086a1f64854964704ce3104b358b511865099eb238c872c8e099a152c42f052a0a2cb238c46839700ac9908455086a1f64854842f052a0a2cb2381cb2aca0bd409384d90d5a565411b8095007230ca133c3c52b0e30ba0e5c2951fcd06de13b968d00fe001c1e284352d3a2cac87087df0002011c41994d3264221442a6854327ba111c8cc41a98722072a099d3a3026e04ca08bc0f70352045c541802f2c1e03dc5874117ac8e10bc14a828b16ca591c015842f052a0a2cb078c8c81ef2aec198811704ce1f742128309036e10bc19f80f6836f10bc19f842504ce0c2408b804d0056049c923843526421f7c3ed84550f2242c40db8e7705f6297c15240f781ee3122133c42f067e0c241338b9a8613045c133804d2c8e26cc2a08425061253b45b643098612414c212804d2c8e045c1888c67047231fa188c4350fbe1e444d985412c8e319c85e8c8b24ee0a960fd82a518720e4c6254309884a0134b23826716c90bee0fd82391bc632a2133c331009a10bc19f8267084a0c2417d802b25650c2601584352c8e4acc3ec8237047e44b436a8c7e84cf013421282f504cd0bee64784351bc61f5c14b839e85eb591c0159323190d099ea4c842f04cd0ba62f0879f0c361864351853510150a1609482590daa54e48748f352be90a0e12c81070d9a18dc25992f884a70cfc12c9640849f01fc2ee9217103d07ae123893c8353013455d40af9be62a2a054c29305c60374add40a384da2a52050c0d9082621ea026cd3700120f3421781a90146013421280a125da0a0a050c0090352028c0268425014202a40038d8b1a0e001c98082531a4d02a66a3842908564e0411b9567024e4ce498083cd061e13bc0f58ff51a4610c43ec87d72152554c05780a883d707ac79840a1885e00240518425079a0a0c00481a90146013421484252602049c9c085250772292c3bf8237032a10ac26980a109ae115433c86ad27921edc3ed842f079a102c07780dd08de0c24186865b0586168c2bf863d138210c4697922b049d0a0e1048d0684a7001c81387b70fb643ec784420988164ee20f5d24d05f502be1e288090bba544476540a99c2e35c44048dce809b028c0d480090056013421480af000e1094054848508661f6439f87b507aa15041a090af021657e46b140a9800e18dc0548b8e81cf44b439f86d50b2e42ba061c73f0f6a42bc1ea810b0a8257e46b840af885210bc19f802b079a109468380af000e0c2c061840d01ce3efc7de8fb709fe0dfc85d8eaf046e0a12073c42f067e0c2c1e684352a3a1f6411b873f225a42bc36a86c320f646d4190891911de0cccb628d68818710bc1e6863301ce3c22057c42f067e1094197842f08520f342128d07018610340578b9d172a13fc10481eb171d08265168c02815f10bc19f86370d9614941dc83290e4e1c8c8428675015d030e19f863301ce2f6c31986cb0a4a0ee43b3868d0e46180426885c908de0b0c32c82830de902be00388e517dd02a6365945d09de10cc6dd90ba809b00240d480a30152013421793f2809b10941b884251a0e013417480c304110136061842b065e0ba4129842b0bba030c1e683c5009a46d4057404d843612a44ef8b9d04e20132174c0c31729094e0618384841313e451688ad180502be5ec95eb145a2e7a054c429014730d417481a9001200ac05193db25da341a051c0092ce602a417481a900120bd41298d07079a049c10481ef015e4eb481380a319d90bd69c08d06815330d400481a905d20bd4054800881ef00ac07b42fba04e34ca17ad2ed024e4ec428e8093218a115411b86ad27921eec3da882905ea109c647959519190bd6015916885d306a400482e9170e57ec17a802b256a08dc98e83d50a82425c21784350fb214c498542f5abf60beca8e8435046e1f643ef873f225a1fe48578c432bf61b54356826d085e0cfc18582f519ce32a419e822a85eb57ec18586ad04da13e417a8c4a861718dc24842fb84da57ec2d2842f079a104c95a82370b4a00aca6984350a821f646f19097225a16b4a36891485eb1a1c372870885db173c81342e9835200245c395fb04da1694494842f067e00ac1e694d3086a54743ec8237225a) (q (ReplayFast.packedGroup 6 0xb5cabd80030066222c77f42d7ab9a3a9a14bc0030066222c0f0424f8a9e12620d6c4ab049d054600181c301c6067c2179645172a0544130837b01c6054400182612cf62e3a0a8c2d7033d038e07181c304ca350c21780032c8a35141dd8c3481c7070c1328b870532351498082e3000610bcb2282f701c605440d684f32abe34141dd8c3282a3000c01996df02a20eec61c4151800600ccb6f8e2481c70bdc1718151035a13cc071955f052d06b66958d130a02557a0a8c2e3000610bcb2280cf27de057461a815103590bde2a384731a590b8e6a1800300664fc48ae82e3238e03f417b95cd1acd0bde0718d4085c7350c001915d2b9a578216fcc1f251a305216bc4f92ac210c2168cf65205235c2152c0cf1de50a76067850509f23e32105c54f04150a66001842f029d0a5e0878d04851f033c640428b800600cc44581f28513033c7344273a51a300a132c0cf1a7508ceb3194d2845b08f41208e94841f559471042079c7655c474441f7836e07da102c12109ad029e0678ed280e3086401a807101b6094410c80a705ba0b6c1d5964083e7033c1da41df85c651820e3c51d25c9067e0678b8c82d335dc6d18c4129c236120abc0d11a11053e0688d068287029c26640cf85be033a08fc6cb0a4a1342026d48929825acc2b1804c819f001c06740f19b8203ac74240ed84b21b541d689af0286029c0b4846701d902ee91282d708ce4e22052c421009a5acc29c80e9045a03c2026c3f9006e0294026947901760b742ce80f0809b03a4026903a8237287c73f82411d1903b61d681292a72431479a953b05a9033e69e81bd00050296952896480ab3b5477282772869013616e88f8801b4d5c005c7df0fae20cc004d00106bd000e55d804d001200340a78b870662108c198842f001a179c001804d00120a543238425014a002c82b80cf00aa341a067c0031a89029614a81a4801710941028425009a002400584350fae400478e919f190d002e212800b014a033c0ab804d001214140cf811b1871033e0528425001610bc00685e70006013400482950c8e509c14688db04ee03b2052c00b014a01340048157001a14149a087d90fde42a41a28eea814b000c217800d0bce013400482950c8e10840ef4055809a5a8c004400b801a179c001804d001210bc14a864705a1000e0038055023e000c2118b8e8007047c02a8341023e0294996811f014a0fdc001800d009a002402a81c3023e071c0f9842f052a179c0058b85047a07ec14584f92742244c4868ad716d1002e0e3811f00aa01340048b7d1786081ca424003801a013400480550386047c0e381f30bce033c00184d5177a25dc5ba4003801a177408f8055009a0024107849f0872000c5b587d70fb607ec00590b283e72ddc6118979177d071e02a81f3023f0bec08f8330827304e43138cbe823f4a8408f804d00120a5400685e710b1047e21181c304960fdc95082332092150408f81c709f20134004800d033e1ce411e8c72838f53a422a90490a8200342798288823f071c08f4233a09215040268009001a10d43ec87d70fb642a480090b10466495c8cf823d18e908ce66c8a5f1d91033e0678b7c840b01340048295247a284c0268c80823f01340048ec5023e33420e3c04d001239dc2c38c8e83871084198411f8052521208dc00d009a002421b87d90fde42a41a24117846e0a74a6180fd22a502960268bcb00ab0034026814f0011010e35c881a801b0cc455d800d1a8d006e14a828d116e09dc797400d884a0bec0268009052a10bc19f828d001a5a8482995f3045e006c45182771cee297c21090b12b923c9200dc04d0012109417d800d2d42010c82995f32742415c62e400d809a002414a8425085e0cfc14682fb00364cb400680a5040a046c02a40a580820294881400d85f6006c021932d085e01340048295084a322cb518c5d001a045c0948824822f10bc0268009052a1094021801b05f64cb419f828d2412322c10280552d463174006828f23d615d408b823320b2070c3bc4117809a00249968c8b040a045c08f88a105322292006c33f0a3a1494325800c838708140e385fd29ba02ac1f781c2838f10bc19f83ed0631045e11b804d001210bc19f8c8b040a0a5445782730c96149445484f908424ad45bb4055a65a48248f58575114641641f68312803710bc0268009052a1094021833f051a0bec00d95f3045e22bc451811b00aa01340048295085e192c85f8272822b1dfc0ca8e410331015613288a106e62db200dc295085e0cfc14683f72c66159ca97801b1336119c907865d0d86182411b8055022a234202ad2b516d9010e021905305f6010cb50804d00120a5411795f3084a10bc19f828d0b8e22bc45188a70c96029402a83f304ee0d6a052cc8b04ee3caa021c2fb00864cb40268009084a10bc1f2833f007a15d414b80a5022e046c61a411785f64cb48f590590aea00f40268009052a1094217833f051a236c32586f70ca60c440e382f6814b10bc19f932d241215d414a828d115e228c32582a502360156643850511521c6c1f6834680871094217833f084201340048295051a010caf9822f115e228c184864b02ce0294af9811b0a1e319a021c421085e0bec1fb85a905f654bc2b383f708420134004842500aa07c414a842f067e0a344688913023618bc64381170085) (ReplayFast.packedGroup 6 0x99400380570006002c99e82330a8204e43198227074e2f341ff85db138a5164504413984ca015c85e80032df2002a02bc0570005046e0678172813b00bc005843525661f6411b8f9d1da10036683800d013a033c2178003002e169404b826d0016033c2178003002e18cca738289005a001c06780032566244c12283ff1ec5037e017809729fa09b204ec0cf085e000c00b800d012e0cfc04e84350fb21ed406f80a7005e09b48ea813a81bf033c217800b086a1f643da873f0006005c04b80a7005e04e413694d3215e4db48ea8541046e18240ed814a814f033c2178152813b003404b80a7013a037c0a890bd02350546067842f0006038e136801681bf0274217829d01c614a40a8802d2172540411b80fd085e14a414e80cf0006005c005833f01be0eb40838199126a40fc1438efa82a310bc19f80cf1d3a34bc75186e5028e1df449a40e3853a038c016828881c7033c2178003002e0ee4005833f2a0203f414180de813b033c2178003002e025c04e80e3027200bc067842f0006005c0058d2f29a610d4a5092b30a821f6411b912d2bf2052e35681439a460cf40fc4139819e10bc00180170616002a04ec143005a04e40a5950101fa42e411b80cf085e000c00b800b067e027477d83ad0daa041ca9c83010cbd052e01680cf085e000c00b800b09de0a141408245256504e600580cf085e000c00b813909f23bca0a1c00b019e10bc0018017067e3a7469784f926ae1f7c3eb87db0ff21f3c3e981391d461b94343881f0e121c3c6e286ad07160474a6e84d908aa525ca81894b01920e240c741398c6e0dba053c0cf085e000c00b800d012e029c13280e304ca046e017884281c742f413640a7801a002ca7d851d057202760678e692832542203ec0cf085e000c00b800701061024a2182b9122a1bc43438f8280ef33c4005405780ae002a02cd33d0295015e99e8b84801b341c0058003019e10bc67880168017351c005800d2c1a099200fc277252205c4150400d8016000c006801f00ae09841f380a700af002cafd8264803f00340058003085e015c068801f084601647fd820680b3399402bc00b2bf6007e0058057003e47e40678e9d09f24cec85c40578842003200fc00b0106033ca3d400d80160034001842f01a2033c0038f371c72581c003916a801b002cafd81f28017002c02b800b000610bc0f996450999002e001800b085e050c06881c302a2025c00f800700b20034683807d027e4e343eb9001013a01dc21183f32b9a046a03bc00703e6573477f400d801a058c78b966510a6274202cc01f0016070c0a1800302a200cc071943300b20a6403e8501027e4e343f087710662108c03b8eeb01920daa03ec0071e02108c792405982a2002ca19801f038609dc02c81631ad209041c8912b28821e3c3c8813721521f7caca84370d5a13bc1028dda80b3007c0e18143001b10bc00180d1001a38b200fc1431a6d002e0a1842f0006034400581571a0e0164b228179271a1f64854817b0396070c07181430016007c0ab8059000610bc0688d07000e59140bc938d0fb242a40bd807d0a9e08f465c8cbd240e04e20bdc003085e59149408c6682f3070c217800302860344005801f02ae341c02c96450412001c0679717041632ea02cc007019e01620abc00b028610bc00180a72c8a31f203ed45518f5016614784251ae5007e0a881432af2000a005c143036e002c14c8501027e49849c6800f00021f643eb87e121521dcc3da90010f9e1dc404e801f02c6016403e823d02ad01f6003817a80b306dc0a18299027e4e343eb9001013a001c04b811a803f0a649c687d7000e05e403e8ed88017002c0db80970286000c0a884bb046e001c00f8501027e49849c6800f00021f643eb87e121521dcc3da90010f9e1dc404e8059023605e40ab817bac5e39da0bccee108463b5208dc0cf247a108c7764059827e02742808097019e18340b187392b5648f200fc003085e050c0a7400b8016108c0a181b703c2007c280813f24c210dc00780010fb21f5c3f090a90ee61ed480087cf0ee2027402c811b045a34cc0abc54f2a9206cc94d8415053612e4244817a82373a246a6854f12fa06d42fb8343067605e202cc143003e06dc28084370fb242a40f085dd02c635340f58e64803f000c0058423028606dc0f0842f01a2083c0018143036e078404b842f01a207dc0018143085e055a005c1c301c6050c0db81e1085e000c0688d070a0210dc00387d90fde42a402c800b0236069c1e095050a5e1b74514801f049e3a347b68d710a9e25f4903424fa3221acc7d8401f9a9a007c6af411b885e000c0688d071f5e3dc4b328f4c80171f5c217800301a2341c003800b00fa3d1202cc42f0006050c0688d07036e04fc0e18501086e1f843b887d90ee642a49308001001e001c071815103c200cc08d824f00b2069ca82817901fa176202cceaf1ee23d342a7910f00b217da127c42f0006034468380070a02002c39c854f1cfd07860f9842303c2140421b8097019e108c09f87d7200248f404e41e1885e000c06880cf1c6e003472541b78386050c15281b7038607820dbc423086a1f643da90271d0a06dc764414381c6054412780030066222c0a1424f82a24c040a880e303860a2c14b82d71a0e093c00380030066222c69342d7800600cc445915d000e))))) (q (q (q (ReplayFast.packedGroup 6 0x39c20783c3114e243caf991bf16b9029e65889a31671026600b905708323cf407380991e91027609396cd22ba005c1179381046e43c4012809d014e457c20c81272d9a415c8ae80e7081e4d5445340a7a2ba4e0411b90571606248c61d409d802e415c20c80e71a9e02740534017a0ae4bb420c801681d3486c20d840328fe2434485848d091621eca258914812b500411a85b90c4901f607b807d01850136029803329820fe40268563038a07247f982f501d101f600180771b2a000c03e812702a600e404a8c3f000608dc0a5815082a7000c642800300fa054406f89a31a510546001915d160d052e4918d52828f000c562407d852a01f20a1c6a914f904ee27d81ac827335dc9808da11a562b1c6d285472062080c466407d800601f49768d5280fb4e0411b90f1004a415c0018f0f00fa3bba08dd1092436100c26594ae81cf415c07340cf819e2e4c6aa9053079a11ac306933d081e03dc31c8847280253fc0838e572c42162451b41078c72211c12d86070cee592435f86da81ef000c6c840cf970e0f3406780df1a12039e8ae9381024e148c20781550889037e0018d52819f4cf412d92ed081e024c06180c58c72056422240c380063442053cd51079a005c6874099813235641e69301002e34bc7318c631c92106c72e40998132342404ed15d21e24e040128039046e58ac59082af1d0d02661e693392602005c68c9273073608dc9fa8ae3048e2b9200bd15d081e005a046d19d17a501f6b158d9680ef000c5c84059abb63ce47a8921b080608c4a404055a60235dc022c4030655005e09390570a464ce435f830e801b29ec2c7400b96120bbc73740038496000c61a40078d0e1b944a54003801a001c03b842f00060cfc85a8f1d001a001c03b90ff0fb21cfc0fa8077000610bc005833f01cd00360538003800600340228017000e059c02a8265005e003421a94d326424acc3ec87df0fae150411b873f0f22400485780fd00b241a403e8277252204d40b5808d054501f60678a2280b3002c217877880ab099402a80592d3a00048464055801a002c829805480b3005c69b405584ca001c00b8097085e002c19f828d00aa09dc0b180f711b6115406292c117a501565c48017802e01541329421000d005e1328055012e09b402a802f0016003412a8295000e068c2f3843529424ba495987d90fae042c35686cb01864004115816b071e0e5c04c945b0f0a0932003cd0700ee0164a548059095e002c067842f0006005c00682550432015c19f900b0d52001c6c08d7b05fa051a02cc059005e002c067842f0006005c00682550432015c19f900b006a025c354826d29a615040ea81e7272a0d1a02cc00b019e10bc0018017001a095410c8057067e402c03e80591f1e3e54354826280b310d43eb82a52002033c2178003002e0034005833f2016095410c80570d52001c029821d013a04c41d681290daa041c138865f2b0648cc8db81351c02016499a409d80160034067842f0006005c12a8219010600d4911802104fe524c42d8cf2800f001c067842f08123dfc9ff8f8280fb033c6bb800b019e10bc0018017001a095410c8057067e402c04b851d084201f203bc00b001a414c5c340598ae63cb202bc63725b5015603b8002801b003413a401f826e375a006c057001a059c067800300aa0274132802f00b242f400f84ad0a2613041ff80de813b015402b800d02ce002c0018265023607b421b87df0fae1e4480080590062027413b8163252250d409b8d690bd2117c9918e088237099402a8059084200c4991831681bf002c217890d10de244a04ec0312646355202cc26500aa046cb4080f680ab015c06f8055013a016200fd0a3248608ec3a2873d0f22400400f405980ae00340b3805501be000c09c805902860ffc289813a828700bc005842f29a64acc2a082370ef10166006805701be015409c8097085e0cfc001805907fe0a342e18e648273001c00596072dda1b541824059805e020c005842f1a5e10d495989290fb208dc062912d0daa51b48bc862a80ab000c006805701be347c02c8139028601541ff800b006659c40188167001610bc28994d30a8249dc29885ca8287002c00180332ce2144c21b87df0f22050c13b81630335050e85e8edc8273016400680df1a3e42f402b81670006144c1a0813907fe04ee005842f059d04e660f816317cd016668f8057001a016421080558016000c0199671000e10d43ef879100a90166006805701be347c02c8097085e0cfc001834107fe0a342e18bc680b342f404b842f067e2f541468d5904ee144c02c411b80ae399206fc00d01be0a242898057019e428c76940df80ae00340b38097085e002c19f80cf00060a240f980df0842046c01996710a260a3491e81390782541429889ee8273033c217800b067e18bc0d240df81be144c04b842f00160cfc0678003023600ccb38843b0fbe1e4491e8ee3286a3b4a08dc167019e2f7408d935117ed037e2898097085e0cfc067828d247a067c02cc1670016000c21780332ce2016406283c12a0a27c202cc51b11a9015e132805701be099402b80310272000c02c800a80af003409c805704ca00bc9868d2a8273099409c80df04ca04e4017800d012e04ec28990b92a0209b411b800b25d21ab436a81428277002c31b86cb0a2610dc16387d88273) (ReplayFast.packedGroup 6 0x80c2a480670cfe1cda048c60d0066024411b810701ca029c61d8c47006300c48af40e58066041c20c8091046e017430680e518de34bc93980a718d902ee05d826504d24ce40b380d904c6099a134d33922e5098e1e182631e522c340668881237e34ea131c263159a0334014827484c7098c13442759102458c2a5940c84d315244638247157e0334440426782ce03641e18ab9019a220469891bf1a4909960b380d9208a347c6a28263957609860668203110a0ad443a424f835a0334014813722c502ee0198091046e5b7c30681b30832029c69d80bb1a5e3ca44048ee8817702ec018962b1a8d02ee73592731ce9029e0198091251e5b7c884841b0806486ca5f80bb024e133c3d584450642190415b965d014d093617f941a84670104119424b8a8223020a1c897028508f65498a950c1a225c3548a7d152d08ce8dc919e800317748b0902f000259b4410422d8c6210042228567044a1324300422b81b209a425b8876844b10044db421da29a0c34861420f9052495a105d19f019a451a034c0690e99081602482a683df268c563411593462cd207cc00b1a81005e31f9109080e089c0c484448017002c00b80f90832030a07cc0f918620454061412d824e51fc222863b2cba255208ac41b1a12343c0408d1481f32e0c0618c310c7e106c08a8445024e03e4062c25b018a024a093d4e90996415202ac63f0066089c02a900e822b106c203840101f2096c0499221024233a46878ab71a2a5ab468e40f99a1e4c047188d051a1a392468a408f8802089c31f94ab00ab01e4028804f22ad006613b8bc6802f002c306801700aa049c0d98523011e5b3420c841b20ae4e0400c80f90c624bb4918964904fe134ca0386790bfe57a4237865b022a41342d190230ba503e682b812708361064b66812d01f207bc1028c33188e1774ac08c3a840b327c6498c69192a0bb464d41ef953e2a8c5589585154d03e69c08237024e023c0128523041609dc07c8041233e1d348588061019206440cc81350716510207cc20b04ee1834093841b025a4e0411b808f0032415c20c96cd0a462ae4107826701f208149d7927f051a1a9c1aa86790db218ec566827703de27ec16c8b30841f08740f78b5715c2083c5a2421d96622cdc56c820fa01a050417f420b824e106c0969381046e415cb668d211da63b7c0f7c5dd06721ab4a03412da0ae148c093933903de0c3c09383b91ce6292a02ac00b00aa01da040d639203d015600b805516ca106c5418419171e2e24231908b233d015629180170c1a18fc1fd844508361004105812d2a6e015410e8b6715022dc45bb8b7b010212ac1e3820e843b2a0c5ca8b8100fe2e3425583c5171e2e64107c5dd0b5d0156a9b811d02920154187412d8c1a005c291863f04162d940968a8684170eb409490e90efe03bc06e82db05260892096c5230c7e11141fd8401025a106c5c28029171a082c1078b8f201a1f043da8b81023a5324a6e93050da2115423783d72d6a1504abf420f8836148c5d094dd260a1b44237844f04fd082e5ca8b8f0956050423b900d109e1f143ff84e70dc62e741dc8a66825b2e6420d85230bba2e14096820b048e2e3481383390f661ab43df94dd173e40345d0420b9ad22fbc7248bec825b17745c683c5204e3c1c3d94003800604b200ac0030029080600182008413000c2a242078006547a0fcc00320d907de001947283eb000c6b241f380062a3a0f6c0031f9907ae0018b4a83c3000c7ea41db8006365a0e5c003181907260018b328387000c7bd41b780063e220dac0031c8506ce0018d3e835b000c6ec41a78006380a0d2c0031bcd067e0018eee8337000c786417f80063c3a0bdc0031e2905e60018d8282e7000c752417180063e920b5c0031e85058e0018b1882b3000c74c415780063a020aac00315e105460018eb28297000c694413980062fca083c003187d039e0018cc2817f000c63840b980062aa2046c003198901f60018c9680ab086c1dc863d14960b0c41680dc802f457400b84072d16148c20c841b00aa18345b88b771c1e2dfa02ac4070a46111431f841b08325a2c8ae860d00aa30246008bdf0dca13ec13b89f528d2292202ac07d080e148c22286310c7e106c20c968b22ba183402a8221006a53448869685017e19c405c8129280e41ec046891881730c3c08e817f05f202e202ac52308360154073812909a6501c22a947f0272041c23b8e49147613ec61541398c1a41ec5fe940b17ed039e02a826f01ce2e547248b98820f30842268be481cf2ff45fb86ab09f6275a03ec4070a461114318863f08361064b45921b297e5254a3f85c52cba01e479a915d00aa01cc13789d512fa290202ac60d177e29345e2847709f625aa00bc0030731002e00b8d13002e01f402a8b931b3e10640058d85019f05446aa400ba602002c20786bf0272096c083863929fe1812005d30123de36140058da080ab005c6cf807d01ce4fd420c8017029601540678d8482a70a3446940cf846e005c0678151a88e321a067c0171e72033c9398f5480ab10646c2933d27ea08dc02e805524e6556a0a5c60d08325024074d4bf0806500448840e79726005e00b8d06814f1bb41ef409d9a1e511c6844099a436132c074401780fa2e1c09396cd22ba005c1179057013a34bc04c80a70832049cb66905722ba)) (q (ReplayFast.packedGroup 6 0x343c68c804904925b9a055d29f015636bc0bf8d8919fa100c20d83c70d7e369c09d8db2815704a41d6929f006e00142918403297e486c20d80a721d206543bf91a90a82053417083811e6a02ac1b091cd046e00fc069c0d31b161dec6d440d3854e34f2002c0d30492076a001c075095e002c0018ce90186001420c80f1020b09b472340f1823e0414078411f9c7a538471f40f1848a09f468640e5abf63432002c0c30c1a100ca5f921b0832106ca00947f1a2e343c91c8d1480071834001852308320394078841b0c72046c002810784da35ea002c639000a041c6b44005848a0014b7494e1039d0016a498cf31ae600146bc411b8d960ee408f905b23ea1c9c161867d0325041ead88d710d0e13ec53640f181e20406afd8d7a81e357ec6b0824501d735cc0468d7c81cb1064291860d080652fc90d841b017e1afca21844528fe133c4aa8639030e029c3d582e10dda0c0c6d98dad0ef6363a001c0e502fe07d4122800304fa067a073c1b700ca07b2072c1f50c1a06f40bf800302f2091401691fb2835034e0ed80c582f202362a4820480eb12bc0058d0500ea0314084814b0a460a1404680a7806e100c8c6407580ea0eb4094814b0a460a14874819501a6023604680a681a710646978403083626a41708d270ef634b2062c11d0296148c05f9407260a53240468679014e11bc31c80bb8cb65ad42be957e80eb34bc03a814b083202ec05fc523080652fc22286bf280e058432b927c80eb34bc0a5841900ea02ee20d8d25078a01fc6758d271a5a40340a084ab08ee1f143e1824d0f461ffc30984e6814f57ec74f408d80ca349203ecec1283501d620c85231a5e183401b8403297e486c20d84450d7e510c23284cf08fa18e44aa87ab030e1bb48c6830305c23b2c3bd8eb0809b107419f402ba21204ac203841b0832059c9e3921b024e51fc222863b0b8254141e08a1c801f03e45c38001001e013401581b304d201d455d80cd00be01a66a782c90836355a015c00f0366059c06c806900ea00ac55d4075957234841198d2480570334015805f805201040fd805e805733bc0158d4e80d3059c20c841b2672057403480cd09c621ca034cab5157e2b0c0758ac8809f03340a3404d82ce06cc06c840129d200ec4608419083604b2007c00102ce183400781b30832101c88493f527de015420d812b046e01343188445051a148484d95051a6e09dc467404d82ce0574026804f00d201d4709889480eb04dc44a406980d235a409f815f03d212ac6e1406984ee4aa48958d272a8e1e3a027c27702ce05740699441113a18ec89f404d9a9a353c0268bc11aae39246a8404d81e239fa007c1670c1a10149e394e90366106488493f508360154093812b28fe111431d85c12a0a0d7450e4001801e30d400a804d2602000477a8edd04662c3200fc391026e040400f4001809a0054980803900d204849ce9247046e013c69b823300022b32034d301009e01a41198aba80d333bc015c167026e2af401581b122c5013e6a7820b1581013600a9433260206cc9fa9053083208dc0268d59009e3c0a026c04d288e3bb40008d8a809b353c6a892731ab5007e0ba9290802b005400f817f083232cc13b804d233e1d443c8806928663dbc447912b1f7501a6a19888f009f36bc9548d6a809b50cc5968b43111e4aa45ae401f802a183400f829504ee013420c944704162c12026d05300470a3432388da803f4c0469b401582ce1834980804d002a32cc13b801f27de106c4e6815d051a224a00fd43303ea05c444792a903d900563068167009a005405c804d014d0056a1993011a9a059c01c80df22124fd49f78403243652fc0e684cf038a06fc03a8079009e23e47fb82db0639003e046800f191600541178c67186e07f40b380d910ea033454c4015988a005408393f5083208dc6338c37187a007c2a58c80803f16240fe85b11032205c3b987bf230e592c61d40159916007c00a841900462a843ba8c828047007c05f8a9f18d2106406695f318de019c8e5950c803f311400f802303fa041c20c841b297e150461e81e31885008e03e910927de106420d80fd18a2325470f8c9a803f02fc88493ef0832106c07e8c4d18de387c63a400f811a003c69b8abb019a57cc034919e801f023405d800f27ea4fbc20c82371a8a029469b8277288e07f400f92aa801f008c0bf80332ce207d406f8277029607f411c943528521e3c00787732026067a05dc08d2af1008e01180150832031405280bb288e268c58240bb814a02ec6a84015845e183400a828d040e228a062cd2f018a4b6469740c5963e3d248d1841b1eb102ee3ba8afe814b3484048d4471a4d008e42c811b10b202440bf803b02ce183401181212cee119405d805307f20294a6040bb81be02e6a238178804700ec0b3860d0172014c1fc94c12912008c052d081014902e601d967103ea02e413b81fd0472511c9558137034d02e60b5944903490246048811b02950246697929f0122029e04c91088123055ca238172811b023461a933d23de02449f180c481234cf412d814b028e00a4127812121b603d409a9184811b02ec0488c33011a0f0c63b933902ce036405380cd27c62562053cab105962a9c1238030811b30cc048808d08322a640668c3d05563112046cc33012202e4066808d00765b7c0fa824701ce) (q (ReplayFast.packedGroup 6 0x64c08dc725070e1c9a070c04900fe2d740708b54820338547f58fe9094a4b3a04ac11d012903862ee9176812b046c0808d45012a18e420c811f01c21dd469e40e18c72106c20c80e1158602ec5688ac909de1b9424f811081c318e420d811f005a183429383b9001a0b0c02b8271046e0384561411f9a5e349ca0d87c10f921cfc3a9883d046e2ae40138eab2031025620c80950836048c08f8d2f1a6a34c434386b1128651b44a241238c1a149c1dc800d05860b1413882370246049c2c28aca824f00b40708d8b0bba152495c8ac281c3506c12687c1026a1cfc07041239a5e34c477e8d26812b190420d8095023f047c6c48db3159604146d3411f8246049a04ac11f1a4e34bc3068589012a244208fc443023d049e4c38d8a8247506c2c487c10f8e1f2485487310e76155c568807511fe2b3208fc60d1a5e38cc6978d350d0e141c08f85b91259047e535859b0b42196c32982e501de12043d841018c1a040420c841b0806486c01b86390d7e510c2bd947f231a0e9430686ed023e048c19b8d8e824711dc51f411f8c1a1bb419b8dac8237046c08ec63f0802244a08dc4191a56046c6cf87751dfd046e584860d0202106420d8403247e486c01b86390d7e510c118857b28fe463437683a5023604741148a2e823b3f8c91c8fb082370cdc7ef4111a83611dc44141098d0e0422031c06306d90426820836c820b127c42740a7878e029a080c4190806486c01b934b0d7e01ec807863f044e20e41e740a78d622642031c3b71349018639e80a70385010e01680ad0e7a01243a1902b0e8242c43df9001048a04444b093252786018c8ad806104f209ec23a8479091a16340ff9263098e1d54251804281e301248e8826c81db01fc1e39297283502dea27929a80eb1a1c2d9407388b21184174400b9a5e2ba4a238aee800712bc005807300ea06cc001872915722b0455e82770476489c058c419158500269df87450e7a20cc0044003836601d40398003095e002c05882cd1a42467c3a6841b08321f0c696948d1a4d02c63068ab9156e2af4016852302da2b343188567044a180420d846508321b2c83d8ac908fa2b0cab68ad08013002420d8ac880eb01cc00185a5095e002c0d980752dba4cec2d2852307f6106c1368ac11af235cc05b9035291a33cc06487c9023a1d4c945819080eb18fc2008d070a461112039c003095e002c076814f1a0e101c03a8523083611143188073267603c4080823b020a558c9b680b11b1504160b68d7c820335446ab8d5b1c92353a078cd2102da34c2039c4070a461114318841b2d1601d4a5f921b0a8217142e0947f00f23cd407881010476230c039826e820301d46a88d5f1aae356c039847709f6092413789e281e334844158d3081db000c30681b3014b089c203863f083201e4222821d0a4655d2001c003014a03b469792d91ab103b60528003095e002c076802701d634da076cab92d1e2af2073c0e7004e03ac69089871ab503aeaf9870081cf2ae45668abd0a9220aa072cae902da2be206ac207219102960018d1f014a35140d98d070c721834291841b0832046c05d87751b0e02cc6c740bb8c1a2b240598ad0814b000c68f84af001602940bf8acb1b5e237c39e84190f7e3624a4693a8814b12bc00580a501761dd44c380c58832362a05dc0a5159a10641248549040a2b0a052c98703b5023639f88de8037148c31c8a74800712bc0058003011a006c0528e2f095e002c711922d1c4d029603a80a51ab208ec6c480abaac635ea053c7bf283502960529447245a35ca052cd5100924744769401b895e002c001808d1a0e183406885230806111400d81290149006e068921b00ea106ca3f84030a461114a5f80371da2029c05580d1297e15041378ed10c1a006c6ac40a79da2034490d8075083651fca5f84030a46111401b80a7015717ec31a90991185029e76880d1080601d430694bf2802150413789d91da218346a8801b9056006a052cdfb280d023669780a51a0a01d620c80d0800701d4001808d014e02ac36a82590176030c31c85ed2a4102ee12c94d50daa048c1d681490212501ca9c884b0d02094c16e82d48157029c257800b078602ac25780e5001502ae091860d075a05240e380ab01ce148c20c9407217e57ec7bf848320f63e84ab68f9681570eb4091860d2bf6067c2918419280e4c140ca90bf0da651b4370846f0cb6166c4e0843f1395029e07684af0016341c94f80370c1a042485f80a72132190c0bf83ad038e183408486f30156092406240ab8cd60782046c00300ea12bc005808d015602ec08280d508323434a708d0e81ab07d40fc96e9036902ee0d9811d0a4618e4a03930529921b4405d846e815712bc00580e50c1a02acafd819e815704742919407260a19e4237844f2d6a507cb34908507721904525944b0e4902360018075095e002c04680ab1a2e02ac30680c3017f00dc20194bf2436106420d86392802111429094970996294411182110342173447c91af15f902ae08e80bf036502360558d1701564a7c6858d191a1e091404640aba53e047405f800502fd000e03a84af0016000c05580eb1a0e096436a83ad025254e41b291b70646063c06a906b2bf103ae257800b020257ec0758419033d03ae0d580ea815702ac076c6d504b203b406186390c0d02ae94f80ab1a2e) (ReplayFast.packedGroup 6 0x1ecc8c980a2804300445c381b30042525420d841900da596c69b805b1b4e02046c4406d8c1a0a3403680631a6d01b620185c31a6d018ea4a841900b6018c013816d1b5d018e02d8ac301022d5202dd4471586009ca1c403d9ea6033c7a2402183662e1c008802104aa18e49374021a92a183402d841b013601b4056803d095e10641188021227a0f742a084550af651fc376806f00c501b6a4b903926ed008602d841b0c1a106404d8d4b00420f6421e8507123624c42438495124a511443f4021a92a016c20d860d083202b404d8d4b007a12bc11893770af651fc376806d02b602d42758443145e0eb41d283b3030a063483880d305ce4adc01080c6816b141c30680a9125a24d430a866080db1834257857b0dda352c128806d0dba110c5178185031641c4159837701e62232036c4af04a21b746a5850700d9026ea4a84190a4e0ee4320809b26ee02dc82c8673023d026ea4a8577013502b601e84af0c1a525420c8231080652fc90d965b20121afc2bb90390af6427437686d7015902ce0808fb8815b1afc10c80ad08821e22056c6bf0606352a031c0632922038204dc527016501be48889151216246424786152191016e04d841b00b635042ba85770c1a525420c803d0a4602cc84c80ad017601bc1d680b50f62061c26940b588fa507c26840ad807a525430685770a4602cc84c8419017a50042ba83d928fe255407780a9015a02d415d83b3030e060446189df20ca03d49b98d392a620ac205ac217037602d2056c541015902f60248041158502ee83d84d081670ee4320811d094e071416140a9905a02a202dc60d0136350402d819d0c1a525420c937728fe44f4291917d08ca037421f80cb292e02cc93780e703e2085c05482c12b3202ec01388c30dfa4dcc80c8d8e816718340f381b91396369c0598db280b74ddc20c803d0a4645f423280dd01a6035c0888217041a0acc05a81970332030405e805a8223075c1699071043d035e15a82b703ae477cad980d6816f525401e85270772190405b87250e4e044412a82510289044608d87250e4e0b0c352823505e1039e0e99071058903761d6914b2196537c87440d7a3be0b4c838829e81970ee40f3819d22fa0bc4360872720b2259c06582c281a707548f881d8816b02d406e40b78a4e0ee4320811b094d026ea4a803d0832106c20194bf2cb64024028803f0a82086403c9685015a074420b813104e202dc6d4809b1b5d02de6a28efd1a7902b611b80d31a89026e3bd8d8a81233c1406b877b1e5101ee1e2807f0bba02da021c4030c721114a29852c8023341c001c1b30006010c00880eb00f6039c5c380910136117413b860d0251026e69292430e7a400480f84191ae50246048823b0136268cab180ad0476558cb458111083208ecab181dd1f61044620c8fa881370244016827702da3e44318809b1f1a1834b458f950dca0ab2048cebf01021064753407b822201ec0888b87022a024411d968f2a0e35ea094c46b02a5024608a8d2508ba02441fe9516822b0454695823b245a558c20c8faa822b3e3cb478e9a82232e1c6a78ed9083200bc8ca87b30f7e03b41df8ed481db3d64a0d8f46815b106459f409b822a3a6a03dcb8700f6026c4d1922d1619026e11d82772d1e161459c40118366000c0758b87015a039c13b809b1a3e08ec0768111093e13c492185850e7a1d0c008902b159a08943188455243e570a088c09b03dd03b611d82770b0a2c2a04dc419297e48fc2a0882b0136490c39e9001203e362a073c0431a6d02b60d98b8701ce02b203dc07b15cd002e03d800a81cf106404892432d1e1cf4800901f1b1102460488d2e815b000c0d9804301d62e1c76c8129045e02b41fa8d2115fe3b7410188a6815b039c096849f09e203b476a84f108ee02b4a0d948d163d02b624f87c10f8a1cfc3ff80ad09c2353437186e51abe149c31a86cd2c2903b66978ae91cfe03b4088941b0c2651ba096cb1d1e8e3a143ba8f5881cf2994073849f025a04ec7a589871e9104ee03f900d22ee1f242ee873b1ebe155c590412d9a5e3a1c9678e7e81cf039c7ac41299db2106420194bf243600dc9a581c10cfa048c3488d5f0a0e04a43728ed5093e044476e41299e8e294c7ac41238c6a2132075c41b0365039657480e515f20094125882a812b2ba4072800b15f200941fa82bc80f7009c07540438366000c5c380950246169420d812904da1834096841900f604ec7798b031dda13c424f802d0086523481a884f279a1f040649527277504ee74e8aed1d2e127c2788027109e4f3481a8ea3026a0324293919a80f7106431f840728d65a2ca73822700f600742358445031206340c1883b288a465c07a85ff08a651a4a588564825b04b403f933b1a4a35e4560813b1ae635f41fd96590a4e360209dc75b0bba35f2096c63f080e51acb45822700f6007499d8445046e06240c184ef01ea39ec04587450e8620a4815812d093e130c6be86b11b0104b63f38f988253048c2d2812784da35da091d33b0836049c09181291a7603c4136845d0c72152c8ba87bd220202b4095849f09e21fcc356860704b234e2095c4191b0d04a669784191a4a117484787b30f7e506c69341278c1a10646958ef102d209b2091d5fb1a4a35ec4c38d7c812b2e1c0d980030129018e5a28b4700c62d0208fc2c3023b)))) (q (q (ReplayFast.packedGroup 6 0x1834010923d08322b044b0874d0f8652346b940658c1a095431c953700361ddc7c781431f2901060b3809701f2020c07a401baa6e006a01ac00d02ce025c07c80830006005c02d8021007e183420c80350082097c9178d4f04ee0a3446c8eed0b123bd202dd68b080e18c42b48221221a261480b86008083025c006816701f2020c0108003002e00fc20c8d4f096235cca2380aa807f183401cc2550c7208649f284b5057e0ecc1d280338432095401a80d32445005e0b3809701f2004e04180e0801b351c00b800d012e059c009808301f211740d983c500fe1774019849f251251f403d879f01fa1ecc3e096cd2326403420c8aee8067005c04b81670026020c07c800d01d600cc01c96cd2602509c8c180fd1ad22c2c07395a31bd100ce00b800d012e059c009808301f2117407580332b46113457a403381d63b6c00680eb0bba004c04b8167010603e40198119012608dc12b8d690d760ce4696403388ba34b4af6807a802f003404b81670026020c07c81b301d600cc884964313ba03f400b8da929461fb43df900d0189005e88480fd08ba0f1403f85dd251235a4af680e68027004c00681b301d6005c01f8041005e106402d83bf1b15016e7ad80a31f6901060098b98807f005c0d98013007e356c04080c4807f025c0b380f9036600340758f5b1fb6148c20c8fb50bd6407a00bc013001a57ec5cc4013801a0f14075807f0bba004c00b806d007e00bc020947d0e7a1ecc9df919315790106017816d1db500fe0068013002e01b422e85dd078a06cc075807f007e127c278947d0f364bac3d988330d5a1ac435d928d23262a5c5458a951512149c31d83b12c76214201fca932b462f9200bc013001a17740b3809700060f140d9807f00ca03e422e80170c7e086c25a803f09e251f44c887b30d76464c057403f801a01940758b94802f025c0b3800d00ca03e425780130bba000c0d980eb00fe183402d849f183e0b7c2a387bb10520db42f78c250d7600fc6b44013801a06cc0758017010e004c20383cd095e084a009c4af0bba0f1403f84190026127ca3e87a30f661f0c946900d1806026c7a440138082004a043c01700db003404b816701f2026c69b40418136025c3068fb301da1f043da9600802f00342ee8167012e000c1e281b301d601fc30694e500ca042407c84af0026127ca3e87a30f661f0c80682728027300460f833505bd00360098d7d002606cc00b80eb001a10645668da91ab6467c3a687c3291a362a006c013018e06cc18a8d6d0076460c82a809702ce020c07c84af2602003420088c129d2520c35f92250af6062c36e83211b6e1ad45058a15064e2892006c0c703664c04009803b2306025c0b3808301f2005c075860d083200345668f051b6e04146d44013818e06cc00b80130832025c0b3808301f2177403f8ac101e61d6c6b94013812e059c063808301f206cc075803b062a4154822918301fa08dc0208401118253a42a084552d12177403f8111251246b400987f50fda20a43ae88ff0fc6340a020c1b3018e411411b905501fa00ec8c18315012e059c04180f90bba005c075807f083201b404880870eb601044918f02808301046a640879ad20104043919e812354b40678b17259e2c7a036c60d0366031c04b8167010603e420c9045046e415407e803b23060c542ee801701d601fc980806d001a02443ad80cb1e0502466b480b30a0e23fc413902b055233ea006c5270772190400682c301520b840f280ef02c901b6586952d259e2b0a01fc2510a4e01b200bc0c7014e02446be81b32d16005cb21809702ce020c07c8757007e02f42788d5b04ee33fc04f8db6817b03ac6d44091814e031c6be81b308324fd48ae80eb297e1d5c201934b038a01440d1809100f1029e0d980c727ea08dc88480fd00662774b21809702ce020c07c915d01d601fc2ee81012d16106400b8115017a13c40538d73093e177403f83c7291e4c1c3f682d0817b01fc7be8df9017a35a208ac5dd297e486c2a08455022246b410787f4822335a435d85f5104e40ac26384c50a0e129470a4101812e059c063808301f206cc9fa9109006627748ae80eb0c1a10640888115247a040208ac5dd046e03f40d980eb0c1a52fc90d8403269615042bb81c508aa15ec88681890d2e1b7c03c8445030e19142f887211042209c37187bf0fa240ac42891ad01d904462ee93f5046e442407e9301008a3bcc24f84f102221aec26187f5105217ca053c5dd095e3cdc51180a71abd042610c94e5006a5a2c203810882233d8c9678f668213403c808863f20fd04066b98efd1af503d601080f381d63bca073c07f0bba1aec10a40e38a9e4a6c12395b481c300840cf40ddabe6228a06bc1c923de058a069c1e50525033e13b80cf165a3bf459340cf80fe59ac41087bf019e129456d941b15bd033e8c48ac28083010403f85dd0d7617cc41087bf1aa205bca0d8dea8197010404b8167010603e40658549040604246a540cb8bba06bc04b8167010603e403f8d231cd605bc6df4073805e0f1413b807f233e50e43a587510f6a20cc1ea8073211d031e0b380970183008469d40bd809205ba05dc1db0296091c09240b7ac062b3205ac035052102b60268558814709ac8ca409b805e05b2037c5a501c501b632084a70c5a0834054405b88ba0f149af87590a8e) (ReplayFast.packedGroup 6 0x2764a29807502f500660a58007040200640bc80070006506c3e0873f0062096436a94d507b21822018c1f503f24e0a00cc179005251240d64005800a001cafd8d7d130e3492002c0050832001400380030c1a00645738987161d00662d28037297e486c20d91a728fe14ec00c944b0042088c47c402188061694453935d01d1006620180370b4a01e452789550882244a002c5a5000e006494f8005000d006e20185a50c1a03a404c85891326221a002c005029500660f5898702a9001e5c393010036001c01480cd00ba000c00c86392281006601880070052008400c4031970e47bc00d40298006341a00dc00700ba000c5c3801b260203640149603006212bc53f846b10f900c604b800f1f2211aca6d887c8053001c00d802900624d8c69d4031970e4c0401c40298bba000c5c3801b012e03e40149301000634346858d0508ba095c03d96d9012500a698086bb1a1a341422e80e280434d8c0cf401b970e001c02e80030366036400d960300624c0420c8d311b5e1dd46c5401ba08a095c11b905501fa001c2ee802124d200a4284801b0802453c20d8d688037000c02e80d9208a095c980801b1a460984774401b8036347a014c00700420334001805d01b24c0404b800f005200c6200887a8053106478c8e6f05de3bfa010d04504ae001c001809701f2342c2ee9045046e415407e803b26021aec010863f08022304a7484450a8211542778e1c8043000c20c80211a2e0bbc71440218006386200dc6bb021e1424014924f0e6e1fbc70d8889098d004e442887b088621fa006c379105a00ca003c01b000618340038013170e003455d4007800e004c5c38039157610644f3933d27ea442411b80fd004200c46a34021807e142469180211a6100fe0018e111a2e117400183d10f761ecc41487bf24ae506c7274039812e003c6a04013800e004c0a34021a37e1e9a009c077267a006422e802100265c540fa810f0175004e0ed850908ba177400981ac8043000c0614019812e003c07b4013820604dcac99558800f006c00981b31576001c69d400d8832003200bc2c3105a077c06d4007895e000c3068007170d004e0018097170e003c07b8ac70c1a001c778400d880e0152003c419267a023c02240038006001c00c845d002e00bc0098167012e020c01084af0c1a11ac00683bf051a106446982771aa100360b38097002e020c0108007095e11ac00c845d002603ac306805102a5000e00c800d002e004c0b380970106000c0d185e701a2010200cc167012e005c04180c0802700340b38097002e020c00182550042001c25780eb0c1a11ac009805d036618e4a9b8777112e006422e891e8033005c0b38097010600840758d7929ee3602009c60d001a005c0b380970106000c00980391575004e075800d000e005c0b380970106008400184af08d6066c2788013028e117412a84af0432015c089401382ce025c0098017800e059c04b800d007e414c0108019002e2f1cad18b8c807f006400b8007007e34dcad18d3a807f183400b8097001a06cc0b38011051a006402e800701d65a4401d8419045e460c01f8d57093e13c46778d5102824f3201fc27701b90066006803f20a603ac5ca800709e212bc0b38097004211ac72981b3002e1834146801913e610f44fc403f807e2aec3068017012e00340d9816700220a3400384f12c9212bc884841901fa014c235805b04ee34ec22e94a313f21fb4293818b0f7e352c4f6900d0df5016e0038d4f29461fb43df900d1da9014e006860d27ea442400384af01d648fca5f921b080617ec2ff857b295e048cad886ed031628bc6a5403f81d62b243068017012e0a340068167002206cc0758007095e106401f846b1af2117476d827700a6101c4f940539ce23c047058f20807f18349fa9109247e52fc90d84030bf617fc2bd94af024656c40c586ed145e3c9a00bc01700374c045c34017801a06cc00b800701d6059c04b8011248a47bc07e81190832006c8c987b92056528c6a1401b9af235cc8438cf2802f003407580970c1a005c31c801b079a00fc98082552a6e00e43bb823c807f001c00d800d002e03ac0b3809700224cf42b8802508322c2c1df8ac28037005c0068167012e006c9808021007e2a3200dc00d02ce025c008933d2261005e00384af001a03ac0b380970c1a005c1e6845d0036000c0e581f304aa13c410c900b00ae082405a852908d6298200dd33d028d005e0068167012e005c0108138802f0a5499e80d6800f001c04b816701f2005c0418003034600342f38073003634da003c007157501060a3807301bd006e0068167012e03e40418003000e00840d9801b1a81001e00380410832014c0408d3c80a700340b3809701f2020c001860d000e34dc04b80388083001c020800d02ce025c07c80830006016c07584191aae3c04a238da680a309dc76d4041801a059c04b80f90106000c01f8006806b01441494007806a03440b3809701f2020c001860d0042005c037800d04aa086402b80b501d60104029911704da0194035818d057651a4003817a80d7034412a821900ae183403584fb0dca1a1c539946913fd01ae06882550432015c0bd406581a2086412a827105760e9403540418c1a10b201ac0eb0335005e00b803502ce025c07c80830006008400680eb008201940b380970106)) (q (ReplayFast.packedGroup 6 0x2e003809b0031002620c80fe800f34ec002860d012e0024041803b0366001ca45800b0832100cb2d801b051a106c2e1801100b23542008c0051aa213dc6ab400b801200eca458015002d001e0d980090006025c008800b0012100c002802b0006106c0034015801a2b2ca2380b08023003455d400b8002486ca5f867d080644249fa803b008a15ec236825d037e0714227812f00f2106c47c82db142e0c7c07d40098022106c004801100061834013800b0832009400e400b8c1a000c0088009004e002cb2d8419002a007ca238d44803f09dc6938d891b0e08ec2254015802210640028022801718340018005002200240138419005a007c27e813f257600543a5874f00421cfc3b7847f2486002c2ba90dd252a358a016c00d000a2c7494a8b16804f18c420082250ace1064300822d088a194c296871505e500965e6944717a900265c3801100320024a5f85411056351a003c00712250026004841b002100260028003003200440068025170e018c0048094804b0014001801900220034a4a8b8701ca00260168009016e08aa011cd57252a354200cc0051a6d005e00680051579004600280030c1a025c00c82770022008c00b81bd0049005e04b860d002d008e306923f002f036402780168023001400c860d012e09dc0088022804b02e40bf4011800a003400c814704ee025c001860d080a40140084021801a2cfca238b4e803f00345aa9447168100560868509027e4aec3fb80150e9e1dbc93a4015827e0bac95d4013905e20d4419873f0f264ca4956808880230a3425b83a2801b00a400680050466037c0068233079a0014034400d8006004c686801303660014001800d00760044a4580148023004c0d9800500060044a4a80158832027468b40118022004c0018d0500be25e4b014011800600140098e22801b06cc009800d000a000c04b8011174e525413b8baf280610645d54013819a00540138021233e1d343a790b10ede493c01280130062491c0198d77286604846b0801f19e500ce0669651284a3584ab58cf2802700848cf87510f2209dc01380150062004c6be8d77286644ac6b04013802606ca018c021019a017c00a8e68804300540028d4e802b06cc00a80212d2200cc00a802120a600140d9801500425a44006801b00263d4c741877508323d12010c01503660034010820b233e1d34858924f004a522c5cb40158366009c0189495002a00ce1058d44802b025ca4a8015000a004c20c803c8027033402e8003002500c6013803b019a06cc006801b0062082c8cf805f0e961d343a78d2f215242c43b788c100ce1504737811724ae39d2018c0cd00ba00140018ed90027142406c8012804f00345c34021801a00760028bc68037025c257800e8033001406f400d8006006400d800d1a19006e00c8005012e009c30680cd249e5b0c8648735247a432413b805d0006006c3df841b000a1064076401b8802497200cc0030186001404b80cd01a9005e1468878801b020c04b8011004e001400194951c5e50e469b40078c7614b448684fd0a2a14247ef4005800a003455d40058006001c014800d019a001400b85a5004e00640504017819a009c04b826d033e5b0c20d8ef2800b00a40668007004e001492787350f7e543401396c30366106c0954005800a3514a4a81b2800b005c0038005005203340138019ad86006a00bc007000a00a40668017004e052c0bf87752d8605e4210819a802f025c00385a504da34ec0028029000e000c00c801d0366005c4c08d46802f106c1168016803b350401480050eca001a00cc029000a033400380190036527c3a5808d1a3d006e20d8d42803307dc8604017a79649a46d4400d80ba001400180970c1a06cc00b80190036086412a8639057e0b1400681df074200d4038401b8d42001a00cc0170366539410c860d292a52fc201965b0aee01e44b380211b5d005e30680070366012ca728219292a52fc201857700f2259c0108d44800b06cc002801b1576001c0148003012e183401b810d0a1200c400c863f044e101c03c80c9003a00b497b87430ede05f41c58016803b00dc0018007005200c400c8407044e01e4064863f088a1424086801d0066106420d80ad046e50ec3a1876f02ee04fc7384033800e025c1368e9e803b101c1138079019218fc00e80070052000c2ee8761006500c6306921b006211543fb93a8806f001c0018097024e18340188f1880671424086808326764bdc3a1876f02ee04d41a58cea8063089c8c5808e803718340d9801b014a2aea00dc0051a8900660038097020d001600284190365001600c80050836347c0038097003603c469e401b9dda5bdc0144005803200140198029000e0544086801a800b001400c8031006705e402491d1033d00c601881f50daa0964003815902e644b43e0941a8063001c014810b003600b412296e900c2022a00dc00702b205cc03e90ae8033006420c8019000a001c0148003003600c49b38ae7005a021403e8b048063020c201841b008654cca59401b8032001455d85a5000e000c04b860d017e006a00cc005003218340de814680331694014800300320364027841110f500660038201003205e4003802928361f0439f92f701ed006600382010b4a18340a58019219e50040bc800700061624a0d87c10f8e1cfc398803104b2) (q (ReplayFast.packedGroup 3 0x351c00c8277000e0014001860d012e00240418011095e000400785a52866004c00a81f527de106c146815d1ad204fc4494015800e00640048097002212bc00085a500260034041958f001d004e2ee827707220904954912b28821e3c3c6813f027a42a480087d10be6554c92b901d299a21442a180470dd220442c940119a82001c00c8277079a002e002860d012e11740944009800e00642ee8277001212bc5c3802f22ca20ac121837d0352438cab180130e8a1534a6688510f224f7c34d94d9107d002600380190c1a025c0058b8701ee00bc12195630011002e00383cd08d6142422e800b00ee246c48f84431211) (ReplayFast.packedGroup 2 0x1b3083e30d40268d490052025c0008003000e020c0028010800f00640038b87026633b400c8003170e001c13b8001001a06cc55d8d41001234e4ac484ef0a4214646a58d43257602043a8874f1a7a20cc3ff83fd0c3900260d9823f2ac65752002d053001d000e00c8277000e0f34257800a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35122 : (runProg 6 (evenMask 217) (s35122,get4 s35122 0) p35122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h56 h72 h74 h85 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have good : Claims4 f s35122 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1004,(R Z5582 u56 56),Z1004,Z1004⟩,⟨Z1856,Z7004,Z1856,Z1856⟩,⟨(R (R Z2800 u102 102) u117 117),Z7361,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4745 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1181,Z6713,Z1181,Z1181⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7097 u21 21) u85 85),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u121 Z2982 121),Z7504,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z674,(R (R (R Z4855 u8 8) u56 56) u72 72),Z674,Z674⟩,⟨(R u91 Z1424 91),(R (R Z6807 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2444,(R (R Z7186 u10 10) u74 74),Z2444,Z2444⟩,⟨Z3274,(R (R Z7600 u21 21) u85 85),Z3274,Z3274⟩⟩,⟨⟨Z809,Z5141,Z809,Z809⟩,⟨(R u91 Z1591 91),(R (R Z6901 u10 10) u74 74),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2593,(R (R Z7256 u10 10) u74 74),Z2593,Z2593⟩,⟨Z3527,Z7739,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3810,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1031,(R (R Z5713 u36 36) u56 56),Z1031,Z1031⟩,⟨(R u103 (R u101 Z1995 101) 103),Z7028,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨Z2886,Z7409,Z2886,Z2886⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4784 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6735 u21 21) u85 85),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z2281 37),Z7116,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3112 57),Z7529,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z706,(R (R Z4873 u8 8) u72 72),Z706,Z706⟩,⟨(R (R Z1498 u85 85) u89 89),Z6826,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2475,(R (R Z7203 u10 10) u74 74),Z2475,Z2475⟩,⟨Z3313,(R (R Z7623 u21 21) u85 85),Z3313,Z3313⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R Z5189 u56 56),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1634,Z6927,Z1634,Z1634⟩,⟨(R Z2645 u123 123),(R (R Z7280 u10 10) u74 74),(R Z2645 u123 123),(R Z2645 u123 123)⟩,⟨Z3579,Z7765,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3841,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1110,(R Z5765 u36 36),Z1110,Z1110⟩,⟨(R u103 Z2045 103),(R (R Z7047 u10 10) u74 74),(R u103 Z2045 103),(R u103 Z2045 103)⟩,⟨Z2905,Z7440,Z2905,Z2905⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4804 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1251 u72 72),(R (R Z6754 u10 10) u74 74),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2351 u38 38),Z7146,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3187,Z7553,Z3187,Z3187⟩⟩,⟨⟨Z739,(R (R Z4895 u8 8) u72 72),Z739,Z739⟩,⟨Z1517,Z6851,Z1517,Z1517⟩,⟨Z2541,(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),Z2541,Z2541⟩,⟨Z3375,Z7650,Z3375,Z3375⟩⟩,⟨⟨Z918,(R Z5376 u36 36),Z918,Z918⟩,⟨Z1656,Z6956,Z1656,Z1656⟩,⟨Z2684,Z7308,Z2684,Z2684⟩,⟨Z3644,Z7803,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3891,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1140,Z5799,Z1140,Z1140⟩,⟨(R u44 Z2131 44),Z7074,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2947 57),Z7482,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4826 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1387 91),Z6776,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2403 u39 39),Z7169,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3210,(R (R Z7576 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨Z774,Z5021,Z774,Z774⟩,⟨Z1547,Z6881,Z1547,Z1547⟩,⟨Z2574,(R (R Z7238 u10 10) u74 74),Z2574,Z2574⟩,⟨Z3446,Z7683,Z3446,Z3446⟩⟩,⟨⟨(R u27 Z954 27),(R Z5477 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1762 u97 97),Z6974,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u37 Z2712 37),(R (R Z7330 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3696,Z7837,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1011,(R (R Z5613 u36 36) u56 56),Z1011,Z1011⟩,⟨(R Z1865 u108 108),Z7008,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2804 u102 102) u117 117),Z7383,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4759 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1195 u85 85),Z6719,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2227 44),(R (R Z7102 u21 21) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u44 Z3072 44),Z7510,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z681,(R (R (R Z4859 u8 8) u36 36) u72 72),Z681,Z681⟩,⟨(R u91 Z1428 91),(R (R Z6812 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2448 44),(R (R Z7190 u10 10) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R Z3285 u56 56),(R (R Z7604 u21 21) u85 85),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z816,(R Z5152 u36 36),Z816,Z816⟩,⟨(R u91 Z1598 91),(R (R Z6905 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2600,(R (R Z7261 u10 10) u74 74),Z2600,Z2600⟩,⟨Z3540,Z7744,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1035,Z5736,Z1035,Z1035⟩,⟨(R u103 (R u101 Z1999 101) 103),Z7033,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨Z2892,(R (R Z7414 u21 21) u85 85),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4792 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1229,Z6740,Z1229,Z1229⟩,⟨(R u37 Z2290 37),Z7126,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3144 121),Z7534,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z713,(R (R Z4880 u8 8) u72 72),Z713,Z713⟩,⟨Z1502,Z6833,Z1502,Z1502⟩,⟨(R Z2482 u108 108),(R (R Z7207 u10 10) u74 74),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3317,(R (R Z7627 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z890,(R Z5269 u36 36),Z890,Z890⟩,⟨Z1642,Z6936,Z1642,Z1642⟩,⟨Z2651,(R (R Z7284 u10 10) u74 74),Z2651,Z2651⟩,⟨Z3613,Z7782,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,(R Z5773 u36 36),Z1114,Z1114⟩,⟨(R u57 Z2074 57),(R (R Z7051 u10 10) u74 74),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2909,Z7450,Z2909,Z2909⟩⟩,⟨⟨Z565,(R (R Z4808 u8 8) u72 72),Z565,Z565⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z6759 u10 10) u74 74),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2367,Z7151,Z2367,Z2367⟩,⟨Z3196,Z7559,Z3196,Z3196⟩⟩,⟨⟨Z751,(R (R Z4901 u8 8) u72 72),Z751,Z751⟩,⟨Z1528,Z6857,Z1528,Z1528⟩,⟨Z2554,(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),Z2554,Z2554⟩,⟨Z3382,Z7656,Z3382,Z3382⟩⟩,⟨⟨Z925,Z5402,Z925,Z925⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6960 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2688,Z7315,Z2688,Z2688⟩,⟨Z3651,Z7810,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4551,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1144 u85 85),(R Z5832 u56 56),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2164 u108 108),Z7083,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2953 57),(R (R Z7491 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z622,(R (R (R Z4834 u8 8) u56 56) u72 72),Z622,Z622⟩,⟨(R u27 Z1396 27),Z6794,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2415,(R (R Z7173 u10 10) u74 74),Z2415,Z2415⟩,⟨(R Z3234 u59 59),(R (R Z7584 u21 21) u85 85),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z778,(R Z5032 u56 56),Z778,Z778⟩,⟨(R u27 Z1554 27),Z6886,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2580,(R (R Z7243 u10 10) u74 74),Z2580,Z2580⟩,⟨Z3465,Z7695,Z3465,Z3465⟩⟩,⟨⟨(R u91 Z979 91),(R Z5503 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6979,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2758,Z7338,Z2758,Z2758⟩,⟨Z3729,Z7845,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3787,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1021,(R Z5659 u56 56),Z1021,Z1021⟩,⟨(R Z1869 u108 108),Z7013,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2819,Z7388,Z2819,Z2819⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4766 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1199,Z6725,Z1199,Z1199⟩,⟨(R u44 Z2235 44),(R (R Z7106 u21 21) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R (R Z3099 u108 108) u123 123),Z7518,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z691,(R (R (R Z4863 u8 8) u36 36) u72 72),Z691,Z691⟩,⟨(R (R Z1468 u21 21) u25 25),(R (R Z6816 u21 21) u85 85),(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,⟨(R u44 Z2452 44),(R (R Z7194 u10 10) u74 74),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R Z3290 u56 56),(R (R Z7609 u21 21) u85 85),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R Z825 u72 72),(R Z5174 u56 56),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1620,(R (R Z6909 u10 10) u74 74),Z1620,Z1620⟩,⟨(R Z2616 u59 59),(R (R Z7266 u10 10) u74 74),(R Z2616 u59 59),(R Z2616 u59 59)⟩,⟨Z3550,Z7756,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1039,(R Z5748 u56 56),Z1039,Z1039⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R (R Z7038 u10 10) u74 74),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56)⟩,⟨Z2897,(R (R Z7420 u21 21) u85 85),Z2897,Z2897⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4796 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1236,Z6745,Z1236,Z1236⟩,⟨Z2332,Z7133,Z2332,Z2332⟩,⟨Z3172,Z7538,Z3172,Z3172⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4886 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1507,Z6839,Z1507,Z1507⟩,⟨(R Z2486 u108 108),(R (R Z7212 u10 10) u74 74),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3326,(R (R Z7632 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z905,Z5282,Z905,Z905⟩,⟨Z1648,(R (R Z6946 u21 21) u85 85),Z1648,Z1648⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7288 u10 10) u74 74),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3620,Z7786,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1132,(R (R Z5779 u36 36) u56 56),Z1132,Z1132⟩,⟨(R u121 Z2106 121),Z7056,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),Z7463,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z586 u10 10),(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R Z1355 u89 89),(R (R Z6763 u10 10) u74 74),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2376 u102 102) u109 109),Z7161,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3201,(R (R Z7567 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z755,(R Z4962 u56 56),Z755,Z755⟩,⟨Z1533,Z6872,Z1533,Z1533⟩,⟨Z2562,(R (R Z7229 u10 10) u74 74),Z2562,Z2562⟩,⟨Z3388,Z7673,Z3388,Z3388⟩⟩,⟨⟨Z930,(R Z5454 u36 36),Z930,Z930⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6965 u21 21) u85 85),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2694,(R (R Z7320 u21 21) u85 85),Z2694,Z2694⟩,⟨Z3666,Z7814,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4659 u56 56),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1148,(R Z5849 u56 56),Z1148,Z1148⟩,⟨(R (R Z2169 u74 74) u108 108),Z7087,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u121 Z2974 121),(R (R Z7496 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z647,(R (R Z4840 u8 8) u72 72),Z647,Z647⟩,⟨(R u27 Z1401 27),Z6798,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2436 44),(R (R Z7177 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R Z3260 u123 123),(R (R Z7591 u21 21) u85 85),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z787,(R Z5051 u56 56),Z787,Z787⟩,⟨(R u27 Z1565 27),Z6892,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2584,(R (R Z7247 u10 10) u74 74),Z2584,Z2584⟩,⟨Z3475,Z7703,Z3475,Z3475⟩⟩,⟨⟨Z989,(R Z5538 u56 56),Z989,Z989⟩,⟨Z1799,Z6988,Z1799,Z1799⟩,⟨(R (R Z2776 u38 38) u56 56),Z7347,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,Z5677,Z1027,Z1027⟩,⟨(R u103 (R u101 Z1985 101) 103),Z7024,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨(R (R Z2829 u39 39) u56 56),(R (R Z7398 u21 21) u85 85),(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4777 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1203,(R (R Z6731 u10 10) u74 74),Z1203,Z1203⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7112,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R (R Z3103 u108 108) u123 123),Z7523,(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z699,(R (R (R Z4867 u8 8) u36 36) u72 72),Z699,Z699⟩,⟨Z1477,Z6821,Z1477,Z1477⟩,⟨Z2463,(R (R Z7199 u10 10) u74 74),Z2463,Z2463⟩,⟨Z3304,(R (R Z7619 u21 21) u85 85),Z3304,Z3304⟩⟩,⟨⟨(R Z829 u72 72),(R Z5179 u56 56),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1626,(R (R Z6914 u10 10) u74 74),Z1626,Z1626⟩,⟨Z2630,(R (R Z7270 u10 10) u74 74),Z2630,Z2630⟩,⟨Z3572,Z7760,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,(R (R Z5757 u36 36) u56 56),Z1106,Z1106⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56),(R (R Z7042 u10 10) u74 74),(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56)⟩,⟨Z2901,Z7425,Z2901,Z2901⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4800 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1245,(R (R Z6750 u10 10) u74 74),Z1245,Z1245⟩,⟨Z2342,Z7139,Z2342,Z2342⟩,⟨Z3177,Z7543,Z3177,Z3177⟩⟩,⟨⟨Z728,(R (R (R Z4890 u8 8) u56 56) u72 72),Z728,Z728⟩,⟨Z1512,Z6844,Z1512,Z1512⟩,⟨(R u121 Z2516 121),(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3353,Z7646,Z3353,Z3353⟩⟩,⟨⟨Z910,(R Z5309 u56 56),Z910,Z910⟩,⟨Z1652,Z6950,Z1652,Z1652⟩,⟨Z2678,(R (R Z7292 u10 10) u74 74),Z2678,Z2678⟩,⟨Z3637,Z7790,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1136,(R (R Z5785 u36 36) u56 56),Z1136,Z1136⟩,⟨(R u44 Z2119 44),Z7065,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2940 121),Z7477,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4821 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6769,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2380 u102 102) u109 109),Z7165,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3206,(R (R Z7572 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z765,(R Z5015 u36 36),Z765,Z765⟩,⟨Z1538,Z6876,Z1538,Z1538⟩,⟨Z2568,(R (R Z7234 u10 10) u74 74),Z2568,Z2568⟩,⟨Z3405,Z7678,Z3405,Z3405⟩⟩,⟨⟨Z934,(R Z5468 u36 36),Z934,Z934⟩,⟨Z1752,(R (R Z6969 u21 21) u85 85),Z1752,Z1752⟩,⟨Z2698,(R (R Z7324 u21 21) u85 85),Z2698,Z2698⟩,⟨Z3690,Z7833,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4737 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1167,(R Z5863 u56 56),Z1167,Z1167⟩,⟨(R u44 Z2179 44),Z7092,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2978 121),(R (R Z7500 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4847 u8 8) u72 72),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1420,Z6803,Z1420,Z1420⟩,⟨(R u44 Z2440 44),(R (R Z7182 u10 10) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3265,(R (R Z7595 u21 21) u85 85),Z3265,Z3265⟩⟩,⟨⟨(R Z801 u8 8),Z5083,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1584 91),Z6897,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2589,(R (R Z7252 u10 10) u74 74),Z2589,Z2589⟩,⟨Z3508,Z7728,Z3508,Z3508⟩⟩,⟨⟨Z1000,Z5552,Z1000,Z1000⟩,⟨Z1848,Z6997,Z1848,Z1848⟩,⟨Z2790,Z7357,Z2790,Z2790⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3757,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1005,(R Z5583 u56 56),Z1005,Z1005⟩,⟨Z1857,Z7005,Z1857,Z1857⟩,⟨(R Z2801 u117 117),Z7362,(R Z2801 u117 117),(R Z2801 u117 117)⟩⟩,⟨⟨Z247,(R (R Z4746 u8 8) u72 72),Z247,Z247⟩,⟨Z1182,(R (R Z6714 u10 10) u74 74),Z1182,Z1182⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7098 u21 21) u85 85),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z3052,Z7506,Z3052,Z3052⟩⟩,⟨⟨Z675,(R (R Z4856 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1425 91),(R (R Z6808 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2445,(R (R Z7187 u10 10) u74 74),Z2445,Z2445⟩,⟨Z3277,(R (R Z7601 u21 21) u85 85),Z3277,Z3277⟩⟩,⟨⟨Z810,Z5147,Z810,Z810⟩,⟨(R u91 Z1592 91),(R (R Z6902 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2594,(R (R Z7257 u10 10) u74 74),Z2594,Z2594⟩,⟨Z3528,Z7740,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3811,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1032,(R Z5714 u36 36),Z1032,Z1032⟩,⟨(R u103 (R u101 Z1996 101) 103),Z7029,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨Z2887,(R (R Z7411 u21 21) u85 85),Z2887,Z2887⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4785 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R (R Z1226 u8 8) u56 56),Z6736,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u37 Z2284 37),Z7118,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3117 57),Z7530,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z707,(R (R Z4874 u8 8) u72 72),Z707,Z707⟩,⟨(R (R Z1499 u85 85) u89 89),Z6827,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2476,(R (R Z7204 u10 10) u74 74),Z2476,Z2476⟩,⟨Z3314,(R (R Z7624 u21 21) u85 85),Z3314,Z3314⟩⟩,⟨⟨Z883,Z5199,Z883,Z883⟩,⟨Z1635,Z6928,Z1635,Z1635⟩,⟨(R Z2646 u123 123),(R (R Z7281 u10 10) u74 74),(R Z2646 u123 123),(R Z2646 u123 123)⟩,⟨Z3587,Z7768,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1111,(R (R Z5770 u36 36) u56 56),Z1111,Z1111⟩,⟨Z2054,(R (R Z7048 u10 10) u74 74),Z2054,Z2054⟩,⟨Z2906,Z7445,Z2906,Z2906⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4805 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1252 u72 72),(R (R Z6755 u10 10) u74 74),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2353 u38 38),Z7148,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3192,Z7554,Z3192,Z3192⟩⟩,⟨⟨Z742,(R (R (R Z4898 u8 8) u56 56) u72 72),Z742,Z742⟩,⟨Z1519,Z6852,Z1519,Z1519⟩,⟨Z2547,(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),Z2547,Z2547⟩,⟨Z3376,Z7652,Z3376,Z3376⟩⟩,⟨⟨Z921,(R Z5377 u36 36),Z921,Z921⟩,⟨Z1658,Z6957,Z1658,Z1658⟩,⟨Z2685,Z7309,Z2685,Z2685⟩,⟨Z3645,Z7804,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4023 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1141,(R Z5811 u56 56),Z1141,Z1141⟩,⟨(R Z2142 u10 10),Z7078,(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R u57 Z2948 57),Z7483,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z618,(R (R Z4827 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1388 91),Z6779,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2404 u39 39),Z7170,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3211,(R (R Z7578 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z775,Z5022,Z775,Z775⟩,⟨Z1549,Z6883,Z1549,Z1549⟩,⟨Z2577,(R (R Z7239 u10 10) u74 74),Z2577,Z2577⟩,⟨Z3452,Z7688,Z3452,Z3452⟩⟩,⟨⟨(R u91 Z971 91),Z5481,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6976,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u37 Z2714 37),(R (R Z7331 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3710,Z7839,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3780,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1014,(R Z5615 u36 36),Z1014,Z1014⟩,⟨(R Z1866 u108 108),Z7010,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2805 u102 102),Z7384,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4761 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1196 u85 85),Z6720,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2229 44),(R (R Z7103 u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z3074 u59 59),Z7512,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z685,(R (R (R Z4860 u8 8) u36 36) u72 72),Z685,Z685⟩,⟨(R u91 Z1429 91),(R (R Z6813 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2449,(R (R Z7191 u10 10) u74 74),Z2449,Z2449⟩,⟨(R Z3286 u56 56),(R (R Z7606 u21 21) u85 85),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨Z819,(R (R Z5153 u36 36) u56 56),Z819,Z819⟩,⟨Z1606,(R (R Z6906 u10 10) u74 74),Z1606,Z1606⟩,⟨Z2604,(R (R Z7262 u10 10) u74 74),Z2604,Z2604⟩,⟨Z3542,Z7746,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1036,Z5737,Z1036,Z1036⟩,⟨(R u103 (R u101 Z2000 101) 103),Z7035,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨Z2894,(R (R Z7417 u21 21) u85 85),Z2894,Z2894⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z4793 u8 8) u72 72),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1231,Z6742,Z1231,Z1231⟩,⟨(R u37 Z2291 37),Z7129,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7535,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z717,(R (R Z4883 u8 8) u72 72),Z717,Z717⟩,⟨Z1504,Z6834,Z1504,Z1504⟩,⟨(R Z2483 u108 108),(R (R Z7209 u10 10) u74 74),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3319,(R (R Z7628 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z894,(R Z5270 u36 36),Z894,Z894⟩,⟨Z1643,Z6937,Z1643,Z1643⟩,⟨Z2656,(R (R Z7285 u10 10) u74 74),Z2656,Z2656⟩,⟨Z3614,Z7783,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1115,(R Z5774 u36 36),Z1115,Z1115⟩,⟨(R u57 Z2080 57),(R (R Z7052 u10 10) u74 74),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2910,Z7451,Z2910,Z2910⟩⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1344,(R (R Z6760 u10 10) u74 74),Z1344,Z1344⟩,⟨Z2368,Z7158,Z2368,Z2368⟩,⟨Z3198,Z7560,Z3198,Z3198⟩⟩,⟨⟨Z752,(R (R Z4902 u8 8) u72 72),Z752,Z752⟩,⟨Z1529,Z6860,Z1529,Z1529⟩,⟨Z2557,(R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85),Z2557,Z2557⟩,⟨Z3384,Z7657,Z3384,Z3384⟩⟩,⟨⟨Z926,(R Z5404 u56 56),Z926,Z926⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6961 u21 21) u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2689,Z7317,Z2689,Z2689⟩,⟨Z3661,Z7811,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z176,(R Z4563 u36 36),Z176,Z176⟩,⟨(R Z1145 u85 85),Z5844,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2165 u74 74) u108 108),Z7084,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u57 Z2954 57),(R (R Z7492 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z640,(R (R Z4836 u8 8) u72 72),Z640,Z640⟩,⟨(R u27 Z1398 27),Z6795,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2418,(R (R Z7174 u10 10) u74 74),Z2418,Z2418⟩,⟨(R Z3237 u59 59),(R (R Z7586 u21 21) u85 85),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z780,Z5033,Z780,Z780⟩,⟨(R u27 Z1558 27),Z6887,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2581,(R (R Z7244 u10 10) u74 74),Z2581,Z2581⟩,⟨Z3469,Z7696,Z3469,Z3469⟩⟩,⟨⟨(R u91 Z980 91),(R Z5504 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6980,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2760,Z7339,Z2760,Z2760⟩,⟨Z3735,Z7847,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1022,(R (R Z5668 u36 36) u56 56),Z1022,Z1022⟩,⟨(R Z1870 u108 108),Z7015,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2821,Z7389,Z2821,Z2821⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4770 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1200 u85 85),Z6726,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2236 44),Z7108,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z3100 u123 123),Z7519,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R Z694 u10 10),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z6817 u21 21) u85 85),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u44 Z2453 44),(R (R Z7196 u10 10) u74 74),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3298,(R (R Z7610 u21 21) u85 85),Z3298,Z3298⟩⟩,⟨⟨Z826,Z5176,Z826,Z826⟩,⟨Z1621,(R (R Z6911 u10 10) u74 74),Z1621,Z1621⟩,⟨(R Z2618 u59 59),(R (R Z7267 u10 10) u74 74),(R Z2618 u59 59),(R Z2618 u59 59)⟩,⟨Z3551,Z7757,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1040,(R Z5749 u56 56),Z1040,Z1040⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R Z7039 u10 10) u74 74),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨Z2898,(R (R Z7421 u21 21) u85 85),Z2898,Z2898⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4797 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1238,Z6747,Z1238,Z1238⟩,⟨Z2336,Z7134,Z2336,Z2336⟩,⟨Z3173,Z7540,Z3173,Z3173⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4887 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1508,Z6840,Z1508,Z1508⟩,⟨(R Z2487 u108 108),(R (R Z7213 u10 10) u74 74),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3341,Z7633,Z3341,Z3341⟩⟩,⟨⟨Z906,Z5292,Z906,Z906⟩,⟨Z1649,Z6947,Z1649,Z1649⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7289 u10 10) u74 74),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3632,Z7787,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1133,(R Z5780 u36 36),Z1133,Z1133⟩,⟨(R (R Z2112 u97 97) u109 109),Z7058,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2932 121),Z7465,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z596,(R (R Z4817 u8 8) u72 72),Z596,Z596⟩,⟨(R (R Z1356 u74 74) u89 89),Z6765,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2377 u102 102) u109 109),Z7162,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3203,(R (R Z7568 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨Z758,(R Z4981 u36 36),Z758,Z758⟩,⟨Z1534,Z6873,Z1534,Z1534⟩,⟨Z2563,(R (R Z7230 u10 10) u74 74),Z2563,Z2563⟩,⟨Z3390,Z7674,Z3390,Z3390⟩⟩,⟨⟨Z931,Z5463,Z931,Z931⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6966 u21 21) u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2695,(R (R Z7321 u21 21) u85 85),Z2695,Z2695⟩,⟨Z3668,Z7815,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4734 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1154,Z5851,Z1154,Z1154⟩,⟨Z2170,Z7089,Z2170,Z2170⟩,⟨(R u121 Z2975 121),(R (R Z7497 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4842 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1402 27),Z6800,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2437,(R (R Z7178 u10 10) u74 74),Z2437,Z2437⟩,⟨(R Z3262 u123 123),(R (R Z7592 u21 21) u85 85),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z790,Z5072,Z790,Z790⟩,⟨(R u27 Z1570 27),Z6893,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2585,(R (R Z7248 u10 10) u74 74),Z2585,Z2585⟩,⟨Z3489,Z7719,Z3489,Z3489⟩⟩,⟨⟨Z990,(R Z5542 u36 36),Z990,Z990⟩,⟨(R Z1815 u97 97),Z6993,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7349,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1028,(R Z5704 u56 56),Z1028,Z1028⟩,⟨(R u103 (R u101 Z1986 101) 103),Z7025,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R (R Z2830 u39 39) u56 56),Z7401,(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4778 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1206,Z6732,Z1206,Z1206⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7113,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z3106 57),Z7525,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z700,(R (R Z4869 u8 8) u72 72),Z700,Z700⟩,⟨Z1483,Z6823,Z1483,Z1483⟩,⟨Z2464,(R (R Z7200 u10 10) u74 74),Z2464,Z2464⟩,⟨Z3307,(R (R Z7620 u21 21) u85 85),Z3307,Z3307⟩⟩,⟨⟨Z830,Z5180,Z830,Z830⟩,⟨Z1627,(R (R Z6915 u10 10) u74 74),Z1627,Z1627⟩,⟨(R Z2641 u123 123),(R (R Z7271 u10 10) u74 74),(R Z2641 u123 123),(R Z2641 u123 123)⟩,⟨Z3574,Z7761,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,(R Z5761 u36 36),Z1107,Z1107⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7043 u10 10) u74 74),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2902,Z7432,Z2902,Z2902⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4801 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1248 u72 72),(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2345,Z7140,Z2345,Z2345⟩,⟨Z3178,Z7544,Z3178,Z3178⟩⟩,⟨⟨Z729,(R (R Z4891 u8 8) u72 72),Z729,Z729⟩,⟨Z1513,Z6845,Z1513,Z1513⟩,⟨(R u121 Z2523 121),(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3359,Z7647,Z3359,Z3359⟩⟩,⟨⟨Z913,Z5354,Z913,Z913⟩,⟨Z1653,Z6951,Z1653,Z1653⟩,⟨Z2679,Z7297,Z2679,Z2679⟩,⟨Z3639,Z7791,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨Z1137,Z5789,Z1137,Z1137⟩,⟨Z2122,Z7068,Z2122,Z2122⟩,⟨(R u121 Z2942 121),Z7478,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R (R Z4822 u8 8) u56 56) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1379 91),Z6770,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,Z7166,Z2382,Z2382⟩,⟨Z3207,(R (R Z7573 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨Z771,(R (R Z5017 u36 36) u56 56),Z771,Z771⟩,⟨Z1539,Z6877,Z1539,Z1539⟩,⟨Z2570,(R (R Z7235 u10 10) u74 74),Z2570,Z2570⟩,⟨Z3434,Z7679,Z3434,Z3434⟩⟩,⟨⟨Z935,(R (R Z5469 u36 36) u56 56),Z935,Z935⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z6970 u21 21) u85 85),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2699,(R (R Z7327 u21 21) u85 85),Z2699,Z2699⟩,⟨Z3691,Z7834,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1168,(R Z5869 u56 56),Z1168,Z1168⟩,⟨(R Z2196 u59 59),Z7093,(R Z2196 u59 59),(R Z2196 u59 59)⟩,⟨(R u121 Z2979 121),Z7501,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R (R Z4849 u8 8) u36 36) u72 72),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1421 91),Z6804,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2441 44),(R (R Z7183 u10 10) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3268,(R (R Z7596 u21 21) u85 85),Z3268,Z3268⟩⟩,⟨⟨(R Z802 u8 8),(R Z5084 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1585 91),Z6898,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2590,(R (R Z7253 u10 10) u74 74),Z2590,Z2590⟩,⟨Z3509,Z7733,Z3509,Z3509⟩⟩,⟨⟨Z1001,(R Z5562 u56 56),Z1001,Z1001⟩,⟨Z1850,Z6999,Z1850,Z1850⟩,⟨Z2792,Z7358,Z2792,Z2792⟩,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1008,(R Z5604 u56 56),Z1008,Z1008⟩,⟨Z1860,Z7006,Z1860,Z1860⟩,⟨(R (R Z2802 u102 102) u117 117),Z7371,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R Z4747 u8 8) u56 56) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1183,Z6717,Z1183,Z1183⟩,⟨(R u44 Z2224 44),(R (R Z7099 u21 21) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u44 Z3066 44),Z7507,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z679,(R (R Z4857 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1426 91),(R (R Z6809 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2446 44),(R (R Z7188 u10 10) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3280,(R (R Z7602 u21 21) u85 85),Z3280,Z3280⟩⟩,⟨⟨Z813,(R Z5148 u36 36),Z813,Z813⟩,⟨(R u91 Z1596 91),(R (R Z6903 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2595,(R (R Z7259 u10 10) u74 74),Z2595,Z2595⟩,⟨Z3530,Z7742,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨Z1033,(R Z5715 u36 36),Z1033,Z1033⟩,⟨(R u103 (R u101 Z1997 101) 103),Z7030,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨Z2889,(R (R Z7412 u21 21) u85 85),Z2889,Z2889⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R (R Z4788 u8 8) u72 72),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6737,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z2285 37),Z7122,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3132 121),Z7531,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z711,(R (R Z4876 u8 8) u72 72),Z711,Z711⟩,⟨Z1500,Z6829,Z1500,Z1500⟩,⟨Z2477,(R (R Z7205 u10 10) u74 74),Z2477,Z2477⟩,⟨Z3315,(R (R Z7625 u21 21) u85 85),Z3315,Z3315⟩⟩,⟨⟨Z887,Z5201,Z887,Z887⟩,⟨Z1640,(R (R Z6933 u21 21) u85 85),Z1640,Z1640⟩,⟨Z2647,(R (R Z7282 u10 10) u74 74),Z2647,Z2647⟩,⟨Z3589,Z7772,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3859,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1112,(R Z5771 u36 36),Z1112,Z1112⟩,⟨(R (R Z2063 u72 72) u102 102),(R (R Z7049 u10 10) u74 74),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2907,Z7448,Z2907,Z2907⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4806 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1253 u72 72),(R (R Z6756 u10 10) u74 74),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2354 u38 38),Z7149,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3193,Z7555,Z3193,Z3193⟩⟩,⟨⟨Z744,(R (R (R Z4899 u8 8) u56 56) u72 72),Z744,Z744⟩,⟨Z1520,Z6853,Z1520,Z1520⟩,⟨Z2552,(R (R (R (R Z7223 u10 10) u21 21) u74 74) u85 85),Z2552,Z2552⟩,⟨Z3378,Z7654,Z3378,Z3378⟩⟩,⟨⟨Z922,(R (R Z5378 u36 36) u56 56),Z922,Z922⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6958,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2686,Z7310,Z2686,Z2686⟩,⟨Z3647,Z7807,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4033 u8 8) u56 56) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1142 u85 85),Z5820,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2148,Z7079,Z2148,Z2148⟩,⟨(R u57 Z2950 57),(R (R Z7489 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z619,(R (R (R Z4828 u8 8) u36 36) u72 72),Z619,Z619⟩,⟨(R u91 Z1390 91),Z6782,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2406 u39 39),Z7171,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3219,(R (R Z7579 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨Z776,Z5026,Z776,Z776⟩,⟨Z1550,(R (R Z6884 u10 10) u74 74),Z1550,Z1550⟩,⟨Z2578,(R (R Z7240 u10 10) u74 74),Z2578,Z2578⟩,⟨Z3456,Z7691,Z3456,Z3456⟩⟩,⟨⟨(R u91 Z973 91),(R Z5490 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1765,Z6977,Z1765,Z1765⟩,⟨(R Z2722 u21 21),Z7333,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3719,Z7843,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1016,(R Z5616 u36 36),Z1016,Z1016⟩,⟨Z1867,Z7011,Z1867,Z1867⟩,⟨Z2806,Z7386,Z2806,Z2806⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z4764 u8 8) u56 56) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1197 u85 85),Z6721,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2230 44),(R (R Z7104 u21 21) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3089,Z7513,Z3089,Z3089⟩⟩,⟨⟨Z686,(R (R (R Z4861 u8 8) u36 36) u72 72),Z686,Z686⟩,⟨(R u91 Z1430 91),(R (R Z6814 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2450,(R (R Z7192 u10 10) u74 74),Z2450,Z2450⟩,⟨(R Z3288 u56 56),(R (R Z7607 u21 21) u85 85),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z822,(R Z5154 u36 36),Z822,Z822⟩,⟨Z1615,(R (R Z6907 u10 10) u74 74),Z1615,Z1615⟩,⟨Z2606,(R (R Z7263 u10 10) u74 74),Z2606,Z2606⟩,⟨Z3545,Z7754,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1037,(R Z5743 u56 56),Z1037,Z1037⟩,⟨(R u103 Z2009 103),Z7036,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2895,(R (R Z7418 u21 21) u85 85),Z2895,Z2895⟩⟩,⟨⟨Z512,(R (R Z4794 u8 8) u72 72),Z512,Z512⟩,⟨Z1232,Z6743,Z1232,Z1232⟩,⟨Z2299,Z7131,Z2299,Z2299⟩,⟨Z3158,Z7536,Z3158,Z3158⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4884 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1505,Z6835,Z1505,Z1505⟩,⟨(R Z2484 u108 108),(R (R Z7210 u10 10) u74 74),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3321,(R (R Z7629 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z896,(R (R Z5273 u36 36) u56 56),Z896,Z896⟩,⟨Z1646,Z6941,Z1646,Z1646⟩,⟨Z2662,(R (R Z7286 u10 10) u74 74),Z2662,Z2662⟩,⟨Z3616,Z7784,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1117 u21 21),(R (R Z5775 u36 36) u56 56),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u121 Z2093 121),Z7054,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2916 57),Z7453,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4810 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1351,(R (R Z6761 u10 10) u74 74),Z1351,Z1351⟩,⟨Z2371,Z7159,Z2371,Z2371⟩,⟨Z3199,Z7562,Z3199,Z3199⟩⟩,⟨⟨Z753,(R (R Z4903 u8 8) u72 72),Z753,Z753⟩,⟨Z1530,Z6869,Z1530,Z1530⟩,⟨Z2558,(R (R Z7227 u10 10) u74 74),Z2558,Z2558⟩,⟨Z3385,Z7658,Z3385,Z3385⟩⟩,⟨⟨Z927,(R Z5408 u56 56),Z927,Z927⟩,⟨Z1712,(R (R Z6962 u21 21) u85 85),Z1712,Z1712⟩,⟨Z2692,Z7318,Z2692,Z2692⟩,⟨Z3663,Z7812,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4575 u36 36) u56 56),Z182,Z182⟩,⟨(R Z1146 u85 85),(R Z5847 u56 56),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2166 u74 74) u108 108),Z7085,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u57 Z2955 57),(R (R Z7493 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z643,(R (R Z4838 u8 8) u72 72),Z643,Z643⟩,⟨(R u27 Z1399 27),Z6796,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2431 u109 109),(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨(R Z3258 u123 123),(R (R Z7588 u21 21) u85 85),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z781,Z5039,Z781,Z781⟩,⟨(R u27 Z1559 27),(R (R Z6888 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2582,(R (R Z7245 u10 10) u74 74),Z2582,Z2582⟩,⟨Z3470,Z7699,Z3470,Z3470⟩⟩,⟨⟨(R u91 Z982 91),Z5533,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u103 Z1797 103),Z6982,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2771,Z7340,Z2771,Z2771⟩,⟨Z3742,Z7849,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3792,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R Z5670 u36 36),Z1025,Z1025⟩,⟨(R u37 Z1885 37),Z7022,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2824,Z7391,Z2824,Z2824⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R (R Z4774 u8 8) u36 36) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1201,Z6727,Z1201,Z1201⟩,⟨(R u44 Z2239 44),Z7109,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R (R Z3101 u108 108) u123 123),Z7520,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z695,(R (R (R Z4865 u8 8) u36 36) u72 72),Z695,Z695⟩,⟨(R Z1470 u25 25),Z6819,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u44 Z2454 44),(R (R Z7197 u10 10) u74 74),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3302,(R (R Z7611 u21 21) u85 85),Z3302,Z3302⟩⟩,⟨⟨(R Z827 u72 72),Z5177,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1622,(R (R Z6912 u10 10) u74 74),Z1622,Z1622⟩,⟨Z2623,(R (R Z7268 u10 10) u74 74),Z2623,Z2623⟩,⟨Z3563,Z7758,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1041,(R Z5754 u36 36),Z1041,Z1041⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R (R (R Z7040 u10 10) u21 21) u74 74) u85 85),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56)⟩,⟨Z2899,(R (R Z7422 u21 21) u85 85),Z2899,Z2899⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4798 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1240,(R (R Z6748 u10 10) u74 74),Z1240,Z1240⟩,⟨Z2339,Z7135,Z2339,Z2339⟩,⟨Z3174,Z7541,Z3174,Z3174⟩⟩,⟨⟨Z724,(R (R Z4888 u8 8) u72 72),Z724,Z724⟩,⟨Z1510,Z6842,Z1510,Z1510⟩,⟨(R u57 Z2490 57),(R (R Z7214 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3351,Z7640,Z3351,Z3351⟩⟩,⟨⟨Z908,Z5297,Z908,Z908⟩,⟨Z1650,Z6948,Z1650,Z1650⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7290 u10 10) u74 74),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3633,Z7788,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,(R (R Z5783 u36 36) u56 56),Z1134,Z1134⟩,⟨Z2117,Z7060,Z2117,Z2117⟩,⟨(R u121 Z2933 121),Z7474,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z608,(R (R Z4819 u8 8) u72 72),Z608,Z608⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z6766 u21 21) u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2378 u109 109),Z7163,(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3204,(R (R Z7569 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨Z761,(R Z5013 u36 36),Z761,Z761⟩,⟨Z1535,Z6874,Z1535,Z1535⟩,⟨Z2564,(R (R Z7232 u10 10) u74 74),Z2564,Z2564⟩,⟨Z3401,Z7675,Z3401,Z3401⟩⟩,⟨⟨Z932,(R Z5465 u36 36),Z932,Z932⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6967 u21 21) u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2696,(R (R Z7322 u21 21) u85 85),Z2696,Z2696⟩,⟨Z3670,Z7816,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4735 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1156,(R Z5853 u56 56),Z1156,Z1156⟩,⟨(R u44 Z2172 44),Z7090,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2976 121),(R (R Z7498 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R (R Z4845 u8 8) u56 56) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u27 Z1403 27),Z6801,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2438,(R (R Z7179 u10 10) u74 74),Z2438,Z2438⟩,⟨(R Z3263 u123 123),(R (R Z7593 u21 21) u85 85),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R Z798 u8 8),(R Z5078 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1572 27),Z6895,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2586,(R (R Z7249 u10 10) u74 74),Z2586,Z2586⟩,⟨Z3491,Z7721,Z3491,Z3491⟩⟩,⟨⟨Z992,(R Z5544 u36 36),Z992,Z992⟩,⟨Z1845,Z6995,Z1845,Z1845⟩,⟨(R Z2778 u38 38),Z7351,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1029,(R Z5709 u36 36),Z1029,Z1029⟩,⟨(R u103 (R u101 Z1987 101) 103),Z7026,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R (R Z2831 u39 39) u56 56),Z7407,(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R (R Z4780 u8 8) u56 56) u72 72),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1212,Z6733,Z1212,Z1212⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7114,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z3110 57),Z7526,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z701,(R (R Z4870 u8 8) u72 72),Z701,Z701⟩,⟨(R (R Z1494 u85 85) u89 89),Z6824,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2465,(R (R Z7201 u10 10) u74 74),Z2465,Z2465⟩,⟨Z3310,(R (R Z7621 u21 21) u85 85),Z3310,Z3310⟩⟩,⟨⟨(R u65 Z859 65),Z5184,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1629,(R (R Z6916 u10 10) u74 74),Z1629,Z1629⟩,⟨(R Z2642 u123 123),(R (R Z7278 u10 10) u74 74),(R Z2642 u123 123),(R Z2642 u123 123)⟩,⟨Z3575,Z7762,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z5763 u36 36),Z1108,Z1108⟩,⟨(R u103 Z2042 103),(R (R Z7044 u10 10) u74 74),(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨Z2903,Z7434,Z2903,Z2903⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4802 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1249,(R (R Z6752 u10 10) u74 74),Z1249,Z1249⟩,⟨Z2348,Z7143,Z2348,Z2348⟩,⟨Z3180,Z7545,Z3180,Z3180⟩⟩,⟨⟨Z732,(R (R Z4892 u8 8) u72 72),Z732,Z732⟩,⟨Z1514,Z6846,Z1514,Z1514⟩,⟨(R u121 Z2529 121),(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3372,Z7648,Z3372,Z3372⟩⟩,⟨⟨Z914,(R Z5363 u36 36),Z914,Z914⟩,⟨Z1654,Z6953,Z1654,Z1654⟩,⟨Z2681,Z7303,Z2681,Z2681⟩,⟨Z3641,Z7792,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨Z1138,(R Z5792 u56 56),Z1138,Z1138⟩,⟨(R u44 Z2128 44),(R (R Z7069 u21 21) u85 85),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7479,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4823 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1380 91),Z6774,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2389,Z7167,Z2389,Z2389⟩,⟨Z3208,(R (R Z7574 u21 21) u85 85),Z3208,Z3208⟩⟩,⟨⟨Z772,(R Z5018 u36 36),Z772,Z772⟩,⟨Z1540,Z6878,Z1540,Z1540⟩,⟨Z2571,(R (R Z7236 u10 10) u74 74),Z2571,Z2571⟩,⟨Z3441,Z7680,Z3441,Z3441⟩⟩,⟨⟨(R u27 Z941 27),(R Z5470 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1760 u97 97) u102 102),Z6972,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u37 Z2703 37),(R (R Z7328 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3692,Z7835,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4742 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1170 u21 21),(R Z5870 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7095 u21 21) u85 85),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u121 Z2980 121),Z7502,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z671,(R (R Z4852 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1422 91),Z6805,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2442 44),(R (R Z7184 u10 10) u74 74),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3270,(R (R Z7597 u21 21) u85 85),Z3270,Z3270⟩⟩,⟨⟨(R Z803 u8 8),Z5085,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1586 91),Z6899,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2591,(R (R Z7254 u10 10) u74 74),Z2591,Z2591⟩,⟨Z3510,Z7736,Z3510,Z3510⟩⟩,⟨⟨Z1002,(R Z5568 u56 56),Z1002,Z1002⟩,⟨Z1851,Z7000,Z1851,Z1851⟩,⟨Z2794,Z7359,Z2794,Z2794⟩,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1009,Z5607,Z1009,Z1009⟩,⟨Z1863,Z7007,Z1863,Z1863⟩,⟨(R (R Z2803 u102 102) u117 117),Z7372,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z4758 u8 8) u36 36) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1184,(R (R Z6718 u21 21) u85 85),Z1184,Z1184⟩,⟨(R u44 Z2226 44),(R (R Z7101 u21 21) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u44 Z3069 44),Z7509,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z680,(R (R Z4858 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1427 91),(R (R Z6810 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2447 44),(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3283,(R (R Z7603 u21 21) u85 85),Z3283,Z3283⟩⟩,⟨⟨Z815,(R Z5150 u36 36),Z815,Z815⟩,⟨(R u91 Z1597 91),(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2597,(R (R Z7260 u10 10) u74 74),Z2597,Z2597⟩,⟨Z3539,Z7743,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3814,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1034,(R Z5734 u56 56),Z1034,Z1034⟩,⟨(R u103 (R u101 Z1998 101) 103),Z7032,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨Z2890,(R (R Z7413 u21 21) u85 85),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1228,Z6738,Z1228,Z1228⟩,⟨(R u37 Z2287 37),Z7124,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3138 121),Z7533,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z712,(R (R (R Z4879 u8 8) u56 56) u72 72),Z712,Z712⟩,⟨Z1501,Z6830,Z1501,Z1501⟩,⟨Z2481,(R (R Z7206 u10 10) u74 74),Z2481,Z2481⟩,⟨Z3316,(R (R Z7626 u21 21) u85 85),Z3316,Z3316⟩⟩,⟨⟨Z888,Z5261,Z888,Z888⟩,⟨Z1641,Z6934,Z1641,Z1641⟩,⟨Z2649,(R (R Z7283 u10 10) u74 74),Z2649,Z2649⟩,⟨Z3596,Z7773,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1113,(R Z5772 u36 36),Z1113,Z1113⟩,⟨(R u57 Z2070 57),(R (R Z7050 u10 10) u74 74),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2908,Z7449,Z2908,Z2908⟩⟩,⟨⟨Z560,(R (R Z4807 u8 8) u72 72),Z560,Z560⟩,⟨Z1318,(R (R Z6758 u10 10) u74 74),Z1318,Z1318⟩,⟨(R Z2355 u38 38),Z7150,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3194,Z7558,Z3194,Z3194⟩⟩,⟨⟨Z747,(R (R (R Z4900 u8 8) u56 56) u72 72),Z747,Z747⟩,⟨Z1527,Z6855,Z1527,Z1527⟩,⟨Z2553,(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),Z2553,Z2553⟩,⟨Z3380,Z7655,Z3380,Z3380⟩⟩,⟨⟨Z924,(R Z5379 u36 36),Z924,Z924⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6959 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2687,Z7314,Z2687,Z2687⟩,⟨Z3649,Z7808,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R (R Z4035 u8 8) u56 56) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1143 u85 85),Z5822,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2160,(R (R Z7082 u21 21) u85 85),Z2160,Z2160⟩,⟨(R u57 Z2952 57),(R (R Z7490 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z621,(R (R Z4831 u8 8) u72 72),Z621,Z621⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6793 u21 21) u85 85),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2408 u39 39),Z7172,(R Z2408 u39 39),(R Z2408 u39 39)⟩,⟨Z3225,(R (R Z7582 u21 21) u85 85),Z3225,Z3225⟩⟩,⟨⟨Z777,Z5029,Z777,Z777⟩,⟨Z1552,Z6885,Z1552,Z1552⟩,⟨Z2579,(R (R Z7242 u10 10) u74 74),Z2579,Z2579⟩,⟨Z3463,Z7693,Z3463,Z3463⟩⟩,⟨⟨(R u91 Z977 91),(R Z5499 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1786 u36 36) u39 39),Z6978,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨Z2753,Z7335,Z2753,Z2753⟩,⟨Z3727,Z7844,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3786,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1018,(R Z5649 u56 56),Z1018,Z1018⟩,⟨(R Z1868 u108 108),Z7012,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2817,Z7387,Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4765 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1198 u85 85),Z6723,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2233 44),(R (R Z7105 u21 21) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3096,Z7516,Z3096,Z3096⟩⟩,⟨⟨Z687,(R (R (R Z4862 u8 8) u36 36) u72 72),Z687,Z687⟩,⟨Z1446,(R (R Z6815 u21 21) u85 85),Z1446,Z1446⟩,⟨Z2451,(R (R Z7193 u10 10) u74 74),Z2451,Z2451⟩,⟨(R Z3289 u56 56),(R (R Z7608 u21 21) u85 85),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R Z824 u72 72),(R Z5155 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1616,(R (R Z6908 u10 10) u74 74),Z1616,Z1616⟩,⟨Z2613,(R (R Z7264 u10 10) u74 74),Z2613,Z2613⟩,⟨Z3546,Z7755,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3820,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,(R Z5747 u56 56),Z1038,Z1038⟩,⟨Z2011,(R (R Z7037 u10 10) u74 74),Z2011,Z2011⟩,⟨Z2896,(R (R Z7419 u21 21) u85 85),Z2896,Z2896⟩⟩,⟨⟨(R u27 Z518 27),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1234,Z6744,Z1234,Z1234⟩,⟨Z2329,Z7132,Z2329,Z2329⟩,⟨Z3166,Z7537,Z3166,Z3166⟩⟩,⟨⟨(R Z720 u74 74),(R (R (R Z4885 u8 8) u56 56) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1506,Z6837,Z1506,Z1506⟩,⟨Z2485,(R (R Z7211 u10 10) u74 74),Z2485,Z2485⟩,⟨Z3322,(R (R Z7630 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨Z898,(R Z5274 u36 36),Z898,Z898⟩,⟨Z1647,Z6942,Z1647,Z1647⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z7287 u10 10) u74 74),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3619,Z7785,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1119 u21 21),(R Z5776 u36 36),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u121 Z2100 121),(R (R Z7055 u21 21) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7458,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4815 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z6762 u10 10) u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2374,Z7160,Z2374,Z2374⟩,⟨Z3200,Z7563,Z3200,Z3200⟩⟩,⟨⟨Z754,(R Z4911 u36 36),Z754,Z754⟩,⟨Z1532,Z6870,Z1532,Z1532⟩,⟨Z2560,(R (R Z7228 u10 10) u74 74),Z2560,Z2560⟩,⟨Z3386,Z7663,Z3386,Z3386⟩⟩,⟨⟨Z929,(R Z5412 u56 56),Z929,Z929⟩,⟨Z1732,(R (R Z6963 u21 21) u85 85),Z1732,Z1732⟩,⟨Z2693,Z7319,Z2693,Z2693⟩,⟨Z3665,Z7813,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z187,Z4621,Z187,Z187⟩,⟨Z1147,(R Z5848 u56 56),Z1147,Z1147⟩,⟨(R (R Z2167 u74 74) u108 108),Z7086,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u121 Z2973 121),(R (R Z7495 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z645,(R (R (R Z4839 u8 8) u36 36) u72 72),Z645,Z645⟩,⟨(R u27 Z1400 27),Z6797,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2435,(R (R Z7176 u10 10) u74 74),Z2435,Z2435⟩,⟨(R Z3259 u123 123),(R (R Z7589 u21 21) u85 85),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z784,(R Z5047 u56 56),Z784,Z784⟩,⟨(R u27 Z1560 27),Z6891,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2583,(R (R Z7246 u10 10) u74 74),Z2583,Z2583⟩,⟨Z3472,Z7701,Z3472,Z3472⟩⟩,⟨⟨Z985,Z5535,Z985,Z985⟩,⟨(R u103 Z1798 103),Z6983,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7343,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1026,Z5674,Z1026,Z1026⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z7023,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R (R Z2827 u39 39) u56 56),Z7396,(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨Z300,(R (R Z4775 u8 8) u72 72),Z300,Z300⟩,⟨Z1202,Z6730,Z1202,Z1202⟩,⟨(R u44 Z2242 44),Z7110,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R (R Z3102 u108 108) u123 123),Z7522,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨(R Z696 u10 10),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1476,Z6820,Z1476,Z1476⟩,⟨Z2455,(R (R Z7198 u10 10) u74 74),Z2455,Z2455⟩,⟨Z3303,(R (R Z7618 u21 21) u85 85),Z3303,Z3303⟩⟩,⟨⟨(R Z828 u72 72),Z5178,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1625,(R (R Z6913 u10 10) u74 74),Z1625,Z1625⟩,⟨Z2626,(R (R Z7269 u10 10) u74 74),Z2626,Z2626⟩,⟨Z3569,Z7759,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,(R Z5756 u36 36),Z1095,Z1095⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R Z7041 u10 10) u74 74),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨Z2900,Z7424,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4799 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1242,(R (R Z6749 u10 10) u74 74),Z1242,Z1242⟩,⟨Z2341,Z7137,Z2341,Z2341⟩,⟨Z3175,Z7542,Z3175,Z3175⟩⟩,⟨⟨Z726,(R (R Z4889 u8 8) u72 72),Z726,Z726⟩,⟨Z1511,Z6843,Z1511,Z1511⟩,⟨(R u57 Z2499 57),(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3352,Z7643,Z3352,Z3352⟩⟩,⟨⟨Z909,(R Z5303 u56 56),Z909,Z909⟩,⟨Z1651,Z6949,Z1651,Z1651⟩,⟨Z2677,(R (R Z7291 u10 10) u74 74),Z2677,Z2677⟩,⟨Z3635,Z7789,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1135,(R (R Z5784 u36 36) u56 56),Z1135,Z1135⟩,⟨(R u44 Z2118 44),Z7064,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2939 121),Z7475,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4820 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1358 u74 74) u89 89),Z6767,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R Z2379 u102 102) u109 109),Z7164,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3205,(R (R Z7570 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨Z764,(R Z5014 u36 36),Z764,Z764⟩,⟨Z1537,Z6875,Z1537,Z1537⟩,⟨Z2567,(R (R Z7233 u10 10) u74 74),Z2567,Z2567⟩,⟨Z3403,Z7676,Z3403,Z3403⟩⟩,⟨⟨Z933,(R Z5466 u36 36),Z933,Z933⟩,⟨(R Z1737 u38 38),(R (R Z6968 u21 21) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2697,(R (R Z7323 u21 21) u85 85),Z2697,Z2697⟩,⟨Z3689,Z7817,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z191,(R (R Z4736 u8 8) u72 72),Z191,Z191⟩,⟨Z1158,(R Z5857 u56 56),Z1158,Z1158⟩,⟨(R u44 Z2175 44),Z7091,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2977 121),(R (R Z7499 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4846 u8 8) u72 72),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1404 27),Z6802,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2439,(R (R Z7180 u10 10) u74 74),Z2439,Z2439⟩,⟨Z3264,(R (R Z7594 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨(R Z799 u8 8),Z5082,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1580 91),Z6896,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2587,(R (R Z7251 u10 10) u74 74),Z2587,Z2587⟩,⟨Z3495,Z7727,Z3495,Z3495⟩⟩,⟨⟨Z999,(R (R Z5547 u36 36) u56 56),Z999,Z999⟩,⟨Z1847,Z6996,Z1847,Z1847⟩,⟨(R (R Z2779 u38 38) u56 56),Z7354,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3806,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1030,(R Z5710 u36 36),Z1030,Z1030⟩,⟨(R u103 (R u101 Z1988 101) 103),Z7027,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R Z2854 u117 117),Z7408,(R Z2854 u117 117),(R Z2854 u117 117)⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4781 u8 8) u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6734,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z2278 37),Z7115,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3111 57),Z7528,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z705,(R (R (R Z4872 u8 8) u56 56) u72 72),Z705,Z705⟩,⟨(R (R Z1495 u85 85) u89 89),Z6825,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2471,(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),Z2471,Z2471⟩,⟨Z3312,(R (R Z7622 u21 21) u85 85),Z3312,Z3312⟩⟩,⟨⟨(R u65 Z866 65),(R Z5187 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1631,Z6923,Z1631,Z1631⟩,⟨(R Z2644 u123 123),(R (R Z7279 u10 10) u74 74),(R Z2644 u123 123),(R Z2644 u123 123)⟩,⟨Z3577,Z7764,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z88,Z3839,Z88,Z88⟩,⟨Z1109,(R (R Z5764 u36 36) u56 56),Z1109,Z1109⟩,⟨(R u103 Z2043 103),(R (R Z7045 u10 10) u74 74),(R u103 Z2043 103),(R u103 Z2043 103)⟩,⟨Z2904,Z7435,Z2904,Z2904⟩⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1250 u72 72),(R (R Z6753 u10 10) u74 74),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2350 u38 38),Z7144,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3181,Z7552,Z3181,Z3181⟩⟩,⟨⟨Z733,(R (R (R Z4894 u8 8) u56 56) u72 72),Z733,Z733⟩,⟨Z1516,Z6850,Z1516,Z1516⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3373,Z7649,Z3373,Z3373⟩⟩,⟨⟨Z916,(R Z5375 u36 36),Z916,Z916⟩,⟨Z1655,Z6954,Z1655,Z1655⟩,⟨Z2683,(R (R Z7307 u21 21) u85 85),Z2683,Z2683⟩,⟨Z3642,Z7796,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3890,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1139,Z5793,Z1139,Z1139⟩,⟨(R u44 Z2129 44),Z7072,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2946,Z7480,Z2946,Z2946⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4825 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1381 91),Z6775,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2398,Z7168,Z2398,Z2398⟩,⟨Z3209,(R (R Z7575 u21 21) u85 85),Z3209,Z3209⟩⟩,⟨⟨Z773,(R Z5019 u36 36),Z773,Z773⟩,⟨Z1545,Z6879,Z1545,Z1545⟩,⟨Z2573,(R (R Z7237 u10 10) u74 74),Z2573,Z2573⟩,⟨Z3443,Z7682,Z3443,Z3443⟩⟩,⟨⟨(R u27 Z945 27),(R Z5472 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1761 u97 97) u102 102),Z6973,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u37 Z2708 37),(R (R Z7329 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3694,Z7836,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4744 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1180,(R Z5871 u56 56),Z1180,Z1180⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7096 u21 21) u85 85),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u121 Z2981 121),Z7503,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z673,(R (R Z4853 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1423 91),(R (R Z6806 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2443,(R (R Z7185 u10 10) u74 74),Z2443,Z2443⟩,⟨Z3271,(R (R Z7599 u21 21) u85 85),Z3271,Z3271⟩⟩,⟨⟨Z804,(R Z5111 u56 56),Z804,Z804⟩,⟨(R u91 Z1590 91),Z6900,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2592,(R (R Z7255 u10 10) u74 74),Z2592,Z2592⟩,⟨Z3512,Z7737,Z3512,Z3512⟩⟩,⟨⟨Z1003,Z5569,Z1003,Z1003⟩,⟨Z1854,Z7003,Z1854,Z1854⟩,⟨Z2797,Z7360,Z2797,Z2797⟩,Z3754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35122 ok35122)
