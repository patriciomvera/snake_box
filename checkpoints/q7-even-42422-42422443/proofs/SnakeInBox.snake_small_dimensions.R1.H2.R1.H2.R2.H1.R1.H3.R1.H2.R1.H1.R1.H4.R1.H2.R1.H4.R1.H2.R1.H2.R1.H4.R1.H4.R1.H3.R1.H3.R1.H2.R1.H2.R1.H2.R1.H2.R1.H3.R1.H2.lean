import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s22811 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981886984891613228) (lf 90117) (lf 90117)) (node (lf 11879653541) (lf 119854821228628) (lf 11879653541) (lf 11879653541)) (node (lf 1728595) (lf 1153040263003439142) (lf 1728595) (lf 1728595)) (lf 13872496543863466164312)) (node (node (lf 13624254603) (lf 17047076948) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 8191029985643268849676) (lf 12282405043) (lf 12282405043)) (node (lf 104576584816600607743361050) (lf 1153049061109858372) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162391)) (node (node (lf 10256777027746147745798) (lf 8855473082258443518004) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916399665325) (lf 8191327224318187470862) (lf 103916399665325) (lf 103916399665325)) (lf 131407277777095) (lf 3408249)) (node (node (lf 2214813711) (lf 119859250413652) (lf 2214813711) (lf 2214813711)) (node (lf 15638077641) (lf 1153043560464629782) (lf 15638077641) (lf 15638077641)) (lf 2089199) (lf 139651668041804))) (node (node (node (lf 1335435) (lf 94564443127852) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 9298140915524447191126) (lf 12550758539) (lf 12550758539)) (node (lf 102762974726248130400632852) (lf 8191291214212866113584) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14020088513050675216444)) (node (node (lf 7527046280383705464964) (lf 139654084280432) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337364) (lf 5534689832924518449166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398294605) (lf 1153049062720471132) (lf 51133398294605) (lf 51133398294605)) (lf 3260741)) (node (node (lf 5972959257) (lf 112162400534604) (lf 5972959257) (lf 5972959257)) (node (lf 401441) (lf 8117288049742616723476) (lf 401441) (lf 401441)) (lf 16175145191) (lf 8926167047)) (node (node (lf 6375530511) (lf 1080983769819512922) (lf 6375530511) (lf 6375530511)) (node (lf 51132727140365) (lf 1153035864151556122) (lf 51132727140365) (lf 51132727140365)) (lf 132507057660081) (lf 139652339114070))) (node (node (node (lf 319495) (lf 1135001672419639340) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 1144040763819868250) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976631447) (lf 1153024871048380472) (lf 122609976631447) (lf 122609976631447)) (lf 1153061709118619886)) (node (node (lf 10805715087) (lf 981886985428484148) (lf 10805715087) (lf 10805715087)) (node (lf 135801968320663) (lf 5903651735997144842254) (lf 135801968320663) (lf 135801968320663)) (lf 6376087639) (lf 3359063)) (node (node (lf 12550627467) (lf 117659958771798) (lf 12550627467) (lf 12550627467)) (node (lf 97926090784102505085681668) (lf 6789095455934860443670) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1958091) (lf 17047076999)) (node (node (lf 99517145063587) (lf 17047175288) (lf 99517145063587) (lf 99517145063587)) (node (lf 8707854107422429315212) (lf 8117360113933724549152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 111830139851395718072385586) (lf 17046741112))) (node (node (node (lf 1187973) (lf 12483674208) (lf 1187973) (lf 1187973)) (node (lf 8781442908838841073806) (lf 140754333909014) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53332287332377) (lf 7969930291925018607676) (lf 53332287332377) (lf 53332287332377)) (lf 3227913)) (node (node (lf 12013707411) (lf 98962489638964) (lf 12013707411) (lf 12013707411)) (node (lf 101717040857240) (lf 1153009475066789902) (lf 101717040857240) (lf 101717040857240)) (lf 12986944728738600517712) (lf 3440993)) (node (node (lf 12684894357) (lf 131953610129520) (lf 12684894357) (lf 12684894357)) (node (lf 5973286983) (lf 6789194535126662774806) (lf 5973286983) (lf 5973286983)) (lf 16175177901) (lf 138550680002684)) (node (node (lf 8486322021408760414342) (lf 981896877006602316) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1071971074081079438) (lf 7969930276531855818784) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 8389566517) (lf 810742497369554988)))) (node (node (node (node (lf 155659) (lf 102266125090860) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 131948912312404) (lf 15637815465) (lf 15637815465)) (node (lf 6107586579) (lf 8117396151526836600880) (lf 6107586579) (lf 6107586579)) (lf 13872496543862660726840)) (node (node (lf 11476885643) (lf 119858445156442) (lf 11476885643) (lf 11476885643)) (node (lf 12550856883) (lf 8191075021639542636556) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066907) (lf 1153049061244076102) (lf 122610245066907) (lf 122610245066907)) (lf 3309861)) (node (node (lf 963853893275631750) (lf 139650057306164) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 139100906021037) (lf 1153049057485979662) (lf 139100906021037) (lf 139100906021037)) (lf 135805189808295) (lf 3506553)) (node (node (lf 270359) (lf 12483231828) (lf 270359) (lf 270359)) (node (lf 1679563) (lf 7674566195271317061658) (lf 1679563) (lf 1679563)) (lf 62129454063665) (lf 9060483156))) (node (node (node (lf 1597603) (lf 8043744281021662281772) (lf 1597603) (lf 1597603)) (node (lf 33538393350157) (lf 139652338810966) (lf 33538393350157) (lf 33538393350157)) (node (lf 103367511432038939215151174) (lf 1153040263674527792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304224653533)) (node (node (lf 1187857) (lf 918834391621926964) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 1153002877996924942) (lf 134702591025301) (lf 134702591025301)) (lf 68725987057749) (lf 3342663)) (node (node (lf 12416393367) (lf 1080976072969683020) (lf 12416393367) (lf 12416393367)) (node (lf 3825606689) (lf 7231952420594004721684) (lf 3825606689) (lf 3825606689)) (lf 16175145161) (lf 94567060471852)) (node (node (lf 794657) (lf 126456320278624) (lf 794657) (lf 794657)) (node (lf 114912724082885) (lf 1153042461221421082) (lf 114912724082885) (lf 114912724082885)) (lf 141303419117745) (lf 1135026961925505114))) (node (node (node (lf 1368199) (lf 102266662404148) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 1144052858447954010) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 135804116066455) (lf 8117504242315940200504) (lf 135804116066455) (lf 135804116066455)) (lf 141304359002353)) (node (node (lf 11879456909) (lf 102266661961780) (lf 11879456909) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 7305604285601620901902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17114587351) (lf 3211609)) (node (node (lf 981886983751221386) (lf 1135024766056366166) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13758931139) (lf 8117261029244364079126) (lf 13758931139) (lf 13758931139)) (lf 1663147) (lf 139650056749061)) (node (node (lf 99517413531813) (lf 112156629172300) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027415695) (lf 7674674284960909033504) (lf 14027415695) (lf 14027415695)) (lf 2007219) (lf 102266259734572))) (node (node (node (lf 1253521) (lf 17047175342) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 140754334122032) (lf 1450033) (lf 1450033)) (node (lf 103972048137830297584074776) (lf 8117540273311982485564) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3178765)) (node (node (lf 14161207443) (lf 8043744285419708792884) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 7969786151448175050766) (lf 103916399583387) (lf 103916399583387)) (lf 12986944727638820388896) (lf 3309929)) (node (node (lf 14832607393) (lf 17047142520) (lf 14832607393) (lf 14832607393)) (node (lf 7047028805) (lf 6936804516513626652694) (lf 7047028805) (lf 7047028805)) (lf 16980484301) (lf 12483338336)) (node (node (lf 2751782949) (lf 1135019264605683788) (lf 2751782949) (lf 2751782949)) (node (lf 1712209) (lf 8117540257918819696672) (lf 1712209) (lf 1712209)) (lf 2007221) (lf 918834391085056044)))) (node (node (node (node (lf 1204357) (lf 7896125292435443646508) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 131949449314388) (lf 11745468587) (lf 11745468587)) (node (lf 14698569923) (lf 7969840213335401267248) (lf 14698569923) (lf 14698569923)) (lf 2072827)) (node (node (lf 9887652990688889487364) (lf 139652607885402) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 6936804511016068513804) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675162) (lf 8191345275000580702288) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244349)) (node (node (lf 1677910037) (lf 117660227911766) (lf 1677910037) (lf 1677910037)) (node (lf 16980091061) (lf 7969669061156398088212) (lf 16980091061) (lf 16980091061)) (lf 1108013067185733798) (lf 3375485)) (node (node (lf 778273) (lf 117660227207254) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 1153009475872096282) (lf 1663171) (lf 1663171)) (lf 13577312605488242360368) (lf 138547525812308))) (node (node (node (lf 303109) (lf 1144031964639707180) (lf 303109) (lf 303109)) (node (lf 103915728511147) (lf 139652339007574) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311441748167) (lf 1153049059767681072) (lf 119311441748167) (lf 119311441748167)) (lf 9445872513900345131228)) (node (node (lf 5435957263) (lf 100067638509620) (lf 5435957263) (lf 5435957263)) (node (lf 9002839869819446395028) (lf 6789077437138304417806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14832853197) (lf 3490125)) (node (node (lf 14563877013) (lf 117659958689876) (lf 14563877013) (lf 14563877013)) (node (lf 13356277955) (lf 7969840197942238478356) (lf 13356277955) (lf 13356277955)) (lf 893003) (lf 12483674245)) (node (node (lf 11476967587) (lf 17047175264) (lf 11476967587) (lf 11476967587)) (node (lf 130306155323589) (lf 6936714450018637217824) (lf 130306155323589) (lf 130306155323589)) (lf 9445818464107209818288) (lf 138547525812320))) (node (node (node (lf 598023) (lf 117659959410774) (lf 598023) (lf 598023)) (node (lf 97318524510351) (lf 138546787582048) (lf 97318524510351) (lf 97318524510351)) (node (lf 9076770979996205891734) (lf 8191327247407931654200) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249059056)) (node (node (lf 14027202705) (lf 7896125296833490157620) (lf 14027202705) (lf 14027202705)) (node (lf 3825639465) (lf 1153006176531857422) (lf 3825639465) (lf 3825639465)) (lf 53332690051105) (lf 3359067)) (node (node (lf 14832378011) (lf 119858982223962) (lf 14832378011) (lf 14832378011)) (node (lf 14430052551) (lf 6789122477532624715798) (lf 14430052551) (lf 14430052551)) (lf 7584194637) (lf 12483739781)) (node (node (lf 1324080283297005574) (lf 139651667624012) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 14966988943) (lf 1153022670414479392) (lf 14966988943) (lf 14966988943)) (lf 2056403) (lf 95669055127596))) (node (node (node (lf 1646745) (lf 112161863761996) (lf 1646745) (lf 1646745)) (node (lf 132503030849709) (lf 140754334449752) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564376728) (lf 1153042463503122492) (lf 14564376728) (lf 14564376728)) (lf 3326221)) (node (node (lf 1220629) (lf 1144031965176578100) (lf 1220629) (lf 1220629)) (node (lf 9224218816401005428890) (lf 8191183109130111352846) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15637979301) (lf 3408241)) (node (node (lf 14832607373) (lf 981896881435787340) (lf 14832607373) (lf 14832607373)) (node (lf 13490512069) (lf 8191201127926667378710) (lf 13490512069) (lf 13490512069)) (lf 7584211047) (lf 138550948454524)) (node (node (lf 7046766629) (lf 139651667918924) (lf 7046766629) (lf 7046766629)) (node (lf 12396644407632368042000) (lf 1153042461624074272) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7986798679) (lf 100067101638700)))) (node (node (node (node (lf 1204359) (lf 9298077842039919706156) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 139654889177172) (lf 11745452195) (lf 11745452195)) (node (lf 51133264076821) (lf 1153029268558086192) (lf 51133264076821) (lf 51133264076821)) (lf 2072701)) (node (node (lf 13758472331) (lf 17047076960) (lf 13758472331) (lf 13758472331)) (node (lf 33538930286613) (lf 1153035863212032012) (lf 33538930286613) (lf 33538930286613)) (node (lf 1810525) (lf 1153042465382170712) (lf 1810525) (lf 1810525)) (lf 3440961)) (node (node (lf 2214797333) (lf 131953879072880) (lf 2214797333) (lf 2214797333)) (node (lf 499761) (lf 6493974571253223391252) (lf 499761) (lf 499761)) (lf 62129454243881) (lf 3473789)) (node (node (lf 221199) (lf 1135024766324801622) (lf 221199) (lf 221199)) (node (lf 14698504331) (lf 7969822186842263846938) (lf 14698504331) (lf 14698504331)) (lf 132507191877809) (lf 117656804655190))) (node (node (node (lf 1351813) (lf 9298140892434703007788) (lf 1351813) (lf 1351813)) (node (lf 97318390243469) (lf 119854821277786) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110881943) (lf 7969840217733447778360) (lf 122610110881943) (lf 122610110881943)) (lf 9335178535360133824700)) (node (node (lf 3288604689) (lf 139650192015412) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 7969669057857863204878) (lf 101717107859607) (lf 101717107859607)) (lf 1826911) (lf 3375445)) (node (node (lf 7969822190145161576596) (lf 12214796372) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14161600707) (lf 1153040261795479572) (lf 14161600707) (lf 14161600707)) (lf 1958125) (lf 11678031992)) (node (node (lf 1351717) (lf 131953878564976) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132676) (lf 6789194540624220913696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 958547) (lf 1135033558995271782))) (node (node (node (lf 1187975) (lf 112162669707340) (lf 1187975) (lf 1187975)) (node (lf 96218744414351) (lf 139654083838064) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332287348821) (lf 1153043562746331192) (lf 53332287348821) (lf 53332287348821)) (lf 3547567)) (node (node (lf 1812127763) (lf 9298077846437966217268) (lf 1812127763) (lf 1812127763)) (node (lf 101717107974313) (lf 7674566188674247294990) (lf 101717107974313) (lf 101717107974313)) (lf 53332555800657) (lf 3490139)) (node (node (lf 12684845197) (lf 12214796384) (lf 12684845197) (lf 12684845197)) (node (lf 15503909063) (lf 8117288050842128351254) (lf 15503909063) (lf 15503909063)) (lf 7315497005) (lf 119858982330458)) (node (node (lf 127005875298467) (lf 9298122895628379537484) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966907023) (lf 8191201133424225517600) (lf 14966907023) (lf 14966907023)) (lf 8389599349) (lf 837768498280562732))) (node (node (node (lf 1812045835) (lf 11677728852) (lf 1812045835) (lf 1812045835)) (node (lf 1080961229026328744) (lf 5903597691702104670220) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1794139) (lf 1153035866970128452) (lf 1794139) (lf 1794139)) (lf 3227925)) (node (node (lf 12147925139) (lf 1144034164199866420) (lf 12147925139) (lf 12147925139)) (node (lf 8389107765) (lf 1153029266276384782) (lf 8389107765) (lf 8389107765)) (lf 129757942939812) (lf 3506545)) (node (node (lf 990895282853200012) (lf 112162669264972) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 14027399365) (lf 8191327228716233981974) (lf 14027399365) (lf 14027399365)) (lf 16175194287) (lf 112159246516300)) (node (node (lf 11342766245) (lf 1135024762163740756) (lf 11342766245) (lf 11342766245)) (node (lf 16174948497) (lf 1153024869706203172) (lf 16174948497) (lf 16174948497)) (lf 16577781975) (lf 139650191949868))))) (node (node (node (node (node (lf 90119) (lf 102266124894252) (lf 90119) (lf 90119)) (node (lf 12416524453) (lf 1135026961187029076) (lf 12416524453) (lf 12416524453)) (node (lf 5839167571) (lf 6936804530807277813808) (lf 5839167571) (lf 5839167571)) (lf 13872496543863466164280)) (node (node (lf 10403045515) (lf 117659421900886) (lf 10403045515) (lf 10403045515)) (node (lf 12550840499) (lf 1153003977374351372) (lf 12550840499) (lf 12550840499)) (node (lf 122610379350227) (lf 8560262136579375169606) (lf 122610379350227) (lf 122610379350227)) (lf 3211543)) (node (node (lf 118209782161559) (lf 1144040761269731380) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107381) (lf 1153040261392826382) (lf 12685107381) (lf 12685107381)) (lf 135805324288199) (lf 3424633)) (node (node (lf 270363) (lf 12483035220) (lf 270363) (lf 270363)) (node (lf 15638143177) (lf 1153049058022850582) (lf 15638143177) (lf 15638143177)) (lf 17114718383) (lf 117656804573268))) (node (node (node (lf 1597579) (lf 94566053740588) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 1144034166481567830) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 1153035865627951152) (lf 1761367) (lf 1761367)) (lf 14020088513050138345532)) (node (node (lf 1215980696489771014) (lf 17047076984) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 101716973740181) (lf 5682263785514463297550) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718605909) (lf 1153049062854688862) (lf 68725718605909) (lf 68725718605909)) (lf 3342661)) (node (node (lf 5973155865) (lf 963882482657837132) (lf 5973155865) (lf 5973155865)) (node (lf 4094107697) (lf 8191075026037589147668) (lf 4094107697) (lf 4094107697)) (lf 15638257865) (lf 95669055430700)) (node (node (lf 778263) (lf 119859250659418) (lf 778263) (lf 778263)) (node (lf 51132458639373) (lf 8191327230915257237530) (lf 51132458639373) (lf 51132458639373)) (lf 141303419314385) (lf 139652339130454))) (node (node (node (lf 581639) (lf 139649520238636) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 1144046261378089050) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 118211661586583) (lf 7969876246530466807864) (lf 118211661586583) (lf 118211661586583)) (lf 1153061709118619870)) (node (node (lf 11879456911) (lf 102266661765172) (lf 11879456911) (lf 11879456911)) (node (lf 828762948696850582) (lf 6493947546356924235790) (lf 828762948696850582) (lf 828762948696850582)) (lf 14967070935) (lf 3408215)) (node (node (lf 14698111115) (lf 1035945574254035030) (lf 14698111115) (lf 14698111115)) (node (lf 11953868501719538221060) (lf 7231817313704694988822) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1958059) (lf 98961684070407)) (node (node (lf 99517413499043) (lf 139654889685116) (lf 99517413499043) (lf 99517413499043)) (node (lf 8707854109071898083468) (lf 8191147090228696973344) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023669) (lf 17046757496))) (node (node (node (lf 1253509) (lf 131953879007344) (lf 1253509) (lf 1253509)) (node (lf 1071953480082866318) (lf 140754333941786) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 66526426865737) (lf 8117504244514963456060) (lf 66526426865737) (lf 66526426865737)) (lf 3260681)) (node (node (lf 14161191059) (lf 98964100251700) (lf 14161191059) (lf 14161191059)) (node (lf 833265998702641304) (lf 1153011674090078222) (lf 833265998702641304) (lf 833265998702641304)) (lf 12986944728738600517664) (lf 3473761)) (node (node (lf 14832378005) (lf 1135039059707527280) (lf 14832378005) (lf 14832378005)) (node (lf 7047028807) (lf 7969786155846221561878) (lf 7047028807) (lf 7047028807)) (lf 2072813) (lf 17047142533)) (node (node (lf 8486322024707362447494) (lf 9298140910026889052236) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1071978771065159822) (lf 8117504229121800667168) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 7852433461) (lf 810742498980167724)))) (node (node (node (node (lf 548875) (lf 1135009372222488620) (lf 548875) (lf 548875)) (node (lf 15637881001) (lf 138546787385428) (lf 15637881001) (lf 15637881001)) (node (lf 14698602707) (lf 8191183127821809025072) (lf 14698602707) (lf 14698602707)) (lf 13872496542763149099064)) (node (node (lf 13624369291) (lf 1080983769014206554) (lf 13624369291) (lf 13624369291)) (node (lf 12282388643) (lf 1153011673955860492) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 8117540284307098763344) (lf 122610245001371) (lf 122610245001371)) (lf 3162407)) (node (node (lf 963870386017198214) (lf 1144052855897817140) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16980091067) (lf 5682272796012252938260) (lf 16980091067) (lf 16980091067)) (lf 1108016365787996358) (lf 3539321)) (node (node (lf 6375612439) (lf 138550948364372) (lf 6375612439) (lf 6375612439)) (node (lf 13758980291) (lf 7969714100451206758426) (lf 13758980291) (lf 13758980291)) (lf 13577312605488510992464) (lf 126452897726548))) (node (node (node (lf 7158066364012550996100) (lf 963864884700430380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 1080981566367072342) (lf 33538124849165) (lf 33538124849165)) (node (lf 103367511432038939215151126) (lf 8191345257408394657840) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304224653501)) (node (node (lf 1140973581) (lf 100067638411316) (lf 1140973581) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 5682272792713718054926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 68725987057741) (lf 3391821)) (node (node (lf 14563877015) (lf 112162400829516) (lf 14563877015) (lf 14563877015)) (node (lf 1441184869865881632) (lf 7969822183543728963604) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 16175145129) (lf 139649520558124)) (node (node (lf 10805772432) (lf 131953878499424) (lf 10805772432) (lf 10805772432)) (node (lf 121510062301387) (lf 1153043560733065242) (lf 121510062301387) (lf 121510062301387)) (lf 9445818464107210014928) (lf 139652607549530))) (node (node (node (lf 1630343) (lf 98967724425268) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 1135033558256894048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9076798002144061571270) (lf 8191291218610912624696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304291885296)) (node (node (lf 14026940557) (lf 1135009372759359540) (lf 14026940557) (lf 14026940557)) (node (lf 1107986675685179542) (lf 7674539167076483022862) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 139652943790294) (lf 3227993)) (node (node (lf 10805797013) (lf 139652339515478) (lf 10805797013) (lf 10805797013)) (node (lf 918844288368394372) (lf 8191048005539336503318) (lf 918844288368394372) (lf 918844288368394372)) (lf 1126030764565676202) (lf 139650057412660)) (node (node (lf 12148088997) (lf 1080976068271833164) (lf 12148088997) (lf 12148088997)) (node (lf 14966988999) (lf 7969822190140798730272) (lf 14966988999) (lf 14966988999)) (lf 2056439) (lf 918829993038544940))) (node (node (node (lf 1384593) (lf 112161863663692) (lf 1384593) (lf 1384593)) (node (lf 3288703017) (lf 140754334220348) (lf 3288703017) (lf 3288703017)) (node (lf 103972048137830297449857048) (lf 8191327249606954909756) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3195149)) (node (node (lf 12013756563) (lf 963869282746941492) (lf 12013756563) (lf 12013756563)) (node (lf 1126003273486450858) (lf 8191147080333092323342) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 843875) (lf 3359083)) (node (node (lf 12684796045) (lf 139654889652348) (lf 12684796045) (lf 12684796045)) (node (lf 5973352521) (lf 8117396137233185439766) (lf 5973352521) (lf 5973352521)) (lf 16980484269) (lf 12483354720)) (node (node (lf 3825541159) (lf 139651667722316) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192781) (lf 8191327234213792120864) (lf 62128917192781) (lf 62128917192781)) (lf 2023543) (lf 100067101540396)))) (node (node (node (node (lf 1335429) (lf 8043699245025388494892) (lf 1335429) (lf 1335429)) (node (lf 11611234467) (lf 139654083772500) (lf 11611234467) (lf 11611234467)) (node (lf 14698569875) (lf 8117414165925346115632) (lf 14698569875) (lf 14698569875)) (lf 2089211)) (node (node (lf 9887797105876965343236) (lf 131953073193056) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1482805) (lf 1153024868095590412) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029609626) (lf 1153042464845299792) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277117)) (node (node (lf 2214797335) (lf 119859251167322) (lf 2214797335) (lf 2214797335)) (node (lf 16980091053) (lf 5903651739295679725588) (lf 16980091053) (lf 16980091053)) (lf 1108016365720617126) (lf 3391869)) (node (node (lf 1812127759) (lf 1035945574522470486) (lf 1812127759) (lf 1812127759)) (node (lf 1794251) (lf 7969786158045244817434) (lf 1794251) (lf 1794251)) (lf 13577312604388730732592) (lf 17046741076))) (node (node (node (lf 565253) (lf 981879283209945132) (lf 565253) (lf 565253)) (node (lf 97318390292621) (lf 1144052858179518550) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441748119) (lf 7231970454783723536440) (lf 119311441748119) (lf 119311441748119)) (lf 9445872513900345131196)) (node (node (lf 2214731789) (lf 1080963978207559732) (lf 2214731789) (lf 2214731789)) (node (lf 9002857884217955877012) (lf 6936651389728249266190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16980353243) (lf 3244369)) (node (node (lf 12416458905) (lf 119858981978196) (lf 12416458905) (lf 12416458905)) (node (lf 13624713411) (lf 1153024868632461332) (lf 13624713411) (lf 13624713411)) (lf 909387) (lf 11678031956)) (node (node (lf 11476983971) (lf 126456320426086) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 8117306070738196004896) (lf 114912724033677) (lf 114912724033677)) (lf 9445818464106941382832) (lf 17046741088))) (node (node (node (lf 598033) (lf 12215238752) (lf 598033) (lf 598033)) (node (lf 97318524477583) (lf 17046634592) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798002144061472918) (lf 1153040264211398712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249042672)) (node (node (lf 1204243) (lf 8043699249423435006004) (lf 1204243) (lf 1204243)) (node (lf 3825639449) (lf 6493974567954688507918) (lf 3825639449) (lf 3825639449)) (lf 53332690018385) (lf 3391835)) (node (node (lf 10403094669) (lf 1135026965079621722) (lf 10403094669) (lf 10403094669)) (node (lf 14430036163) (lf 6936696430122569564182) (lf 14430036163) (lf 14430036163)) (lf 7584194605) (lf 112162400952396)) (node (node (lf 100617059377319) (lf 8043744298613848326220) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040730767) (lf 7674692299359418548256) (lf 16040730767) (lf 16040730767)) (lf 2056371) (lf 1135002775152721964))) (node (node (node (lf 1646761) (lf 139651668361292) (lf 1646761) (lf 1646761)) (node (lf 132503030833321) (lf 140754334482524) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311374549144) (lf 1153043563014766652) (lf 119311374549144) (lf 119311374549144)) (lf 3162383)) (node (node (lf 10182836929063844724740) (lf 981883681256456244) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126002723126591642) (lf 1153022669206519822) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16443285669) (lf 3441009)) (node (node (lf 846764701211852940) (lf 112162669068364) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14027399367) (lf 1153024868766679062) (lf 14027399367) (lf 14027399367)) (lf 16175194343) (lf 17047175301)) (node (node (lf 3825606697) (lf 1144052857508429900) (lf 3825606697) (lf 3825606697)) (node (lf 12396716465226405969936) (lf 1153043561135718432) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 17114783975) (lf 1080963977670688812)))) (node (node (node (node (lf 1335431) (lf 1144026467081486380) (lf 1335431) (lf 1335431)) (node (lf 12550791339) (lf 981902372954128470) (lf 12550791339) (lf 12550791339)) (node (lf 48933972254741) (lf 1153030368069730352) (lf 48933972254741) (lf 48933972254741)) (lf 68727329366109)) (node (node (lf 11611021453) (lf 139653413191782) (lf 11611021453) (lf 11611021453)) (node (lf 31339638464533) (lf 8117540246923703418892) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555817045) (lf 1153043564893814872) (lf 53332555817045) (lf 53332555817045)) (lf 3473729)) (node (node (lf 3825410069) (lf 12483739768) (lf 3825410069) (lf 3825410069)) (node (lf 499745) (lf 6789122476433113088020) (lf 499745) (lf 499745)) (lf 66528037642281) (lf 3506557)) (node (node (lf 6375563279) (lf 139652339548246) (lf 6375563279) (lf 6375563279)) (node (lf 1679437) (lf 8117396139432208695322) (lf 1679437) (lf 1679437)) (lf 132507057856721) (lf 1035945570965700694))) (node (node (node (lf 1613957) (lf 1144034163662995500) (lf 1613957) (lf 1613957)) (node (lf 130304812916909) (lf 1135026961187078234) (lf 130304812916909) (lf 130304812916909)) (node (lf 135804250415303) (lf 8117414170323392626744) (lf 135804250415303) (lf 135804250415303)) (lf 141304358953183)) (node (node (lf 5436088337) (lf 918836590645182516) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669479) (lf 8117243010447808053262) (lf 135802102669479) (lf 135802102669479)) (lf 53332690034775) (lf 3391829)) (node (node (lf 1269787) (lf 138550679928916) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 1153042460818767892) (lf 14161633475) (lf 14161633475)) (lf 2056429) (lf 138550143131772)) (node (node (lf 29140078370853) (lf 1135039059975962736) (lf 29140078370853) (lf 29140078370853)) (node (lf 8117504253868195217548) (lf 6936768493214165762080) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974931) (lf 139653412872294))) (node (node (node (lf 1253511) (lf 12483674196) (lf 1253511) (lf 1253511)) (node (lf 131403384938639) (lf 1144052859924349040) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526426882133) (lf 1153049060304551992) (lf 66526426882133) (lf 66526426882133)) (lf 3383707)) (node (node (lf 5570256915) (lf 1144026467618357300) (lf 5570256915) (lf 5570256915)) (node (lf 101717107974297) (lf 7969714093854136991758) (lf 101717107974297) (lf 101717107974297)) (lf 53332555800609) (lf 3318163)) (node (node (lf 14832328845) (lf 138550679928928) (lf 14832328845) (lf 14832328845)) (node (lf 8486466154191170060422) (lf 8191075027137100775446) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1974509) (lf 12214919264)) (node (node (lf 127005875364007) (lf 1144031966787190860) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040845455) (lf 1153024869437767712) (lf 16040845455) (lf 16040845455)) (lf 8121131093) (lf 810742496564248620))) (node (node (node (lf 9597722763) (lf 131953073193044) (lf 9597722763) (lf 9597722763)) (node (lf 1080961229026328720) (lf 6493893502061884063756) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 104576584825608357357961290) (lf 8191327254005001420868) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3277077)) (node (node (lf 12147957909) (lf 98964100350004) (lf 12147957909) (lf 12147957909)) (node (lf 8389107757) (lf 1153030365788028942) (lf 8389107757) (lf 8389107757)) (lf 134155989450916) (lf 3424627)) (node (node (lf 990895282450497676) (lf 1135019268766662732) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14564270277) (lf 1153040261929697302) (lf 14564270277) (lf 14564270277)) (lf 17114718439) (lf 1080976069815566412)) (node (node (lf 11879653543) (lf 139652338729044) (lf 11879653543) (lf 11879653543)) (node (lf 132505178579145) (lf 1153018272770555942) (lf 132505178579145) (lf 132505178579145)) (lf 16577781943) (lf 918836590108311596))))) (node (node (node (node (node (lf 155655) (lf 1035930180420157484) (lf 155655) (lf 155655)) (node (lf 15637749925) (lf 139652607197268) (lf 15637749925) (lf 15637749925)) (node (lf 6107603027) (lf 7674674293757002055728) (lf 6107603027) (lf 6107603027)) (lf 13872496543863466033208)) (node (node (lf 11476787339) (lf 117659422097494) (lf 11476787339) (lf 11476787339)) (node (lf 12148170915) (lf 6493974566855176880140) (lf 12148170915) (lf 12148170915)) (node (lf 122610379350171) (lf 1153040265150922822) (lf 122610379350171) (lf 122610379350171)) (lf 3277079)) (node (node (lf 118209782145171) (lf 1080962874669400116) (lf 118209782145171) (lf 118209782145171)) (node (lf 139100906021045) (lf 1153042460416114702) (lf 139100906021045) (lf 139100906021045)) (lf 135805324288167) (lf 3449251)) (node (node (lf 6375612443) (lf 126456320278612) (lf 6375612443) (lf 6375612443)) (node (lf 1663051) (lf 6493974574551758274586) (lf 1663051) (lf 1663051)) (lf 1958063) (lf 119855827861588))) (node (node (node (lf 1335443) (lf 1135001672419541036) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 1080981565830070358) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232775720983) (lf 8117540266714912718896) (lf 52232775720983) (lf 52232775720983)) (lf 114852565098911132447113276)) (node (node (lf 11745222795) (lf 139654889586812) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447573) (lf 5903624714399380570126) (lf 103916265447573) (lf 103916265447573)) (lf 68725718605901) (lf 3162439)) (node (node (lf 10268893333) (lf 981896881167351884) (lf 10268893333) (lf 10268893333)) (node (lf 4094107681) (lf 1153018271562596372) (lf 4094107681) (lf 4094107681)) (lf 15638257833) (lf 918828890909671468)) (node (node (lf 778255) (lf 1135026965348057178) (lf 778255) (lf 778255)) (node (lf 100344827939109294114947140) (lf 1153040262198132762) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 141303419314353) (lf 119855827910746))) (node (node (node (lf 1171591) (lf 139649520435244) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488486564) (lf 1135026961187274842) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609976533143) (lf 8117450199120411656248) (lf 122609976533143) (lf 122609976533143)) (lf 1153061709118554334)) (node (node (lf 14026940559) (lf 1035930180957028404) (lf 14026940559) (lf 14026940559)) (node (lf 1107986675685277862) (lf 6789095451536813932558) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 140202699612375) (lf 3424599)) (node (node (lf 14698373275) (lf 1080981570527821910) (lf 14698373275) (lf 14698373275)) (node (lf 11953868503918762827780) (lf 7674539171474529533974) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 2056395) (lf 98964099989511)) (node (node (lf 11611185315) (lf 963882476215369804) (lf 11611185315) (lf 11611185315)) (node (lf 14027415751) (lf 1153018272367902752) (lf 14027415751) (lf 14027415751)) (lf 2056437) (lf 139654889250940))) (node (node (node (lf 1384581) (lf 12483674232) (lf 1384581) (lf 1384581)) (node (lf 1071953480082833550) (lf 140754333990944) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 103971162662587912732344344) (lf 8191291220809935880252) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3293449)) (node (node (lf 10403111059) (lf 1135006070466052148) (lf 10403111059) (lf 10403111059)) (node (lf 101717040758936) (lf 1153012773601722382) (lf 101717040758936) (lf 101717040758936)) (lf 12986944728738600452128) (lf 3490145)) (node (node (lf 12684894349) (lf 139654084345968) (lf 12684894349) (lf 12684894349)) (node (lf 5436416069) (lf 8191147084731138834454) (lf 5436416069) (lf 5436416069)) (lf 1941709) (lf 12483338324)) (node (node (lf 8486322024707295297670) (lf 1144034165810479180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978771065127054) (lf 8191291205416773091360) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2072821) (lf 1144013272941756460)))) (node (node (node (node (lf 286739) (lf 139650460385324) (lf 286739) (lf 286739)) (node (lf 8560118009301034123428) (lf 17046437972) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14430134467) (lf 1153022671488221232) (lf 14430134467) (lf 14430134467)) (lf 1024123)) (node (node (lf 7453250302387237781643) (lf 119858445353050) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 8191147079233580695564) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 8191327260602071187536) (lf 120410684874907) (lf 120410684874907)) (lf 3457325)) (node (node (lf 963870385950048390) (lf 112162669772876) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058221) (lf 5903633724897170210836) (lf 12685058221) (lf 12685058221)) (lf 1108016365787996326) (lf 3187075)) (node (node (lf 270351) (lf 17047175252) (lf 270351) (lf 270351)) (node (lf 14698520779) (lf 8117288053041151606810) (lf 14698520779) (lf 14698520779)) (lf 13577312605488510992432) (lf 8053751815))) (node (node (node (lf 106501) (lf 8855401020266358947884) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651620) (lf 1144046261109653590) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 103367511405016791359471638) (lf 1153042462697816112) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 141304224522429)) (node (node (lf 2214731791) (lf 963870387895713844) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424759972) (lf 5903633721598635327502) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 68725718556749) (lf 3440973)) (node (node (lf 10805780629) (lf 1135019268498227276) (lf 10805780629) (lf 10805780629)) (node (lf 1597507) (lf 8117396136133673811988) (lf 1597507) (lf 1597507)) (lf 1080992019110232232) (lf 98967724531764)) (node (node (lf 2617548835) (lf 12483231840) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082829) (lf 1153049058291286042) (lf 114912724082829) (lf 114912724082829)) (lf 9445818464107210014896) (lf 139652607565914))) (node (node (node (lf 139271) (lf 139650057748532) (lf 139271) (lf 139271)) (node (lf 8707709976289488437388) (lf 139653412601952) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8191327264458147414166) (lf 1153035866164822072) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249059068)) (node (node (lf 11879587985) (lf 139650460450868) (lf 11879587985) (lf 11879587985)) (node (lf 1107986125593821334) (lf 7969687072256372719630) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 53332690051161) (lf 3277145)) (node (node (lf 10805797005) (lf 119858982027354) (lf 10805797005) (lf 10805797005)) (node (lf 1630279) (lf 1153006177068728342) (lf 1630279) (lf 1630279)) (lf 1941613) (lf 139650056749063)) (node (node (lf 12148121765) (lf 112158239785036) (lf 12148121765) (lf 12148121765)) (node (lf 14027382927) (lf 8117396142730743578656) (lf 14027382927) (lf 14027382927)) (lf 2023635) (lf 95669055029292))) (node (node (node (lf 1646737) (lf 963882482120966220) (lf 1646737) (lf 1646737)) (node (lf 7583703085) (lf 140754334302278) (lf 7583703085) (lf 7583703085)) (node (lf 14564376776) (lf 1153040264479834172) (lf 14564376776) (lf 14564376776)) (lf 3244301)) (node (node (lf 14161240211) (lf 8855401024664405458996) (lf 14161240211) (lf 14161240211)) (node (lf 1126003273486450842) (lf 1153018271159943182) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16443580613) (lf 3285391)) (node (node (lf 14832279693) (lf 112162668970060) (lf 14832279693) (lf 14832279693)) (node (lf 7047094345) (lf 8191183113528157863958) (lf 7047094345) (lf 7047094345)) (lf 15906480301) (lf 12483338360)) (node (node (lf 7046766631) (lf 1144046260438564940) (lf 7046766631) (lf 7046766631)) (node (lf 53331750395921) (lf 1153040262600785952) (lf 53331750395921) (lf 53331750395921)) (lf 8121147495) (lf 963870387358842924)))) (node (node (node (node (lf 1597573) (lf 918828888426643500) (lf 1597573) (lf 1597573)) (node (lf 12550774955) (lf 138546787582036) (lf 12550774955) (lf 12550774955)) (node (lf 981902380672499858) (lf 8191201142220318539824) (lf 981902380672499858) (lf 981902380672499858)) (lf 2056411)) (node (node (lf 9887797121270329483268) (lf 11677925472) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339638579221) (lf 1153029266142167052) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224362949183415074970) (lf 1153043564356943952) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3350935)) (node (node (lf 3825410071) (lf 12483739744) (lf 3825410071) (lf 3825410071)) (node (lf 1135011022429913260) (lf 6493947549655459119124) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1908841) (lf 3416479)) (node (node (lf 221207) (lf 1080981570796257366) (lf 221207) (lf 221207)) (node (lf 1663115) (lf 1153018271965249562) (lf 1663115) (lf 1663115)) (lf 132507192074449) (lf 17046757460))) (node (node (node (lf 1155205) (lf 8855419034664868462636) (lf 1155205) (lf 1155205)) (node (lf 95119232770189) (lf 1035947767908532314) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110881991) (lf 7305757431078695960632) (lf 122610110881991) (lf 122610110881991)) (lf 9445872513900345000124)) (node (node (lf 3288473613) (lf 100067638706228) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 7231799294908138962958) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16980353229) (lf 3260753)) (node (node (lf 14563942553) (lf 12214599764) (lf 14563942553) (lf 14563942553)) (node (lf 14161584323) (lf 8191291198819703324692) (lf 14161584323) (lf 14161584323)) (lf 614443) (lf 117659422220374)) (node (node (lf 12013854883) (lf 1135033562417823846) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301325) (lf 8191093047033168429088) (lf 121510062301325) (lf 121510062301325)) (lf 9445818463007429755056) (lf 17046757472))) (node (node (node (lf 598057) (lf 131953610571888) (lf 598057) (lf 598057)) (node (lf 131403519221927) (lf 139654889177184) (lf 131403519221927) (lf 131403519221927)) (node (lf 9076798001593970114710) (lf 8191345261806441168952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3416479)) (node (node (lf 1543675923) (lf 918833286473154612) (lf 1543675923) (lf 1543675923)) (node (lf 8120639541) (lf 6789122473134578204686) (lf 8120639541) (lf 8120639541)) (lf 53332690018337) (lf 3440987)) (node (node (lf 12684845205) (lf 139652607950938) (lf 12684845205) (lf 12684845205)) (node (lf 15503777987) (lf 7674566193072293806102) (lf 15503777987) (lf 15503777987)) (lf 8389501005) (lf 12214902868)) (node (node (lf 127005875314855) (lf 963882476886474828) (lf 127005875314855) (lf 127005875314855)) (node (lf 14966939847) (lf 7969840204539308245024) (lf 14966939847) (lf 14966939847)) (lf 1728691) (lf 139649655078956))) (node (node (node (lf 7379454317793767374980) (lf 117659421818964) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132503030833297) (lf 140754334580840) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311374549144) (lf 1153049060572987452) (lf 119311374549144) (lf 119311374549144)) (lf 3178773)) (node (node (lf 10182981044251920580612) (lf 981883682867068980) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548349) (lf 8191201123528620867598) (lf 1548349) (lf 1548349)) (lf 134156258181316) (lf 3457393)) (node (node (lf 990879889287708812) (lf 1035940076964331596) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14564270279) (lf 1153030366324899862) (lf 14564270279) (lf 14564270279)) (lf 17114734831) (lf 963882476215304199)) (node (node (lf 7046832169) (lf 981902372551442516) (lf 7046832169) (lf 7046832169)) (node (lf 16174948557) (lf 1153049058693939232) (lf 16174948557) (lf 16174948557)) (lf 17114783959) (lf 100067101835308)))) (node (node (node (node (lf 1597575) (lf 963864884029325356) (lf 1597575) (lf 1597575)) (node (lf 11745452171) (lf 8855419057754612645974) (lf 11745452171) (lf 11745452171)) (node (lf 51132995510293) (lf 7969930285327948841008) (lf 51132995510293) (lf 51132995510293)) (lf 14020088513050675347548)) (node (node (lf 13758505101) (lf 131953073258608) (lf 13758505101) (lf 13758505101)) (node (lf 33538661720085) (lf 1153040261258608652) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555817037) (lf 1153049062452035672) (lf 53332555817037) (lf 53332555817037)) (lf 3522881)) (node (node (lf 5972893717) (lf 138550948839548) (lf 5972893717) (lf 5972893717)) (node (lf 466993) (lf 6936696429023057936404) (lf 466993) (lf 466993)) (lf 13282196222757367775272) (lf 3539325)) (node (node (lf 778267) (lf 119859250462810) (lf 778267) (lf 778267)) (node (lf 51132727140421) (lf 1153022670011826202) (lf 51132727140421) (lf 51132727140421)) (lf 141303419347153) (lf 1035945571099918422))) (node (node (node (lf 122887) (lf 1080958476085887020) (lf 122887) (lf 122887)) (node (lf 130304007577741) (lf 139652607246426) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441649815) (lf 8191201146618365050936) (lf 119311441649815) (lf 119311441649815)) (lf 141304358887647)) (node (node (lf 5436219409) (lf 102266661666868) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669463) (lf 8191029986742780477454) (lf 135802102669463) (lf 135802102669463)) (lf 6510338139) (lf 3424597)) (node (node (lf 12550627475) (lf 17047142484) (lf 12550627475) (lf 12550627475)) (node (lf 945866985711370435) (lf 5903651740395191353366) (lf 945866985711370435) (lf 945866985711370435)) (lf 1941707) (lf 138550143148156)) (node (node (lf 88253503491431971867082756) (lf 139654084378736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707800064226900869260) (lf 7674638256163890004000) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974899) (lf 139654083960944))) (node (node (node (lf 1384583) (lf 117660227846230) (lf 1384583) (lf 1384583)) (node (lf 792729753094504590) (lf 139654889177208) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 66526963769431) (lf 1153029269363392572) (lf 66526963769431) (lf 66526963769431)) (lf 3178761)) (node (node (lf 10134659219) (lf 963869282075836468) (lf 10134659219) (lf 10134659219)) (node (lf 833265998702641304) (lf 8117288046444081840142) (lf 833265998702641304) (lf 833265998702641304)) (lf 53332555735073) (lf 3375457)) (node (node (lf 14832607387) (lf 17047142496) (lf 14832607387) (lf 14832607387)) (node (lf 4899528773) (lf 1153009475603660822) (lf 4899528773) (lf 4899528773)) (lf 16980517101) (lf 131953610236016)) (node (node (lf 6715398561535624495238) (lf 981896875395989580) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1071978771065159878) (lf 8191237162221244547104) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 8121131061) (lf 7896017206044386557996))) (node (node (node (lf 10403029131) (lf 11677925460) (lf 10403029131) (lf 10403029131)) (node (lf 1080961229026295952) (lf 8190993956846249820172) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 104576584825608357357961242) (lf 1153040265016705092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293461)) (node (node (lf 810731505810817156) (lf 1135006070466150452) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570810925) (lf 1153035863346249742) (lf 68723570810925) (lf 68723570810925)) (lf 134156257886372) (lf 3252619)) (node (node (lf 990895282853150860) (lf 139651668459596) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 15638012101) (lf 8191345243114743496726) (lf 15638012101) (lf 15638012101)) (lf 1958119) (lf 112159246712908)) (node (node (lf 12416524455) (lf 119853210615892) (lf 12416524455) (lf 12416524455)) (node (lf 132505178579089) (lf 1153024869840420902) (lf 132505178579089) (lf 132505178579089)) (lf 16577650871) (lf 102266124795948))))) (node (node (node (node (node (lf 548871) (lf 1080966176693944364) (lf 548871) (lf 548871)) (node (lf 12416589993) (lf 126450683084884) (lf 12416589993) (lf 12416589993)) (node (lf 6107619411) (lf 7969822198936891752496) (lf 6107619411) (lf 6107619411)) (lf 113643491687329514818043960)) (node (node (lf 13624270987) (lf 139652339449942) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 8117288045344570212364) (lf 12148170899) (lf 12148170899)) (node (lf 121510733373595) (lf 1153042464174211142) (lf 121510733373595) (lf 121510733373595)) (lf 3178789)) (node (node (lf 819738705199775878) (lf 1135006070466347060) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12685107373) (lf 1153043559927758862) (lf 12685107373) (lf 12685107373)) (lf 128108608413863) (lf 3473785)) (node (node (lf 2214780943) (lf 131953878499412) (lf 2214780943) (lf 2214780943)) (node (lf 6107537483) (lf 6789122479731647971354) (lf 6107537483) (lf 6107537483)) (lf 1974385) (lf 8926265428))) (node (node (node (lf 1597587) (lf 139649520140332) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 1135024762163822678) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 8191327243009885143088) (lf 48934106488855) (lf 48934106488855)) (lf 141304224719069)) (node (node (lf 783705509597364358) (lf 102266796671028) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973625493) (lf 8191020979543525720078) (lf 101716973625493) (lf 101716973625493)) (lf 53332555767885) (lf 3211591)) (node (node (lf 10805780631) (lf 112162400632908) (lf 10805780631) (lf 10805780631)) (node (lf 4094042145) (lf 6936804515414115024916) (lf 4094042145) (lf 4094042145)) (lf 132506789404841) (lf 94566926254124)) (node (node (lf 1318945) (lf 139652607983706) (lf 1318945) (lf 1318945)) (node (lf 100344827939109294114947084) (lf 8191345245313766752282) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132506789224625) (lf 1035947770123173978))) (node (node (node (lf 1237127) (lf 1144052855360946220) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 139652607443034) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 135804653068439) (lf 7969930289725995352120) (lf 135804653068439) (lf 135804653068439)) (lf 1148555360443678942)) (node (node (lf 10805715085) (lf 1080966177230815284) (lf 10805715085) (lf 10805715085)) (node (lf 1107986675685277846) (lf 7231817309306648477710) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 17114587355) (lf 3490135)) (node (node (lf 120409073868947) (lf 117659958968406) (lf 120409073868947) (lf 120409073868947)) (node (lf 13490495683) (lf 7969687076654419230742) (lf 13490495683) (lf 13490495683)) (lf 2056363) (lf 98965107179572)) (node (node (lf 12148056227) (lf 981896874993287244) (lf 12148056227) (lf 12148056227)) (node (lf 14966989003) (lf 6936804522011184791584) (lf 14966989003) (lf 14966989003)) (lf 2007251) (lf 139654889267324))) (node (node (node (lf 1646725) (lf 138550948774012) (lf 1646725) (lf 1646725)) (node (lf 1071952929991475342) (lf 140754334040102) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103972048106303450790821912) (lf 1153035866433257532) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3326217)) (node (node (lf 12013723795) (lf 139650057011252) (lf 12013723795) (lf 12013723795)) (node (lf 101716906541208) (lf 6789194530728616263694) (lf 101716906541208) (lf 101716906541208)) (lf 12986944728738332016672) (lf 3514795)) (node (node (lf 14832377997) (lf 138550679928952) (lf 14832377997) (lf 14832377997)) (node (lf 5973286981) (lf 1153018271696814102) (lf 5973286981) (lf 5973286981)) (lf 1941677) (lf 119859250782298)) (node (node (lf 1384489) (lf 112158239883340) (lf 1384489) (lf 1384489)) (node (lf 1071978770662473870) (lf 1153035864554209312) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16980549813) (lf 102266796605484)))) (node (node (node (node (lf 1138821) (lf 918828887621337132) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1135033558256894036) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 7674692308155511570480) (lf 14430134419) (lf 14430134419)) (lf 1007707)) (node (node (lf 1155085) (lf 1135026964542750810) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 1153018271025725452) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029675210) (lf 1153040265822011472) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424565)) (node (node (lf 1253401) (lf 12483739732) (lf 1253401) (lf 1253401)) (node (lf 139100905971885) (lf 6493929535256949604372) (lf 139100905971885) (lf 139100905971885)) (lf 1071984270166769830) (lf 3219847)) (node (node (lf 6375612431) (lf 981902378993926230) (lf 6375612431) (lf 6375612431)) (node (lf 13758980235) (lf 8191075029336124031002) (lf 13758980235) (lf 13758980235)) (lf 13577312605488510795824) (lf 138546787287047))) (node (node (node (lf 172037) (lf 963864886311043116) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651596) (lf 1135024762164019286) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122610110882003) (lf 1153043562209460272) (lf 122610110882003) (lf 122610110882003)) (lf 139104664395965)) (node (node (lf 3288473615) (lf 981884786405228596) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759956) (lf 6493929531958414721038) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 139103053766861) (lf 3457357)) (node (node (lf 12416393365) (lf 139651668426828) (lf 12416393365) (lf 12416393365)) (node (lf 4765294659) (lf 1153022669609173012) (lf 4765294659) (lf 4765294659)) (lf 909421) (lf 12215238791)) (node (node (lf 11208532131) (lf 138550948364384) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301381) (lf 6789140497428692369440) (lf 121510062301381) (lf 121510062301381)) (lf 8892402629997261095088) (lf 8926462048))) (node (node (node (lf 204807) (lf 12483739822) (lf 204807) (lf 204807)) (node (lf 97318524510375) (lf 139654083772512) (lf 97318524510375) (lf 97318524510375)) (node (lf 9076798002144061571222) (lf 8117540271112959230008) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304291885296)) (node (node (lf 14027071633) (lf 918833285667848244) (lf 14027071633) (lf 14027071633)) (node (lf 1515577) (lf 8117261024846317568014) (lf 1515577) (lf 1515577)) (lf 53332690051153) (lf 3342681)) (node (node (lf 12684894363) (lf 1080983769551077466) (lf 12684894363) (lf 12684894363)) (node (lf 12027664485213765386246) (lf 6493974572352735019030) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 8389533805) (lf 139650057429044)) (node (node (lf 6641602578041397330052) (lf 1135019264605585484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16040845521) (lf 8191183119025716002848) (lf 16040845521) (lf 16040845521)) (lf 2023603) (lf 981880387821846572))) (node (node (node (lf 1384601) (lf 981896880630480972) (lf 1384601) (lf 1384601)) (node (lf 97318524526737) (lf 1130525566756962392) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311374549144) (lf 8191345264005464424508) (lf 119311374549144) (lf 119311374549144)) (lf 3260685)) (node (node (lf 7748434236364146507923) (lf 963869284357554228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126003273486385306) (lf 6936804512115580141582) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 16443580581) (lf 3375473)) (node (node (lf 14832607381) (lf 963882482926272588) (lf 14832607381) (lf 14832607381)) (node (lf 7047159881) (lf 1153022669743390742) (lf 7047159881) (lf 7047159881)) (lf 1957999) (lf 138550948438140)) (node (node (lf 3825541157) (lf 1135019264605880396) (lf 3825541157) (lf 3825541157)) (node (lf 62128917192777) (lf 8191345248612301635616) (lf 62128917192777) (lf 62128917192777)) (lf 8121147479) (lf 981884785868357676)))) (node (node (node (node (lf 1138823) (lf 918828890037256236) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 17046634580) (lf 11611234443) (lf 11611234443)) (node (lf 51133264076869) (lf 1153024870511509552) (lf 51133264076869) (lf 51133264076869)) (lf 2056379)) (node (node (lf 11610988683) (lf 138550143058016) (lf 11610988683) (lf 11610988683)) (node (lf 33538930286629) (lf 1153030365653811212) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956382669815962) (lf 8191345279398627213400) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408193)) (node (node (lf 5972893719) (lf 126456320933990) (lf 5972893719) (lf 5972893719)) (node (lf 499769) (lf 6051252713483388846100) (lf 499769) (lf 499769)) (lf 66528037642343) (lf 3441021)) (node (node (lf 6375563287) (lf 117660227403862) (lf 6375563287) (lf 6375563287)) (node (lf 14698504387) (lf 6936804518712649908250) (lf 14698504387) (lf 14698504387)) (lf 141303419363537) (lf 981902375571374166))) (node (node (node (lf 1220741) (lf 981879284820557868) (lf 1220741) (lf 1220741)) (node (lf 103915728511141) (lf 1080983764853325914) (lf 103915728511141) (lf 103915728511141)) (node (lf 135804653084887) (lf 7674692312553558081592) (lf 135804653084887) (lf 135804653084887)) (lf 9445872513899808129212)) (node (node (lf 5435957261) (lf 1135007173736103988) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957911) (lf 7674521152677973508110) (lf 101717107957911) (lf 101717107957911)) (lf 138553297944780) (lf 3342673)) (node (node (lf 14564139161) (lf 131953610063956) (lf 14564139161) (lf 14564139161)) (node (lf 13624729795) (lf 8191327227616722354196) (lf 13624729795) (lf 13624729795)) (lf 109412288176133264657432618) (lf 131953073365104)) (node (node (lf 801734203301724323) (lf 139653413290086) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 130306155323533) (lf 8191102054232423186464) (lf 130306155323533) (lf 130306155323533)) (lf 974965) (lf 1080990363466727526))) (node (node (node (lf 79791760605869320014184452) (lf 138550680338556) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 1144052859253260390) (lf 131403519221903) (lf 131403519221903)) (node (lf 1777753) (lf 1153042463234687032) (lf 1777753) (lf 1777753)) (lf 3514795)) (node (node (lf 1812111379) (lf 918833288083767348) (lf 1812111379) (lf 1812111379)) (node (lf 8120639513) (lf 6936696425724523053070) (lf 8120639513) (lf 8120639513)) (lf 53332689952801) (lf 3473755)) (node (node (lf 14832328853) (lf 131953610063968) (lf 14832328853) (lf 14832328853)) (node (lf 127008023044291) (lf 7969714098252183502870) (lf 127008023044291) (lf 127008023044291)) (lf 8389500973) (lf 117659959074902)) (node (node (lf 100617059360931) (lf 963882478497087564) (lf 100617059360931) (lf 100617059360931)) (node (lf 14966939791) (lf 8117414157129253093408) (lf 14966939791) (lf 14966939791)) (lf 1126035163149123762) (lf 819754099771080748))) (node (node (node (lf 1006739467) (lf 119858445107284) (lf 1006739467) (lf 1006739467)) (node (lf 797232803100295312) (lf 5682236762817187397644) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564262040) (lf 1153030369411907652) (lf 14564262040) (lf 14564262040)) (lf 3195157)) (node (node (lf 83418980840614172431630340) (lf 9298140896832749518900) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4094074925) (lf 1153024868229808142) (lf 4094074925) (lf 4094074925)) (lf 134156258181284) (lf 3482023)) (node (node (lf 990895282853200020) (lf 1080976073238118476) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 15638012103) (lf 1153035863883120662) (lf 15638012103) (lf 15638012103)) (lf 1974511) (lf 981896878013235276)) (node (node (lf 7046897705) (lf 1080981565829988436) (lf 7046897705) (lf 7046897705)) (node (lf 16174948553) (lf 1153018272636338212) (lf 16174948553) (lf 16174948553)) (lf 17114783927) (lf 1135007173199233068)))) (node (node (node (node (lf 1204363) (lf 981879282807242796) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 981902374564741206) (lf 12550758563) (lf 12550758563)) (node (lf 102762974726248130400632900) (lf 8117504237917893689392) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14020088513050675347516)) (node (node (lf 13758734477) (lf 1135039059170656368) (lf 13758734477) (lf 13758734477)) (node (lf 93091568025198314593337380) (lf 1153042460281896972) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725987057755) (lf 1153043565162250332) (lf 68725987057755) (lf 68725987057755)) (lf 3227973)) (node (node (lf 3825475609) (lf 17047175350) (lf 3825475609) (lf 3825475609)) (node (lf 466977) (lf 7969714097152671875092) (lf 466977) (lf 466977)) (lf 13282196226605859799080) (lf 3383707)) (node (node (lf 188431) (lf 1035947773545726042) (lf 188431) (lf 188431)) (node (lf 44535388872717) (lf 1153024869035114522) (lf 44535388872717) (lf 44535388872717)) (lf 141303419347121) (lf 1135024762902249558))) (node (node (node (lf 188423) (lf 94566053838892) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 9298194960918998990938) (lf 103915460010125) (lf 103915460010125)) (node (lf 135804250415255) (lf 8560136028093227171896) (lf 135804250415255) (lf 135804250415255)) (lf 9445881521099734106334)) (node (node (lf 9731956877) (lf 963872586918969396) (lf 9731956877) (lf 9731956877)) (node (lf 100617327796375) (lf 1153003977508569102) (lf 100617327796375) (lf 100617327796375)) (lf 6510338135) (lf 3473749)) (node (node (lf 14698111123) (lf 981902378725490774) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 6493947550754970746902) (lf 1613893) (lf 1613893)) (lf 1941675) (lf 17047076871)) (node (node (lf 10773132748219717271556) (lf 138550948364408) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8707854109071898132620) (lf 7969786161343779700768) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 679987) (lf 138547525812344))) (node (node (node (lf 1646727) (lf 119859251101786) (lf 1646727) (lf 1646727)) (node (lf 1071953480082866342) (lf 140754333843470) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 66526963769429) (lf 1153030368875036732) (lf 66526963769429) (lf 66526963769429)) (lf 3211529)) (node (node (lf 10403094675) (lf 981883680853753908) (lf 10403094675) (lf 10403094675)) (node (lf 101717040857256) (lf 8191075022739054264334) (lf 101717040857256) (lf 101717040857256)) (lf 53332287299617) (lf 3408225)) (node (node (lf 10805747853) (lf 1080990366620844134) (lf 10805747853) (lf 10805747853)) (node (lf 5436416071) (lf 1153012774138593302) (lf 5436416071) (lf 5436416071)) (lf 16175177933) (lf 12214919288)) (node (node (lf 8486285992611741450374) (lf 8855419052257054507084) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 999913480043151502) (lf 1153030366995988512) (lf 999913480043151502) (lf 999913480043151502)) (lf 8389566549) (lf 8043591158634331406380))) (node (node (node (lf 11476770955) (lf 138550143058004) (lf 11476770955) (lf 11476770955)) (node (lf 1080961228892078224) (lf 1152999579327774732) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 104576584825608357357895706) (lf 1153042464039993412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326229)) (node (node (lf 1237015) (lf 139650057109556) (lf 1237015) (lf 1237015)) (node (lf 1423205656064065580) (lf 8117540248023215046670) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 57731273252903) (lf 3375481)) (node (node (lf 2214813719) (lf 117660227125332) (lf 2214813719) (lf 2214813719)) (node (lf 14564335817) (lf 1153042460952985622) (lf 14564335817) (lf 14564335817)) (lf 16040911023) (lf 1135019265344110668)) (node (node (lf 15637749927) (lf 1035947767908483156) (lf 15637749927) (lf 15637749927)) (node (lf 1080978823225868432) (lf 1153029267886997542) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 66527500640313) (lf 963872586382098476))))))
set_option maxRecDepth 524288 in
private def p22811 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c2389cd630e25187e306861e8d1b1bdc34646218c1a1882118c2310a9536662b985ac9b2f10c42eb4bff97fe13fc63b4d95806a00e41388211048d364e2a185b09b0f361c02b4d918af2086c1334d8f8aea19026c6c5730a191b46368871f0dba13826c5c1a917e5198637e866100ad1ace35980569b1304a403a46818e1a1a02536c13314d9198e33180568e1f1b2433bc70f0ced361e335865e93c7127c4f14d85894a127c3bc49dd93fa12b44ee49e3894a128c4e446fb8df6278c4f484a11415278e24d849d139d1bee51d89e3094e280a2e0c7050df61702339c70d0ce519ae387866a94eb04d4536c0cd00e9299e53a8a6709fe29b2531c0cf00e92986531817f14c1360e19f841e8cc7198c07a86ed0cf533ce02b8cf30d991ace35986608d971b2c359c6fd0d65360606280749aff09c42bc82629afb32cc2ef85310c3935ee16682c501ca04a40844cf9872633e26bcc6150b020e4c32385cd091d35de24a854b0826104410b8d75842600aa65dc307197535ce148828f1a2d35c630985830c8135be30985f30af619026b6c4e5198f331c3684d6b819a06aa6b4c53f0a7614e46a4cd490c811b1638286c49acb116464d427b84f62422693c6df09c5344e20384bb08f509ee13d88c899f703441ff890580e609fa13dc53f0a7a2414689890711ea09ec24f88fa84f714fc29d827b02760bcc14488b484f714fc68988f504f6132447784070a7a2414483860d19f6153429c847d0da21c7c693490591f6344c47a860f19f6185c1858d650ad2157446b8905070e0fac24e82ef027611fc32dc6d10352196c6b3c6dd09c93596484827b0c2e34cc31e854a85d7185c31985c905d5358e38a86de9a4f1c44693448b8c2e160c2454d1384f6131c484448b8a96122c1cc839705e60a3c6894d618726152a6afc5850a9535766528d5b840e0b9a6acc3f507c1355e1c483b89aab0df403a4d1b8c2e32b41788caf051e0a4468d4d538aba19426a8ccf300ad32b630b8549043e08846564d4f880e10aa6a6c6170c89352e2af85aa9a93173c1754d478aea18fa6a2c561072634926a1c5f50c7d346630b85d5051e0a4468c84968cab19543894d418436152a69fcd170a9534f630b821b0b06191c2e782f29a73185c10d858305d6173c3234cc38ada330a685c215060e330e04f824888a71c7c368427b88a6185c185827b11ea12cc0a284910926171c29e863884f7114c67d860f04f6235c1c38d331a16330c22988fb19f61b4432d86dd1a7224141f58d3b8352139269cc649121134de1ac8ca89a670c2c666427b8c2e114c25a830b0ad218e42e4827b1a5b185c1754cc388a623ec1858d2d028a330a696c49908a623ec30b8d2d05e217242ea8639092215a447a849d11ad34b624c85490926330e471849b11e91b9630b8cc288a723ec30b89070dca114c69646e58dca23ec67d8d33193e06a40a88bf29a671b944838cfb0c2e34cc64f8bf302d231cc17d8cbb0fc534d62ba86449a6706a447d46e58c2e1b92698cd230a9534be2bb8cde9a5b126424f8d2d092623d2372c64d0ca615d465388b48caf195c3724453893e114a696c49f095623d41c688d69a570394086447188b210aa236c46d00e211c2694c20904ed09ee10d884a84f309ec035827899f733ec694839311e934a669484c111dd33ee69488ef19f6130447a4cfb8972185c6958cfb121212e430b85cd0c8d34ae0a284969a5324242fa84b90c2e16043234d278c460bec68187e288a7051447a444d88a617342264d258aee152a691c395072200aa690c57d06b217e42894d0d8712343268fc5df11c5347632486408dd707fc0fc84f68a6f196c37585368db3195c36c46d38e2a1b4a68dc3991a330e5c0154d17871e0e2c0154d1581160cec076802a9a270a440154d1184da1632357c6f70d5d343e38987150de134362b68cde9a17238c684c405094211ea683c5e50ac613da682c21b04c5340e2b38cde9a03027c1254cff8256041a67ec403085133ee2c0890899f3102c2474cf78da21c7c3884cf581ba03f2679c6ed0cc50ad614685d701d20b1a155c2ab0b920ad2070c0e301c2175a678c28305d533be08385fd021133b614082c6995317ec6544ceb8b9e17542254437885e10dc2eb4ce9806e04bc03a45078a0e0ddc66a4ce7835e073c672c5e9055d338e02482110426077a670c1fb03f209121eac3d519c20d6c1e58331077133861b883730771337e30b82150a9533762be8cdb8712152a66ac04919a9336602481fd00e92c760a981591639335e1c6854a99ab0784014835a99a7012c1bb807499a32fd42c48be6999f184c2f985d680070124001401383f2004a352c1330355004e02481af03c1000e0f0801300e9000600580030002015c1a7865d0e1a1a92666c6110ac617943194ccb870201d2664c58507cd331e38f86dc995732ac24b4cc588b21382661c2ed05de172429f86388d3b17f42eb42e18c2a0b8232cc6590d39330630a840b09860e4c2474cbf8c2a102c2618393092d0bf62f0855705fa187a65ec37d0a5932ee10a82ee85c30e4c205849685bf0b8403782de997317642aa861e996f11742f78cb58bba0b543024cb38c1e1014251847a9963155c17d8622995f12542ea82f0995b1254655c411082600aa654c57f03b6144a653c5f70c8d3296034806f04fd) (q (ReplayFast.packedGroup 6 0xa0c1574de9860e37a267cc127020d251625f8cf91289215620188549c4307342b384fc9c3f01a423b45f18ca617c270ec5310c39372e0a28d1a92cb372c4b24e1b871a37fa70cc1451c11385e2b583130c7138360a28e0c9c2b08546964e09871a12c424a46b38506175a2e0c5df08b218841f9c71309c50a5635186bd0b82108414a860486db0db40fb86b307e50a8616a82a092cb38244b24e138ad224641858e11896a18e2704c957129e382424d89369c1f37346e84e0d86161b92705c45f1b9a1b9a704c9570352253c49b896112ae12e4202845f0992138c4a286e10dbe17bc36286d30856065423e4e07842a33c2702c1c30489380e1ac83dc9c030cd41a54dff8ada027c1df4dfd8aae0bec30f4dfb835237e622e84e28be317c46b789649bb3142c28885390afe1bac0ee81af09ed375638d86571a9137262bd85f306ea0e0c2854dc183fe07726a1c0e519dd17c62f889571b8225846a18dd91289350e2f88d4298fb177c6e34a7186821a5402b485588b610a22f8cdcb0be11d762b185e50c6117c66e4894512ae258422e875d12c6215403985f107020e0c1be8c8f199a158c2f28c7d0c6212d40b88929073e2a723aec9651baa25144b0895709722154039807100da1d743098581098e253c2f88dbf0702334c1c1892914e215941c48df794da0f826facbed17be109c5ae4dd38ac6374a6f9c083014d37c632a87009bdf03946f6c129020d37ae09b84769bd308541784de7841614b26f2c49f08b2349e3068d269bc71af436a4de186060bc216ec20705b9377e10d8d2c9bbb189423f4ddb8b0219126a1cd4312c934762508d1d0dcd362e0e682ac996332c4651462599ee18926bbc5570c49215642a89571baa25146bb8d8a9bb311742368c9a9b17370449b8459193604d46c54d779baa2154037852d1b9617c24afcdd1093a35da2f8c94512ae258422e893708da32742f88963199a0c2c48c45f1929e126c203845d12be17c46e0860d14e21b0c0f18429069a3002306c6d30caa18326ebc1010d0219726eacd7d12c9374e2f284f49b77053c5f5485592ae370442a8dba9ba312741c386f69b8712746d0485590aa37246e18dcb898e25926e1c475128a255c4b0845d1b82253c2038a7112c617942b186310932370c49483871aee11ea538c94f08ba29c42c28dc11b7e24a41c485651b96152a6e7c1a917e1373666384e29b97086c48c4dc9899225926e3c4ab1b8b155430e4dc392c2253c4ab893708ee117c24d84b51931370625c84bf12ca350c4a24dbf8bb215542528daf1b7b33dc30e4dbb92ae258449b847708be326a6a1c5811a8536e622f849b09c136de32b84e0998b12a46624db58ad236ce25a86309b5f101c2528da1870e11ea6bec5f50992190a6bdcae103122afa6bbc4530dba35260d484e29a3b107c35186d49a2703940834d098bb6117c3004d01870e11fa673c45d0c013216104852c87bf15041ef4c01980213fc6424cb198b217fc64d4caf86620d6a655c45b0c011b9e1c386e6963b18546bb448b8436122a536c0451b5d1c7e6cf8d7a8c1b18346be47158c2a32aa386c03919cd1c163098d4887ab012c1ea47038c2e32ba37ec20714d91bde3078d128deb183465846ed8ada3402374c6131a391b9e3078d08837f053458e40f3805e03ca018c031037d06f601881bc868300cc1a0434380660d0a048c02d0121024e0168092812b00b404a4101807e040207bc02f01ed028e01e80a283a301040e8434580660d1207ac02f01e90d3e021834e8d571c5435546bb8e2a1aea360c71f0d811a8637686a08cdf1bb433746b58dda1ad234fc6fd0d3d19e637e86788d8f1b9c36346b18dce1ac236dc6f70de91af638287028d1f1c1434746a38e0a1af234ac6950d451b3e34a86ce8d6f1a5435b46a98d2a1aa2345c6db0dd11a2636d86888ccf1c3434540578cce015a332c66500ad197e32f80568cbb197402b461d8c1a1872312c60d0c49188e30686229973183465c447f8c1e11fa23dc60f08f511f6307847c8903183c2404cff808e33fa6c7c6131b1d366e1fa8da09b2b157c6cd4d0b8ada342a65dc617197533e630a8cf89aff08446bf4d358c2634d26a3c6131a8d35e62638d789a9b160c6a64d438c26350a677c04719dd33d601b8cf49a57011c6954cf18c2e33c2283c1ff0a0d077602481dc83bf01240ef41e1809207820f2c04903c90d6e025835a8c87184c32146418c261902322c6130c8918fe309863e8c8f184c3234ca78c26329a0f1c04903c5124e30a84928923185424842f38c2e0bca24bc615092d123e30a848e892b185424a46358c2218d2084c04702110436023810c8217011c08540a7808a029a050c035014103f601b80fc820f011c08341cf8072073a1a5c03b06950bb630b82ec85df185c17742f18c2e0bc217ec60d05f918e630886388c6f184431b46338c2218ca318c6110c6132063068c80951715846ca4225845208945454db186522fd26d7c0a7010a021e043854a913f2c240c08bac8fa7227c13687d29b5b0d6c19c85d69b57088410f85d71b531034207802a9b4f2f6c63384df18d936965ed8c410652305a03ec17d02ee01f40504da3808a01241304c818c1e29225ffcbff190136862bb838907c5367e0238049059936765c68b5903262b726cdc57707ea16c26b1c57707f2) (ReplayFast.packedGroup 6 0x13f410284f49e7f15941a484fc9e7b032406883bc9e77157c1fe80c7077d3ce60608df29e6f16842cc854a9a33175468c4f358a92087c11087149e67115409584769e63127c22f8d269e5f157471bc3051ad116d66d784a51c6d16ce2da85390b653cb609381089e5717542418489195a0bca794c61d1e4f37c43004f258bee398a791c4c50c8d3c86784858a9e3f2ef418e8bc89e3b04a40854f1b9be2181268cc4970732346278cc40b08953c5e1ac85f90895346e2448d1a9cc7185c7314f158c9218ca789c20104ed3c4614085fd058d3c3e14380e105653c3625e8d489e17180c784c6bd0de508b6136822c9e0f0a246964d118aa63442782c5210ae616aa781ce0106960cc42254f01867e0e9277fc6d90e36188a77ec6130bee0a042eb46b18d621be277dc5fb0bad3be60d781dc9def0cfc1e04ef58b9e0ab2779c1351de3033c0d54eef850e03e41574eed849a09240e18217005538a610a8e289c63159c7184e458c2e3912412c4a90bbe1872410c8211dda207c24f88249ddb126c25488389043208441984a310813bae1ff80c507cd06f614d81bc9dd303a407385d69dcf0e242c28ecc8aff15fc12f43c38a7215041de43bb878614f41dd4ee5851e087c1784ee386ba0cbc07a8ec906810b8e09481fd05720b8a66dc34b0aca336a2cdc53f0a920efa2cac38107fe166c2ca854a87cb17a427e43df87be0f92770c57b0c8d3b7e26f8c9a9dbb0d0434ac6950ce139be0398e6e9db706a45f64c9d81a20ffa600cc0119393b661da83fe9c7701bc71d4ed78b02152a76acec901e93b4e09a81aa9c3712c470d4ed18a7215041df4ecf9d9e117c22e881c9d9f208c22c882e9d9b15b47284ecb80e206aa764c6950cfd328e2c48ca29d8f05b41254ec586c61982761c07304f93b062fd857f03b6143275fc53d0a92091275ec56b1d77179c31c42cb875a0edc2a542c38596173c1614eb987120efa03dc0bf00f503ae07585d69d6f035407a4eb5857a0adc2eb4eb3857e175a758c66d01213abe73b80f48d13035c07a46778cee03d233ec6890cf93ab603b80a29d13348c7444d558bbe12a43104a35819a1a92503c03b1aa9202e17b880a80f701ec05049ff946a281c24f89fe946b12a42518a349d57102c22746c78d8e1c22754c80305f626ba214c5ef08ba12ec2144ea785f61ffa752cc6b18c2135c5ea42a5825e0a941734ea3825e0aca750c41901e93a7e035806905cd3a7609482e49d37155c2ef861e9d33202417d89be9d2f2f0461284df183d3a566d4844e9d0f01ec0534e6f80e20b92657c371195d27b617d82f90fb126ee7438a4f1cde12cc74389bb0932296c50981a913da195c2718459098628b2749c61705121a72748c21505dd3a3e1448dba9d1b049c0854e8b8afa0764289468381e619dc3414e898afa152a743c4c71cdd3a1614482c69d07195c2714e6f93763a0c2f8447188b239bc2384e839ce6222a740c21b1c9131f6733862d142127b638d8a430962293c5098c7d13d939fe10d8d710b9e0bca73ec5d90c4139ee2c08e689aef177c6bb4e67851239ac7344e6185da0bbc2e785430c81284614482ec937726ec50884b51cce39844c34e7988b2138a733c4530dba284424c8e669cef19bc33d4e3b80d209f26ddc21b05e5284650889bb1a67194469944679aa2119a508c9bb0c2212642f882890bee0c2c71d8e7305da189c09d81571b76114c36e8e771422224a73bc2891a5a175c6cf8dab0882019401c8063058e0acc17344678d9a119a515c6e109c528460d484e313ef284451589f69423117422c8a109457117c5154e759b5634b2739c2891c8539c60ed82cc9cbb15543114c5581ca04224ddcc551cba26ea737c4e30d821b7262ace5d137a39744d581a9130e379462a4e5d9cba17c41448e6f1ce204ec179821b114139c624c847d080a284a737c5f1051239bc09d82f30a86194c7344e6f9cba36ee24c8dba9cbb194c72e4e438436390c6ef4e6d842a0c1c6964e6b8a860bca72ec4530dba12647358a4f142606a472e84e29cd716042f88e698bee1902733c9ab130e06a4271845f137139962b586329cc70a242eb4e618dce25da72fc57d0bf20d642854e5d88be296272dc5df0c4135a62f38632925324a46b486329cb317dc6b84e578422092272ac21104c5394e2f485d69ca308442a54dbb9b7611f271dc2890bee38ec3204e4f880a11f2726c5830c8d392e0e682b29c930c0c6784e47860638ba722c2831b5633c2721c15d05e5362e2f48d8a9c8336ac1784e038afa380a71fc5651c7b17a427a4e3b8a860bcc0ae8d2c9c73155c30e4e378aaa189271ac125020d38ce14182f09c63073427b4e2f85060bb2695c10d1a56039c1764471880611c2716c5d91b8d36ee2648dba9c2715241244dbb880e10144fb4c55899226524b2c12b0215078e0fe81e2928b145427b49298b86172432085431a591c162c1821b0e0917c62f8892912ca255c25e894f09662512494c95712ca17c462a8929035224dc6dd894f094e258422f84b3192e2fbc705c13508ee01b40d54dbb894e06a4705896098ab17c42b48957126e25944b0845f035231544a7838d095e124c24785c7081618e42368dba98ab126c25a8c550bce384a715c13305c931564b088b305be0b5462a4e29839a1bb2713c6570e11389603483fe9c47))) (q (ReplayFast.packedGroup 6 0x12946ee4e419e161632175c56b042a0baa2a2c6171c810a8e30b8e7481171514045412f825e0a8a3a2c05d0e89349e24d8d268b8312a42e04dab8c2e36aa6d6c04b1b5935a61868d68812b0d9404a442d88b610b268dc4831a353a6630c8e989bcb12ec6f24d1d880a3472386c1f90e193eb62bd8fb69f4b15747d6446b8bea3e921b7c36f08d5298e0238a629f070c4c7c14cd982363362171c56105c506f60f781bc9c530c0c71449bb897226ea306c4a30c193ec62b28fb09f4703247d14f8d86223e327c0c3051f013d560928f5493c717d44f140f78ac603da782c55b1e093a2e2fd8e8a9d5b02ac75646e98aea1ba27dcc5f71b1d3be60fc8ef8800b00f40024ee18be63b82710c5e91c413ede2f98dc09f6b1484328408b81d6022c0a44af1830e062c5784f93850e3e4a7d9cd171ae604f41784fb1896a03da6bac64919991c3e08e870e963b027c1c68b1d0782152c09f8143069235d27d7c2711cad3eb618986490c6d3cfe18986369ad317a40e686ed1e7e085c109802b050e03e4159430f861e35a27d5c3710a153ea62fd85129f4f0e0c23b4fa58af63b8422285129f47080411c827e8d2b08040e74095816e0e7c1a2869501293e8601f81170cc138f671e81ce9f3f15dc13e425b843a096c0434f9d8b0a0f82750c0d7023a3a827cdc1230cc111ae09185ff08d53e660618df29f2f19ac354478d84121e327cac08b0112152a7c9c28500553e462bb83890abe152a0a3c1470055298e0938a629f1f17d46c746b38c2e1aca7c6c4b51d753e2e2af83891b363e261288f87818629b2132cd0f0b1d0976132854304b914de27585710a6d3e1644c895d19522932028c56300a13e0e736856b0b9218e27c0ccf10bce14fc31c4f7f8512377a7bec40b098a123a7bdc55f0412169c50383b89ef315cc2854eb782223ada7bbccef14be175a7bac44502111b366a886cd08d13dce1a5837106660f72237c0b708dd3dc62ad84f681d703b40754f6f87421aa603b86a88d6f01bc03581aa8d5302ac0494671846a152a237c079012619c435b83f080af1aa402b437586ea04d421a846e9edb19b4049839b0695361e03c80b71b0e3d8a126c13508ed090e121853f04993bee01281dd03be0a3477d434f865e0d3a7b5c37706b53da609b838308e53d9e0f382e69ca70a04729437186620dc41a54f6586f611ba7b1c0b7073e024a7b0c07901253d7e2fa84c91d0d3d761af834e9eb7082c03a4f59826a03040d54f579dd204227aac0dd02113d4e10582e69d8b010c7624f518022006403a4f4f801e005c03a4f4d8746024a7a5c06900da11da154cee919a90a8e07e82a30552175a040c1190d1101fe03f80810a953d2621c8eb29e8b0dfc095843908dd3b660fc8f448cc700bc3314ebd805e04741b586629d6704ac62a4ea387920f4c2a54e9d86fe0ffa743c5810c8d10b62f784030bb6181437f86c1085938c62ec861e93c7132472649dd861e3af237dc9e30df6277425484ab138d278e4f186fa84af12dc0ae8ccc84a3094412b854a99e7035c20e8ee299b3035c14d80f286ab00a41aa81de99ab04ac21c81089997035c08e84190e1f03d4387846494bf1104074810883d3039467f403183d206b4018478f8416080c27b478d81a2332a3a2c04500b2099c13e47438532046c0794721826e1a861bf8476817f02fc7434509807200d4125450780f2024227dc13108ed13ce16f8ea305c91126038807305cd0ece25d840708f90b8e139820b0b590b861bc80cb07660ffa160c0cb1db10afe3248d4681ef0c4c028c5e50c71013e0a1813f005501062f48e30800b00fc0028abe800f33cc2324005857e17a40218afb000a1124581400599ea2aa40208ae5000a0ae457982bf009e106c0038af8809f1d0c14d8ae309de2c242ff878c800f33d45548007057d001615f804315f60b0421e8b0309f62aa40028af90bd2001e27682e31611001627d8aa90a0e010c57d82c1087a2c0c2228b0708460afc0208ae508361c84002874309e6011c26a84d315c22bf409380cf00ea33640fc8af305362b8a002c41b160e108c0038005009e014414985e701ee1e3c33d867f0d421b3c1a08465073612ac26a8b0515c212dc0a882e089f713ec15f450780862bec160843d160611145838423057e0dcc1b88afd15f2134c279841b155213ee2f48cf489e7001c027805108ca0d0c35086cc85830b04581804315f6010457285071612043415f80dd155217a4171c2bf00822b941718af30bfe1e343a2841b05362be42798ae28583010c57d812b05811126095843d05830dd423942bf88922b84093804115ca010c57d8a5f057e0b0428484439dd2041a160c04115ca010c57d8a5f19f2009c01280e703c2110c039835a857f1124570812700822b940218afb14be0b0415f82b9056a110c084444980822b940218afb14be335422184fb08920ae418f8af28893010c57d8cd514be010457285091dd20434221c4430892175a66ac04115ca335415f831f1d3a2bca66ac1fb03fa2bb41948af289f70104572804315f6297c6578cd50026141c27d4cd599aa0b0415c82b502113356038806f06b6335419c82c11d653d1e6778eb3020d33d60928cf49e8b06bc0e7451183f608242884429880e10a26ecc5cf0b9213d41988dd89e870a3c10f8d2c9b83144c6e0850a9e83) (q (ReplayFast.packedGroup 6 0xb7c65d815103522f1a577c2cf05aa2bbc4544c3f8602194c18982151e0e249a180c6530626085478385f10602117c329904f09320c4c10a8f0707d6381c16f8b2705aa22bc61ac4bd1e1a30ce66386e6964f30e461b8e9d06fe387a577cfbd02ae388a28dc4530dba3c32180c6530626085478383010be1118e61e8aef172d0c063298313042a3c1c4a686530626085478383011c0e0b7c8278cbb02a22f1c0ab8b27023215ac811845708c6116c28d4aef830a066c5e38aef15230304536451b844605440ad8157178e092c5488c33005a02cc2788371187e30d428d80011d8a3ac2180c2cf06020cca811c653209e189c24c856b1b061b54811433385aa22c216bc6530ad6186430983330a023fec2fb85e5200e0b5c4b989711176117c82b42d78446409c22f82d71342231c82bc2d520ab360c829c6e11e190b5e22f85db07d61ab43518d8305aa0b5c19288c105fe13a420286910dbe108433c86d301e6035c7fe50278bb626744d588c305aa3c0435e9027135215ec3098861042240240ed854b07ae099a780c6d51e0141460d484e8a00b12f46e14f018dce12e4379d00910c11ab61f585510d5a1b8437984e9064e163c2c985330a2a3c027fdc3330a02194c2b586130bca40142c182111ff63b5c828897312e228ae0d4845f097a360c51550518666194c80285830c2608447fd8ed70bca14042b5905106662452802c5e50a0215ac80288591dae2454828c1a908be360c37084e909c60fac25e89a09b07176c35186bd0c16181428a85bb1b0613d2802c31313ba388402081cd200a0dc41be80291f5a32146f38243204305b41554ed785aa229a6f5c4491bd5140628084a709422672280c973093625c2045c08b01d605240448ed6866732ec32983130ad608542848613027a0ccc2c190210a960f5c7a182670092348a199c653062608542b5904f02b6092c1248201028204f4313827d00da016410a8f070666160466f4333842a14247a18d2d005614041998fe2a09f3e0c329500d880640327e6c1c51f9941361c683bea09718546a05049828a086c6f0501b8af2157c138901b0b5d411e082840f01dd41162908ec0a087116c58a9035a06a107a820c5fd1b5540fe0948d5aa04b18843888453204940f680c8c08a07700d401b8174a073128c7274dc189463702812d0251ff937861418de0a06f0be417d87e4a06b145419f84f4a067400c40d50318ae2145c813831d0b1940be024804b0a2540b609d847ca0570b546555023a0463ff2164c1af0591362e0d781de86030a0c1808d8aa053035c07950278a2e17b43014e6b851239ac6535025833a1b9a811c13b197540861838d38a03f0a2c7e6501d843a0864015501b813e166c1dd84f1048d406618f8bc0a02f102c2eb4c43861a17a47108041039a310c6c5878f06fa090c04d8ce8a02b00a41a48fd49fdb35743c782e71bce15fc094821d043239c4784c28d00552c562ed8b149ac33c246884cab8bb63fb25c9c5851ac12c662b48f8c962b17bc6554b0f82b22e4c20c8b19161e05fc58a4b9396c62efc0bf8b92a0270cfc808c3e907713efe1428fbea01f15ec2f9850ca01b116c2104ffd89423ff2596cd691ff52bd66b49006882f2bd420b8b2c9f7f084c7df4ffb8ace38847fd9004a01700e401a8242a013160c6534e4b813a026405344f78726124a1f2c3e51c9613da803ce210082394c19a8e4aa00b38840208e4b86fa0d2a66bc0270291310e2f48e4a96e3157c66b4b6d82523d4a5a9c06f00d209da595c0c901412ca6103827695af2b5c5a981a117b12bd65968419083a310a578c2891cd92ace5788b71031e2aca578c18b030e2bd2558cab115e1105e594841716552bc65e78b5103422b52558caf116da063c55850038602381a800c06b00d20b9245bc8b712cd3cd610d82ee9a333cd468c82f09fff173424b4ffd880a0e1c2404c33964e30e420d8c329ff70ccc2a54ff9840e0b927fbc6590e153c0678084f49feb3f54039834a9fe70ccc1a54fed8bde116c30247d59fda1f526eccdd912d10d5e025835700553fc61008fd89fdf161412f4df78a8615246fb457f83b615fa7f6c26d114139c62fd8e70988b3fb418e831f177d2cb66278b2d083631127f6cc0706422f2a6ecc2d51171370620284808a0317542e78dd909e2370428083371a0537066e0854106793fae1b884f506ee3f8a7f4c0d104fd1496292820109ed368e19d84148dd71bac0f04cff99d633fc22a47458076086c30b854b06660d2c6b980490e8a368a7f3c1d31db23f9629684f69fb73b647ed4fe39e8214b427a4fe188e604ac09b82c280e73f54039837d039e13da7efcf070a86329a7eec45b189d08be2a9822e916f0b5445b4fdb89ee32f427e4f099e1218027ecc0c304fd3f5e79a8d1905e53f5627e8f41039d3f4e2b085b09deb170c77a4e05842638127e8c12902113f3e10d8cf09f9b08640eb81b69f970e3424944919f96013c248849308260e640154fcb88220e5c2474fc9871a027c2b683c09f8b085437681c31f893f1e01c8065006e018c17282aa9f8b085468586ed0ada080413e803900b23ecc66f4fc389e60ab27e0c02b00963eb219cc02906723eb27dfc1c3036d3ef61418de89f77158410a82449f6f39a42a18f069e1708547834e75842215842a54d2f8ac20e4c6974ddd870e) (ReplayFast.packedGroup 6 0x353a6cdc5db1bfa148c68e85db1bfa358638b86bd066632ac7af89409a3b1c5c35e9009099226447478e731efe30260ac87269323264481588c28a47148c6048cdd89621c9c2638e4b1b35331e0a28e469813412448a8b61898e40223ecc38d1c121bd62088413203a152a291ccc70a46128c37a88888e4f157c1fa8eb88deb128c740899c8a471f6429187271111148e740899d1006245437a8717201217dc25c85230e533d7c4c845238d7a1b1422d85ef0a451c9e66385750bb6214c3938dfd0e22114c60488608e4f200c39487270abe0c0c5088f43027a05040158b6102b60d245774b618e521c9c5b04cc78c92331c3248896998f3a044d74b618c2617a4181855f07ea0e247c883b9077e087c1108349013a00ac09e80f91dde1a940bb475b8fb2192425b86fb0eb625344ce83031efe22223adc5750c92176c5b0875b17721c442298c090bb62ee4388845312e6330e37384b9194d302665383030972284409d9038977337f430e855510291d6e3248b610eb62452587c5f50972191a3adc3031f8e156c3f8875b05f62c3c236894108b631a25b0c95b135e0c0c7bf8896961f17a418185f507c91f663ec90030ed61da46b44aef87ea0e241de4ae784e2084466145239a9e32ac07f8522918b0fd41c48dfe91770c3410a8cdf0dda070c7d947d98c261f642fb90068fb3400c48a476789ba3072371c26d0fa114961908c248a470b3c676446b860a3f3a210c3091c290c0624d8dcd1c9d0b5e7fb832a845f194c16b8569096a3e3411785e500a20c2c4d588c713420b5422f8420854b31a46f58c3a845f194c2b48f8d096a17947d8805105ea0c2c152845f198e22bc30985db045e0b54235826d15de148c13c8d5d194a160c8048301189e126c3b3899f0a4a3b040ed827f0f1a030c04e859b04cd148e2918c071812126c4cf8dc908ee04d40d48bb88a471e3c6f582e7026622ea235c45f1002108624d9054845f117c30985db0fb223041368aef080a126c462838919ba083c78686e30dc21a34351822f083e023c77b430188da0c0421c843505160b0c65480731fcd0a963298569096a3e342f28fb100a20c2c66382a508b62644210865300a210b61858860854b200c136876b11860b5466388af202a176c57789a9054a3b040ed8ca90a463fb4161834d01fe11ac2168990854b15ec3098279054a301c6e4847700d204d40958bb916c229b40c38ae6854b15ec2fb86130f1e37ac17382a5184a04a40998b0f02ea34460758f950291331e16f8915198e244c16a845f0936313c7af846c998f117c16f85db0fb23b5c460826d15de126c4628c09189e32942368fa71cbd30fe1c29010986b0c2c7bf4c1186163c2a601c569096a245418586390b92377c4294b27850203ec16d82ae8a1715ec2854b158ad6394257ac45f1e192bbe2b885170bda3582515c5e50a03158c27e442189924022180c43708d90b5e32985db05ae0c04280842112e625dc4b887fb08be10144868f0d0dc61b8436d86a30d7a107c19f894f0c02344458a85ed0ade25bc4ba885906b2076c7d4494f8a2a374a210c2d706021404210845f129e30d44d0494f8842117c16b83010a0215441f5894f100209b44898a2b0df2195c8284a2b8b1e164c2b88515133e3b0442f494f8842117c16b83010a0230d2210c2d706021404329899d122a158c2f28f5f1322116c21082d5129e0c44461494f8bee184c16782d5056a230c1408ced055e0ab416280fb0396071c7bb90091dc2077a210cd831e010c06329830b060217dc7bf8f07142214fc10f822102763f7c25c842110e221bc22f870d8936146c727442189720a246cf813d0616108422f84a70bca014473188af0546055c015871f066a13f438682cf1b061b846a4442189720a246cf813b06163dfc2f280510932055c45782a311123ff436a888308b61082457c03b007213f2210c5db1a3a360c19f82cf055e3f52180c6530602249c492830b00a212642f2845f0bb6101445782cf05aa22a414182af01e210843519052915f0c2c02884990ac6179451547458e121ab632b8f0c86030c043a2894f0ca60c2c18085e500a21d1435682cf05aa22bc71181571c8d22ee0d48bbe8d5b0fac32985630bca129c22f8d830d5a2c9c800878f05ca01c409b8af48e8b129c22f8c3486030c044a689570ca60c2c02885630bca22ec22d8c3f05be0ccc3a28279180609b43f847458b063d0c7218fd500e61d1245dc6530616014424c85630bca22ec16f83331872360c23686d50bea3ff4373813b09723b947fa8fd500e60cd41b88f329177194c18580510932158c2f28283117630fc16784231c461fc4236815704da36ec13c8c1086032bbc22d830087cb1acc141840d0a8a0f940a081c71b510c061808c3f8ca61794329830b05063f1c3ad89410bea0a8a577c94d0602194c18580510932158c2f2831711770a0c6c186d51ffa04ec6dd885286031fc417b88b085af194c309856b05ae0c042808aef08be3fec2fb8c3f12e23c3437085e5200e360c16a88ba987f3fec2fb865305ae0c04577845f0a020c4c2b58613200e30fc16a8c35118130fe32985e508be14046c186e1187e0fac78689a0987f2c9c74f84491bd62bd61ff8c6095df15ac30987690ed625cc48a85f715ea409a180c653062608548278f070c4e0c0461f8aef1c0e)))) (q (q (ReplayFast.packedGroup 6 0x10b42318303136110b615286f3028a21c4231830b0606256c526846d06660b7c21681691282116c6288b99030a2f2a216ca4d06660b7c216846d1282249c7ee4a4d997e0a924adc6f3054a05142638e6a8de71bcc48a4927924e12b44ad4a1b8816286a379c8710de528ee0308063035640ea50dc3931187123c0ae84968c87190c461864690a732fc0ae8cc088c7118c41e82a50dcb051425986e488c720f415284631c521f82231ca1b107a0a94231864d1c520b7c1998c4088c7118c2368a1b144e0b7c19988531871289e41e8cc70549118e41e82a5028a286c30a840b098a34f424b853d0a9215046f082df0666118a50dc2a5107a051450849e9907a0a944d7c145197d264601c8037056525362598cc091fb179c2598634907b20f448a48eb898e3a1a46ac5f51e4520f641e8860918715d432948b18aea329a449c393092d21c626382a4907b26c45b082a5854a224c1858871107a28f425082a50bb629546e2871108a63ff409d895d11073a3c44c483d91260a941858893054a0c1c41e484185e6173c323483d90e2224c461842d096e1bec41e82df0666315c1178575129a10b42ed88411772256a420c3330e2e1c4435e845319561b9c5878940907b224c43888c3085a1bec2ed88b1110621046e2883d0e2215d42298cc2910721c444988c3116210b437d85db110604ec7fe86d90e362ee447e82d511aa3d7c5134883854a0a247338dbb1cd618f44418896916310b437d85db147623cc6e2883d05aa1c5c2ba86bd194e32ac2648a1a9127224c458895c89eb15cc27a48b19126293415248939162224c15248d5898232ac6f186e68c6b18d46a98638916321c4152842d0df612dc4c888eb11aa0b7c19988b11875235621685db1efe2844785813b11a923ae21686fb096e26444d782a5147623cc16a82f918e230ec11782df0aea3dfc44188ea935f193452a88ff05f231c24c8c871054a0a0c176813b20063f3c21686fb0bb6222446acffd0db21c6c5dc889690e321c421689eb054a0c2c21688c311aa0b5417a85db0df627a431087170d7a32ac7af89d491870c0c1524871885a27ac152887111271ca44944871885a27ac43888d505aa0a9437d84b713d20be46388c3b045e0b7c2ba8f7f1e16220c40a4871885a0a947e788708eb7148472f44f58a423eac27a42a593620a943948d4f12291ca6324822e854b0a9417a842d0df6176c4d7899d204a25ca284c6e311250a964d8842d096e1bec28482a505be0ccc61d86fd91860be44d742a5854a1f841118991135d0a9621686fb096e230c16a82a508b61ca2284c9150eb608bc3ad842d1d623aa414084b70df639642fb8d9f0c8214e42a1831906360c5c2848c2d17e2315c4ab86fc8eb717dc3ad8d8e88372cec64c841b18fd3ac621684b70df631c4329875b885a1d6a458c8b105f2256a731c46d18a538a6141814505d91da62578638885b10b43b4895c8deb1bd424a4e1f8bf636323b4c769085a38a470f47698ed210b4326846d145226c422d88991cc63a760a28e8e9ceb07e40ef4e639452132c51e84c11935289e5138dfd10551da63b48e51896233023b4ce1f0ed210b4714c30b149b3dfc44c4769885a38a44d888991efe0bd452a85870bb6153c3b487190e2e1b6c35e9031149a0d647c24e4b86063dfa714c42d149e0e2470f8289085a33742af864d0bfa381c1fa85771b2a337c2af85ab041209dc02c8e288fc31f8447e82f710811f8617c82fb0fc138a630b855f0a9616ac2d88dab041209dc2768f3c9c0f185c7034e1f885a26c2703c5791a8137366368c5d08362cca6e4c5791ce936ce1bd84769b372fc462b8329185935867c58d9499bb157c01d803515dd300e30985831a812896236833305be194c66e442d885a12c46bc495780da3b0a291c4c70c8510b6216822f0a4628944ab89151ac2300c44b4d618e0a0c2c4ad4957866608bc2ed89570a9e2534251861d0e2e1af46558d7d128134762b48d1c944b10b441ec22f1cf5148e58c8d6112b63584216822f107a148c236891506063a042c08fc504f21b8c60b8c2905f6116c415483d885a08bc4d583031d0216046be8fc508da289441e845b05f631b26b0c42d045e28dc6a7ce5910c128de1818fb68ed3176c3108e310946153c51b4523885a08bc6be442d8ed2148c2af8d611a9e12d421686369ac31da4291855f1cb235c42e18db312b5353e7dc895a9a3b12d418586369813051465647698a461da42368fb918120b7c1998cdd90a6314a604c5230ed23ee448a830318120bec71487f0981311b4636885388b625023e8cc7315ee06845b947698a4635f2174c2e90a95148e2918649112e192429189af0436256c7838e8f1ce63022291c5750c26214c2918cdd071a12c42af904b10061dac3b48b1c8a47214c29186130fa2218410a8f9093230bd417c88c31e161f82475c83315e22672291c8530a46176c4758991094634746b086209a3b0bd417c8ae70fc12646419899d060e2b9a475c8530a4619242ba86130bb6347447582f505f23dfc46148eb8abe188424c8821203635fc10883c90a95214e291855f0aea176c6fe87170d7a214c258838d19ba3df4825899090a7148c2ba8d9b10a6220e2fb85db1bfa1c5c35e86c510c20a2465384b9099223ac655888291d70b3c16a82c711e623ac07f845b0bde) (q (ReplayFast.packedGroup 6 0x4440805099824e06aa84bc1271ad542560f581d0a127011402482669a1f163468789e6a12304d46b5508f840e3fa2846c8a3186a2702845c2f91199422617d880ca10f07fc0ef5085895212ac4e850839c860c52840c15105e13ea62be83591f5141f683e883ea0ff14fc2a185ac9c8b17a44c88e44a0fb0a945064d8186fe360283dcbb31782089c5435079854a20fa718c5571c6141de5f88c9309ae327a83acbf11932137c6494787854a1e1a839c4dd09b6323a39bc26d0e6d3dce1be8f72a0e33b14302506f897a11fa34ec95b0d3941b65828b7f030e2fc2835c5f5081640aa528c39314a141a62c0838907cd294e36986551b8616e45294d598aee012c02283891ab12fd62bd85f3205d11ce02d805f08e5227e44f8bf4a057011c0258454914340ac450906899ff173c67f48a1828a17c474788a0a0d340ac4de50678bfa0a2c2eb502ba0ce12e474383930b9a40aa833cf5f132a12fc4d5506584a229b271ac0dd1c69418e0838d4ea0c315ac31c41e9881607a282ec14f14b306a45f549b9825231524b0c6511e7d227652c89b9113a30d44b04a598ca6296444e8e5912c1294e2528dc494a316041f344898b9a122431f44958726125251ccc5502ed279e2a7861e935b15742f3483f907e26b24acc2ad11f707f427942af8bd20acc15782031c5522565b9818715ed20fe44a89591d1e04ec83182f50436418441f861706060c2c0a288fb14a228e42ab85e114a641748048653097237747c889e6a0c722547bf8958928b18ac4a2858ca0c30c1c10a8f0712b1405e30a9016a0bf161c328425d87b2097282ec8951cb2256282dcec514a6116451850598bd200e401b82b0886310c423650578ab62e62621c5671885375625f8dd495b72b6c0cf8b569f930e247e448d58aea2352828c5c7091d413e804890e927b3dfc49e4ce78bde339a7d7c5611f5d3c5e78b83b8a0970a94824cec520353c5e0b883bc90ab17bc42a4d2f9cbe3c5c6978ec2a08715dc1ee503586a60f72818cd4b0e4e365446280c91a513a2e76183591c063a2c0828d22a05b131c1c9902b828a125a386c4bd0e19409e253902588064092341c0d502221a0a812c459083d408e22c8a2ea03b1c4c73c4fc58e2633126d7c4c11b5d3ca617d88448dcb1b944124d27898e224a57ac57916e126de2a78824936b33dc4ee49b386a611524d4c1a91cf1267e2af8e069327117c0d48d26930b17b42a785171e51253e5a98d6a922f391c369902c900b26dc402899f122e17dc47548059352261424d8fc5132611642018805136a2bd44d986e10bde253a80dc49b1e192bd64c2849b15ea26ca7e2c805136a26146be8649136608bc40289b507263f124bac18d160920164028993135206a480d8975130a39444cf84bd1e6226ca41ec58107b920164d481a9130a12a480d89750bbe100c25f84591cf237942e086e1133e0bec3518805083e0cfc41e501b930a277438d8657095a26a40d48e7913263d7c4db4e79897e39e2247c393098e123a6dec555093a16ec2db8dbd1b854056066827e9d6f39dc75b5011810605227adc3811eb5403658381871701180e16a85dd0c053bae1bc8eea9fff08645c9494f8bb61a8c35e841f0c020cfc4a7435186a20f7a7fdc55d0abe25ea7fbc5af0b6615743264fed83f606cc12781dc9fcf0d647f54f9f81863e7c7c34fe5880a107a604c38907ea0ee2381c703096630226a5c3f50aee352a6afc21b1abd14366838ed90a193ede2b29014972718545c94b718c2a2dc24eec5df13b92bbe2af8aee962b184458a42eb86120baa381c4b30616051417885c91f6e1c0a14ac5dd05293f761c3849d074d0afe2e182be9e7f15ac79f450b8be6142a7e4c3f507b92e6635186bd173122be2b188ae9f8b12cc7be4fb78a7a18e27d5c4a713e53c862b885171e41162e2b8858a99d7184c2fa85d708aa33ac221c12b08853e962b185e508be176c35186bd1f193c867908d089f1b40d46844f8589723522761c5f91d853d764fe845d13e93cce22e89f89e4715dc1f04f0987d615442c74f01893e12ac4094d318aee34c2758c6111d610c3e2b5830e9cab161472a44e188ba138277bc54904c13b1622f82a49d870d6422a457384220982287c5730a1d0d5e6d48d1706ae00aa1c7c099071e0efa5ccc5db17313aee10a82769d63161458a4e1180323842754c4c707263ffc2914e6781ce043271bc5610b5938a62ed900c8c3b153c30e4e1180b603f26f0c5691c21354e1a9833c9a9f11dc2284769871a12bc3b485c7091d015e02b8f5c9a7b170c3744d2f82563e9a661cee902192ee61828cf10a7e38da0f4c5f906b23c5c0f484549733100c82147698ad21da2319c3111d75179e2f383110c652cee2c086408493150c1244b0f83ae0b12578c5d512b60e5c24b435786ae289e1a4833c8733050c1cc8496944b158412449e9871a3df241ec4b11f911b9667b9038885b073c0398fe4854b10b441e82a513d20c2437249e9944e27a45788a25085a20f469782a495e310b4578883c949b12cc7d249dd895a37124aec4c52011256e1458f088bff31b463a85ff1881249e1ee8883818a37ca438c4b313b91bce2fa84c5057d18c62fa85d688c715743248630885b118c216830b10e110b621686f312b921c621689b08de710b423182a50de60c540a288828de7) (ReplayFast.packedGroup 6 0xd5e00183569a33000c68c495b8006256a578c00315e11bd600186f49ad3000c82043e580060f923ecc0030fb122ee00188ba965b000c5964491800612426b0c0031f81298e0018a629abf000c7d94d53800635a26a7c0031f252c760018b1c809f000c027478d80061e326a0c0031e55346e0018d1a9a7f000c744454580061512691c0031d290a8e00182a29a3f000c6d44d17800636aa03ec00300f934560018d14995b000c656448b8006122a686c0031a4533fe0018d168e2b000c38a4cd38006334a015c003005501d600180748c63000c2b08eec844f2a4c1138bf88ba7184c318428f8006174c148828f042a34c2661c5cd0ba2171c6614cdd8b0615ec0ef4cc99af6067c0c68b5c8eab04cc3aa4cb380863e6a654c2831c892a2e2ea8cfe828f151c54540898112051a270c49d09c12fde30b8d5e83d3130c0f4434f86ba0d3a046c39501192f9617d8e308b5b19242d64baf881a354a528c4c714a10a361469046964f17a45934b618bd2388a359c5e90d652cd62f48eee960f17a477e42ad8bd20ab2159c5e905651716262906a825f17142e385c3025d2b7e2f68f20951714fc6fb4a778aee3e2a53acec51eb913d62ad84f4845b154c1164a3b863a40624dac5e91e1d26460018383041229d2457ca5f1e8d210615c8dec8f831f045f981a515c11f060c8818d160d1ebe5ed831f18811eae16682c501d23f423d0c003028a3cac7eb479b83022aea3c9c30b00a11e163c2849f09361e423c2c78509521ea23c3c05b0096011c02f85c30b8e353a3b9c18d033e2d523b7c5c30b8e11423b6c5630c651d96090811f0c091d8e26c8be4828f000c10f81468ec315dc6b047599a963654104855f0aee0e2439380c91a1a381c13b41bd835a06f23abc3db07ae152a158c5e905611d5674f81aa8ea30304352474b8252297c75a81070216111c774473b87b63e1a39cc003056a34fa39bc5271b311cce0018f5a84a3030c6f9838904a10d0e197835d0685197601680ab0cb9118673d84ca80af010c230845900ad1cc6001878d0b4e3292396c5d90bc2347a270c3eb1ba212ec22986dd09c11c8e00185d31ae63502312c321063a2f42240c0030b9e17548158d5300550ef62f482870565097e762907908b2265a052c151029e049c072810714963ce40418f7f19820522046c21d014a0232032c0e50599018e2bc821b04bd00e600180471b1100462ef84a30c4a3702001c01100061cc2008c011007101860c38a76807715241de4039807609a401c80030e461d2c398403b80ca018c173803b0006018401c827d115e1ce416a8653181900e601c803b80061cb201cc0030e761ce401c803b09021cdc16a851505f2178400187331d8a33246aa473b915e000c39d422b982e2a3c1158bf68e6f1e1c3d7472380061cdc39145ad8aba15d42d6474b860e402a392c9b50dcd191625185df0aaa189437344f996462cd426f8b368903156c27c4011860600421e0c03f1bad076e74782891a6e076c2fd871e853b156c27e425d87120f02033cd6d1ba100de2aa8ddc806b066c0c98b5a802b2b7c0cb8aac802326447e3400f975e0a745e3400380061dcc0018765000600540318011001e019c01a814904ba041c23b87871d8a131c01b806300c21d5c25f81ab14b10976008800f16c2052201bc5f51d55005600180151cb21d4200ac003002a1db201ac0030ed9005600180150ea21d9403180670c922a2c030806520121e8412e8cdd0ede1e1c2ed84a9006a00da12ed0091d8232a40ed85a504b900de7168e390e4900d63c384a91d8a176c38b871b0d7a195c27181a7006a0a0482c82cf207632ac30284b70bda13143cd4035806e00d418a8172802b22bc32940038e96000c3b1875480071d2c3b187ab06161d843d5874b0b06086c0018841098e1d2c3d580031cfe086c2c1884109720c2c17a87630f8241e46aa871108a628ec25b855f18060e14659875880070c2c18382f50ec6160c10d861700c6018403280670276051400a8d6f0c8a000c25c82671fde0f5c128854d0f25005609d806500c6160c10d8061002a019c3ac84050946396c38884531c9e120425c83851c9a3b842fa800306b63fbc1ee85a904fd1f1638b8e9a8f571d2c3b1821b00c6018401b8035007200ec69682ef0e0a17240a287ab0c321f040d5817d096e157c27e47c18c32194a3d5c8af0ec11e4e83c87610dca1d623b1c5f705123dfc031801100ca0c0c17382c713c604223a5c06300ca1e4c3e087631d1e3dfc7398c35060605143e2864d0e960b9c3d584a305aa315a664cdf10c15261676289848f6717f42f48281202d1e866648075216212e480487b3097e1e8465f9009028a1dca858ccc900ea42c425c9009097a1eca457c5e5115d42c625c90090f5526462f482811321332625c804500963324857c049008a15242a082668cfb094c13e41bd837a19f466c50ad83521702855ce5f100942a625c8dda91a7234c25188ce9ec304d47b050a799821bea7b0c0a9035504b609681aa810302cc0408e779cee3d82852c3631aa11b2e06b86628417082c503446586d60fc43658464a14718b432950a1841633a27cdc3611f35292e0938c54947f011c0258450941f2064780881493ff27fc5258a0f093628fa84fc37f09f542761bf8474a137037466a446988ca3b14234410181aa))) (q (ReplayFast.packedGroup 6 0x2ede5ca8b25183633cc60c4bb5816e39da5c6cc95194630ba5bec549036e34325b2ce3110852c8e5b28c0b06422f3a0decb8f179e2c8c5da81bd176d2d660a284ca850b3be40f2828505592d265ac8b7d030a062c5a44b59971a2d640cb8bee97572e045c88b5d032e2fca5c0cbab02fe06145c0438387063f8a62dc3831909063e0c7818b157d29e60e284fc83432d745f981a115c1279e62d8db11861164e06980d501ae05245a642658a9e09944f340338066164a2c8ca790b212cbe1b4836318ed00d608c811f165d005600a803517572d340c58baa912b22545ed4cd783122d9a668c0ad016629fa57ecafd17cd32861c48f9c96ef32846184a79817229e2565cacb02ed1b8e2c386e28b132e0c5b3858916ed32865fd84ff18352b2e0ba809f06292ade55b8b45033e2b2a55bc199032a2ada649cb130efe12743d44839893a20e2589c7790f6212943d24a8596262a125d0cba7175a05fc5d08acf0b122e0a5a7c3d720c92ad66498c2d0b123282296c52d030205fc55a4ad3985a2c9420e8c189587307c5618ad1030e2d32561c18102fe2afa557cac315a606040bf8aae95a72b4c0c98b4e959f36945ca479b99ae2b3c3cd8d9c974f33445e24b7d974e05fc5be4b898b0e194a5aac49f1b512b765ac819f15b9183630686de8fa72d540ca8b888dc71b8c3e9849f1ac1166e1dd859b07120dec66d833107b900ee29f803a9c27121425b41b58a263eb40da8cce9b0f084c38a4cdd9a9e339266bcacf16912b06190903c953302fc0df425d835e337211dc25d077508c611d82308413082451e423d95822a620f0c1fb03c108ce119823d0a95182e29e8e12849314e412446098ada0efa2dbc6090b6e182a61bcd4f05612d9618e831f17852d0e1048fd895d73d447a7814891a734341f0467191a62362120c2410ce12b1e78f8ac1863e0c6c61b46cb82321b2a0a9c02102a52aae2b18fd495332f2418b8bd294e3008c66b425d86fe0972199c333107d1dce1c483e0837f2aac0df4153804a0522007c15902a6003a296cac7030e2d0a280c52d040a14021d1c773156d06fe54c8ac1033e2cf2007c00f037d00ce6c38aeb031e2d92005c0330cc219b41d18f4d001629c25d8cf9500552c6e0a0802a962f19743398eac80c305fc030400f801e0a6414d8bb0837f06fc58d8297162d3a5606090989c332f14576818716cd36965e2817f16cd361e0c48aae9543135c26f8c268c37186c70c426195420982552c189168d28f60228a3c95432a940c0817f15412a96586819315492aae54c818d03122aaa542cbc5182e0c9460645918b222b4c0558a8495b31dcc56c4c1f97222b840c98b5c95d7061c0c58aea95fb2bf40c38b768ba317447514767983e1d9c6124c1f89be136c60f4a7b8402081c158459395a62d3c0d08bc28b2302cc0568a7a8a5f164c29785909a1f153c2ec8d0e9ad3303418f8bc49ac309b43e7425d84ba0ffa589c269162531fe5b78b9d03262bca5d0cba117ce05fc5bb4b139b4a0c9c1918bd09617184c2bd8f951ac12a8e08c8c7e84c32a8c58981871615021e10e808704c134fe2968bf500e9330e0248cc294f302bc05a8a78952b01dc54a4cc39a9e00ac0d782b29503061c5404c7f823a04445ab4b11822604845884c7980864292604c55f181104d609a8f64873b0e74679436586ca361a2cac365065e1652595cbcf17860c8c5ec4abd8df629ca165c2391655028616580a086873b241a14aad8882330a54fc2891ad115f62be86171a5a34fc2e7902e953306640c18195155900d600a803502fe061455e4015953200d400a4a9995822cf40d08b8e952b3adc048422b8236198a113c22704562a7c1ce8a9484570e7c1d08c7e844f31e454c83a3192508961158225044d3a2e2c084c920693a261bc83fe8f9b09b43e64e7f842239162b3854a9aef128c81c8cf71aed38e6100823704fd2e1611a81b1039d2cfe00f80a6952f3ba479640659d1e0a242fb82c5059a01940948a9686b3176c1ac436d86da138a01ac18100692b0e5618b85030e2cfa0f0c1b503c1106e253841a959f03fc6ce817f030e2b3a718c83b097620c251ec0c300e913066478a29098228f2712c04700920b0a70ccedf19292eb65ca8ba10b122eb2647c4bf097a288a30dc4d709aa323a2dcc53f0a72424a298c5310b72186c23d47a18f423862711c40b0ba5380e27287130c4537de0a88bc49bdb176c8384ddd9d8a0c02619cc331b71375e3c087bd07d61ed26e5c55107d6164a6e0c43508d936f60388e249b5715441f5858a9b53155477f8dd09b3312f46de4d8b840e080c1214d738aba15d432485aa8ecb149c156828503b91d0e06a87428c0b00b405a8d508c030bc477282911a6107a62598e168007102c65f84c3000607a21b6c0bb0c0a18043b2836c952f3d7c08445959ec60e7c76e452785020ab2225c201055903c607882cf19c90d6622f8f8c83ff07e46c5407f80fe02820eac1d50a4e387a0ecc38107fd02162fd857d205e3ea41ac8e5f03b2000c2e88d1f072a380c1f380c5010a29b42b285948007397c7d481ff03b20d642fd857d205e35cc2258ec3020a04ac686800307cd1416282801295072a0c54e8427152d36261488d0c9b033bdc7ce40038006360234ec0030d3935ee0018dca9ae7000c745470380061c0a698c0031a61) (q (ReplayFast.packedGroup 6 0x86610c8af487c30f844d8453d98d22f5c26a8c6e8a6331a45eb84df18c50f861f0864d1b9d13ee27d853d09aa135c64544fb97d22fbc2698be287c305e46bd84fa84a30f8412844fb8a6213ea1fec5cb0b210fee1fe83fb00e914c632685310a220fd41fc83cb035201f47aa8bed16ba2f7c2138999095625ba21ec597087916262c984db09ba3182298c1791af614c22a0c213005514f664884df192d14ee5f88c9909aa327a298c1790c2a0e4c6e488688a2341cc5f684d917cd13ee326845484a309443b18bea899f18546a244558a7a14c21f0c4cd09a2133c5f0425189b61374646417982f2094432784c108a909460bc851104a205e41f0853b099613ea29dcb6505f6295227dc64d193d0f861f08561051e3852128c17909f6323c0bc84cb04a110f62ce838284a3094464f4383819601fa128cc9717de137c1938c910b5230aa0bcc1790a76193c21e417987c2150432783830ba21bec30b8d0b013e15b40be817916b23d5412880be8a831bec1f08589070615042e8c2fb1041150630b8d0b042a17442a088bb20f20be447045d19e6e37fa1c1c3830b131624254849f1409162629d85890c9e132c298453b8c9a0f843ac86fa8a632fcc26d8c9a87c30f84298853a8b13162451945318a620f844d2849b1315172e26684d117a9164e5ea84d917a516465ec84db18d5162625d8a488a7b13342688bec8a630f84298853b8c9a2fc464c84d508a913ee6348bd709aa13ea298c49f09522602296cc6d09b62f6a288c4c109f7132c63744558996327a21ec4c1099631ca1f0c83f054a260a1d8c59707610f4e2b08d24879b14f42a085b086ff15dc1fa837f1b290eee51d8ac117990ede1db8a01093a27321dbc49b094e27821d8c59d0a95028606580a0875b2dd45c184ff16bd054e0a98a7101ca2ec21c5c189031a2aea05cc57707cd02ce05c80b315190e0e83c8a0a86ff3e241f04357808a012c1ef427595d62b0a130c27304ea01d211dc6ad0e3508c631185310c41089e2f088e0806b0eac2d84001806a00042c38313047500d611384c31ebe161c3278001006a0d5c1ed83d704c205640ae82590462182455e426180020d5c84885871ebe193c11383db07ae10e4130823114c229921abc22708723d7c2c3864f0002424466442279ebe161c3278001212200d4113815902ba14ec66086fb17e2064464f42279ebe161c327800121222eac65f8f5f0b0e193c0008035087a089c2c283dd071212dc37d8ac8844f04ac11342e187123c5a130c00104b3161c11dcca51e96241423b422792ae11da0d0c5c90bd2420a0c7c40b1185061683b818517ce134464a4185899e13745f940358b0e00041bf8c9d071200d423b8099994a3ac471d40359de6161c7af864f013200d41e88cc8806b161c000837f193a39447798f5f0132034401a83cd030a161c62d864f175605747cc8b7704a627fc23b8a671dce32920c2c5f91a42144433e40359ebe161c3278cc8800300d40b48000821f0fcc311406180c206540cc8abe80c32b440cf8b4c800300d40ae822700023e9c09b812b0c4a2b3a00ac83f054a2722000c185044e00d42c3837f1e960ffc1d7839b08ee04ac09b810f049a0b04211815d0476164400289e703420054557852d031e018421a81f506d2000211dc3d117550616113803502ba05a40c24227806a161c85141a197560f4460f418f969a06045c083d1157d03be1c4883c817f06840c7900c806b00d421c812b017e2b5c7058fa708ee2ad45d38b8d06f6134441f82a5030a05641dd8227139102fe01a809982561a8201ace0b01322eb401a8ad71f4e04dc8538d9a806b382c56b80990eba00d47d3805b026204dc2b2838f01de056404f8ac3175602fc217843507ae2fdc1c583b9062a13c461b40ef8aca3ae204cc03515ae16240c48ba6806b161c1bf8ef3006a36f423b403586fe13ec2c380990aca00d40ac837f15ae3d2c23b823b00de32f46908cc907a237cc12c85d11d85026601a81590b0e3d2c04c8565047502661bf847700b6397c1c48ad719823d2c5d683b119920f4c1e883cd010637cc5fb81531a3e11542e185cb0bfa3b343758b7713fe21fc4104035975a0dfc56b858702ea0b841d6809f076e02645d78cc104c22fdc56585e908ee00d402d81370706353c15881c71a3e03bc1ab4261817e1e6c3718e18806b2b5c2c3837f02ea330404c83b7013e0eb41708bad073611dc087813717562b3c21a83d1006a001444f8261183e14b43cd8bf7165e07d42c980b9083a198a5d6cad70eb92e865bf819f160906165d38bad1742061421c8b8c95af161c7af86509567256c16347ab8baa1eaa142cab315ad078e0f182848cbb00f432e4c858bee3a12588c3911d15289e08c8b1087170e2c5134c778aee3f2212ec1f904b92ebe1c88bae8e73389439c43e586060f924a2c5e512892c762b38b1c930b176c4c246f58c2a1bd23ecc6150fb122ee2b688ba976f15246af4ac9993e06745d44661993e2fc40c28ba881272c145f881811751000601686610cda024c354807900022b225bbcbf1193e062c5bf4035886a10e401a879a90ff09b45bb459b8b3621e443f849f10ed00d63718bc5006a2eda60cc7850f121ec425187a4912f38041b88454911318946b4459b8b36126c254888e8b37222425188968a773ae4768853b0b35) (ReplayFast.packedGroup 6 0x3047448c7a81ff005425d8407139a17bc375863b1e1a1b8436f86c50d7a1b4c215877508fa03fc4908ced02761a543a88624810312cc666825702de05a40b88ba516722fb40408a9c90df00540dd86eb10de12cc4f089f1097606a41808979027631f4495486f837600543758587096623444f28925045e396443748d18bde100c24c886d9e1a3e94370477b92ee1dec38189de902319446664775919e32dc4e64409862223f2073c10d01ce2d1a0ddc96f03760c0c4a241bb93aa2d444ec89db12de248c4a2886d11a20a24736881105fa1c6c32b871108a606a417c87751ce63a3c0329009027605640a2814f02aa3b6425c89d3093e3c346bb84e508fa2a1c5908bb306d602dc204811d0376198a5abc27918292d464b7830b128b25bc4368f7f12451d9677c87648c3f155c30f422d845a06e44a24541842e1502456c18b17b5172e45685ca969b08541838de902b628925a5c5e91f852d1e71a8f1d19c92d162b08cde8b6b16d44bf4b419a1a40d40154b3d85f62002598cdc9079235fa147c28f1cd92cbe7ef815d1cd5222e6b0888a9657145428b90aa963b17942fd84f48d631ac41d34a8d941e3cda455c105115500a629f85430b55008e0118029072e1c52513ce7d1cb639744e646018ac2085430049e79cde379a456c19113cd181e30388ac8b1338945134067893a019a22bc4570b11227e30a8b1c83cb3fb40f245a78b4e2a32115c08f04550a3e2b0828e8f5717343d5436986ce0da21d4c3a9113d015e1af805687cb17a41f2457d9e8615f21b2c02f06c9180630b8600963b12c458e400f829a003a58fc1271de12c4e211847294133ebc43447779626324c6c284ab0eed27b60d48a08901727b440588ca962f16146c04b0d80be01641ff4af584723c4a575c46d01412b762ae8f1495af33b429382c30bf639d256acec50fa5140e79185031ed61c7a567c5f719d90fc61cf83f08b630f5c2bb83d11f1216c201ac55f006a152a566c3fb0e6d079629f81b303c91b8e371818d03062b42565cacb032a06245c34acb96a2060c5a04ac98c2e283c2cf854a958334f423140218042005c00f82171a612af66388c6d09b2319a55dc55b0b61140e38f85031e452ae61ad8146800300042364ab395de0e24657837e954713c41214a278bfa2aca0f2c1e503b91cde29f8d9283cb1cdc0f244518baa11424ebc12302362cc242acea510aa2ae2174c61705d1045e5138116936700ac68f89b2915711340258d22889f170c2e3844e8d8f1b1c455443b8876365a08bcaa313ae045c58643c386920f0a557c205039d215626a84d317a5092610a856b0492182c2a546c785aa24e2303c2d5128d019e25d83eb00cd0c261848aae88b7116c42a86c70c0d2ae663284df17b12ad62b185e506e213f21b6c36d1b7102e6022804b01712abe7588f431a192a9676b8c52951b38ec3c64a8181d2368a53ec5df0bb2262253cc1c51ee1299e36c871b1cb929862f08036884b31b45b9842518e528ee28b8d0e844f177c1134a398bb23c9c73e4a0f84363aea4ffc3091d211e6e3cd8b2a895f12bc7e5403d807a2c5a3cdc79b187a0ca460a49e7833a068c59e45939c4a2aca2c4c589099a164a4ebca2715462c7a115ccd101562b82057c1f3015e08aa470c8e108be408a482cdbd1de123867998a1491bb1bac46e47d3931211744bf467d8cfa1f4a46ec9c508be275a43fc87f08be1164477487f91ba117447143d387a62f5418b8bca8c4b18945c5819516ad1a5643f819503322ae2153cd8b04860a9c173461b91c2186c34a48e18c362fb245dc52b0a5201d2356c6ad15a9227e1bc8ff290ff2b340cf8b468b430f242d085991f111d9e06786a48b971d9c2e5487d96f206545d146378aba18da2c9c593185520e61408ce48a6314c456d4099813235aa3cdc327064a302a1b4c36906ba320a3b3c183031206445a5476381a2169c0ec471f8a7e150c2d7469597e6134c5f342cb859608e401086948dd7117422c89cc8dc72e440cc8ae08d5b06645c3467d830606245a243d386360c7c61c42338c2a0e4c6c383d280ff0324119807e8c4b060c552460995122a0453e438b87162b722b3c56714f1174664c8b7f084e321a2e5cb8f032a2d6a2c9cc2709b62f0a2c4cc2b184a13545e0453d9e0220e4507453b8ece3a5c5de84d9177d14e62f085df11cd14c60c4818d157113ee8428fab1431125624a845f08b2221224ac87d08ba21d21fec37906e60cf2050d07d0142323c26581a907c22faa128c25109f502866bd80a0849f162429840a1849e0284265865108a905e61fe853c814305e4127853b0ad215ac29f85390c2218d432885c70bd2144405084948b230c8c5df453b8ca218da050cdbd028604fc07e80a102f9093e4cd824f0996323c0d48beb08ba14b622c898887c3416c1f089fa849f266c0bc86350b8e12542ae85c90b8606a412783e188ba116450b424f97aa0c644348bbf123e2e4c127871e82f305e46bd89b102f235ec1f0864f0a5a14ec0d48bf10b220bec25487fc8b2306a45f6898b08b2266229dc3e10c9e05e429d8dcf08aa14441e884a9095625b404f817d1eaa332229dc64f1b9e185429d8ee710cd14ee327851108aa0f2c6de853b035237d44ec84a713f114b62968c708a773d5451c45118a2241d222ac4550a750f860bc8d7b07c1))))) (q (q (q (ReplayFast.packedGroup 6 0x12be02d8059008a011c0d5816a89171efc32487c288af18cc00d805d0bca03dc2164447808a011c0df4443888e110c519848b13b627ec24d8a2308ae12ba245c4a713f5111e51484431466325c25984b5144627ec0dd86e70daa114c36e8447088628cc2f2856318d6138c51883251b05115e5148443146641743b444478c5a326a221c6190c9a326a21fc2790faa028a21ac9ef145e374452243c18a42403a1dbc22f130d06d62f981b484bf097c3e942a588ae309461384d1177d07661ff81d905490e8e31f85c31b690d8e2f48d4f0bad0d0e022804b06ae41a458642a1914212ec4d0429b897636fa11fcbeb120a3232119c57516e104fe2b08615004208ca011c2970dfa202c01189c31af2262c263813f0352054411f8999097e11642368bea847f1dc46be8653072618542678dc9047e1502011c297101608ac1c987710c2a131c2c080231126104c2a08e44852f422c17c85810726202c30a8e7f109109ee32b8e78847f2c441a9888314a108ae84589c2835b06b446441d19b5e129453341ad835a09ec3a3883f109624246a687051ae2122c60182f5061617d447a890711de0e245aa88d6835b08ac3f188c9035a23d43a38909047e192441f889d097a033447183b711ae1b9c0e886d6847f241c11587e311921d1c11f80cd11ad08fe41f81ad11ea12f439288e2845706b447a823f113a08ac46b89090c92241c41f82fb16aa23bc4f1884a8457242411588c8847f161c328823f119209ec3a3884b1806377c7a18d88847f161c464830b0ca508ae13d8747116a212c0328e8f1806075c09e8cfe83a30fac2a881ad11ea0e1c13d86af0db63f741d2808f067e212c6e985151b9609a413687e30626395a0d6c83f035a0744263864c83a306b432681ad03a2235c4718907045623bc11bc5f50c8508ae4ee871b0cae12ac4d441d18e8e1e8446441ad8e8e1c0c464416b95b206241d1416185060c1417641558bfa28fc34e412f8bba0bdc150412d8c2215746984119888610fc4b240859a6e021208ac0e519f100c60188047199100c60188af300b21a92080c587202903661a180f48063011c55f812f020200c40968aa8806305ac53f802d025e012c57d816115c208ac06c836306ba2c2457c84f100622b8a06cc12f0092011c5728abf022a046406c832515a2055457b416180b6058457b83231ad6028a0b5c15f02d6074457041018036017414981ad15c6073c080823f04722bdc19180a282030174149801b035a2b8c0e7812f0092011c57281eb157e04540258afb000a29fc01682971552040414c868515ee08dc05180b50c0a31e41ae8b0909e22be214bc2931c2107461928af6835b011c14d829715522bdc0b08155158504be0238abf00962bec2138b13160500c60248ae5035a011c55f812f1552384414980310d0e199c84a412f853604b63418100823307ac1e04113818204b2051c113178a028c08c8b67032a2e5208cc113178a028c5b38119034630ba08cc435185a074408c8c1b02262f140518b6702962c942238c2306be04bc5768f591852109c20c84d90e1d04be21a8c2d02262f140518b6702962c940a68a8f088e308c08881d1025e10647058c28888f044c5e2814f182e052c59281191836028c5b38ef30ece30a460684270e8619d4340810083a3044c0e88bc48233044c5e2843503a2046221ac1131bed04660898bc5023230b40898bc507b22bb40a58b250a1610646148435088d142e0898bc501462d9c088812f0796308a223c113178a04d456942b7818e3b4a0f6c1311eaa38d406e8cf519de10cc72941d181462d9c06c80d503da2e52054c6770d4d028e74a8aed024e06ac77880a9018e308c54780a303322e52051c07702a230b47b786690ce6028a006c00d03a107b60a58b24825f3abc7b74119829a2a3a089ccd702260644617411383520464614850b08461104223844518361534592802f03da0d840218113025e001c76286cc83db02ec0568c2307a22bb2097c2b7025e29a4094874b108217a45fd81ed1ea630c22a6ca691c6a394c67a450b825e042409482b7834e2222097c0e50a15047e83c870e8233060c0c88b951e9230ba089ca690242047c0898119185230345b38b251c6a03747aa82bd056e04bc21985d68a17060c5ca44d78352089a244cc5105322cda23ec4df18a10f0e26b84d5188d03361838f4301990a4630d822684fb0a4409e8de8819b32ec04f8307042a2edc68186ed1a1608042b686171dce04f40a080cd005616641e140cd976e38ec13e80fd019a3cf40b9834916350afe15f8adc8857157432485e6885312fc6b240c981922bd21b9c5811d52122424741fb83f61d92113c227107d0a961b9850a844f0a9401bc879141a24d44c184290f123dfc747900900ca30d417a813b028a04f425c81d7141627f41138037139233fc2b28c0288533a044c141af9f7e06bc7638cc2845b154c136868d0db608b212bc5211b1a3b647b841718ae228ea07fc26d0fd209b43e5881b0b0609a48048e590ff6086c6828e8f027603fc0a2881281ff3c1c25c86130eae20542a6862b10321b94407408183760054375846d0b0e12cc24c886f13a227344e384bb010203fc0d48beb02a22e8c2c084bb080e17bc24c81a702c637e459b86e10dbe035c36286d3085210ac23d834d02220e141f38ee3107a) (q (ReplayFast.packedGroup 6 0x186401d9003103e29d423684b70df60bec1818c688a9b186443b854d140915ce32a8dfd103d15363298e58816b09e405140b381662f0c05a8a888a8b150c29f80c514d915066e88de3196d149635f870706b10d8e1858a10802f005c1b1413f802e04fa066c017019904b600b812c8a33005c2a0450f802e2d02147c017051d12be00b86008923005c566448b802e234a23ec01715d511de00b89b28613005c1844473802e169a22bc0171175028600b80a087f7005c1fd4153802e054a130c01704c1114600b8b7c888f005c66e420b802e082a044c017011110a600b87228837005c3184415802e26421ffc0170e610f9600b873287ab005c85043d3802e35ea1e1c0171a610f0600b8d188767005c4ad43ad802e2bc21bfc0170de90dde00b8a9e86d3005c1f24357802e1f621a4c01718850d0e00b8b2c866b005c2484327802e354a160c017113d0a8e00b8f7a809f005c027427f802e1e3213ac0171951099e00b8d1a84a3005c50341e5802e15120e7c0170545061e00b8d1e81fb005c68b40b9802e345203ac0171959017e00b8d0c80bb005c38a405b802e33a2015c0170055011e00b8074808b14945f4403b802e157c30985e9008a011c31d86b31a82016c7238e4901d60fd420a803b066a355a02dc017060632a202cc32700972a8460e4047808e15d43234049878611f462540479c9217d4113846d07ea157c023803b802e087c1108e47027a056c01583490075011e2a483bf04a2053472340459f1e15d47348d350abe184c1c4837f133e0c0c3098f9103ca352c1bb855f008a17cc55983d502b63982022c2830bd2184c1e08dac80630ecc23f8387037500766e883eb0da1006e2ba854a803316a43cd4017802e00c41338049008a193432885a90b2e168c00c85730e81006600d801d00ba017c6838dd3039e2c641a5401788ae016c02c81ab0096006400b804514a2052422340318172099c01883f50096011452880fd0ab6114425b4031809601145288d7d01fa2fd4133805b00b2017402f83ff05820d0c1cd84b5075e12e423982271a7e061c02380310f6d011e239826700b2017c1ff839b009601240c38c01044e27dc018c54f008a00c40258049008e09d43ce87830f2e0eb40c986e484eb0114018826707d2012c0238a83005a02ac354866d04ea1e9c3c5860d198909d60258049008e2ffc1d68c0109160da428c8fa0830f11cc02580490f621ee43cf879108b2300207ec26700b2012c022805f04fe35f4528818707fe09d43d8879f08da1e1407e427580b60164022804700ba017c68e8274830f012c0228a511afa09fc13383e907ea1d740228031008e1dfc3d8879f0f521ddc6e884bb16fe114c0c38d6684ff35f413f4275835609d213fc27f0c32099c025804514a230643cc805b213a03f213fc26704fe0d5c3c184a907a50d5e30c804500b6011c2e2878506ad09fe30c8423008a012c23980fd14a21e1207ec04b008e174205cc7b501721eb407e87c7093e0f4c20d84290e9e03f43e380b90f5a1ed413383e900b2017c1ff87bd075e153c3ca88250bbe1c6436d8e3f04fe14542c587ba88531ed405c87ad01fa1f1c13383e90bc209fc3dd841b0f7a153c3ca8adf0f85106e05c80fd04ce0fd425b427f8096012413f85210a1d09fe3da849f04ce0fa402487bd1a4218743d1871b07c212ec6db40fd84ce1d7425a8477161902e63da826700b6006400e805f0172130c13f83f50f0210a43e3855d0966179c1a5879508e603f420d442984ce09fc1fa87810172130c3d184b90f6a0fa43ca8fc513b90f4e022826700b6011c1abcef120d909fe05c84c304ce016402f83ff096209fc25887a30f6a1e5422c84a908e6326205cc3930f6a099c02c805f01720ffc3ca8e510f4611cc214426786ae0f4c1338741008a016c0258049008e328458b8dd71ad62bf213fc7bd04fe3cfc3e3427f80b2017413f872b04da028a1abc3d300b601640d584570032005c022804706ae131c0a48ac28917012c02480471912300421383ac88af115c245872e88af17dc22b448ba15e16e4601426787a6122c257854d1a6a099c2638019002e0524022804700c1099e6c785cf0aea2aec73682668a9b012c02280471e460e4c3d684a5199201840a88ba0895f12bc6ac8780895f0f4c6c785f71ab21d4a245c3d308ee01140258f23215e1cf2133c05900ba283c133827688ef1574228c5e700360074666875d0bca0c4c25a8ff487a7114430c83d30c9911d6256803688af0a246cf43d386ae0f4c02d805903561314022804700be11d40df81450ed612141c58045008e12bc26c853087a7114430c865306ae12e402d804b008a017c2648d591e4611d42a490af0e6a18643bb805b00b206ac1e9883f0ef236fc3d243d380b6006400b8045008e01741c581bf0292057478382e50ebe11741e9445186ae122c228864d0f62016c02c8045008e017c0d581a9099211d43cf845d15b511461ab84570c92016c02f847708a215344348267809201142bc82668a9b012c02285491e45114602c804b0616142c3c3863508a234b4721814688a3012c02385cf08a1142e26584cf8966383222bc05b00b2017402f865117ea34fc26784b50ad2115a267c01d00be0d2c6e9448b8916133a268c6ef1e11133e1ab86510096011431e883f113a12bc1f587730ef9) (ReplayFast.packedGroup 6 0x15fc0ec82df158d01de1088019062615ac376824b048a023c1348979070e0fac3588dca80b3089c7d8849b00b1012e434801908f2161c1898ccd10b608bc43240498032161c18988108033089c1758577003203da010cbaf00550066175828f004201dc00c8049020a0c4c2b5861100fe012c70281390b89012e71b862702062c7c08283130ad6184467a804b012e29e40c38eb51e8e04b411a820d0121012e189856b144a084c02540918486091475f809b012e084c28c8047030e0ff203fc07705d60a3c01080190092040c1fb82608093040c082856b0c2216bc2d5827104e63e7c1308049088a110407b862720ce122a024c6110ad63e7c1a8401980ee008414782eb0ad600642d785ab212e35cc7aa846d062611f404884b30c4e215426084f900fe2c9c0948049053221fc1928bea80ff11b47aa83131ae6024423e84b30982215425a861104e209cc11180ed18aa0424173817301d23bec02482cb064a06f200cc0771eaa008417583130ad618441ef83f7017e00641e38b45012229342d6815300fe05ca048c4cb096611f200cc07705d60fdc05f83f9051e0c4c30882bf08fa006401c8129057a0b8c3138f5680330c4c17582bf00ee02fc23e84b309823d54010828f1072006404840bf8d6e298a048c313057e3d5423686371c6e12cc81f84c1196206b41f0848918d501de010828f05d60c4c2b5861100ee18dc1878e650b5638dc25985c30b92168437482c71bd605240488461017d024622783cb0edd01de17580210c92184403b85e5012209c45988ff68123385c0ad8167153101de175828f0c920c4c7d78f0b10d1002617f86910d2619e43378091001201dc0798aa6829328d43b38ff6828f338c0ff824a80b312741a4404b8bfa18440be81730966189c7ca8d11030e3a4a010c28f05d60c4c2b586110c0a168c2d2802108da382c7d3812b026217f409b814700960924028805902e5051e109828b05920912025c097013e11b42fe8f4b0c22061c2c48027009617240a38371066e090414e4147825a08440a3404b8c2217942eb402185d618142d2828f062615ac3088021164e381402580ed0b8a041409cc40d030e025c20d40ed850217a47aa8f57057a3392025c5a50ad618cc1408b4d0626381459386490c22012c07682b31412056c0b38241153235fc1eb85ca81db05b4153404b907205b47d78ad6804303dc175828f0c0a19242d185a5009603b401084b302ae093c02cc5a5062615ac30884b30c4e056c6888a25048617ec1028ce3058500861898cbb0042016409c8faf00a2289425a8213163a421c16141398626059c306906080b311f425984cb00b22152010c3130ad6184401081390bfa2a8c5d78592827303dc0b6809b01ee115c0b3813881db16942d1864906261d542248e9f07aa07a4076817702e612d4313814910aa32ec0aa80598982097c02c4155851a14ea0a4c3d50626132c1468149042208d455a8146829315ac293824481db0c4c0768a2502b603da076c56b0c223e5474f81e90a9208541088a71029229b407685e51a220554281405980b22faa025cb6d009607a62f281e880970bac30285a50b461924189804b1d2a049c0d5809b0c160f8c194c4cb088a3c8a025c6110ad6181467a824f02a60bac2d285a30c920a3c18981730136105c42a804909be1354194804a8a7715ac7b98f410ace0a745c2812c89bf16441918bc309a62ef226ac4df09aa0c8c61044178996040c22b404980922f2c5e484d3179d093e17585a50b460a3c1898611051232ec0668fbb04922d340a684f1049e14ec19184170a9a0d2424e8c49189e137c5e6460d8b92170c163460586263332300cec513810a3e17583131aea0a3a2e8cec510d9149e0e2812c851f0a3c48f440f85b2072429341af862615ac30886330b8a103c0d781868b8b17f472943df896a2312175c3df05d607a425990508b4f382c3aa8c4e85d70c4c1ef889d05d6169c2b943df85d625842598a4285d70c4c1ef889d05d611e42d3c22f19990bae4de889d07be0bac23c822f0ca10f7e4c38f830626261c10a83df02a2169a1efc313130e08541ef85a785e20a2449b43df896a0d241c38313130e26ec24c821504fa27b425e856b0c2204ec0ad847f04922a24125845304021b7427283e9073e2f741b883df06123e7a2cccf5f1d9d162e3e680b486932744158c5991ebe00dc46e89cd0b1611b42c3892106920b5446782810bd217dc3098acf1eaa2a5c7ab8839056231140348e388693162c2c38f5f08da00dc46e8599124206a45e583490d6e405407f8c068b3324842fb8f5f006e23742c5858708da184c0d4834901fe16642f482db05b23d5c2d390150ea22d8c0cf8ae88b4f2efc7ec8ada8b3335743aa8bbe86930d242c585870ca630444b643499ebe11b42cc85a7006e23740d48bed0d6e1d5451a8e2b05020d222d3c9cd1ebe11b401b88dd18a60b544678921146e25b22ccc58b0b0e03fc05182791cb224822c5c86b0b16273c4e589d10b4e24822c5c9d10b32233c17c86190b16271401b89cd0eea1c0432a8e7d0b7312646bc86fa8b4f192472c45999d0225b22c5c9e313a115ce2a68980868708441a1454d90ee15347bf89328a9b0c2c5018a05140215344f189f48a9b1764499854d11be26041448037196e1c0473685728a9b108c502854d1302))) (q (ReplayFast.packedGroup 6 0x319c0bb839b0ec505de76a8344812b2a4c76c8223012905b65da868882d70cbc1ae83408073081c1bc80d1007105563568183031a2b120a9c5711c8103a670e86f6817f0be43018df1197100467478f7f02760bd400840778c9e10fa039c04b1319019e09d80768097012c185893d1102012e025830b1aea0c2c43d8f7f126d012e009857302aa012c2358037017e158c1cd81a900ce21d42fa836880970c2c02587cd0b0e09e40aa80e9006e15cc2f287931bc20ac41f58073165e0b7c36384bd181501ce2b185e504f218f47a1807315563fd470083311e4a06d416f86c7085a30140358e888097055401b804b0ae503a60a980e882ab161c699415386161c12074c5870b15012e074830b070e0fac0798d391e6a12e409d804a81d3160c1588569061610a46ef40bf96320ac2045c38917ed006605f80192012247407482270116006480484bf122104e656a85b682130a844ca408b8116192400c900912320e6c11380190116192407483eb08da042456a81a9047d04264cb81a90a5a08fa074c08b0c9202fc4a68109076e03a2084c08b044e00644a68109201204e424e83eb1a761b7c36986e7121d051e1f58c32827312f4084c649134608bc2b940198992022c05f801901d212e411384c7021226644d2845d0137127404d41098c9226544d0845d12bd03a644e8649137d006626380e9044e268c2648019132d03a62638587011608bc113857309c213244bf40bf817e186411b84c9017f02fc07484c7021102fe05f80e90213402448840bf81d2263c25c80be820b0fac69d8a530dbd03de2058399002d03a611384ab084629f412f8dc70e221c6c22986571ba203dc0748f85201103a60748e7881ef15cc263904e81e71274250803681d306a448a40bf8e4a25fa045c08b1cb2247407980bf1cb203dc6ed84b9084611b4113845d01d20b7c55240e9844e26b42f884e107d603a42b940f789660dca045c08b01e7396448d408b844e022c05f40e99866244a05fcd7d1cb2244204dc51b1ba1025e0d48cb51c4e139a045ce2d0e36195c255845d097e3522011c8690092218405a885d097e06a407488670116008c07b408b81d2219c04588630aea025c02485e901361044209885b0a3202fc5b88858811721840d480b501162172074c013012f1f2407480f3012d03de2e0885a81e7218443280b510ba11742f7884f063a17dc37488670bb23c6c6fe4097816a11b443081a9016a217425f804910ca117404b8b531ad603b62638bea812f218405a885d097e0124432845d012d03a63e48861016a217425f804910ca1174431827904da11b404bc4c7184d0126430885f012e02d442e886510c2117442f80491092039e3a28cb681c3127c1184049816a2174430885f009217a405a885d10c221941888b1910b213844318add10d102fe43280b510ba12b44ee90570e2d02d67af886881372c1c42740978936216a048c58704da02d2045c85b00ff26dc254901c809306a44338de510b500660d48066802701242b580190b0e004c32885e6802715ac02486330626004c2e7807f03923bd4159816d1b1501fe0248313002617dc2e781cd1695004e0488049062615ac319808b00260a04207807f0b0609740a3816d056501fe18980910032161c30880490ad6022c009840f19c6394c438854b067602fc0d78da3004a26d40ef807f1f4639543ab90088027078c0098211048a33840f08b4a811701247df809b012e17a44389003062615ac58c80190b0e18442c080bf01c201fc75880e90c8e022c07380ed07a224140df407f8bd2182c03f805e81db2adc2c08a910cf903a63d58e5281c316042648187002e2c441c88baf06a63baa05fc217017d026e2b580490c66089c58c80190c220fac040809b042e160405fc3950a95026e1f481871622005a04bc049039a15ac02483130c6605b41598281055600642c3809113ce0102048c049163217cc2bd80910a260dc4710409180920c4c2b58633163200642c386110122025c702809b039a077412181fd2041026e0248611163217cc80340978be638ec8038ff903f502462bd80490c220d0a03fcb35146a02fa024c56b009201fc189821504fa15f203fc07f1f06012203fc0490842012413e85c90b9e175403f830900920c4c308815b049205442b580190b0e03347f58c11044e09f44ab8e3b1f323274083906301020fac0b5407f93fe012203bce4f08fe0e1c1a4407180662ac419182848097196c23f40498032161c189804b009201c4259857300ee3332038c3130092012c00c8f3f20c2171c038848f0b0e01de11789a280e30c4c83085c70092012c247857280b307c4365404b8032089c0388fb108f201242c38313199a08bc1a484e107d60e1c2f28059009615ac25e8d3b0dbe25fc36984c91fce11ec804840119d501c603b85150096089c00c83131f6201246e98583162a3fcc1d4806d00e211244bc83eb012101de03b8fb112f101de02c804b044e00641cd83870aa20fac03b807f0de21be43558657074e0e94047833f00b2012c189856b1cae089c30885e5009207142c18b15012e17cc04d805f017f038407581728137069c25e84e4812f374c3b183130bca09bc00c85870a0201c42248091835608f203fc227009600641f5839b0422161c189856b1b9636ac1348e57013603dc0248167100a) (q (ReplayFast.packedGroup 6 0x5340a88a9318e202dc20c8c670e1e0f442668c72800f0034029802718da010c599800516e62e7c0cb8c73000e059c63883d1157a332a003c00d152602dc003400d804e089c0068abd1b4e00bc57b800516e6064c04a400d805e2bdc0138c6d000a2dcc0218b33112a064c5cf80370832003201bc02f000a009c6368b730072317c21380431666015444a80cf01aa044401f8663006e3174054834e807300bc002803880ab00bc0138c6d000a0d8462f803987961f42017c02718da089c0178c7309a6029c633403786f20162017c02718da00e4113802707b2317c1e88c671b4e2af40a880c1173e059c5498055006e089c0138c6d00862ccc0028b7300b20354088802f007e01e433180a5065a015a02cc1e700b204cc02340a5805e3e847b6405581823b2a01bc027000a2dcc0218b33022231746e6839f02d9009e0138c73000a2dcc4568f59004e00143e84027816202bc01b8f5915ee009c0218b33000a2dcc8488ed30146031c1358a95152500de058803718ba36cc09b8058806f02bc058803717b6009c0528c6700aa00145b9804316660354088817f035203d45cf867b02b61ad41f88a92806f2f6c01380a518ce31c426e8036816302bc01380a518ce00145b9804316660354088803f0cc60d7c6e08c5e815f029463380bb1ec22f6a013c02700862ccc0578c71083a31741bd824c815f00145b98151032a2e7a052cef30149029e0028b7307a2068c63940a597b600145b9889503160f446394043804e052c5cf800516e6064c57b8113004d00e61b58006805b05345cf402797b600140c48b728017062c639400580162f6c002819118e5002e013814b173e002c6368b1f18ce0dac0028c7309a6058c0af8c7115260e842374027801631b4599811d163e319c1b5800518e6134c013842308d21b24335802d173e0534052815115262bdc7b78c70805b31b4599842318ce0dac63984d301ae047a013ca4b173e00140ce8c7280170adc0058b9f000a31cc0cd8f5915ed002e005800d82a231c2005c00b093205ec0028c73014a069457b400b94d607b2002c039001a31040658b9f000a10e484d8cd51666046c1ba8c5f00863d14633802700160adc5494027988207ac0f981f703de01645fe8c1718ea2fe40138c5c80170d9409a8c5c800b00e4002800b152602dc016400b800a029c0058c5e814f0f6457b804d816206fa005c00b18ba00e40068c410196059c0af8b9f166631b46388123073a00b658f8c66801700e40068c41019600140b3815f173e2ccc06b8c6d18e210640058c171d4219fc3678127163e319c55e80b106de2bdc63a837d0411002e599804d00a602bc05e8176800f0f44633400598da00e40038a9302be00e40b38c71166610640658b9f1666035c0068c410246001462f804306c2198c02c80d918b900160658b9f01ae00e4063800d1882048c09383d90392001433181e703ee334c63a4007801a3104636812301962e7c01c8127000e317c22281c91eea3d540698b330796319c005816d073e31740d780590cc5002e0168c4118da048c6e681af07b201641b88af70cbe0e6c7cb400781962e7c016800d188231b40918039024e297c535804306c2002c6598d510cca19b433d868b0a0e088c00380a71666373466c902917f20a4c2788ed91d8a31d45fe84ff0a39029e7aa81d91c69001e0068c4118da048c1b0802d0086002c6a8867b01962e7c01c81270d122ccc7aa81630846001a005c0cb173e01e40068c410072049c0f981f7039a016460b8c75014e09fc633400798e231b41b08043011e00b462081231966001c00584670cda2af462e85ff0a0e033c0de8251040a0892065c00d188200e45258f490296108c63689d71666053454980a502a22bdc63880ab08322c7c6388c6d18ce2af41d08464801b032c57b800d03322e7a006c0cb15ee001401c8a6b0e9617a40938a4b022a3d240a58151029a111415c8c6d166631c45498c5f17fa047420c83611ece02ac32e86630cce0032065ce950071029e62e8dcd0b2902461ec8af680732f6c01c87af1372060c5cf40838446024202ccc4103de029a01ccbdb015a108c21c844518be037401c80591526020c11340a7836a2fe2041cc6d06c2010c5ed81211b4e136c6388a8507a2020c57b839b075e1aa462e8dcd0cda1a7c0b5408398822ccc0178c6d0ec6034463a85ff03ee1994233868b1b9a3a242c3851e80b310e46368bdb044e369c26d83d118e22bdc0ad8181173d00e61138a6b0e9617a404180dd087231b42228c5f06c2010c5ed80ad1b4e136c63883b502b62e7c01c8321014500e609480cb07ca31d459980390596373402c8bf8810710e40418da717b60f44053408397b60374535874b02fa17240b98def01ca020c053c18d15ed020e242901101063c2c6968f7f014e14fc39d8d630a12028a06ec12501ba1104535810703b3171467a41cd824a037453581eb03ee07bc5fe8c7517f213bc45741c986d606fe1e58c66837b29ac03041b5988207dc2788c74835f010c00283d918bd02b605d80ad02ef319c1e88af6812b05445cf406188e60ffc7738762804f13bc5358061004e310404a80eb1dd22e7c0ca8b72812b0aec282406189de080453580dd01be038c77d825300c1009e20a8c6d02460b3c1b380d3003e009c19f8b33088e373476c8239012a) (ReplayFast.packedGroup 6 0x406c025405d85ee09b41954025801e0a4c0d4805d05be1d546f58087015211e40558bed17d2192424d8024815717dc762804b0dd2261a054c00f01523b142b9845d1d8a009426786f312fd02a6007805d05261d540438deb03522fb432480a90f262682054c649114203b2043c2931bd606a405480871d8a12cc2b940a9852637ac23c80ab1d8a012c56a80a91af902ae0d4808781522fb202ec00f010e0174054c649004a12cc117405d801e021c32481a905aa0a4c00980251d8a02a424d80ab106a133c02e40ab801e021c324802505260b540d48ec50152126c25382f70ef602ac7058c390616053c4d084c71f9502ae17b8bcb178e11b418589e9134102a62d38bcc804b00944c3408783520b545e88e0b18a63b143ae8013096605a4025800505ee1ff2030c0d10c2201843ae8051010e341a04ac5ed0129003e0d480a9001e004c267804b05aa3b1417b80ab107502a60078293099e0c2c0258ec50152382c16a80ad8eaa30e2054c04b1d8a0a4c16a80a8801f004c00740a9815e2f1a007c1a905aa0a4c05689a7096626344068ec505ee02a434c86e1065609a41368869137a15742bc8fff066a12e427384e307d2129c7fb897d155e41341ab8159029a003c057cdeb17a902b616a898d1d8a02ae24d85630bca4152054c2930d7a32d42f585ed100a029e2f2875d04ae1942050c2791116028a04ac51702a5022600987e680bb004c4034025899e012a00fc025003e03ac02e4081994a33ec6ad8d6b047901f65e98cfb177501c67db808100e20ecc3a5878f1ce23f6c166407180f20ad439c821d005501b66be894680b70064011404393160bec3fe403589460d22019c4330b8900be328800480430b5416b8cb680370084141800900361cdc17887371e5e185c11385110c3600d4709402180360a0c00485b3079a17a430b802119ca3da421b843b208500860988fa680370084141802f0036002414185e90c2e00cc21b8185044d00ce236801b8012006c01081571c5d00861418ce5015200846ef8fb905ca400c5a9402185060acc01082f1043603240b9402185060acc67280a9001217a48018cf11f9e2d4c13b806d1e0a0b940ff83771fc2028414884850995006e288822680130a0c30b80ad0042006c0048f2f0066010c06880a901762a3417880a1090e0eac25b40438012001418c80a28067033c77886a5015d002600d80210012142c326400980b616742d4802100122d847aa80710c2e0f240628e070085002602d801b004202b41418009014200be0ab82ec8013006c3268619015a016c01080a10b3a16a414185e90526185c5a684091bc210f40b989b9098200bc80080090086086c75140098166045c1428609006608a4004402f80360084326805b050616a405680a1169a185c2f48de1087a05cc15983f905b6080c2ce85a300360a0c30b802f014a087c1bc8e3c80b716742d1859700360a0c2f4864d0c72058c0a48ce48037331c00d85f7050638bc02d814b055d016e00d805b0c7616a401d85e915ba02b425b8227054a0c640bc405b80b6006c2fb85cd050600ec2f48add015a022403e80df014e0f2c6788f430a92088405d907f00560cf42788094814f12dc05b407da006006c2fb828319ca400402d803b0bd22b7425b807c8113006c2fb805b050615d401d86171f7a0bc429f80bb20fe0e0c1c08a8520020f540b9405b803617dc14182af02960bb200dc6170bd20a0c2eb805b04ce10446a383c101121674246801a80b7156c01085e90c2e016c05381291ead029e2f48add0c86016c2f48add007612dc3b386fb07a20e2a02dc6170bd20a0c2eb803b15ba00845b080e31b46006c05d86fb096e0bb40a583ba804302b414185e900422b7401d85750ba6388c2fa84b701fa079478380b90156016c5b08e35014e006c1e284c90899029e14185e90042174c01d85f503ca15d471180fd1e0e02e40558add096e377c02d8b610296029c2ce8a8480b740041018e6f1c56016c03e40ab850617a415688fb015502e614185e9168a02e40e189591f7d02ae0db8141030d00860108cf0805f0ec432683f7008e02ac05e8451038204b2010c221043e38bc09e802b00420a0c0c385490a7e0ff42f483f9008e00bc3c782ac817b037c1de820319c902ee14180d10152283a017c1cb008d008614185e919e2088410f837704360854017806900de38bc05784f3165241fc278813d004102de22a8226805f02bc0948133015a1934663804b19e2086c01785311d8a228a058c6170786088401540af81f62d82056c283213e1c8467240ab83fa07e415640a9840e112a053c0d11e25029616c82db008d0106020820b1c4102562958b4a81230b7c62b40878b5238e2040c21d010e096c131407985162c3a01ac5770069016617c864b0009015e5bf818917e1006e309801a80ab007c01285fd1155014e22e80e6809b0c544058004808715dc536403f8c2a03da01cc4b5010100b62f7802c801b0f6c00640378c320a5a017c5470a8900b62ed845a804f18bc0d0400d81862d3a005c05f0901001e2af83b8800b00145b9800d000e2f6c056800a800f009c636800516e6001c212842718be02440138c6d000a2dcc003842718be1094026800c800f00340028b73000e2bdc0558193005a2a4a003c00d00a6009c636800516e6010c59980d5000e)))) (q (q (ReplayFast.packedGroup 6 0x8600a8b19096a009483c801d0026003c01c85eb0bda008405389028043007400a9079004a12d400780390bda3b1424d85e508c62c6425a838900423d7c23681a904da2fa404c8c24804323b44598021120100e62ed84b5093610142b480390e021c2436986bb0cae017419f84bd08f630fc6dc4039897a176c58c84b50ad20e6c1c480390d721b7402e90131b7100e668485db1d8a003c24d840508a6393c23d85350a6600e43a4874d01921794028875d0a4a1b8417a822d06d900e600780390f26229a01cc13b001e0d8c45f8b2b1afa19244634025802a02ec0078b19096a1e4c05788c0802b005401280c1015e268a012c01d002a41e40128283062217a40578039143e291c2fa81ce8073009401c80af007a30d44aa403d815e224201cc013015e10ac394846b014100960578025035a23a402288f8804b004c057800f05ee27842f289a30616009456e889d04da0fac0d48081181e241403e4025815e003c5234015802a009461a830b044e00740578039007a24a43948884807b11b405783e10982132c2214039802a009418585fd051217940e74015802a00e405540158072007400a899a802f17b46f64015804a00541138039080a005c40284bd1382051c58e89bc802f005c36a9004802f1af435185fd0bd203cc2028017137a15744e085ed06b1005e13680168073016c00a4025802a10141138025007a10ac01c8087012d00e601c8025007a10ac1138015003a02f44cb4039804a00f4215806d044e00542ac801d0be20fac01c894315be251a01cc5f5007100f600e894b002a089c01280490b9e17ac0448969060a03cc2028fa50daa00f47fe4089809217ac00a822701e610142e889c08093009401c891e802f0fac2ac80f3070e183c2b880890b1e083c37886d30d563ff41d383a50276023c19f8017060a38ca00bc0af0c2201245158baf011a071c0c3801680db00541138025012a01b405440bd81362652036c42b080a01b404bc097113902a600e83111336397c7da8ccc812b007404a894b0bf200e204ac3050506377c2f48ccf06723e045dc8f431c8e18a409e8b0a80db02bc3948d6e804b0074057802511720b7c0d68ec50e5235f43038e62804b007404a80250c92003c0364095801e2274113801507d6101404a409b87d602bc6198729215100e62b18368802b005400e81bb12f202bc022897c802b00e400e81bb002a06b446d8087815e01163948d7c802b007400a81ba807b04ec176401582c2005401e813b13e23b14386403d861617d413a4039a0f200e417b800f007a00740dd8013113a0c2c07f80050ca212f426489e316ad00f6007803d13e100e60078978803b026c00e800f007201144f88039008a003c030c4b50f262702022c045096a2b02022c00f007b35d41858978807300e46ba830b00b500e6012800f211900960078968803b089c05e809b003a02bc025800f1311007600782930846116424d846d113a007401c8025184a011418e85a6804b0144007889d0526004c0308d5d010e00946278aff07de0b4c168831f007a2fa40b28a9a8137026c0d68227017a032c04d80a9018a108c18880cf15ba227400e80391f0225e200ec49b08b212ec00e40cf884611b411380cb08b202f425d8423019e02bc2658a58819f089c05e809b019603140d3849b08b212ec70789f0819703141a480af00e602bc025805a8137089c062845d017a101c04d83490936414c2f78fa48137089c22e809b017903267d288e6818b089c05e8569096a2c642f28793018a117445e849b1732031e370901a818b2c640d640bd884602bc05e85ef08ba0304185804b0f26333420184990e523e9437080af09823522060c00f0ac602bc4d388c10bce1ca42b940bd817617942b180af13c2268c523830b15ba22741f5888d0616004c308858308d634e410d87570102341205dc0af096a1e4c4d140b9897e12f450f40b7909e006448640af896633040578393099e02dc263849301721db445f40b9844e097c2368227035212fc5f5814f00a102de26780af08122332059c00f108902be2678013001e20fc40482f70966133c0078cc1132e270425f81a9098e11b412f84f717d6053c63540ad82b20dfa055c8cd001e2702054c5e90359025e1f58095835202a2044c5710a6e1342043cff11686341a038c013104d0176762849b1fc9003e0078226804b01440008c8a80431324042400f80423d7c00740218352021c25f8cb70e12195c6fc849900420bd4028402180420a4c23682d50352021c22e830b015a2f52010c02505aa06a40438cb70e161964149800f08da117425f85ef012e0fac00987090cae37e424c805d07d2161c30887fb0ad23ae42c085e50eba014417a816500422fac0118269011218ec03840878026021c26787ff03520b54012800f0bba0a4c136855300ba025434c88050d7a15ec2f9850d0a2a04e2043c2d5004a003c2ee808700261ffc1368553015602542f98804815706a42ee829304da154c02e898f012a1a6c34c8697097a201436d86bd0da615ec28685150c06163429785b70b7614cc26c847a810f004c04385bb004a0c2c05585e51bc102ae18581a90b0e06ec1f580a9105224fc17b826d0f260d8c0a8807c815312f424e8d6d1b85021e0438ec50095021e0d482d5004a32d4384870b0cae196402e80131052) (q (ReplayFast.packedGroup 6 0x49401640418032001c02f82271e520bec41384bd132500fe00c800705f20bec0d680cd01e61f7c25e81a91e621f6a012c0f5094a12ac479401d897a127c0824019800e051400c8de90512007417c88b9000e0bd41e981450782120c69340198032007666380068033001c17a83d3028a0f0424182f905f6349c3f24007862e0c6418d801d000e006417a80e3014621a448f826f164e06ac0208bd0803b4224003c2fb007e200c0d480070ff612ac01289dd00b61c6c13d87fe800f00fc012801d0abe0bec01f8803035200642f482f50bbe12a402d87ff1bca39e440086e109620e343519025067e00b40038f41164e0fea02dc2fb007e200c0d4801d11aa2cf425e8f311d3100fe01f805b00e100fe17a801d15ce008a00ec11d00320bec40389ab035200fc0848131025a00744c34131935626541f4813100e212ac4c3901d13b904c64ca8e1b134237944c3403f823a0bec4038019007e268419389ab097a01c43928986807f17d42f487b31c4613141438a8b06a600fa094c4a9093e15ca08ec2fb0252200c09480250b0e26dc254871b0cae06a473c811d1d4d04a600c8129025b0c9c038412982520fac113412982520bec4018025136e1c6c32b84a900b601c40d48d3b1cf212f47538e51167904a602d80710c2604a200cc023025a01c400c8044825b422c30980fd02533b9c01140f19c5203c46554127870e41ba069c2fd035902e64cb88850436049c50f883f01a6185c05c8a31006e3a046b881ad00860be47c881bb14c204ec7478946824f28c42638a31110a00dc72640e18da619540704125808639ea06bc97517e100a639b8d29005100de11380d7024a17dc01b845d08b224e2092c0370bee17d42e784bf024a0bd46ef812705da34ac5bd8189033e2fb479c8b02824f173c6ef85f70bea18ec1768d2b16f206240cf8beb1e722c02092c037097e049418181a90bee0b7c25f8125024e314c07785c10d8d049e2fb85f50c762fac746814f10f90496002863b18d5048e255849f1249035e2fa846c806f00dc2fb85f5128100de2fb85f5006e035a090c2fb05f21f7201bc5f50bee21442fb85f50b9e377c6dd830305be181c7218145029e24fc0d4849f179900c617c82fb05ea12ac0d68e2d0e221c6c2298657006200dc14d88be806306b40d4839b205a048422e87dd11d212f401884e502760fac25788ec824306a42718f0d097e23a201bc0371181046e25e8da080e325f40908071023606ec4bc85d912e611740748971097e06a429184c700860d2423684a90b82325c5f582fb02a204fc3fd40e9893e3c3436f86d30caa03a2090c5f71219046e4bc811b12e225cc25e8071023f06a47988348823b010c6be411b80e2102c26288d512ee0e4c7be8499069225e44c28d2f1009045e4d3805f92aa22447bf8307011a20ec17a805f0d1e1f142b9405f9efe0c0c47c830700be023417c8a43107609b4523804302e2020c52081db12a9017e2ad811712aa22442ad8e071d1e407c09e805e822f20ec0468a4717ca1c5c35e82d505f2178414981b91db20a7c2de86030a2a22442bc8e071b220f2407185aa81ff12f452740bb81c6001202cc0ff13d611d405d400f801e016208ac00f0b7101de00780768227003c21a4111801e2382083c00f0a7903fe00784fa81fb003c40540f7801e166a07ac00f0ce103ce00787e081df003c45b40ed801e215a075c00f0df5039e007882081cb003c64040e3801e193206fc00f0c9d0376007891c81b3003c4a940d7801e252206ac00f111d034e0078a2e81a3003c4df40cf801e2662065c00f119503260078a44818b003c4d240c1801e288205ec00f143102ee0078a548167003c4b340af801e2972055c00f114902a60078a32814f003c4e1409b801e295a04cc00f12c5025e00789f2812b003c52d408f801e211a046c00f14910226007890a810f003c47b4081801e12da03ec00f125901ce00788d880e3003c4bd406d801e2852030c00f1275014600789f8809b003c472404b801e262a024c28b11860e6419a848707590116007822a8087003c329403d9752327c0cd8b04805b1fc43fc8f5f0fda00b43f9803d0fde010c02284590fd5011600787f7093e08ea01ec7ed005a00f43f9402d808a1fbc01687f4808b1fb425d8049008a1fa2024c00f0fee36fc3fa40458fda1fd400787f7093e014c3eb803b0fcd00b600787ed08ba1fdc01687e909563754716402d801e1fb422e85ef0c261fdc11984c707ea29dc07784bf0e3e1fac236834d0a2a12a46138a39064600b2021c00f0fee26dc3f5403d897e11b43f5800f0fee12a44db84590e36131c32b8c97198a12c41f587e88073003c5c44025801e010a010c00f0099007625581a909ca1c4c4ee4015801e295425f8a32802725ac007c00f1ebe0082007c021002a007400980af105220ac012882d001e1f7458c81bb103a026c417400f803a0054009800e804b0054009801d004219244d687dd001f003c4174021802a004c01080b30fc9008605780131076210c25e80710936101458c881b1b42114c36e90491089005600a8021015e01ca010c015003a3d7c057804b12fd00560129079002a00740108039007a19242ba8d1d074613244cb403d963206b417b849b113a09b401e84b500260c2c6f08c130b92377c13c403d9ebe265a01cc01500c2) (ReplayFast.packedGroup 6 0x100411384bd010606a430980d10096126c6ee8ec5203604ec37086df00b61a8c35e86d300ba401419f8071026e04940b0818b02ce03c45f584c9019d005e113804d01a2012c065849b1d8a406c16a80530dc2033c35e84c9010a005c402404d844e12f404181a905123d7c031804d035a01b42f184050936406c18086e10dbe04ec35186d314220bcc20f81130a7e152419f80c31e2d01367af8073009a01442a080530692022c07b40739ebe0a2425e81a9080a377480d813b0dc21b7c50882f30d461af4369853f00ba401419f818b00e632dc0dd4061844e020c05980d900c2412c25e840509361b7c36980dd200a11ec01f807d070a051c0764083898e00dc6ed4031844e06a42c085f711d603242b98ec5018a00fc6538f5f097203040188087196e1c2406a86570116045427140318b02329c25c803f0bee06a4583803b0062045416784e31c4e32aa02dc46d0286382c01984310106016c0ab403d800e00f44ce898f00be15ca03fc1a9122201fc487403781c600e401b40b78e5a188201bc4c71af203fc6538647006e12c405b40ab895611d202dc0391755003e8018215060e003c07a827d0c2e3d0c099400f860e00fc02d800f007e004c01f83071efe02aa02dc03f01120c1c01c805a806717a40198118810702040758b4880f3088c010826d0106028c070818305123a3c739813d028a053c03c82070282057c3e08cc901ae3dd465080ea80f303840c48d43058a01e40e9825504a6056c3e08f750915062616182531991060e17a8043044609b405180e105ba008401f801301421c7432c832b0312060c5b78d131739063649383e680eb051430a84b100ea04720c5c0c305c1061e01f803a828710bc236408b81e6022a077ccbf0986050c23b40439bb21b1c077833300be3d7c303403f8b0e010a018c03f006100a601480308013002401840b1816200c200dc01b006100be2c3802e801f161c0074185865200c20c0c587087d00ee01d803082fb2cc4018417b8b6200c20bcc491006105de55d803082e73de40184171843200c20b6c3cd006105ae71b803082c73f4c0184161981200c20afc5871fb1056e2c38fe882af31dc018415383aa00c20a5c7590061052670f8030828f267c01841418b0e423a09fd031006104e66a58030826f3fec01841358eb600c2099c3c3006104c627a8030825b411401841278ec200c2092caef006104863938030823f3724018411d9f2200c208dc2a30061044679d8030821f3c14018410d9b2a00c2085c521006104262948030820f167c01841058aee00c207fc575006103d62b0803081e7157c01840e78ab600c2070c5871949037e138803081a70fe401840cd87ee00c2061c3f5006102d62d5803081432f940694003914602ac44c84bd112233040018499113626144404043806e160402186408133042c0868069167d01762ed805c812b001c132406f893a049a00fc615003d00f632285b4806300c450981250be100c604a80070062010c00240318086028425c8095044e12a4037814f02d200c474a803c80df089c04c80a1097a01bc05a81a9012a12a45f8815d1d5102d66be8a1c80df028425c8095000e026406f806f145a286c00240a1812a089c25485df000e188438d86570352138c113845f11390266113809500bf12fc02f40958132049404a4077800e39f2014c02901861cda024c5d5009101be07f8a4280c704441134011914616140578307108a155c0318a47142e25a40578e8f00220e141c382e90aca27c2031c145197e02e450b883f097e02bc02fc0072159016e0038004807f3ee445885c70aea184c64282b50552110452f8a811e5a01bc0348ac9188900b62aa84ab021d00960168019004a209a016c019004a001c0168d55108500b600c80250e36195c01681a9095239e44188019004a26bc406402d8032009442140198032210c00c8117104e12f40d48f3110890066073805b005a006400388b1044e12e407086df0b323c32018cb7f193e065c5d440198032009601680250062257405a4031844e06a401280070ffe12fc2e087fc804b00dc4754019805a00940218018804b20040168025106e20cc0d4803b1162204c08384b91c5a1c4c0844025906e20cc0d4802d0c26001c3ef82d51002009419582690f9e018c10d8e8f03ae04f42ad83c2804b001c34b865501ce39f200cce590141001e17c803f0062006446d800705f600fc018903300330bec00c803f019a03cc003802500620bd47238e491e863a0409d8141027a150c02f80f509722d94287800900ed03d668086d90e3637142ec884481e7041c2528832819b001c8018025806200fc00c82f9004a03cc47f8019000e017c17c81ad0bb237143888453000e033465d40f3a06e00c600c82f905f600c407a8105035a03cc3ef8e2d0e22114c6e88f5f0241041611380f50956001c01b803100320bec17a81a9020a20dc716871b0cae042425c8fdf005904262718ec50a99041625580070d66100417d84bd02361c9436c871b1c5a208a07ac031007e006417d8813102a205c25e811e808311740744031807e001c17c82f5042a3c2c02082ef1cda04ec2ea88a9000e00dc74384b905f206b42ec8019007e00946e2871108a634044798f5f0061033609d81268083400c003403f800e00fc8018007007e0bec020803b00b7))) (q (q (ReplayFast.packedGroup 6 0x6e009801502de002c140816914f6222200ac0150005004e0018013002b001c0364013802600540a78ba900363a540cc8b0480372ea40ca8b7e802b004c02b8001044e000c005830d002a048400b82f51cfa1c44229801b027629cc037803300ce32643d98060803729cc14085e902ea03ec07c8f770cc100560b2815917e22ea40bf8b7f002a01ec04940158002043409c80c30712027408d812b0a21004e00081050006089c24f84ab00ce005c01d839301e6048409f80ad00d9002e0018227000e01b40d4800b06060192005c00105be010c5e8816502d2048403880430121000e009804100720004001803f1d8a00d430a80e70016171c2f4802b003600c42f6804f003e11b400a835b004e00f402c814500bd009e0008393020a185444988c318d60f740a2818d02fa03f200fc9af0071006e00080030056002c2e1804f01ce041400d8371003e13b42618897004e3c6408186a08037000c00585e90036171c01f8035006217b4762822707262ebc19e803d002a0d3467e86c10dfe32da005c00300161044026400b8002000c015804f0c2a04141c980e70a960d2c27e800b0362104c0588038809f00040738105019a0424013400b80020134001802b0016005401e846d0c2a04141c980e70a9600fc01a80310bda016427e81b1009e125c02fc001007e3b14113802503522e940bd8b03032611c2026c001000600ac0058015007a100c073803f006a00c42f68ec500b2089c1c9801f067a0d3467e86c30d821aec37f8358803f005401e803f0bb600ac02c8227002e0cfc81386a30dc237ea005c0010726041430a85fd0816130c65f901720ce007c1cc804f001603bc287834702061a847814035800600ac00085fb02a60e4c082861501ce00d4098812d0216152c2e3814902e606cc1e58355009e224a015c0030056382400084b11ca204840ac814d00c500ae0008003096203cc30a84130822102c08280c3024204740b08027071e02741be802b006a05c455c402f800201d2001c03f044e00bc012804d007a00e400080e70bfa000c1b4402f8002117c017849b009a00f4202805f003604d401884eb0bda0a54063404d844e108c01784590976126c026846d192e29bc04080738002009409340718956005a01dc0070071009e013803a8097009c0254059804e0162008c027002101b601380ba80cf009c08b4015804e0052032c027123d0116013804480c7009c23e4061804e0f8202fc02701c90176013873e80b7009c4cd4055804e221a029c02711e1014601389c0809b009c2654049804e2132020c0270179004e0138012807f009c057403d804e02a201cc027014d00c6013809a805f009c046401b804e0222004c0271319000e14080010606392c007800900362c9c35b894f035605e40b680030221009601380e2803b397467b8da0800705a48404001804e000c0008007005e0c340128303131a417c13680a30062089c12c86011db5000e82f8013014e0004725800f030100060138039014e00e448f8039000226c401c853920be008400b8003035200e482f8021013e15b42a78045005e045c09484bd1c060e241f483bf004605a401e4003813e15b470d84b105820fa42a1856f012a09a412381c5079e0cd2000c54f0072417c0108045005e02ac311871b0cae007408b8227000206a41f58e0309d212e41f080490006102c0c7805507320e5c7e6802a803b00744d84039801e00fc00380250072013201fc03f20be003c0478041009b01e400240379ce63a3c7bf814f17e100d601b810e802f00d400b8096806b009c0388035028a0144747892e806b009c4f28035009901460138872809b009c4f2802713d60134388845300e212f4439892f00ce3a3a026c0071aaa0d22025ccc90f82030c0c24041800e022417b808e807b2994773403380663aca01dc0e3016900c635b8100804f005c01385f716763a1c25c80310bee23ac007801900723d7c11381a9007600f40c380a10e3603dc24a8e82807b089c0d4800701d6289c24a83f28077184c7478f7f1d0239cc10d80650116053c0ac813d03ae3b64075907b020e04ca018c5f711d63d7c74384b9000e16043098227035229f412f803d00e20e240118ecd0032187c38d86570252138a013cf5f044e06a40188037002e001c0138123007601dc38d8657008224fc25f8df88083048c03b871b0cae06a425e8f311bf224c201dc951017207444954027844e009c0188037002e061c01d85d9123500ee488891b0082244a013c4d7044e3d7c02182df006200e401b8017000e009c5e38e8d007605440a68c3b0242048a01dcb69032a2e5a013c04305be00c401c8017000e184c01d849902d2057405b8b870e3a19641958269033a2b2c5918155155a399c31d809907ae175c08f80268077010c16f8031006e005c01d8129179900ee02182df007200dc7468165029e04840918b6b032a2e6a018c017000e35f401d82df0086135c113800500622f44746814f02d22dbc5ce8c7f18ae065c26c8c5907a2313201dc2271afa005c01d803f00fd00ee00b800701060134025895103a2246c01d892a809b005c00380051afa0c0c488404b8bb2017c22e80e90ae500c616f80431cc5005e0308017007e00e472c8022802f089c01884bd002e2c1c1408401009600ec7af811500c63c3448b86de8097) (ReplayFast.packedGroup 3 0x24007861701e604341c4814700e600344a7804a802b00042f78009001e185c0018227000e01b400980671b32005c0618389023a052c0a3802902d2012a009c00900163a744d780548013000408280030bb2089c0048021008a01b4009810d02d6058c00b851507d2371c38b86bd19ce00546cc806710a6016a00ac5d9002e371c38b86bd19ce1c6c32b84ab035202fc2728053097a214c03340138002002401080df00450026009801502d20574027800900d601a400d8a3d0dc5006e00080d3020a05da004c001009e002c052801b008e004c00a849900060bd473e87170bd2039c00f805b1732002200fc1031e21)) (q (ReplayFast.packedGroup 2 0xe0018007000a0044000c003044e0034033849f00ee1c7432c871b0cae1c4422987170d7a1a3c004800700da0c0c00a800f0016006400081a9097a412c786801709ca00dc00e804900ba34041f685bf01b60b54301812f1d7a07d4195400d8006001c0048227005e004c00b845d097e06a401640018002) (ReplayFast.packedGroup 0 0x94001800100a1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22811 : (runProg 6 (evenMask 217) (s22811,get4 s22811 0) p22811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h64 h78 h96 h103 h106 h112 h114 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u15 Z1556 15) 31) 32)
  have u27 := (R u32 (R u31 (R u15 Z1559 15) 31) 32)
  have u23 := (R u32 (R u31 (R u15 Z1561 15) 31) 32)
  have u63 := (R u32 (R u31 (R u15 Z1563 15) 31) 32)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s22811 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5107 u29 29),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1008 68),(R (R Z5765 u106 106) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2083,(R Z7626 u64 64),Z2083,Z2083⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z208 65),(R (R (R Z5276 u23 23) u63 63) u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1265 121),Z6761,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2320,(R Z7817 u64 64),Z2320,Z2320⟩,Z3422⟩,⟨⟨(R Z517 u27 27),Z5408,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1531,Z7028,Z1531,Z1531⟩,Z2645,Z3859⟩,⟨⟨(R u15 Z707 15),(R (R Z5543 u29 29) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1863 68),(R Z7291 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 (R u103 Z2846 103) 117),(R Z4512 u63 63)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5150 u106 106) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),Z5794,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2159,Z7675,Z2159,Z2159⟩,(R Z3181 u64 64)⟩,⟨⟨Z277,(R (R Z5309 u23 23) u63 63),Z277,Z277⟩,⟨Z1311,Z6884,Z1311,Z1311⟩,⟨Z2353,(R Z7851 u64 64),Z2353,Z2353⟩,Z3637⟩,⟨⟨(R u4 Z564 4),(R (R Z5444 u27 27) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u31 Z1614 31) 32),Z7078,(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,(R u114 Z2693 114),(R Z3935 u106 106)⟩,⟨⟨(R u15 Z723 15),(R Z5562 u29 29),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1939,(R Z7387 u64 64),Z1939,Z1939⟩,Z2901,(R Z4618 u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5176 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1121,(R Z5831 u63 63),Z1121,Z1121⟩,⟨Z2228,(R Z7696 u64 64),Z2228,Z2228⟩,(R Z3259 u95 95)⟩,⟨⟨(R u68 Z365 68),(R Z5332 u29 29),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1387,Z6917,Z1387,Z1387⟩,(R u15 Z2414 15),Z3716⟩,⟨⟨(R u78 Z633 78),(R (R Z5474 u27 27) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1734,Z7177,Z1734,Z1734⟩,(R u117 Z2744 117),(R (R Z4252 u23 23) u63 63)⟩,⟨⟨Z892,(R (R (R Z5585 u29 29) u63 63) u124 124),Z892,Z892⟩,⟨Z1975,Z7430,Z1975,Z1975⟩,(R u57 Z2929 57),(R (R Z4726 u63 63) u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5228 u23 23) u29 29) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1178,(R Z6232 u64 64),Z1178,Z1178⟩,⟨Z2255,Z7754,Z2255,Z2255⟩,Z3353⟩,⟨⟨(R u65 Z421 65),(R (R Z5375 u106 106) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z6945 u64 64),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,(R Z2475 u64 64),Z3760⟩,⟨⟨(R u78 Z690 78),(R (R Z5503 u27 27) u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u4 Z1827 4),Z7227,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2783 117),(R Z4362 u27 27)⟩,⟨⟨Z967,(R Z5684 u124 124),Z967,Z967⟩,⟨(R u103 Z2026 103),Z7474,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 Z2953 57),(R Z5081 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5112 u29 29) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),(R (R Z5770 u106 106) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2102 57),Z7639,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u65 Z218 65),(R (R Z5285 u23 23) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1274 121),Z6790,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2334,(R Z7832 u64 64),Z2334,Z2334⟩,Z3495⟩,⟨⟨(R Z541 u79 79),(R (R Z5416 u63 63) u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1535,(R Z7036 u64 64),Z1535,Z1535⟩,Z2659,Z3863⟩,⟨⟨(R u31 (R u15 Z711 15) 31),(R (R (R Z5548 u29 29) u106 106) u124 124),(R u31 (R u15 Z711 15) 31),(R u31 (R u15 Z711 15) 31)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z7301,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,Z2878,(R (R Z4564 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5157,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1090,(R (R Z5801 u63 63) u112 112),Z1090,Z1090⟩,⟨Z2210,(R Z7681 u64 64),Z2210,Z2210⟩,Z3198⟩,⟨⟨Z334,(R Z5315 u27 27),Z334,Z334⟩,⟨Z1330,(R Z6900 u64 64),Z1330,Z1330⟩,Z2360,Z3651⟩,⟨⟨(R u68 Z580 68),(R Z5450 u27 27),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1623 32),Z7120,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u114 Z2704 114),(R Z4164 u112 112)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5567 u29 29) u112 112),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1951,(R Z7394 u64 64),Z1951,Z1951⟩,Z2905,Z4644⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5194 u23 23) u29 29),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1126,(R Z5837 u63 63),Z1126,Z1126⟩,⟨Z2235,Z7719,Z2235,Z2235⟩,Z3292⟩,⟨⟨(R u68 Z372 68),(R (R Z5337 u29 29) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1391,Z6925,Z1391,Z1391⟩,(R u103 Z2444 103),Z3726⟩,⟨⟨(R Z651 u79 79),(R Z5479 u27 27),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u114 Z1744 114),Z7184,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u117 Z2751 117),(R Z4309 u63 63)⟩,⟨⟨Z901,(R (R Z5665 u106 106) u112 112),Z901,Z901⟩,⟨(R u103 Z2007 103),Z7438,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u121 Z2934 121),(R (R Z5059 u23 23) u29 29)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5234 u23 23) u29 29) u63 63),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,(R Z6492 u64 64),Z1182,Z1182⟩,⟨Z2267,Z7759,Z2267,Z2267⟩,Z3372⟩,⟨⟨(R u65 Z428 65),Z5382,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1481,Z6977,Z1481,Z1481⟩,(R Z2480 u64 64),Z3799⟩,⟨⟨(R u78 Z694 78),(R (R (R Z5507 u27 27) u63 63) u124 124),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u4 Z1834 4),Z7238,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2787 117),(R (R Z4394 u29 29) u112 112)⟩,⟨⟨(R u4 Z973 4),(R Z5691 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2030,Z7479,Z2030,Z2030⟩,(R u121 (R u114 Z2981 114) 121),(R Z5090 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5129,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1053 117),(R (R Z5783 u106 106) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2126 121),Z7647,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z249 u14 14),(R (R Z5291 u23 23) u63 63),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1280 121),Z6829,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2344,Z7837,Z2344,Z2344⟩,Z3601⟩,⟨⟨(R u4 Z548 4),(R (R Z5422 u27 27) u29 29),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u78 Z1545 78),Z7048,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R Z2663 u113 113),Z3873⟩,⟨⟨(R u31 (R u15 Z715 15) 31),(R (R Z5552 u29 29) u112 112),(R u31 (R u15 Z715 15) 31),(R u31 (R u15 Z715 15) 31)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z7306 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R Z2884 u64 64),(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5164 u63 63),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1104,(R (R Z5815 u63 63) u124 124),Z1104,Z1104⟩,⟨Z2217,(R Z7687 u64 64),Z2217,Z2217⟩,Z3205⟩,⟨⟨(R u4 Z341 4),(R (R Z5320 u27 27) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1338,Z6906,Z1338,Z1338⟩,(R u78 Z2383 78),Z3677⟩,⟨⟨(R u68 Z587 68),(R (R Z5464 u27 27) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1689 65),Z7132,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2724 53),(R (R Z4198 u23 23) u29 29)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5571 u29 29) u63 63) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1962,Z7401,Z1962,Z1962⟩,Z2909,(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5213 u23 23) u27 27),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1158,(R (R Z5850 u112 112) u124 124),Z1158,Z1158⟩,⟨Z2239,Z7724,Z2239,Z2239⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u68 Z379 68),Z5354,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1405 32),(R Z6931 u64 64),(R u32 Z1405 32),(R u32 Z1405 32)⟩,Z2458,Z3733⟩,⟨⟨(R u78 Z682 78),(R (R Z5485 u27 27) u124 124),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u103 Z1796 103),Z7191,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u53 Z2756 53),(R (R Z4314 u27 27) u29 29)⟩,⟨⟨(R (R Z938 u23 23) u27 27),(R (R Z5671 u63 63) u106 106),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u103 Z2012 103),(R Z7443 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u121 Z2940 121),(R (R Z5066 u23 23) u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5251 u23 23) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1212,(R Z6688 u64 64),Z1212,Z1212⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z7765 u64 64),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3380⟩,⟨⟨Z440,(R Z5389 u63 63),Z440,Z440⟩,⟨Z1498,Z6989,Z1498,Z1498⟩,(R u114 Z2602 114),Z3827⟩,⟨⟨(R u78 Z698 78),(R Z5524 u29 29),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u68 Z1848 68),Z7254,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2807 53),(R Z4416 u29 29)⟩,⟨⟨(R u4 Z986 4),(R (R Z5706 u63 63) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2052 u39 39),(R Z7485 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u57 Z3013 57),(R (R Z5095 u27 27) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5136,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),(R (R Z5788 u63 63) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2149,(R Z7666 u64 64),Z2149,Z2149⟩,Z3158⟩,⟨⟨(R u78 Z263 78),(R (R (R Z5297 u23 23) u63 63) u112 112),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1300,(R Z6873 u64 64),Z1300,Z1300⟩,⟨Z2348,(R Z7845 u64 64),Z2348,Z2348⟩,Z3616⟩,⟨⟨(R u4 Z557 4),(R (R Z5427 u27 27) u29 29),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R u31 Z1608 31) 32),Z7070,(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩,Z2673,Z3877⟩,⟨⟨(R u31 (R u15 Z719 15) 31),(R Z5557 u29 29),(R u31 (R u15 Z719 15) 31),(R u31 (R u15 Z719 15) 31)⟩,⟨(R u117 Z1917 117),Z7348,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2895,(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5170,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1114,(R (R Z5820 u112 112) u124 124),Z1114,Z1114⟩,⟨Z2222,Z7692,Z2222,Z2222⟩,Z3209⟩,⟨⟨(R u4 Z351 4),(R (R Z5326 u27 27) u63 63),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1375,Z6912,Z1375,Z1375⟩,Z2401,Z3707⟩,⟨⟨Z595,(R (R (R Z5470 u27 27) u106 106) u124 124),Z595,Z595⟩,⟨(R u65 Z1700 65),(R Z7166 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2737 117),(R (R Z4242 u23 23) u124 124)⟩,⟨⟨Z864,(R (R Z5581 u29 29) u124 124),Z864,Z864⟩,⟨Z1971,Z7423,Z1971,Z1971⟩,(R u57 Z2917 57),Z4704⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5223 u23 23) u29 29),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1167,(R (R Z5870 u63 63) u124 124),Z1167,Z1167⟩,⟨Z2243,(R Z7731 u64 64),Z2243,Z2243⟩,Z3339⟩,⟨⟨(R u1 Z398 1),Z5361,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1422,Z6940,Z1422,Z1422⟩,Z2465,Z3739⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5491 u27 27) u112 112) u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u103 Z1808 103),Z7198,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u53 Z2763 53),(R Z4338 u27 27)⟩,⟨⟨Z958,Z5678,Z958,Z958⟩,⟨(R u103 Z2021 103),Z7450,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u57 Z2947 57),(R Z5074 u29 29)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5270 u23 23) u106 106) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1230 u96 96),Z6716,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2295,(R Z7807 u64 64),Z2295,Z2295⟩,Z3415⟩,⟨⟨(R u78 Z472 78),(R Z5396 u63 63),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 Z1513 32),(R Z7015 u64 64),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u114 (R Z2609 u113 113) 114),Z3831⟩,⟨⟨(R u78 Z702 78),(R (R Z5529 u29 29) u124 124),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u68 Z1857 68),Z7284,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2836 117),(R Z4488 u112 112)⟩,⟨⟨(R u68 Z999 68),(R Z5759 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2066 103),(R Z7530 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u121 Z3039 121),(R (R Z5101 u27 27) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5108 u29 29) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),(R Z5766 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2086 57),Z7633,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z212 65),(R (R Z5278 u23 23) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1268 121),(R Z6763 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2322,Z7825,Z2322,Z2322⟩,Z3424⟩,⟨⟨Z529,(R Z5411 u63 63),Z529,Z529⟩,⟨(R u78 Z1532 78),(R Z7030 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2647,Z3860⟩,⟨⟨(R u31 (R u15 Z708 15) 31),(R (R (R Z5544 u29 29) u106 106) u112 112),(R u31 (R u15 Z708 15) 31),(R u31 (R u15 Z708 15) 31)⟩,⟨(R u68 Z1864 68),(R Z7292 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2847 117),(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5154 u106 106) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R Z5795 u63 63),Z1076,Z1076⟩,⟨Z2189,(R Z7677 u64 64),Z2189,Z2189⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z304 u23 23) u39 39),(R (R (R Z5311 u23 23) u63 63) u124 124),(R (R Z304 u23 23) u39 39),(R (R Z304 u23 23) u39 39)⟩,⟨Z1317,Z6885,Z1317,Z1317⟩,⟨Z2354,(R Z7852 u64 64),Z2354,Z2354⟩,Z3641⟩,⟨⟨(R u4 Z566 4),(R Z5445 u27 27),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1617 32),Z7079,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u114 Z2695 114),(R Z4122 u23 23)⟩,⟨⟨(R u31 (R u15 Z724 15) 31),(R (R Z5563 u29 29) u124 124),(R u31 (R u15 Z724 15) 31),(R u31 (R u15 Z724 15) 31)⟩,⟨Z1942,Z7389,Z1942,Z1942⟩,Z2902,(R Z4620 u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5177 u63 63) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1123,(R Z5834 u63 63),Z1123,Z1123⟩,⟨Z2230,Z7707,Z2230,Z2230⟩,(R Z3260 u95 95)⟩,⟨⟨(R u68 Z366 68),(R (R Z5333 u29 29) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1388 u95 95),Z6920,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u103 Z2438 103),Z3718⟩,⟨⟨(R u78 Z634 78),(R Z5476 u27 27),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1736 u50 50),Z7180,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u117 Z2745 117),(R Z4275 u106 106)⟩,⟨⟨Z895,(R (R Z5586 u29 29) u63 63),Z895,Z895⟩,⟨Z1976,Z7431,Z1976,Z1976⟩,(R u121 Z2930 121),(R (R Z4728 u63 63) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5231 u23 23) u29 29),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1179 u95 95),(R Z6292 u64 64),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2256,Z7755,Z2256,Z2256⟩,Z3355⟩,⟨⟨(R u65 Z422 65),(R (R Z5379 u106 106) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1444 u124 124),(R Z6958 u64 64),(R Z1444 u124 124),(R Z1444 u124 124)⟩,(R Z2477 u64 64),Z3761⟩,⟨⟨(R u78 Z691 78),(R Z5504 u27 27),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u4 Z1828 4),Z7233,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 (R u114 Z2784 114) 117),(R (R Z4366 u27 27) u63 63)⟩,⟨⟨Z968,Z5685,Z968,Z968⟩,⟨(R u103 Z2027 103),Z7475,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u57 Z2956 57),(R Z5085 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5113 u29 29),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R (R Z5772 u106 106) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2121 121),Z7640,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u65 Z219 65),(R Z5288 u23 23),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1276 121),(R Z6805 u64 64),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,Z7833,Z2336,Z2336⟩,Z3498⟩,⟨⟨(R Z544 u79 79),(R Z5417 u63 63),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u78 Z1536 78),Z7037,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R Z2660 u113 113),Z3864⟩,⟨⟨(R u15 Z712 15),(R (R Z5549 u29 29) u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u117 Z1903 117),Z7302,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z2880 u64 64),(R Z4572 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5158 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1093,(R Z5811 u124 124),Z1093,Z1093⟩,⟨Z2212,Z7682,Z2212,Z2212⟩,Z3199⟩,⟨⟨(R u4 Z335 4),(R (R Z5317 u27 27) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1335,Z6901,Z1335,Z1335⟩,Z2362,Z3672⟩,⟨⟨(R u68 Z581 68),(R (R Z5451 u27 27) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u32 Z1632 32) u64 64),Z7123,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,(R u114 Z2705 114),(R Z4188 u63 63)⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z5568 u29 29) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1952,(R Z7396 u64 64),Z1952,Z1952⟩,Z2906,(R Z4646 u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5205 u23 23) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1127,(R Z5845 u112 112),Z1127,Z1127⟩,⟨Z2236,Z7720,Z2236,Z2236⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u68 Z373 68),(R Z5338 u29 29),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1392 u95 95),Z6926,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R (R Z2450 u79 79) u112 112),Z3727⟩,⟨⟨(R u78 Z679 78),(R (R Z5480 u27 27) u63 63),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1760 u106 106),Z7185,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 (R Z2752 u113 113) 117),(R Z4310 u63 63)⟩,⟨⟨(R u114 Z905 114),(R Z5668 u106 106),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u103 Z2008 103),Z7439,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u121 Z2935 121),(R Z5061 u23 23)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5248 u23 23) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1193 32),(R Z6568 u64 64),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2268,Z7760,Z2268,Z2268⟩,Z3373⟩,⟨⟨(R u65 Z430 65),(R Z5383 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1495 u95 95),Z6979,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u57 (R u53 Z2518 53) 57),Z3801⟩,⟨⟨(R u78 Z695 78),(R (R Z5508 u27 27) u63 63),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u4 Z1836 4),Z7244,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2788 117),(R (R Z4396 u29 29) u112 112)⟩,⟨⟨(R u4 Z978 4),(R (R Z5692 u63 63) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2044,Z7480,Z2044,Z2044⟩,Z2999,(R (R Z5092 u27 27) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5130,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),(R (R Z5785 u63 63) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2128 121),Z7648,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z250 u14 14),(R (R Z5294 u23 23) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1288,(R Z6847 u64 64),Z1288,Z1288⟩,⟨Z2345,(R Z7839 u64 64),Z2345,Z2345⟩,Z3602⟩,⟨⟨(R u4 Z551 4),(R (R Z5423 u27 27) u29 29),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u78 Z1546 78),Z7053,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R Z2665 u113 113),Z3874⟩,⟨⟨(R u15 Z716 15),(R Z5554 u29 29),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7338,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R Z2885 u64 64),(R (R Z4586 u63 63) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5165 u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1105,(R Z5816 u63 63),Z1105,Z1105⟩,⟨Z2219,Z7689,Z2219,Z2219⟩,Z3206⟩,⟨⟨(R u4 Z345 4),(R Z5323 u27 27),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1339,Z6907,Z1339,Z1339⟩,(R u78 Z2384 78),Z3691⟩,⟨⟨(R u68 Z589 68),(R (R Z5465 u27 27) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1692 65),(R Z7136 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2728 53),(R (R Z4214 u23 23) u106 106)⟩,⟨⟨(R u65 Z849 65),(R (R Z5578 u29 29) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,Z7407,Z1963,Z1963⟩,Z2910,(R (R Z4670 u63 63) u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5215 u23 23) u27 27) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1161,(R (R (R Z5851 u63 63) u112 112) u124 124),Z1161,Z1161⟩,⟨Z2240,(R Z7726 u64 64),Z2240,Z2240⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨Z387,Z5355,Z387,Z387⟩,⟨(R u32 Z1406 32),Z6934,(R u32 Z1406 32),(R u32 Z1406 32)⟩,Z2459,Z3735⟩,⟨⟨(R u78 Z683 78),(R Z5486 u27 27),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u103 Z1802 103),Z7192,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u53 Z2757 53),(R Z4324 u27 27)⟩,⟨⟨Z948,Z5672,Z948,Z948⟩,⟨(R u103 Z2013 103),Z7447,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u121 Z2941 121),(R Z5071 u23 23)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5257 u23 23) u63 63),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1221,(R Z6700 u64 64),Z1221,Z1221⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7767 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3382⟩,⟨⟨(R Z461 u14 14),(R Z5390 u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1499 u95 95),(R Z6991 u64 64),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u114 Z2606 114),Z3828⟩,⟨⟨(R u78 Z699 78),(R (R Z5525 u29 29) u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u68 Z1851 68),(R Z7256 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2833 117),(R (R Z4418 u29 29) u63 63)⟩,⟨⟨(R u4 Z987 4),(R Z5707 u63 63),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2053 u39 39),(R Z7487 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u121 Z3036 121),(R Z5098 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5137 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),(R Z5789 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2151,(R Z7672 u64 64),Z2151,Z2151⟩,Z3175⟩,⟨⟨(R u78 Z268 78),(R (R Z5306 u23 23) u63 63),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1302,Z6874,Z1302,Z1302⟩,⟨Z2349,(R Z7847 u64 64),Z2349,Z2349⟩,Z3617⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5428 u27 27) u29 29) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u31 Z1609 31) 32),Z7071,(R u32 (R u31 Z1609 31) 32),(R u32 (R u31 Z1609 31) 32)⟩,Z2684,Z3878⟩,⟨⟨(R u15 Z720 15),(R (R Z5558 u29 29) u63 63),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1924,Z7349,Z1924,Z1924⟩,Z2897,Z4602⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5171 u63 63),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1117,(R Z5821 u112 112),Z1117,Z1117⟩,⟨Z2223,Z7693,Z2223,Z2223⟩,Z3243⟩,⟨⟨(R u4 Z352 4),(R Z5328 u29 29),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1376,Z6913,Z1376,Z1376⟩,Z2402,Z3708⟩,⟨⟨Z599,(R (R Z5471 u27 27) u106 106),Z599,Z599⟩,⟨(R u65 Z1703 65),(R Z7169 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2739 117),(R Z4246 u23 23)⟩,⟨⟨Z875,(R Z5582 u29 29),Z875,Z875⟩,⟨Z1972,Z7424,Z1972,Z1972⟩,(R u57 Z2921 57),(R Z4708 u63 63)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5225 u23 23) u29 29) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1174,(R Z5871 u63 63),Z1174,Z1174⟩,⟨Z2245,(R Z7732 u64 64),Z2245,Z2245⟩,Z3341⟩,⟨⟨(R u1 Z405 1),(R Z5362 u63 63),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1423,Z6941,Z1423,Z1423⟩,Z2467,Z3756⟩,⟨⟨(R u78 Z687 78),(R (R Z5492 u27 27) u112 112),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1815,Z7199,Z1815,Z1815⟩,(R u117 (R u114 Z2780 114) 117),(R (R Z4344 u27 27) u112 112)⟩,⟨⟨Z961,(R Z5679 u63 63),Z961,Z961⟩,⟨(R u103 Z2023 103),(R Z7452 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u57 Z2949 57),(R Z5078 u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5273 u23 23) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1232 u96 96),Z6719,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2316,Z7809,Z2316,Z2316⟩,Z3417⟩,⟨⟨(R u78 Z478 78),(R (R Z5400 u112 112) u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1515 32),(R Z7021 u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u114 (R Z2610 u113 113) 114),Z3837⟩,⟨⟨(R u78 Z703 78),(R Z5530 u29 29),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u68 Z1859 68),(R Z7286 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2843 117),Z4500⟩,⟨⟨(R u68 Z1002 68),(R (R Z5760 u63 63) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2068,(R Z7577 u64 64),Z2068,Z2068⟩,(R u121 Z3040 121),(R Z5103 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5110 u29 29),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),(R (R Z5767 u63 63) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2089 57),Z7637,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z213 65),(R (R Z5282 u23 23) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1270 121),Z6781,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2325,(R Z7826 u64 64),Z2325,Z2325⟩,Z3427⟩,⟨⟨Z535,(R Z5412 u124 124),Z535,Z535⟩,⟨Z1533,(R Z7033 u64 64),Z1533,Z1533⟩,Z2648,Z3861⟩,⟨⟨(R u15 Z709 15),(R (R Z5546 u29 29) u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1871,Z7295,Z1871,Z1871⟩,(R u117 (R u103 Z2848 103) 117),(R Z4560 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5155 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1087,(R Z5798 u112 112),Z1087,Z1087⟩,⟨Z2196,Z7678,Z2196,Z2196⟩,Z3183⟩,⟨⟨(R u103 Z323 103),(R (R Z5312 u23 23) u63 63),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1326,Z6886,Z1326,Z1326⟩,Z2356,Z3642⟩,⟨⟨(R u68 Z574 68),(R Z5446 u27 27),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1618 32),(R Z7117 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u114 Z2696 114),Z4142⟩,⟨⟨(R u31 (R u15 Z725 15) 31),(R Z5564 u29 29),(R u31 (R u15 Z725 15) 31),(R u31 (R u15 Z725 15) 31)⟩,⟨Z1945,(R Z7391 u64 64),Z1945,Z1945⟩,Z2903,(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5191 u63 63) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1124,(R Z5835 u124 124),Z1124,Z1124⟩,⟨Z2233,Z7708,Z2233,Z2233⟩,(R Z3261 u95 95)⟩,⟨⟨(R u68 Z367 68),(R Z5335 u29 29),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1389 u95 95),Z6921,(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2439,Z3719⟩,⟨⟨(R u78 Z635 78),(R Z5477 u27 27),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1738 u50 50),Z7182,(R Z1738 u50 50),(R Z1738 u50 50)⟩,(R u117 Z2749 117),(R Z4303 u124 124)⟩,⟨⟨(R u114 Z897 114),(R Z5663 u106 106),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u103 Z2004 103),(R Z7433 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u121 Z2931 121),(R Z4730 u63 63)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5232 u23 23) u29 29) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1180 u95 95),(R Z6348 u64 64),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2264,Z7756,Z2264,Z2264⟩,Z3357⟩,⟨⟨(R u65 Z424 65),(R Z5380 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z6970 u64 64),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,(R Z2478 u64 64),Z3762⟩,⟨⟨(R u78 Z692 78),(R (R Z5505 u27 27) u63 63),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u4 Z1831 4),Z7235,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 (R u114 Z2785 114) 117),(R (R Z4382 u29 29) u106 106)⟩,⟨⟨Z969,(R Z5686 u63 63),Z969,Z969⟩,⟨(R u103 Z2028 103),Z7476,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u121 (R u114 Z2977 114) 121),(R Z5087 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5114 u29 29) u63 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1018,(R (R (R Z5773 u63 63) u106 106) u112 112),Z1018,Z1018⟩,⟨(R u121 Z2123 121),(R Z7642 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z225,(R (R Z5289 u23 23) u124 124),Z225,Z225⟩,⟨(R u121 Z1277 121),Z6826,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2339,Z7834,Z2339,Z2339⟩,Z3531⟩,⟨⟨(R Z545 u79 79),(R (R Z5419 u27 27) u29 29),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u78 Z1543 78),Z7038,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R Z2661 u113 113),Z3866⟩,⟨⟨(R u31 (R u15 Z713 15) 31),(R (R (R Z5550 u29 29) u63 63) u106 106),(R u31 (R u15 Z713 15) 31),(R u31 (R u15 Z713 15) 31)⟩,⟨(R u117 Z1905 117),Z7303,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R Z2881 u64 64),(R (R Z4579 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5161,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1098,(R Z5813 u63 63),Z1098,Z1098⟩,⟨Z2213,(R Z7684 u64 64),Z2213,Z2213⟩,Z3200⟩,⟨⟨(R u4 Z339 4),(R Z5318 u27 27),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1336,Z6902,Z1336,Z1336⟩,Z2365,Z3674⟩,⟨⟨(R u68 Z583 68),(R Z5452 u27 27),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1659,Z7124,Z1659,Z1659⟩,(R Z2717 u124 124),(R Z4190 u23 23)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5569 u29 29) u112 112) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1954,(R Z7397 u64 64),Z1954,Z1954⟩,Z2907,(R Z4648 u63 63)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5207 u23 23) u63 63),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1128,(R (R Z5846 u63 63) u112 112),Z1128,Z1128⟩,⟨Z2237,(R Z7722 u64 64),Z2237,Z2237⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u68 Z377 68),(R (R Z5339 u29 29) u63 63),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1393 u95 95),Z6927,(R Z1393 u95 95),(R Z1393 u95 95)⟩,Z2455,Z3729⟩,⟨⟨(R u78 Z680 78),(R (R Z5481 u27 27) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1765,(R Z7187 u64 64),Z1765,Z1765⟩,Z2753,(R Z4311 u63 63)⟩,⟨⟨(R u114 Z908 114),(R (R Z5669 u106 106) u124 124),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u103 Z2010 103),Z7440,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u121 Z2937 121),(R (R Z5063 u23 23) u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5249 u23 23),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1197 32),(R Z6652 u64 64),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z7762 u64 64),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3375⟩,⟨⟨(R u65 Z431 65),Z5386,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1496 u95 95),(R Z6981 u64 64),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u114 Z2600 114),Z3823⟩,⟨⟨(R u78 Z696 78),(R (R Z5522 u29 29) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u4 Z1837 4),Z7245,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2789 117),(R (R Z4410 u29 29) u124 124)⟩,⟨⟨(R u4 Z980 4),(R Z5704 u63 63),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2045,(R Z7482 u64 64),Z2045,Z2045⟩,(R u57 Z3001 57),(R Z5093 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5131 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1058 117),(R (R Z5786 u106 106) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2131 u106 106),Z7649,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z254 u14 14),(R (R (R Z5295 u23 23) u112 112) u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1291,(R Z6862 u64 64),Z1291,Z1291⟩,⟨Z2346,(R Z7841 u64 64),Z2346,Z2346⟩,Z3613⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5424 u27 27) u29 29) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1548 u96 96),Z7056,(R Z1548 u96 96),(R Z1548 u96 96)⟩,Z2666,Z3875⟩,⟨⟨(R u31 (R u15 Z717 15) 31),(R Z5555 u29 29),(R u31 (R u15 Z717 15) 31),(R u31 (R u15 Z717 15) 31)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z7342 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,Z2891,(R (R Z4588 u63 63) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5168,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,(R Z5818 u112 112),Z1108,Z1108⟩,⟨Z2220,Z7690,Z2220,Z2220⟩,Z3207⟩,⟨⟨(R u4 Z346 4),(R (R Z5324 u27 27) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1340,Z6909,Z1340,Z1340⟩,(R u78 Z2394 78),Z3692⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5466 u27 27) u106 106) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1694 65),Z7160,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2735 53),(R Z4220 u23 23)⟩,⟨⟨(R u65 Z851 65),(R Z5579 u29 29),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1965,Z7408,Z1965,Z1965⟩,Z2911,(R (R Z4672 u63 63) u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5218 u23 23) u27 27),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1162,(R (R Z5852 u63 63) u112 112),Z1162,Z1162⟩,⟨Z2241,Z7727,Z2241,Z2241⟩,Z3331⟩,⟨⟨(R u1 Z389 1),(R Z5356 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1407 32),Z6935,(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2461,Z3737⟩,⟨⟨(R u78 Z684 78),(R (R Z5487 u27 27) u63 63),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u103 Z1803 103),Z7196,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u53 Z2761 53),(R (R Z4330 u27 27) u106 106)⟩,⟨⟨Z952,(R Z5673 u112 112),Z952,Z952⟩,⟨(R u103 Z2014 103),Z7448,(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u121 Z2944 121),(R (R Z5072 u23 23) u63 63)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5268 u23 23) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1224,(R Z6712 u64 64),Z1224,Z1224⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7768 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3412⟩,⟨⟨(R Z462 u14 14),(R Z5394 u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1500,Z6998,Z1500,Z1500⟩,(R u114 (R Z2607 u113 113) 114),Z3829⟩,⟨⟨(R u78 Z700 78),(R Z5527 u29 29),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u68 Z1853 68),(R Z7277 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2834 117),Z4479⟩,⟨⟨(R u4 Z989 4),(R Z5753 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2059 103),(R Z7488 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u121 Z3037 121),(R (R Z5099 u27 27) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5148 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1065 117),Z5792,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2154,Z7673,Z2154,Z2154⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z269 78),(R (R Z5307 u23 23) u124 124),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1305,(R Z6877 u64 64),Z1305,Z1305⟩,⟨Z2350,(R Z7848 u64 64),Z2350,Z2350⟩,Z3619⟩,⟨⟨(R u4 Z561 4),(R (R Z5429 u27 27) u29 29),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u31 Z1611 31) 32),Z7072,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,(R Z2690 u50 50),Z3879⟩,⟨⟨(R u31 (R u15 Z721 15) 31),(R (R Z5559 u29 29) u112 112),(R u31 (R u15 Z721 15) 31),(R u31 (R u15 Z721 15) 31)⟩,⟨Z1935,(R Z7352 u64 64),Z1935,Z1935⟩,Z2899,Z4604⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5174 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1118,(R (R Z5822 u63 63) u112 112),Z1118,Z1118⟩,⟨Z2224,Z7694,Z2224,Z2224⟩,Z3245⟩,⟨⟨(R u4 Z353 4),(R (R Z5330 u29 29) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1377,Z6914,Z1377,Z1377⟩,(R u15 Z2405 15),Z3710⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5472 u27 27) u63 63) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1706 u113 113),Z7173,(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u117 Z2740 117),(R Z4248 u23 23)⟩,⟨⟨Z885,(R (R Z5583 u29 29) u63 63),Z885,Z885⟩,⟨Z1973,Z7428,Z1973,Z1973⟩,(R u57 Z2922 57),(R Z4720 u63 63)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5226 u23 23) u29 29),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1176 u95 95),(R (R Z5872 u63 63) u124 124),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2248,(R Z7747 u64 64),Z2248,Z2248⟩,Z3351⟩,⟨⟨(R u65 Z415 65),(R Z5373 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1441 u96 96),Z6942,(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2469,Z3758⟩,⟨⟨(R u78 Z688 78),(R (R (R Z5493 u27 27) u63 63) u112 112),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u4 Z1822 4),(R Z7201 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2781 117),(R Z4354 u27 27)⟩,⟨⟨Z964,(R Z5680 u112 112),Z964,Z964⟩,⟨(R u103 Z2024 103),Z7465,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u57 Z2950 57),Z5079⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5274 u23 23) u106 106) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1233 u96 96),Z6728,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2318,(R Z7811 u64 64),Z2318,Z2318⟩,Z3418⟩,⟨⟨(R Z490 u106 106),(R Z5401 u112 112),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1518,(R Z7026 u64 64),Z1518,Z1518⟩,(R u114 (R Z2611 u113 113) 114),Z3854⟩,⟨⟨(R u78 Z704 78),(R (R Z5531 u29 29) u63 63),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u68 Z1860 68),Z7287,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 (R u103 Z2844 103) 117),(R Z4504 u124 124)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5761 u106 106) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2072,(R Z7596 u64 64),Z2072,Z2072⟩,(R u121 Z3041 121),(R (R Z5105 u29 29) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5111 u29 29),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1013 68),(R (R Z5769 u106 106) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2095 57),Z7638,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3076⟩,⟨⟨(R u65 Z214 65),(R (R Z5284 u23 23) u63 63),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1271 121),Z6789,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2330,(R Z7829 u64 64),Z2330,Z2330⟩,Z3488⟩,⟨⟨(R Z540 u79 79),(R Z5415 u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u78 Z1534 78),(R Z7035 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2649,Z3862⟩,⟨⟨(R u15 Z710 15),(R (R Z5547 u29 29) u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u53 Z1879 53),Z7296,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2859,(R (R Z4562 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5156 u63 63) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R Z5800 u112 112),Z1088,Z1088⟩,⟨Z2198,Z7679,Z2198,Z2198⟩,Z3196⟩,⟨⟨(R Z328 u79 79),(R (R Z5313 u27 27) u29 29),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1328,Z6898,Z1328,Z1328⟩,Z2359,Z3644⟩,⟨⟨(R u68 Z577 68),(R (R Z5447 u27 27) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1620 32),Z7118,(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2699,(R Z4162 u112 112)⟩,⟨⟨Z758,(R (R Z5565 u29 29) u63 63),Z758,Z758⟩,⟨Z1948,Z7392,Z1948,Z1948⟩,Z2904,Z4632⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5192 u63 63),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1125,(R (R Z5836 u63 63) u124 124),Z1125,Z1125⟩,⟨Z2234,Z7718,Z2234,Z2234⟩,(R Z3263 u95 95)⟩,⟨⟨(R u68 Z371 68),(R Z5336 u29 29),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1390 u95 95),Z6924,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u103 Z2441 103),Z3722⟩,⟨⟨Z644,(R (R Z5478 u27 27) u124 124),Z644,Z644⟩,⟨(R u114 Z1741 114),Z7183,(R u114 Z1741 114),(R u114 Z1741 114)⟩,(R u117 Z2750 117),(R Z4304 u124 124)⟩,⟨⟨(R u114 Z899 114),(R Z5664 u106 106),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u103 Z2005 103),Z7434,(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u121 Z2933 121),(R Z4732 u63 63)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5233 u23 23) u29 29),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1181 u95 95),(R Z6448 u64 64),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2266,(R Z7758 u64 64),Z2266,Z2266⟩,Z3359⟩,⟨⟨(R u65 Z427 65),(R (R Z5381 u63 63) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6971,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R Z2479 u64 64),Z3763⟩,⟨⟨(R u78 Z693 78),(R (R Z5506 u27 27) u124 124),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u4 Z1833 4),(R Z7237 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 (R u114 Z2786 114) 117),(R Z4392 u29 29)⟩,⟨⟨Z970,(R (R Z5690 u112 112) u124 124),Z970,Z970⟩,⟨(R u103 Z2029 103),(R Z7478 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u121 Z2979 121),(R (R Z5088 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5128 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5781 u106 106),Z1023,Z1023⟩,⟨(R u121 Z2125 121),Z7646,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z228,(R Z5290 u23 23),Z228,Z228⟩,⟨(R u121 Z1279 121),(R Z6828 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2342,(R Z7836 u64 64),Z2342,Z2342⟩,Z3566⟩,⟨⟨Z546,(R (R (R Z5421 u27 27) u29 29) u106 106),Z546,Z546⟩,⟨Z1544,Z7041,Z1544,Z1544⟩,(R Z2662 u113 113),Z3868⟩,⟨⟨(R u15 Z714 15),(R Z5551 u29 29),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u117 Z1907 117),Z7304,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z2883 u64 64),(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5162 u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1100,(R Z5814 u124 124),Z1100,Z1100⟩,⟨Z2216,(R Z7686 u64 64),Z2216,Z2216⟩,Z3203⟩,⟨⟨(R u4 Z340 4),(R Z5319 u27 27),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1337,Z6905,Z1337,Z1337⟩,Z2382,Z3675⟩,⟨⟨(R u68 Z586 68),(R (R Z5453 u27 27) u63 63),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u1 Z1663 1),(R Z7127 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2721 53),(R (R Z4196 u23 23) u27 27)⟩,⟨⟨(R u65 Z840 65),(R (R Z5570 u29 29) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1961,Z7400,Z1961,Z1961⟩,Z2908,(R (R Z4662 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z5208 u23 23) u27 27) u29 29),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1156,(R (R Z5849 u63 63) u112 112),Z1156,Z1156⟩,⟨Z2238,Z7723,Z2238,Z2238⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u68 Z378 68),(R Z5353 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1394,Z6928,Z1394,Z1394⟩,Z2456,Z3732⟩,⟨⟨(R u78 Z681 78),(R Z5484 u27 27),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1787 u39 39),Z7190,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u53 Z2755 53),(R Z4312 u63 63)⟩,⟨⟨Z911,(R Z5670 u106 106),Z911,Z911⟩,⟨(R u103 Z2011 103),Z7441,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u121 Z2938 121),(R Z5065 u23 23)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5250 u23 23),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1211,Z6680,Z1211,Z1211⟩,⟨(R (R Z2290 u106 106) u112 112),Z7763,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3376⟩,⟨⟨Z436,(R Z5387 u124 124),Z436,Z436⟩,⟨(R Z1497 u95 95),Z6982,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u114 Z2601 114),Z3826⟩,⟨⟨(R u78 Z697 78),(R Z5523 u29 29),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u4 Z1838 4),(R Z7247 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2806,(R Z4414 u29 29)⟩,⟨⟨(R u4 Z984 4),(R Z5705 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2047,Z7483,Z2047,Z2047⟩,(R u57 Z3002 57),(R Z5094 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5135 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z5787 u63 63) u106 106) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2147,(R Z7651 u64 64),Z2147,Z2147⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z262 78),(R (R Z5296 u23 23) u112 112),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1299,(R Z6868 u64 64),Z1299,Z1299⟩,⟨Z2347,Z7843,Z2347,Z2347⟩,Z3615⟩,⟨⟨(R u4 Z555 4),(R (R Z5426 u27 27) u29 29),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u31 Z1607 31) 32),Z7068,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,Z2671,Z3876⟩,⟨⟨(R u15 Z718 15),(R (R Z5556 u29 29) u124 124),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u117 Z1914 117),Z7343,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2893,Z4592⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5169 u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1113,(R Z5819 u112 112),Z1113,Z1113⟩,⟨Z2221,Z7691,Z2221,Z2221⟩,Z3208⟩,⟨⟨(R u4 Z347 4),(R Z5325 u27 27),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1370,Z6911,Z1370,Z1370⟩,(R (R Z2395 u106 106) u112 112),Z3696⟩,⟨⟨(R u68 Z592 68),(R (R Z5469 u27 27) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1698 65),Z7164,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2736 53),(R Z4238 u23 23)⟩,⟨⟨(R Z859 u113 113),(R (R Z5580 u29 29) u63 63),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1966,Z7420,Z1966,Z1966⟩,(R u57 Z2914 57),Z4696⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5220 u23 23) u27 27),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1165,(R Z5868 u63 63),Z1165,Z1165⟩,⟨Z2242,(R Z7729 u64 64),Z2242,Z2242⟩,Z3337⟩,⟨⟨(R u1 Z392 1),(R Z5360 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1413 32),Z6936,(R u32 Z1413 32),(R u32 Z1413 32)⟩,Z2463,Z3738⟩,⟨⟨(R u78 Z685 78),(R (R Z5490 u27 27) u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1805,Z7197,Z1805,Z1805⟩,(R u53 Z2762 53),(R Z4334 u27 27)⟩,⟨⟨Z954,(R Z5677 u124 124),Z954,Z954⟩,⟨(R u103 Z2018 103),Z7449,(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u121 (R Z2945 u113 113) 121),(R Z5073 u27 27)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5269 u23 23) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1229 u96 96),Z6715,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z7802 u64 64),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3413⟩,⟨⟨Z464,Z5395,Z464,Z464⟩,⟨(R u32 Z1511 32),(R Z7000 u64 64),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u114 (R Z2608 u113 113) 114),Z3830⟩,⟨⟨(R u78 Z701 78),(R Z5528 u29 29),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u68 Z1854 68),(R Z7282 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 (R u103 Z2835 103) 117),Z4484⟩,⟨⟨(R u4 Z990 4),(R Z5757 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2062 103),(R Z7511 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u121 Z3038 121),(R Z5100 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5149 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R Z5793 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2157,Z7674,Z2157,Z2157⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z274 78),(R Z5308 u23 23),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1310,(R Z6880 u64 64),Z1310,Z1310⟩,⟨Z2351,(R Z7850 u64 64),Z2351,Z2351⟩,Z3635⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5430 u27 27) u29 29) u63 63),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u31 Z1612 31) 32),Z7077,(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,(R Z2692 u50 50),Z3881⟩,⟨⟨(R u31 (R u15 Z722 15) 31),(R Z5561 u29 29),(R u31 (R u15 Z722 15) 31),(R u31 (R u15 Z722 15) 31)⟩,⟨Z1937,(R Z7361 u64 64),Z1937,Z1937⟩,Z2900,Z4616⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5175 u112 112) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1119,Z5830,Z1119,Z1119⟩,⟨Z2225,Z7695,Z2225,Z2225⟩,Z3258⟩,⟨⟨(R u68 Z361 68),(R Z5331 u29 29),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1381,(R Z6916 u64 64),Z1381,Z1381⟩,(R u15 Z2408 15),Z3712⟩,⟨⟨(R u78 Z632 78),(R Z5473 u27 27),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1712,Z7176,Z1712,Z1712⟩,(R u117 Z2741 117),(R (R Z4251 u23 23) u63 63)⟩,⟨⟨(R Z888 u50 50),(R (R Z5584 u29 29) u124 124),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1974,Z7429,Z1974,Z1974⟩,(R u57 Z2928 57),(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5227 u23 23) u29 29),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1177 u95 95),(R Z6100 u64 64),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2254,(R Z7753 u64 64),Z2254,Z2254⟩,Z3352⟩,⟨⟨(R u65 Z418 65),(R Z5374 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6943,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,Z2472,Z3759⟩,⟨⟨(R u78 Z689 78),(R Z5499 u27 27),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u4 Z1825 4),(R Z7226 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2782 117),(R (R Z4360 u27 27) u124 124)⟩,⟨⟨Z966,Z5683,Z966,Z966⟩,⟨(R u103 Z2025 103),(R Z7473 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u57 Z2952 57),Z5080⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5275 u23 23) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1234 u96 96),(R Z6730 u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2319,(R Z7814 u64 64),Z2319,Z2319⟩,Z3420⟩,⟨⟨Z493,(R (R Z5402 u63 63) u112 112),Z493,Z493⟩,⟨(R (R Z1525 u14 14) u29 29),Z7027,(R (R Z1525 u14 14) u29 29),(R (R Z1525 u14 14) u29 29)⟩,Z2623,Z3858⟩,⟨⟨(R u15 Z706 15),(R (R Z5542 u29 29) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u68 Z1862 68),(R Z7289 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2845 117),Z4508⟩,⟨⟨(R u68 Z1006 68),(R Z5763 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2082 u112 112),(R Z7611 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3072,(R Z5106 u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22811 ok22811)
