import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s28290 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424615) (lf 90117) (lf 90117)) (node (lf 88859811120685952419553286) (lf 9298086849239174463532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564335817) (lf 828744801452490774) (lf 14564335817) (lf 14564335817)) (node (lf 15906676941) (lf 7674701301061115166742) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812045835) (lf 1135001673023848492) (lf 1812045835) (lf 1812045835)) (node (lf 26941189349391) (lf 918833285802065972) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523155985) (lf 1044959919931719728) (lf 44535523155985) (lf 44535523155985)) (node (lf 1859795) (lf 1153030366995988512) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 1026922978548154426) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 9298086856935755857978) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 1153009474932572172) (lf 122610245001371) (lf 122610245001371)) (node (lf 14020088513050675347548) (lf 8560289150480558047288) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 87971266199692) (lf 1135032458745249797) (lf 87971266199692) (lf 87971266199692)) (node (lf 516153) (lf 9372081016405773746266) (lf 516153) (lf 516153)) (node (lf 108203214782563847118798886) (lf 7969822180245194080270) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162407))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 9371972904725949218860) (lf 7046766629) (lf 7046766629)) (node (lf 8043708269824413548682) (lf 1130507970409906202) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718439) (lf 8560289131788860375062) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797121270329483268) (lf 98965106638900) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131404458762415) (lf 8412697181293080428596) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 1130525565012131902) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 1153022670682914852) (lf 2007269) (lf 2007269))) (node (node (lf 1253525) (lf 112159246434380) (lf 1253525) (lf 1253525)) (node (lf 1116994424494424216) (lf 9150620990736868098106) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 69825364451407) (lf 1153029266142167052) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445881521099734106302) (lf 140750642446404) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 4228079639) (lf 1144052852877934716) (lf 4228079639) (lf 4228079639)) (node (lf 14161600707) (lf 1022421578413490188) (lf 14161600707) (lf 14161600707)) (node (lf 108807751456828358694338600) (lf 140747018567694) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506491))) (node (node (node (lf 122887) (lf 3441023) (lf 122887) (lf 122887)) (node (lf 3154485291) (lf 837765193974366254) (lf 3154485291) (lf 3154485291)) (node (lf 8707800064226900869260) (lf 1022439171941974048) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248919729) (lf 828747000005984282) (lf 17248919729) (lf 17248919729))) (node (node (lf 927820697673220230) (lf 1116991671687872517) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318524526761) (lf 102260353220662) (lf 97318524526761) (lf 97318524526761)) (node (lf 118761350267028) (lf 140754334302278) (lf 118761350267028) (lf 118761350267028)) (node (lf 17114783975) (lf 7674674293757002055728) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893719) (lf 981897977524863054) (lf 5972893719) (lf 5972893719)) (node (lf 3959857197) (lf 8486529206778466173004) (lf 3959857197) (lf 3959857197)) (node (lf 14966988961) (lf 7969669057857863204878) (lf 14966988961) (lf 14966988961)) (lf 3416479)) (node (node (lf 1319057) (lf 8412526040109193527340) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 1022413881966198798) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 6789095455934860443670) (lf 909355) (lf 909355)) (lf 3457359))) (node (node (node (lf 1187975) (lf 918828887084204039) (lf 1187975) (lf 1187975)) (node (lf 3020201997) (lf 927840484519755828) (lf 3020201997) (lf 3020201997)) (node (lf 131405666967751) (lf 1022413883576811558) (lf 131405666967751) (lf 131405666967751)) (node (lf 974931) (lf 1153012774809681952) (lf 974931) (lf 974931))) (node (node (lf 10805715087) (lf 119855827861558) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 1144034160575987766) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248486395928) (lf 140754334498910) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 9445854497302812360888) (lf 855785090444673080) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269787) (lf 138547525812310) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 9372081009808703979598) (lf 8523341871) (lf 8523341871)) (node (lf 1859747) (lf 7674566188674247294990) (lf 1859747) (lf 1859747)) (lf 3162383)) (node (node (lf 99517413531813) (lf 8043618180232095678508) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 1022405086275698708) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 1153009475603660822) (lf 2056395) (lf 2056395)) (lf 3440987)))) (node (node (node (node (lf 155659) (lf 3260777) (lf 155659) (lf 155659)) (node (lf 127005338427555) (lf 1035922479141011500) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302231115) (lf 1022431474689376278) (lf 5302231115) (lf 5302231115)) (node (lf 15906480301) (lf 1153025968278323222) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476770955) (lf 95666571755566) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 9150503893848021368884) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513254010252525584) (lf 1022421581366280248) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007157) (lf 1153040262600785952) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 1116994970222804997) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 1035930175722405946) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126021967331803290) (lf 7674638245168773726220) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2089087) (lf 1153030369009254462) (lf 2089087) (lf 2089087))) (node (node (lf 10738630796) (lf 1144039658738401380) (lf 10738630796) (lf 10738630796)) (node (lf 4228325409) (lf 9298276032309361573990) (lf 4228325409) (lf 4228325409)) (node (lf 131407143297191) (lf 1153022669206519822) (lf 131407143297191) (lf 131407143297191)) (lf 3440943))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 9372080991117006307372) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 1022439171539320858) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 7010483408616565243930) (lf 17114718383) (lf 17114718383))) (node (node (lf 11611021453) (lf 918833288956182580) (lf 11611021453) (lf 11611021453)) (node (lf 105015105872015) (lf 9371927873127721943092) (lf 105015105872015) (lf 105015105872015)) (node (lf 1794259) (lf 124807723843652) (lf 1794259) (lf 1794259)) (node (lf 8523817079) (lf 1153049058962374692) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691192343) (lf 1026932874152804428) (lf 3691192343) (lf 3691192343)) (node (lf 3959840811) (lf 9372062984415078187066) (lf 3959840811) (lf 3959840811)) (node (lf 6376054863) (lf 1153040261258608652) (lf 6376054863) (lf 6376054863)) (node (lf 17249067261) (lf 1153043563685855302) (lf 17249067261) (lf 17249067261))) (node (node (lf 6375858203) (lf 783720898934194220) (lf 6375858203) (lf 6375858203)) (node (lf 11953832472922519257092) (lf 1022435872064864268) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257865) (lf 7010438369321756573716) (lf 15638257865) (lf 15638257865)) (lf 3547567))) (node (node (node (lf 1171591) (lf 98965106622469) (lf 1171591) (lf 1171591)) (node (lf 12550774955) (lf 9150422825756193669166) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 1022408385884373028) (lf 1695823) (lf 1695823)) (node (lf 15638077617) (lf 7969849208440028119066) (lf 15638077617) (lf 15638077617))) (node (node (lf 1187857) (lf 1135006070465789957) (lf 1187857) (lf 1187857)) (node (lf 11879702673) (lf 1135009369000722486) (lf 11879702673) (lf 11879702673)) (node (lf 134154915709076) (lf 1044959922079203408) (lf 134154915709076) (lf 134154915709076)) (node (lf 13872496543863466164280) (lf 8191210149419573297200) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825475609) (lf 1135020364117164037) (lf 3825475609) (lf 3825475609)) (node (lf 1024053) (lf 1026933971449725006) (lf 1024053) (lf 1024053)) (node (lf 17248755873) (lf 1153003977508569102) (lf 17248755873) (lf 17248755873)) (lf 3383707)) (node (node (lf 12013838499) (lf 837764092583657516) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 1022424877082640398) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 693636812161368086) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3260753))) (node (node (node (lf 1187973) (lf 94567060389932) (lf 1187973) (lf 1187973)) (node (lf 97318390243469) (lf 1135006070465806388) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813078204559) (lf 1022435873809694758) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023669) (lf 792721501521838112) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 138546787041285) (lf 11879456909) (lf 11879456909)) (node (lf 31339638464533) (lf 7600977394952135344186) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885001) (lf 6493893502061884063756) (lf 16711885001) (lf 16711885001)) (node (lf 9445854496202495295672) (lf 882806688208945208) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12550627475) (lf 1035947770123173978) (lf 12550627475) (lf 12550627475)) (node (lf 4228341807) (lf 1117018059967332438) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 8560009904213916385294) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195157)) (node (node (lf 6641602578041397330052) (lf 9297996777246626889772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286981) (lf 1022418280415428628) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 8191102048734865047574) (lf 1941613) (lf 1941613)) (lf 3195229)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 8412697176895033917484) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980291) (lf 1130525562327777302) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 1153030366324899862) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 981880385338818606) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 8043708256622689763380) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448525) (lf 1022435875017654328) (lf 14027448525) (lf 14027448525)) (node (lf 8389566565) (lf 1153043561135718432) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182836929063844724740) (lf 1135009369739460666) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8120639543) (lf 8412697184591615311930) (lf 8120639543) (lf 8120639543)) (node (lf 191321265094732) (lf 7674674273965792755724) (lf 191321265094732) (lf 191321265094732)) (node (lf 14093884496544365527102) (lf 1153040264614051902) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6375612443) (lf 1144040758250029158) (lf 6375612443) (lf 6375612443)) (node (lf 401441) (lf 1022398488668962828) (lf 401441) (lf 401441)) (node (lf 8781695141208057757862) (lf 1153025967741452302) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309873))) (node (node (node (lf 172037) (lf 3375485) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 810743596210094126) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939107644646129676) (lf 1022413883174158368) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040927409) (lf 8191075029336124031002) (lf 16040927409) (lf 16040927409))) (node (node (lf 1171471) (lf 98964972683316) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 9150620987438333214772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569875) (lf 140754334285892) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 1153022670817132582) (lf 8523800679) (lf 8523800679))) (node (node (lf 83573018345606) (lf 1117004866700378188) (lf 83573018345606) (lf 83573018345606)) (node (lf 1126004372998078634) (lf 8486430127586663841868) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 17114587355) (lf 6789068429939049660430) (lf 17114587355) (lf 17114587355)) (node (lf 2105599) (lf 1153049061915164752) (lf 2105599) (lf 2105599))) (node (node (lf 6375858191) (lf 9297942734051098345516) (lf 6375858191) (lf 6375858191)) (node (lf 13758931139) (lf 140754333827084) (lf 13758931139) (lf 13758931139)) (node (lf 15638241449) (lf 1153018271562596372) (lf 15638241449) (lf 15638241449)) (lf 3260741))) (node (node (node (lf 139271) (lf 9060401157) (lf 139271) (lf 139271)) (node (lf 11745452171) (lf 8486430111093989425198) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784527) (lf 1022425978070679588) (lf 52232238784527) (lf 52232238784527)) (node (lf 1071986469257216176) (lf 1153030366593335322) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 5435957263) (lf 1144013270325116980) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 113255469662262) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1044959922616074328) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956299961) (lf 1153035865627951152) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12416393367) (lf 1144027564110495822) (lf 12416393367) (lf 12416393367)) (node (lf 4228341815) (lf 1144027563506188366) (lf 4228341815) (lf 4228341815)) (node (lf 140752388292768) (lf 7305604285601620901902) (lf 140752388292768) (lf 140752388292768)) (lf 3260681)) (node (node (lf 55528894341157) (lf 981879282806997036) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 124804099964942) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941707) (lf 6789122477532624715798) (lf 1941707) (lf 1941707)) (lf 3490135))) (node (node (node (lf 1384593) (lf 1026915279751708679) (lf 1384593) (lf 1384593)) (node (lf 792728653582860428) (lf 837768492509249588) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131406606491791) (lf 140748629237798) (lf 131406606491791) (lf 131406606491791)) (node (lf 2007219) (lf 7305739403486046912544) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 139647037456438) (lf 14027202705) (lf 14027202705)) (node (lf 828761849185206420) (lf 8486421110491804434490) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52233044189211) (lf 6789068428839538032652) (lf 52233044189211) (lf 52233044189211)) (node (lf 1007675) (lf 1153030368606601272) (lf 1007675) (lf 1007675))) (node (node (lf 14698373275) (lf 1135026961791287386) (lf 14698373275) (lf 14698373275)) (node (lf 8523341879) (lf 1135043453861691478) (lf 8523341879) (lf 8523341879)) (node (lf 128108474179749) (lf 6789149494732342476814) (lf 128108474179749) (lf 128108474179749)) (lf 3162391)) (node (node (lf 8412526040113757855876) (lf 8412634126500250615852) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047159881) (lf 124804502618132) (lf 7047159881) (lf 7047159881)) (node (lf 8389501005) (lf 1153018271696814102) (lf 8389501005) (lf 8389501005)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 9371927868729675431980) (lf 3288670247) (lf 3288670247)) (node (lf 14698537163) (lf 1022407285701640218) (lf 14698537163) (lf 14698537163)) (node (lf 1958119) (lf 8191327228716233981974) (lf 1958119) (lf 1958119))) (node (node (lf 9887652990688889487364) (lf 1135002771930857477) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524510351) (lf 981883680853770292) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712333) (lf 140752723574840) (lf 1712333) (lf 1712333)) (node (lf 16712114405) (lf 7010591500505180471332) (lf 16712114405) (lf 16712114405))) (node (node (lf 12147925139) (lf 927853682350473292) (lf 12147925139) (lf 12147925139)) (node (lf 136901614280857) (lf 9371927876426256826426) (lf 136901614280857) (lf 136901614280857)) (node (lf 1826911) (lf 8191210129628363997196) (lf 1826911) (lf 1826911)) (node (lf 140204310388927) (lf 1153049060707205182) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228128783) (lf 1144050653720461432) (lf 4228128783) (lf 4228128783)) (node (lf 13356277955) (lf 1022407284762116108) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498665) (lf 1153035863346249742) (lf 57731273498665) (lf 57731273498665)) (lf 3424567))) (node (node (node (lf 1220741) (lf 3473789) (lf 1220741) (lf 1220741)) (node (lf 15637815465) (lf 837765192095285294) (lf 15637815465) (lf 15637815465)) (node (lf 114912724033677) (lf 1022425977802244128) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248919785) (lf 6789194537325686030362) (lf 17248919785) (lf 17248919785))) (node (node (lf 81605370723237347941498886) (lf 1026919677798285319) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 9372062981116543303732) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564237461) (lf 1022439174492110918) (lf 14564237461) (lf 14564237461)) (node (lf 7986798647) (lf 1153030367398641702) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 1135019265344110668) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 1135019264605601868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967054545) (lf 6789077437138304417806) (lf 14967054545) (lf 14967054545)) (node (lf 2105593) (lf 140752387293276) (lf 2105593) (lf 2105593))) (node (node (lf 1318945) (lf 7527082324569524437036) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 1022401787338113038) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150634525732254580904) (lf 1153025968144105492) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293511))) (node (node (node (lf 335889) (lf 138547525812229) (lf 335889) (lf 335889)) (node (lf 3020251173) (lf 9298140893534214635566) (lf 3020251173) (lf 3020251173)) (node (lf 100949364644899552838074382) (lf 1022439172210409508) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974965) (lf 1153043560733065242) (lf 974965) (lf 974965))) (node (node (lf 3288604689) (lf 112159246352438) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 136347495612470) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038389123694614) (lf 17181728860) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303956185273) (lf 1153043562209460272) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14563877013) (lf 136348368306262) (lf 14563877013) (lf 14563877013)) (node (lf 4228309039) (lf 9298185947122674466894) (lf 4228309039) (lf 4228309039)) (node (lf 843875) (lf 6493974567954688507918) (lf 843875) (lf 843875)) (lf 3195149)) (node (node (lf 95119098552483) (lf 1144008871808253996) (lf 95119098552483) (lf 95119098552483)) (node (lf 1035937878814244998) (lf 140747018821646) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958091) (lf 7969714098252183502870) (lf 1958091) (lf 1958091)) (lf 3293529))) (node (node (node (lf 1646761) (lf 1116987273641295877) (lf 1646761) (lf 1646761)) (node (lf 1062944631225090188) (lf 9150422829054728552500) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125297806) (lf 1022418282294476848) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023603) (lf 1153022670414479392) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 102260353220615) (lf 1812111379) (lf 1812111379)) (node (lf 1098977826827436180) (lf 927843783591706682) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584825608357357895706) (lf 1153003977374351372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056379) (lf 8191327247407931654200) (lf 2056379) (lf 2056379))) (node (node (lf 10805797005) (lf 1035953267681312868) (lf 10805797005) (lf 10805797005)) (node (lf 139650796044462) (lf 9298185953719744233562) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074083391570215076) (lf 1153018271159943182) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522847)) (node (node (lf 56628540137507) (lf 8043708252224643252268) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638012103) (lf 1022405086409916438) (lf 15638012103) (lf 15638012103)) (node (lf 2072813) (lf 7969822184643240591382) (lf 2072813) (lf 2072813)) (lf 3424613))))) (node (node (node (node (node (lf 90119) (lf 3457383) (lf 90119) (lf 90119)) (node (lf 96218610196643) (lf 9371873825534146887724) (lf 96218610196643) (lf 96218610196643)) (node (lf 15638077641) (lf 1130507970141470742) (lf 15638077641) (lf 15638077641)) (node (lf 15906676909) (lf 7969849206241004863510) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812062219) (lf 1135001673158066220) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 8043699249423435006004) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513254010252525640) (lf 140752723509296) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1859763) (lf 8191291205416773091360) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 1026922978682372154) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 9371873833230728282170) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410684874907) (lf 6789140486433576091660) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975724) (lf 1153043562746331192) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10738679956) (lf 1135032459349426276) (lf 10738679956) (lf 10738679956)) (node (lf 516145) (lf 9150621013826612281444) (lf 516145) (lf 516145)) (node (lf 108203214782563297027211302) (lf 828740402936217614) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227943))) (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 9150620983040286703660) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 1022424877887946778) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 1153043560464629782) (lf 16040911055) (lf 16040911055))) (node (node (lf 11610988683) (lf 837768490630152197) (lf 11610988683) (lf 11610988683)) (node (lf 131403519221903) (lf 8486484157588052852788) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 140754334236734) (lf 6107619411) (lf 6107619411)) (node (lf 16443547829) (lf 1153030367264423972) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147957909) (lf 981896877879017548) (lf 12147957909) (lf 12147957909)) (node (lf 136351858360472) (lf 9298194943326812946490) (lf 136351858360472) (lf 136351858360472)) (node (lf 6376087631) (lf 1153030365653811212) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099733975230) (lf 1153035867104346182) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6375563287) (lf 6641611587432091074604) (lf 6375563287) (lf 6375563287)) (node (lf 14161633475) (lf 1022424876948422668) (lf 14161633475) (lf 14161633475)) (node (lf 15638257893) (lf 8560289127390813863950) (lf 15638257893) (lf 15638257893)) (lf 3522875))) (node (node (node (lf 188423) (lf 3473791) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 8043618181331607306286) (lf 3959808043) (lf 3959808043)) (node (lf 1062963875027697804) (lf 1044959918857977888) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906513073) (lf 8191183115727181119514) (lf 15906513073) (lf 15906513073))) (node (node (lf 7600842263877932630150) (lf 1116991672560844852) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524526737) (lf 981886979388424246) (lf 97318524526737) (lf 97318524526737)) (node (lf 134154915823764) (lf 1022435876628267088) (lf 134154915823764) (lf 134154915823764)) (node (lf 2039929) (lf 828759094633889840) (lf 2039929) (lf 2039929))) (node (node (lf 2214797333) (lf 1026933973798649934) (lf 2214797333) (lf 2214797333)) (node (lf 8389091381) (lf 9298276018015710412876) (lf 8389091381) (lf 8389091381)) (node (lf 17248805025) (lf 675618015605342222) (lf 17248805025) (lf 17248805025)) (lf 3482023)) (node (node (lf 2617548835) (lf 9150395803058917769260) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 1022418280012775438) (lf 56630151028807) (lf 56630151028807)) (node (lf 811083) (lf 7010456384819777716246) (lf 811083) (lf 811083)) (lf 3490127))) (node (node (node (lf 1253511) (lf 918828891043889196) (lf 1253511) (lf 1253511)) (node (lf 97318390292645) (lf 98961818304564) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858267791) (lf 1022418281623388198) (lf 114912858267791) (lf 114912858267791)) (node (lf 811091) (lf 6789194540624220913696) (lf 811091) (lf 811091))) (node (node (lf 11879456911) (lf 125353386082358) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 1117019159478976566) (lf 1482805) (lf 1482805)) (node (lf 1777865) (lf 140753059471464) (lf 1777865) (lf 1777865)) (node (lf 9445854497302812229816) (lf 8191210153817619808312) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107127827) (lf 139647037456470) (lf 6107127827) (lf 6107127827)) (node (lf 1040447) (lf 1117012562409111638) (lf 1040447) (lf 1040447)) (node (lf 1876069) (lf 7969714093854136991758) (lf 1876069) (lf 1876069)) (lf 3211535)) (node (node (lf 125905692598437) (lf 8412553061706957799468) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286983) (lf 1022407285298987028) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 8191093041535610290198) (lf 2056363) (lf 2056363)) (lf 3473755)))) (node (node (node (node (lf 286731) (lf 3391851) (lf 286731) (lf 286731)) (node (lf 783718705347707014) (lf 1116987273641639980) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6107537483) (lf 1022435872735952918) (lf 6107537483) (lf 6107537483)) (node (lf 1957999) (lf 8191237156723686408214) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 918829990555516974) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 9298077846437966217268) (lf 34637770711055) (lf 34637770711055)) (node (lf 1513254010252492816) (lf 1130507972423172152) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8389599349) (lf 999887084515459104) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161240211) (lf 1116994971229945914) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 1116994970223034426) (lf 1515577) (lf 1515577)) (node (lf 1126020317460381850) (lf 1153018271025725452) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544902529118) (lf 8191291221909447508030) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214813719) (lf 1117019160485757030) (lf 2214813719) (lf 2214813719)) (node (lf 4228259873) (lf 9372081023002843512934) (lf 4228259873) (lf 4228259873)) (node (lf 135805189808295) (lf 7674701296663068655630) (lf 135805189808295) (lf 135805189808295)) (lf 3457327))) (node (node (node (lf 1597603) (lf 3473785) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 810743594062610478) (lf 11879653543) (lf 11879653543)) (node (lf 59929625501773) (lf 1044959918455324698) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040714415) (lf 7305631313796454940698) (lf 16040714415) (lf 16040714415))) (node (node (lf 13758505101) (lf 918833289090400308) (lf 13758505101) (lf 13758505101)) (node (lf 131403384938639) (lf 9150611980239078457396) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 1022439174357893188) (lf 1728707) (lf 1728707)) (node (lf 8121147495) (lf 8191147093527231856678) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691175955) (lf 1026932871938015239) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124557991190806554) (lf 9372080998813587701818) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523604055) (lf 140746884349964) (lf 8523604055) (lf 8523604055)) (node (lf 17249067261) (lf 1153049061244076102) (lf 17249067261) (lf 17249067261))) (node (node (lf 4228046863) (lf 8043564137036567134252) (lf 4228046863) (lf 4228046863)) (node (lf 97926681079912863791333380) (lf 1022439170599796748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257833) (lf 8191029990041315360788) (lf 15638257833) (lf 15638257833)) (lf 3178821))) (node (node (node (lf 1237127) (lf 9060139013) (lf 1237127) (lf 1237127)) (node (lf 11611234443) (lf 9297996778346138517550) (lf 11611234443) (lf 11611234443)) (node (lf 44535523139599) (lf 1022413883442593828) (lf 44535523139599) (lf 44535523139599)) (node (lf 17248690353) (lf 855768597770256410) (lf 17248690353) (lf 17248690353))) (node (node (lf 1140973581) (lf 1135006071070359604) (lf 1140973581) (lf 1140973581)) (node (lf 11879686313) (lf 1144016568389681206) (lf 11879686313) (lf 11879686313)) (node (lf 48934106587159) (lf 140752723771472) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543863466033208) (lf 1153025970023153712) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5972959257) (lf 1135020364721520718) (lf 5972959257) (lf 5972959257)) (node (lf 1024045) (lf 1035941170838683726) (lf 1024045) (lf 1024045)) (node (lf 17248690337) (lf 5903651735997144842254) (lf 17248690337) (lf 17248690337)) (lf 3178761)) (node (node (lf 12013854883) (lf 918828887084285996) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1022425976594284558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 8191048005539336503318) (lf 1958125) (lf 1958125)) (lf 3359063))) (node (node (node (lf 1253509) (lf 981879282806915077) (lf 1253509) (lf 1253509)) (node (lf 130304007577765) (lf 1144013269854765108) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609439694991) (lf 124805710577702) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056437) (lf 8191147090228696973344) (lf 2056437) (lf 2056437))) (node (node (lf 14026940557) (lf 138547391594550) (lf 14026940557) (lf 14026940557)) (node (lf 3557072917) (lf 918836584336949306) (lf 3557072917) (lf 3557072917)) (node (lf 16711885001) (lf 6789041407241773760524) (lf 16711885001) (lf 16711885001)) (node (lf 1024123) (lf 1153029269094957112) (lf 1024123) (lf 1024123))) (node (node (lf 14698111123) (lf 1117012563281772634) (lf 14698111123) (lf 14698111123)) (node (lf 69823216705583) (lf 1135032458745249878) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598382910851810972958756) (lf 1153009475066789902) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3227925)) (node (node (lf 8412490009117514285188) (lf 9371783753541599313964) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 1022424877485293588) (lf 7047028805) (lf 7047028805)) (node (lf 8389501029) (lf 1153012774138593302) (lf 8389501029) (lf 8389501029)) (lf 3244381)))) (node (node (node (node (lf 1138821) (lf 3539307) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 8486484153190006341676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698520779) (lf 1044959918186889238) (lf 14698520779) (lf 14698520779)) (node (lf 8523735119) (lf 936831192039817238) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476885643) (lf 1026916381612605486) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 8486430114392524308532) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712335) (lf 124806918537272) (lf 1712335) (lf 1712335)) (node (lf 8389566517) (lf 1153012775078117412) (lf 8389566517) (lf 8389566517))) (node (node (lf 1243022085866012676) (lf 1144016568860000314) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 66524279136281) (lf 8486484160886587736122) (lf 66524279136281) (lf 66524279136281)) (node (lf 191323345494106) (lf 828739303424589836) (lf 191323345494106) (lf 191323345494106)) (node (lf 115457101795695841518534718) (lf 999903577189875774) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2214780943) (lf 1135043453861691397) (lf 2214780943) (lf 2214780943)) (node (lf 3825606689) (lf 1022399588180606988) (lf 3825606689) (lf 3825606689)) (node (lf 9076870067985174806694) (lf 1153029266276384782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424565))) (node (node (node (lf 303109) (lf 3391869) (lf 303109) (lf 303109)) (node (lf 12416524453) (lf 8043591159733843034158) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082885) (lf 1022418281220735008) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248936145) (lf 1153009475872096282) (lf 17248936145) (lf 17248936145))) (node (node (lf 5301739535) (lf 98965106901044) (lf 5301739535) (lf 5301739535)) (node (lf 8781442908838841073806) (lf 9298194940028278063156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564352197) (lf 1022431477910601798) (lf 14564352197) (lf 14564352197)) (node (lf 8523800663) (lf 8191210143922015158310) (lf 8523800663) (lf 8523800663))) (node (node (lf 83573018345606) (lf 1117004866834595916) (lf 83573018345606) (lf 83573018345606)) (node (lf 1126004372998078618) (lf 9150512914241415659596) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17114587343) (lf 1153002877996924942) (lf 17114587343) (lf 17114587343)) (node (lf 17249050873) (lf 999917870841036888) (lf 17249050873) (lf 17249050873))) (node (node (lf 10551960982613844508694) (lf 9371729710346070769708) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 125907840311491) (lf 1022398488803180558) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835899593) (lf 7010591491709087449108) (lf 136904835899593) (lf 136904835899593)) (lf 3342661))) (node (node (node (lf 204807) (lf 119855827861509) (lf 204807) (lf 204807)) (node (lf 12550758563) (lf 9298086850338686091310) (lf 12550758563) (lf 12550758563)) (node (lf 52232104501263) (lf 1022431475628900388) (lf 52232104501263) (lf 52232104501263)) (node (lf 1153052362329948336) (lf 1153035864151556122) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 2214731789) (lf 1144013270459334708) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 1117005965339246646) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 140754334449752) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775325369) (lf 1153040263674527792) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563877015) (lf 119855827861590) (lf 14563877015) (lf 14563877015)) (node (lf 4228341807) (lf 9150566958536455831630) (lf 4228341807) (lf 4228341807)) (node (lf 140752388227232) (lf 7674539167076483022862) (lf 140752388227232) (lf 140752388227232)) (lf 3293449)) (node (node (lf 88253503491431971867082756) (lf 1026915279751790636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 113812943986883) (lf 1044959917650018318) (lf 113812943986883) (lf 113812943986883)) (node (lf 1941675) (lf 7010483406417541988374) (lf 1941675) (lf 1941675)) (lf 3211609))) (node (node (node (lf 1646737) (lf 1026915282100977708) (lf 1646737) (lf 1646737)) (node (lf 1062946280693907620) (lf 8043618184630142189620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781650092566125297862) (lf 140752723427366) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056439) (lf 7674674284960909033504) (lf 2056439) (lf 2056439))) (node (node (lf 7674638256168252850316) (lf 918836587625283642) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1098979476296319140) (lf 9150503897146556252218) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 51133398278171) (lf 6789077436038792790028) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072827) (lf 936849883737489464) (lf 2072827) (lf 2072827))) (node (node (lf 120409073868947) (lf 1135026961925505114) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341871) (lf 1144050653250650198) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229124) (lf 747675609643401230) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211543)) (node (node (lf 1368103) (lf 9298077842039919706156) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1044959918052671508) (lf 13490512069) (lf 13490512069)) (node (lf 8389500973) (lf 7010591492808599076886) (lf 8389500973) (lf 8389500973)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 8486529189186280128556) (lf 3825541159) (lf 3825541159)) (node (lf 13893197963) (lf 1022408385213284378) (lf 13893197963) (lf 13893197963)) (node (lf 2089199) (lf 1153040261929697302) (lf 2089199) (lf 2089199))) (node (node (lf 9887797105876965343236) (lf 1135002772535476270) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015240155303) (lf 1116991671688151092) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432081) (lf 140754334187576) (lf 14027432081) (lf 14027432081)) (node (lf 2040053) (lf 7231952429390097743908) (lf 2040053) (lf 2040053))) (node (node (lf 1220755) (lf 927853682484691020) (lf 1220755) (lf 1220755)) (node (lf 101716906541208) (lf 8486529196882861523002) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232909938767) (lf 1153025967607234572) (lf 52232909938767) (lf 52232909938767)) (node (lf 140204310257855) (lf 7969885260326791331908) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375612431) (lf 1144050653854679160) (lf 6375612431) (lf 6375612431)) (node (lf 13624713411) (lf 1022408384273760268) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755017) (lf 8191327224318187470862) (lf 66527500755017) (lf 66527500755017)) (lf 3473719))) (node (node (node (lf 1351813) (lf 3359103) (lf 1351813) (lf 1351813)) (node (lf 15637881001) (lf 95663283421230) (lf 15637881001) (lf 15637881001)) (node (lf 130305886822541) (lf 1022431475360464928) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906709713) (lf 7010555466210603302938) (lf 15906709713) (lf 15906709713))) (node (node (lf 113811198713999) (lf 1026919680147488820) (lf 113811198713999) (lf 113811198713999)) (node (lf 1450033) (lf 9372080995515052818484) (lf 1450033) (lf 1450033)) (node (lf 16443449493) (lf 1044959921408114758) (lf 16443449493) (lf 16443449493)) (node (lf 7986667575) (lf 1153035864956862502) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 1144026463994478597) (lf 1677910037) (lf 1677910037)) (node (lf 483381) (lf 8412697194487219961932) (lf 483381) (lf 483381)) (node (lf 17248805081) (lf 7010438366023221690382) (lf 17248805081) (lf 17248805081)) (node (lf 3162371) (lf 140753058463836) (lf 3162371) (lf 3162371))) (node (node (lf 270361) (lf 7600869300864496861228) (lf 270361) (lf 270361)) (node (lf 15369576645) (lf 1022405085873045518) (lf 15369576645) (lf 15369576645)) (node (lf 909421) (lf 140747421220884) (lf 909421) (lf 909421)) (lf 3342663))) (node (node (node (lf 598033) (lf 810742499852582956) (lf 598033) (lf 598033)) (node (lf 3288703013) (lf 9372062977818008420398) (lf 3288703013) (lf 3288703013)) (node (lf 122609573945547) (lf 1044959919126413348) (lf 122609573945547) (lf 122609573945547)) (node (lf 958563) (lf 6789140497428692369440) (lf 958563) (lf 958563))) (node (node (lf 5436088337) (lf 113258757996598) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 138546787303478) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 1044959923018727518) (lf 1777753) (lf 1777753)) (node (lf 141303956054201) (lf 1153049059767681072) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12416458905) (lf 136348502523990) (lf 12416458905) (lf 12416458905)) (node (lf 516151) (lf 9298194954321929224270) (lf 516151) (lf 516151)) (node (lf 1876195) (lf 6789122473134578204686) (lf 1876195) (lf 1876195)) (lf 3244301)) (node (node (lf 99517413499043) (lf 7527109346167288709164) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035941177416278150) (lf 140754333843470) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1958059) (lf 720658409925640214) (lf 1958059) (lf 1958059)) (lf 3342681))) (node (node (node (lf 7379454317793767374980) (lf 1116987274514333740) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062946280693858444) (lf 9297996781644673400884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092566125265038) (lf 1022425978875985968) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056419) (lf 8191210140623480274976) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 102263641784378) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296204436) (lf 8043708259921224646714) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 104576584816600607743361050) (lf 6493974566855176880140) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072701) (lf 1153040264211398712) (lf 2072701) (lf 2072701))) (node (node (lf 10403094669) (lf 1117018060839911524) (lf 10403094669) (lf 10403094669)) (node (lf 17047216314) (lf 9298194960918998990938) (lf 17047216314) (lf 17047216314)) (node (lf 1892455) (lf 7010591488410552565774) (lf 1892455) (lf 1892455)) (lf 3178789)) (node (node (lf 56628540203047) (lf 8412643133699505373228) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 1022407285433204758) (lf 14027399365) (lf 14027399365)) (node (lf 1941709) (lf 828744800982728726) (lf 1941709) (lf 1941709)) (lf 3457381))))) (node (node (node (node (node (lf 155655) (lf 3506535) (lf 155655) (lf 155655)) (node (lf 127004935774371) (lf 981879282807259180) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638143177) (lf 1022424877619511318) (lf 15638143177) (lf 15638143177)) (node (lf 16980484301) (lf 855766398747000854) (lf 16980484301) (lf 16980484301))) (node (node (lf 9597722763) (lf 1144008872278605868) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060967) (lf 8412634130898297126964) (lf 61026184060967) (lf 61026184060967)) (node (lf 12396576851988690042896) (lf 140754334122032) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 1153035864554209312) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 1035930177802911802) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 981886979388653626) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331868874) (lf 1153011673955860492) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 140754468946164) (lf 1153029269497610302) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10738679948) (lf 1135032459483644004) (lf 10738679948) (lf 10738679948)) (node (lf 516129) (lf 9298276031209849946212) (lf 516129) (lf 516129)) (node (lf 131407277777095) (lf 8191183109130111352846) (lf 131407277777095) (lf 131407277777095)) (lf 3309863))) (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 9298276000423524368428) (lf 7046832169) (lf 7046832169)) (node (lf 51132458688525) (lf 1022425977399590938) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911023) (lf 1153049058022850582) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758472331) (lf 837768495663366196) (lf 13758472331) (lf 13758472331)) (node (lf 96218744414351) (lf 9150566944242804670516) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107586627) (lf 1022425980218163268) (lf 6107586627) (lf 6107586627)) (node (lf 2007221) (lf 1153035864822644772) (lf 2007221) (lf 2007221))) (node (node (lf 1482901) (lf 981896878013235276) (lf 1482901) (lf 1482901)) (node (lf 1116994424494424216) (lf 9371981919621785370682) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8523604059) (lf 8191291194421656813580) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099197104318) (lf 999907975236386886) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 4228079631) (lf 6862972516317008347180) (lf 4228079631) (lf 4228079631)) (node (lf 8338874188302428700867) (lf 1022425976460066828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608659625) (lf 1153043559927758862) (lf 128108608659625) (lf 128108608659625)) (lf 3350935))) (node (node (node (lf 319495) (lf 3506559) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 8412553062806469427246) (lf 11745468587) (lf 11745468587)) (node (lf 1062962225558880396) (lf 140752723378208) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248886993) (lf 1153022670011826202) (lf 17248886993) (lf 17248886993))) (node (node (lf 927837190414786694) (lf 1116991671687872519) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879702701) (lf 1035930175722176566) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070428668052) (lf 124808529150032) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 66527500640313) (lf 8191183127821809025072) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825410069) (lf 1035941173053407310) (lf 3825410069) (lf 3825410069)) (node (lf 8389091373) (lf 9372081008709192351820) (lf 8389091373) (lf 8389091373)) (node (lf 17248755921) (lf 8191029986742780477454) (lf 17248755921) (lf 17248755921)) (lf 3514795)) (node (node (lf 11208532131) (lf 9297969755648862617644) (lf 11208532131) (lf 11208532131)) (node (lf 56630151012419) (lf 855762001170251790) (lf 56630151012419) (lf 56630151012419)) (node (lf 811051) (lf 7305604289999667413014) (lf 811051) (lf 811051)) (lf 3211601))) (node (node (node (lf 1384583) (lf 927836090298646572) (lf 1384583) (lf 1384583)) (node (lf 97318390292621) (lf 981883680853508148) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945487) (lf 1022425978204897318) (lf 122609573945487) (lf 122609573945487)) (node (lf 679987) (lf 7010555469509138186272) (lf 679987) (lf 679987))) (node (node (lf 14026940559) (lf 126452897726518) (lf 14026940559) (lf 14026940559)) (node (lf 3825639461) (lf 1135043453861691446) (lf 3825639461) (lf 3825639461)) (node (lf 2040025) (lf 140754334580840) (lf 2040025) (lf 2040025)) (node (lf 9187586568371679461560) (lf 1153025970560024632) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6107127819) (lf 1026940570734198874) (lf 6107127819) (lf 6107127819)) (node (lf 34638576148527) (lf 1135026961187029078) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731139018789) (lf 720654011879129102) (lf 57731139018789) (lf 57731139018789)) (lf 3490067)) (node (node (lf 125906229469349) (lf 8486340038001930223660) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028807) (lf 1022408384810631188) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 6789149499130388987926) (lf 1663147) (lf 1663147)) (lf 3490139)))) (node (node (node (node (lf 548875) (lf 3441003) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 1135001672419557420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107553867) (lf 124804636835862) (lf 6107553867) (lf 6107553867)) (node (lf 8523735143) (lf 891795195766030358) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 927837189810274350) (lf 10403045515) (lf 10403045515)) (node (lf 91276186993368266130636814) (lf 9371864822732938641460) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1513254010118275088) (lf 1022425979412856888) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8121131109) (lf 140748226527264) (lf 8121131109) (lf 8121131109))) (node (node (lf 1220629) (lf 1135009369605242938) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 1135009369000951866) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956382669815962) (lf 7010591487311040937996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544902529086) (lf 1153035866567475262) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214813711) (lf 1135033558256893957) (lf 2214813711) (lf 2214813711)) (node (lf 466993) (lf 9372081032898448162936) (lf 466993) (lf 466993)) (node (lf 9076870068535266394310) (lf 855762000700489742) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522863))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 6862999539014284247086) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140365) (lf 1022407286104293408) (lf 51132727140365) (lf 51132727140365)) (node (lf 17248936169) (lf 7674566195271317061658) (lf 17248936169) (lf 17248936169))) (node (node (lf 13758734477) (lf 927840488345157684) (lf 13758734477) (lf 13758734477)) (node (lf 131404458745999) (lf 9298185932829023305780) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728659) (lf 1044959921273897028) (lf 1728659) (lf 1728659)) (node (lf 8121147479) (lf 1153018272770555942) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 1026932874287022156) (lf 5838921751) (lf 5838921751)) (node (lf 105015911276699) (lf 8043708269816829296716) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523604047) (lf 1153043559793541132) (lf 8523604047) (lf 8523604047)) (node (lf 17249067257) (lf 140751447752784) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375530511) (lf 8412499018511429255212) (lf 6375530511) (lf 6375530511)) (node (lf 11953940559313576148996) (lf 1044959917515800588) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016101) (lf 8191048004439824875540) (lf 16712016101) (lf 16712016101)) (lf 3195205))) (node (node (node (lf 1368199) (lf 112159246352389) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 9371783754641110941742) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784583) (lf 1022418281489170468) (lf 52232238784583) (lf 52232238784583)) (node (lf 1153052362330144976) (lf 8191210137324945391642) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 2214731791) (lf 1135006070465789959) (lf 2214731791) (lf 2214731791)) (node (lf 11879686289) (lf 112155958018102) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 140754334384208) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543862660726840) (lf 1153029268558086192) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5973155865) (lf 1135020364855738446) (lf 5973155865) (lf 5973155865)) (node (lf 8389042221) (lf 1117005965339312206) (lf 8389042221) (lf 8389042221)) (node (lf 140752388292816) (lf 6789095451536813932558) (lf 140752388292816) (lf 140752388292816)) (lf 3211529)) (node (node (lf 8338730055520019054755) (lf 927836086473244716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 1022431474152505358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941731) (lf 1153006177068728342) (lf 1941731) (lf 1941731)) (lf 3424599))) (node (node (node (lf 1384581) (lf 981879285692973100) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 7527109350565335220276) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439662223) (lf 1130525563401519142) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007267) (lf 1153018272367902752) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 138547525812278) (lf 11879587985) (lf 11879587985)) (node (lf 93091568007182266614972436) (lf 8043699252721969889338) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711884953) (lf 7010402336126691033100) (lf 16711884953) (lf 16711884953)) (node (lf 1040507) (lf 7969885253729721565240) (lf 1040507) (lf 1040507))) (node (node (lf 12550627467) (lf 1117012563415990362) (lf 12550627467) (lf 12550627467)) (node (lf 4228309039) (lf 1117019159478976598) (lf 4228309039) (lf 4228309039)) (node (lf 107598678076771388835266596) (lf 6789140487533087719438) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277077)) (node (node (lf 8412526037914533249156) (lf 7600977387255553949740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 1022425976996937748) (lf 5973352521) (lf 5973352521)) (node (lf 7315693645) (lf 6789194535126662774806) (lf 7315693645) (lf 7315693645)) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 9150566939844758159404) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 140754333909014) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 8191291199919214952470) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624369291) (lf 1035923580867362862) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 9150512901047276126260) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027432137) (lf 1044959920468590648) (lf 14027432137) (lf 14027432137)) (node (lf 7852564533) (lf 6789194542823244169252) (lf 7852564533) (lf 7852564533))) (node (node (lf 1243022086067363844) (lf 1144016568994218042) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 8120639541) (lf 9150566947541339553850) (lf 8120639541) (lf 8120639541)) (node (lf 1567320846287716428) (lf 8191183108030599725068) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 141304358953183) (lf 140750239793214) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 4228128791) (lf 1135043454465704056) (lf 4228128791) (lf 4228128791)) (node (lf 1441185969377509408) (lf 1022401787203895308) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1908841) (lf 8191246159524894654478) (lf 1908841) (lf 1908841)) (lf 3359031))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 15637749925) (lf 9150395804158429397038) (lf 15637749925) (lf 15637749925)) (node (lf 112713566560397) (lf 1022421579755667488) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248936113) (lf 8191102050933888303130) (lf 17248936113) (lf 17248936113))) (node (node (lf 5301723147) (lf 981883680853491717) (lf 5301723147) (lf 5301723147)) (node (lf 8781505959783715651726) (lf 9371981916323250487348) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14161584277) (lf 1022435875957178438) (lf 14161584277) (lf 14161584277)) (node (lf 8523800631) (lf 1153025969352065062) (lf 8523800631) (lf 8523800631))) (node (node (lf 10201784454) (lf 1135019264605519877) (lf 10201784454) (lf 10201784454)) (node (lf 1126004372998013082) (lf 9298086866831360507980) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 140202699612367) (lf 5682272792713718054926) (lf 140202699612367) (lf 140202699612367)) (node (lf 17249050873) (lf 140751984623704) (lf 17249050873) (lf 17249050873))) (node (node (lf 10551960982613844475918) (lf 810742494550982700) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 15369543875) (lf 675618016075104270) (lf 15369543875) (lf 15369543875)) (node (lf 16712016073) (lf 1153022669609173012) (lf 16712016073) (lf 16712016073)) (lf 3162439))) (node (node (node (lf 335879) (lf 126452897726469) (lf 335879) (lf 335879)) (node (lf 12550758539) (lf 1116988373153267758) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465414) (lf 1022435873675477028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153052362061512880) (lf 8191327230915257237530) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 3288473613) (lf 102263641554998) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 119852807929910) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151174) (lf 124809468690524) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641107641) (lf 999895880608481328) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10805780629) (lf 125351037157381) (lf 10805780629) (lf 10805780629)) (node (lf 516155) (lf 9298140911126400680014) (lf 516155) (lf 516155)) (node (lf 140751985574048) (lf 8191048001141289992206) (lf 140751985574048) (lf 140751985574048)) (lf 3326217)) (node (node (lf 88255274378863047984037892) (lf 1116987273641377836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 927851487757353094) (lf 140747018625038) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1958115) (lf 7305631311597431685142) (lf 1958115) (lf 1958115)) (lf 3227993))) (node (node (node (lf 1384601) (lf 1035922479140667397) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 8412553066105004310580) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8191291231262545068174) (lf 140748629434406) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023651) (lf 7969822190140798730272) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 927843786880041018) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319124) (lf 9298077849736501100602) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825608357357961290) (lf 7010438364923710062604) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2089211) (lf 8191291218610912624696) (lf 2089211) (lf 2089211))) (node (node (lf 981886983751221386) (lf 1144034161180262490) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200551866543) (lf 1144052852273938518) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229092) (lf 1153012773601722382) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359007)) (node (node (lf 56627600613411) (lf 9371864818334892130348) (lf 56627600613411) (lf 56627600613411)) (node (lf 14027399367) (lf 140752723279892) (lf 14027399367) (lf 14027399367)) (node (lf 7315497005) (lf 7305739397988488773654) (lf 7315497005) (lf 7315497005)) (lf 3375461)))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 9150611975841031946284) (lf 7046766631) (lf 7046766631)) (node (lf 14698504387) (lf 1022418280818081818) (lf 14698504387) (lf 14698504387)) (node (lf 1958095) (lf 999881586957320214) (lf 1958095) (lf 1958095))) (node (node (lf 81000834017446539126980612) (lf 1135002772669693998) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 1135006070466068532) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712329) (lf 1022431477373730878) (lf 1712329) (lf 1712329)) (node (lf 2072821) (lf 828752497564123172) (lf 2072821) (lf 2072821))) (node (node (lf 12147925139) (lf 112155958018053) (lf 12147925139) (lf 12147925139)) (node (lf 136351858458792) (lf 9298185936127558189114) (lf 136351858458792) (lf 136351858458792)) (node (lf 69825364451415) (lf 7969876222341210996748) (lf 69825364451415) (lf 69825364451415)) (node (lf 140203773386943) (lf 1153030369411907652) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375858209) (lf 1144052852273938437) (lf 6375858209) (lf 6375858209)) (node (lf 14161584323) (lf 1022413881831981068) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738601) (lf 1153040261392826382) (lf 66527500738601) (lf 66527500738601)) (lf 3522871))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123428) (lf 1116988373153005614) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1062963875027697860) (lf 1022435873407041568) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906709681) (lf 1153018271965249562) (lf 15906709681) (lf 15906709681))) (node (node (lf 113811198697611) (lf 1035926877187244037) (lf 113811198697611) (lf 113811198697611)) (node (lf 3288719405) (lf 918836583665713206) (lf 3288719405) (lf 3288719405)) (node (lf 16443285653) (lf 140750776721478) (lf 16443285653) (lf 16443285653)) (node (lf 17114800375) (lf 1153043561538371622) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797335) (lf 1144026464598868044) (lf 2214797335) (lf 2214797335)) (node (lf 483373) (lf 9298140910026889052236) (lf 483373) (lf 483373)) (node (lf 14967054497) (lf 7305586271203111387150) (lf 14967054497) (lf 14967054497)) (node (lf 3227907) (lf 1153049062854688862) (lf 3227907) (lf 3227907))) (node (node (lf 270353) (lf 810742496698466348) (lf 270353) (lf 270353)) (node (lf 15369609413) (lf 1022407284896333838) (lf 15369609413) (lf 15369609413)) (node (lf 893003) (lf 1153043560330412052) (lf 893003) (lf 893003)) (lf 3375437))) (node (node (node (lf 598057) (lf 837764097751072812) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 9372080992216517935150) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300559) (lf 140752723410980) (lf 114912858300559) (lf 114912858300559)) (node (lf 958547) (lf 6789149504627947126816) (lf 958547) (lf 958547))) (node (node (lf 5436219409) (lf 8926183478) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 1117012562409111606) (lf 12148170899) (lf 12148170899)) (node (lf 1549287205854838808) (lf 140752387334238) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 136904835801273) (lf 7674701319752812838968) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563942553) (lf 138546787303429) (lf 14563942553) (lf 14563942553)) (node (lf 8523341879) (lf 9298276019115222040654) (lf 8523341879) (lf 8523341879)) (node (lf 1892579) (lf 7010483402019495477262) (lf 1892579) (lf 1892579)) (lf 3260685)) (node (node (lf 125905692565667) (lf 7600896322462261133356) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 1022399588717477908) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859787) (lf 8191075027137100775446) (lf 1859787) (lf 1859787)) (lf 3359067))) (node (node (node (lf 1138699) (lf 1116987274648551468) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 9371783757939645825076) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 1022431476434206768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056403) (lf 1153025968949411872) (lf 2056403) (lf 2056403))) (node (node (lf 82814444134824463330082835) (lf 981886979388424197) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772698647) (lf 8412643141396086767674) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825607806998102042) (lf 6789122472035066576908) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389566557) (lf 999900278654992440) (lf 8389566557) (lf 8389566557))) (node (node (lf 10805747853) (lf 1117018059967332359) (lf 10805747853) (lf 10805747853)) (node (lf 139650796044462) (lf 9298276025712291807322) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731273252903) (lf 7305739393590442262542) (lf 57731273252903) (lf 57731273252903)) (lf 3260709)) (node (node (lf 88858040197222780681601030) (lf 8486430109994477797420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 1022408384944848918) (lf 14564270277) (lf 14564270277)) (node (lf 1941677) (lf 8191183113528157863958) (lf 1941677) (lf 1941677)) (lf 3359079))))) (node (node (node (node (node (lf 548871) (lf 3539303) (lf 548871) (lf 548871)) (node (lf 127005338443943) (lf 1026915279752052780) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 1022425977131155478) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 8191210135125922136086) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403029131) (lf 1144008872412823596) (lf 10403029131) (lf 10403029131)) (node (lf 61026184060943) (lf 8486421107193269551156) (lf 61026184060943) (lf 61026184060943)) (node (lf 12396576851988690042896) (lf 855785090914435128) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056518695862450) (lf 8191327234213792120864) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 1035930177937129530) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 1026922976333447226) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967331868826) (lf 6789194529629104635916) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105000128748) (lf 8191246185913173721150) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10335977612) (lf 1144039658134208517) (lf 10335977612) (lf 10335977612)) (node (lf 4228325425) (lf 9372081021903331885156) (lf 4228325425) (lf 4228325425)) (node (lf 128108608413863) (lf 8560117990604973473806) (lf 128108608413863) (lf 128108608413863)) (lf 3326247))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 9372062976718496792620) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140421) (lf 1022431474957811738) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718415) (lf 6789122479731647971354) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552835723) (lf 837768495797583924) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105904783) (lf 9298140896832749518900) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107586579) (lf 1022431477776384068) (lf 6107586579) (lf 6107586579)) (node (lf 2023543) (lf 1153043561404153892) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1026932871938015237) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9298276008120105762874) (lf 1531963) (lf 1531963)) (node (lf 69825364418639) (lf 1153035863212032012) (lf 69825364418639) (lf 69825364418639)) (node (lf 9408965512754617893054) (lf 140750776664134) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6375563279) (lf 7527055302971760164908) (lf 6375563279) (lf 6375563279)) (node (lf 1613893) (lf 1022431474018287628) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 1153049057485979662) (lf 16712016103) (lf 16712016103)) (lf 3522881))) (node (node (node (lf 581639) (lf 3539327) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 8486340039101441851438) (lf 11611234467) (lf 11611234467)) (node (lf 1062963875027648652) (lf 140754333990944) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17248886961) (lf 7674701303260138422298) (lf 17248886961) (lf 17248886961))) (node (node (lf 927837190347636870) (lf 1116991672695062580) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11879702697) (lf 1116994970222805046) (lf 11879702697) (lf 11879702697)) (node (lf 134154513055892) (lf 1022439175163199568) (lf 134154513055892) (lf 134154513055892)) (node (lf 13872496543863466164312) (lf 1153022671488221232) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972893717) (lf 1117005966346223694) (lf 5972893717) (lf 5972893717)) (node (lf 434221) (lf 981897974504931406) (lf 434221) (lf 434221)) (node (lf 14564335777) (lf 8559964868217642598414) (lf 14564335777) (lf 14564335777)) (lf 3547567)) (node (node (lf 11476967587) (lf 9371756731943835041836) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 1022421578547707918) (lf 56630687883331) (lf 56630687883331)) (node (lf 614443) (lf 7674539171474529533974) (lf 614443) (lf 614443)) (lf 3244369))) (node (node (node (lf 1646727) (lf 94566926172204) (lf 1646727) (lf 1646727)) (node (lf 95119232770189) (lf 1116991671687888948) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967695) (lf 1022431475763118118) (lf 131405666967695) (lf 131405666967695)) (node (lf 111830139851395718072385586) (lf 7674638256163890004000) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715085) (lf 136348502523958) (lf 10805715085) (lf 10805715085)) (node (lf 3825639445) (lf 1144052852273938486) (lf 3825639445) (lf 3825639445)) (node (lf 1777817) (lf 5903597691702104670220) (lf 1777817) (lf 1777817)) (node (lf 9445854497302006923448) (lf 7674728341350577111096) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6107389979) (lf 1026940570868416602) (lf 6107389979) (lf 6107389979)) (node (lf 69823216705591) (lf 1144034160575987798) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304280644) (lf 8191075022739054264334) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178773)) (node (node (lf 125906229502117) (lf 9150422824656682041388) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416069) (lf 1022413882368851988) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 7305658333195195957270) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539291)))) (node (node (node (node (lf 286739) (lf 3457387) (lf 286739) (lf 286739)) (node (lf 1035920284480454790) (lf 1144008871808516140) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893214411) (lf 1022439171270885398) (lf 13893214411) (lf 13893214411)) (node (lf 7449927759) (lf 8191246163922941165590) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 95666572017710) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 927840485056823348) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448525) (lf 1022431476971077688) (lf 14027448525) (lf 14027448525)) (node (lf 8121131061) (lf 8560289137286418513952) (lf 8121131061) (lf 8121131061))) (node (node (lf 1243006692703223812) (lf 1135009369000722439) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524279136309) (lf 1144016568389910586) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605901) (lf 7231952416195958210572) (lf 68725718605901) (lf 68725718605901)) (node (lf 14093884496544902398014) (lf 8191327250706466537534) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 4228128795) (lf 1135033558995271782) (lf 4228128795) (lf 4228128795)) (node (lf 466977) (lf 1022395190134030348) (lf 466977) (lf 466977)) (node (lf 9076870068535266394278) (lf 8191210130727875624974) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211569))) (node (node (node (lf 106501) (lf 3219847) (lf 106501) (lf 106501)) (node (lf 15637749927) (lf 7527082325669036064814) (lf 15637749927) (lf 15637749927)) (node (lf 51132458639373) (lf 1022408385615937568) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040927441) (lf 720660608948895770) (lf 16040927441) (lf 16040927441))) (node (node (lf 7527046280383705464964) (lf 98961818288133) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7010555477762724118670) (lf 9371972909123995729972) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569923) (lf 140752723673156) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 8191183122324250886182) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546404981246148614) (lf 1035940073541779532) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911211163) (lf 8412643151291691417676) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070927) (lf 1153049057351761932) (lf 14967070927) (lf 14967070927)) (node (lf 17249067257) (lf 1153043564356943952) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375858199) (lf 9150368781461153497132) (lf 6375858199) (lf 6375858199)) (node (lf 11953940561512800755716) (lf 140752723214348) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638241481) (lf 7010501419716539875348) (lf 15638241481) (lf 15638241481)) (lf 3227973))) (node (node (node (lf 1630343) (lf 113258757996549) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 927837186521940014) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 1022421580024102948) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153052362330144944) (lf 1153025968546758682) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 3288473615) (lf 1135006071204577332) (lf 3288473615) (lf 3288473615)) (node (lf 797232803100295312) (lf 1135019264605519926) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775720983) (lf 1022439175700070488) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496542763149099064) (lf 1153030368069730352) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805780631) (lf 1144027563506122757) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 1135020364117229646) (lf 1564735) (lf 1564735)) (node (lf 122060287901856) (lf 7010456380421731205134) (lf 122060287901856) (lf 122060287901856)) (lf 3227913)) (node (node (lf 1351717) (lf 94563771793452) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1022435872199081998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056429) (lf 6125039690877872898070) (lf 2056429) (lf 2056429)) (lf 3473751))) (node (node (node (lf 1253521) (lf 981879285827190828) (lf 1253521) (lf 1253521)) (node (lf 130303739076749) (lf 7600896326860307644468) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 1044959919260631078) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007251) (lf 7010591498306157215776) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 139646903238710) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 8412634134196832010298) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 1152999579327774732) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 8191246182614638837816) (lf 1007707) (lf 1007707))) (node (node (lf 14698111115) (lf 1135026961187028997) (lf 14698111115) (lf 14698111115)) (node (lf 69823216672815) (lf 1135033558256894038) (lf 69823216672815) (lf 69823216672815)) (node (lf 130307766132933) (lf 1153011674090078222) (lf 130307766132933) (lf 130307766132933)) (lf 3326229)) (node (node (lf 8412526040113556504708) (lf 8043699245025388494892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 1022431474555158548) (lf 7047094345) (lf 7047094345)) (node (lf 7315693613) (lf 8191147084731138834454) (lf 7315693613) (lf 7315693613)) (lf 3342685)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 9298140892434703007788) (lf 2751782949) (lf 2751782949)) (node (lf 13893198019) (lf 1022405086678351898) (lf 13893198019) (lf 13893198019)) (node (lf 7449731119) (lf 1153035863883120662) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 1116988374160179246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155307) (lf 9298086853637220974644) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432137) (lf 140749837197368) (lf 14027432137) (lf 14027432137)) (node (lf 16980582645) (lf 1153018272636338212) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268876947) (lf 927853678659469317) (lf 10268876947) (lf 10268876947)) (node (lf 136901614280873) (lf 9298140900131284402234) (lf 136901614280873) (lf 136901614280873)) (node (lf 191323345494092) (lf 1153022669072302092) (lf 191323345494092) (lf 191323345494092)) (node (lf 141304358756543) (lf 1153043563148984382) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6375612439) (lf 1135043454599921784) (lf 6375612439) (lf 6375612439)) (node (lf 4765294659) (lf 1022405085738827788) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 1153030365788028942) (lf 66527500755045) (lf 66527500755045)) (lf 3408183))) (node (node (node (lf 1155205) (lf 3441021) (lf 1155205) (lf 1155205)) (node (lf 12416589993) (lf 9297969756748374245422) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323589) (lf 1022424878290599968) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040730801) (lf 1153012774407028762) (lf 16040730801) (lf 16040730801))) (node (node (lf 5301985295) (lf 981883683873701940) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959783715618958) (lf 9298276004821570879540) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443449541) (lf 124807858061382) (lf 16443449541) (lf 16443449541)) (node (lf 7986798679) (lf 8191246172719034187814) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134634630) (lf 1135019265209892940) (lf 10134634630) (lf 10134634630)) (node (lf 1126002723126591642) (lf 1117004865827684428) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139652943790286) (lf 5903633721598635327502) (lf 139652943790286) (lf 139652943790286)) (node (lf 2105597) (lf 1153043564893814872) (lf 2105597) (lf 2105597))) (node (node (lf 10551960982613441822734) (lf 6862999537914772619308) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 13758963909) (lf 1022399588314824718) (lf 13758963909) (lf 13758963909)) (node (lf 16712016041) (lf 8191210134026410508308) (lf 16712016041) (lf 16712016041)) (lf 3227975))) (node (node (node (lf 598023) (lf 136348502523909) (lf 598023) (lf 598023)) (node (lf 1417261) (lf 1135002771931185198) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 124805576359972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153051262549885104) (lf 140747823874074) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 5435957261) (lf 112159112134710) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 126450683002934) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 127558583386204) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956185305) (lf 140749300269104) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416393365) (lf 126452897726550) (lf 12416393365) (lf 12416393365)) (node (lf 8523341883) (lf 9371927887421373104206) (lf 8523341883) (lf 8523341883)) (node (lf 827491) (lf 1153006176531857422) (lf 827491) (lf 827491)) (lf 3178765)) (node (node (lf 88255274414891845003001860) (lf 1135001672419295276) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 140752723230734) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056431) (lf 7674566193072293806102) (lf 2056431) (lf 2056431)) (lf 3277145))) (node (node (node (lf 1646745) (lf 1035922481355735084) (lf 1646745) (lf 1646745)) (node (lf 1062946280693907596) (lf 8486340042399976734772) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8781587041621250719886) (lf 140754334040102) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023635) (lf 8191183119025716002848) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 102263507566650) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 9371864826031473524794) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825608357357961242) (lf 8191029985643268849676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056411) (lf 1153035866164822072) (lf 2056411) (lf 2056411))) (node (node (lf 10805797013) (lf 1035953267547095140) (lf 10805797013) (lf 10805797013)) (node (lf 12819316910) (lf 8486529214475047567450) (lf 12819316910) (lf 12819316910)) (node (lf 9003056068993060733092) (lf 6789194530728616263694) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490079)) (node (node (lf 56628540153895) (lf 927836087010312236) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270279) (lf 1022401787874983958) (lf 14564270279) (lf 14564270279)) (node (lf 1941733) (lf 7674674279463350894614) (lf 1941733) (lf 1941733)) (lf 3391845)))) (node (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 9298185928430976794668) (lf 3825541157) (lf 3825541157)) (node (lf 14698504331) (lf 1022421579353014298) (lf 14698504331) (lf 14698504331)) (node (lf 1958063) (lf 140747555438614) (lf 1958063) (lf 1958063))) (node (node (lf 9887797121270128132100) (lf 1144009971924451374) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015240155279) (lf 1144013269855027252) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712273) (lf 1022439173955239998) (lf 1712273) (lf 1712273)) (node (lf 16980549813) (lf 8191183121224739258404) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147957909) (lf 112159112216652) (lf 12147957909) (lf 12147957909)) (node (lf 136351858458776) (lf 9371972912422530613306) (lf 136351858458776) (lf 136351858458776)) (node (lf 6376087639) (lf 8560172032700990390284) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099734106334) (lf 1153035866970128452) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1812127759) (lf 1144052852743716988) (lf 1812127759) (lf 1812127759)) (node (lf 13624729795) (lf 1022418279878557708) (lf 13624729795) (lf 13624729795)) (node (lf 13282128667113555558440) (lf 999877188910809102) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391803))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 7527109347266800336942) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 124805307924512) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17248919761) (lf 7010591495007622332442) (lf 17248919761) (lf 17248919761))) (node (node (lf 783705509597364358) (lf 1035926879402246196) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11215841098488869093392) (lf 927843783054671926) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134154915823812) (lf 140752723689542) (lf 134154915823812) (lf 134154915823812)) (node (lf 16712130791) (lf 7010591507102250238000) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825410071) (lf 113258758062158) (lf 3825410071) (lf 3825410071)) (node (lf 1024059) (lf 9371927886321861476428) (lf 1024059) (lf 1024059)) (node (lf 17248805073) (lf 7674521152677973508110) (lf 17248805073) (lf 17248805073)) (lf 3326211)) (node (node (lf 1319065) (lf 8043591158634331406380) (lf 1319065) (lf 1319065)) (node (lf 8412634141899923931268) (lf 1022408384407977998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909387) (lf 5903651740395191353366) (lf 909387) (lf 909387)) (lf 3440973))) (node (node (node (lf 79791760605869320014184452) (lf 918828890909671468) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288702989) (lf 918833285130797108) (lf 3288702989) (lf 3288702989)) (node (lf 122609573945543) (lf 140754334023716) (lf 122609573945543) (lf 122609573945543)) (node (lf 958515) (lf 8191102054232423186464) (lf 958515) (lf 958515))) (node (node (lf 9731956877) (lf 9060401206) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 1135026961187029046) (lf 12550824099) (lf 12550824099)) (node (lf 12691900403601495359512) (lf 140752723886174) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445854497302812360920) (lf 7969849224932702535736) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14564139161) (lf 138547391594582) (lf 14564139161) (lf 14564139161)) (node (lf 516143) (lf 9372062995410194464846) (lf 516143) (lf 516143)) (node (lf 1859779) (lf 7305631307199385174030) (lf 1859779) (lf 1859779)) (lf 3326221)) (node (node (lf 125906229436579) (lf 837764094462738476) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 1022401787740766228) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 8560009908611962896406) (lf 1859755) (lf 1859755)) (lf 3391835))) (node (node (node (lf 1006739467) (lf 1135001672419213317) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 7600977391653600460852) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 1022435874480783408) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 8191246169420499304480) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 981886982408585274) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680279) (lf 8486430117691059191866) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066907) (lf 7674566187574735667212) (lf 122610245066907) (lf 122610245066907)) (node (lf 8389501021) (lf 140749837140024) (lf 8389501021) (lf 8389501021))) (node (node (lf 87971266199692) (lf 1117018060974129252) (lf 87971266199692) (lf 87971266199692)) (node (lf 17047216302) (lf 9372063002007264231514) (lf 17047216302) (lf 17047216302)) (node (lf 108203214782563847118798918) (lf 7674674275065304383502) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309861)) (node (node (lf 88859811084653856798556166) (lf 9150512896649229615148) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 1022413882503069718) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 1153022669743390742) (lf 16980484325) (lf 16980484325)) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p28290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17fc54489c31556102c12085570b913d062098f4299bb231c461878b8df213cc19b8f4505be0b847ee47459f56017a279c6f90bca094c12a8f40840b3ffc2ec85cb204e2adc8108aa5051e3fe44638f390a1e2a241028ab90c52189c51a8a950e8a02dc0528da50886126c06242059ff23ffc3058fd120422a947fc828f1e72081472c84f319ba3ffc2ed9027156e1bbc37c883f0e82206c19b86fd05a21e2c33342059ff20a3c7ff816d0e8a081455c4745918e18a43138a35152a031c05b8da4840b3fe4147816902c23ffc1028ebd0c163f4442287450eee299c463837120620bf418e8f02a063388c0d981310372139c2a84fffa0422a94377828f1ff240c455c90351ffe0d3c533831d200a3c0c42287450eee40dc0b0838d071e3b640d9829b05fa3af281bcff920422a94377903115723ffc1a7903514ce401441f874110361ad41478f3919ba093c8138ab70df2396427983370dfa0b443334fff9ff20a3c8188fff157140d68188ab9146a40d41478ff906c23c5a81ad03106fd40ce25184d6a0630a3c7fc86f90e3e40bc54d8a35118e1b045588a67025a07ec7118ebd026e009c109502f8df20dd4392502d8bf61932815c6790661203e40785c8a053186c38f5027851e403a812c5fd08323fd2810c1711ec53dbe37586b30e1d0a3e1478aa502e20a3c7b18aa490671d044194f638df23dba147c73115720a3c0b086ef1ff21be48108249066e0cd433882df05c20d3c53390051ec6231c4618ab71f922a240568fdb0bfa408e24c84429f931bbc20585f11f9140864e1873706962ada80fc24f0bcd40763988ab8a0370ef421e428f8e620a3a80cc6710d0a130a76ac6091da90a3e14790178e6e2ada80ac4fd09462a6a805c4db09850a3e55c8ff9051e0d8c2878a890bf61264377900b107e1d043ef883b0e921fd42878a890dde3fe41a586fd0dfe270c12480ad1f7a110c22381cf080e0e9c1de84fd1556198c2b6501384923b560568276851f1cc414747dd907a1f72147cff90e6e2adc80186ef15723f543ee874910620a3c2dd86150e0228d41a5865913861c3c16283831da93f5637784f909ee16fc7ea428f9ff20a3c38850118dda1c42807c6f9201b1a74382500ba00a299a804c6130e21401e30d8724a00b1ad438750038dd620ec41f87490e8220c43ef84f909ee16f432e8700a003040c09b4fff94ce0d7478b4ffd895612b40164ffb84720b3a7fcca9b1ff63ff455284191ff13ff628f8a9a9ff72a6c7fd851f15493fee28c81710df214227fcc52915293ede380834b0d22270c7db8aaa9fef05c45524ff58c3a179a7f9c41b082e00b2386c6ed0d62183438645838ab2160a7e6c40f1f993fc61ba87209fdf08bc11485749fdb15742b0820c9fd73d4c3854fe98cc617223f2c7450fc93f9e273807a9fcb3ef43c64fe39e962ada7b5c5f10a1e3daa7f0c6f902d20cda7b5c5210dda3f8438088310e921f7441d8f6a9fc3148420686130dda196432e870b1eee13d27efc8350fbd3f7620f841d00593f6e20a841100593dde7bb87de9fb302541d1810b00593f5e40088409fab19843854fd38abe15840164fd18f161c2a7e7c6b30a4e1c2a7e6c6091f2d3f2e29784788e0f1a7437c87069f9320fc3a087df10761d24418850f0e02197427a4fc78dda1c327e2c1711512143c5524fb9849e0ad27dbc55b0c063e5a7d8cfb110751e361a589c28e8f1d1c3c64f9b8c562a52147c35d14cd08167e28205118e09f430c8212840b3edc30d8ab90dda3ee41018a3514ce0d641028ab10d72182c2ed85cb03e63e6c4e18241051d1e262c08789100320a44004fc58c3e28d218fc31f0b913f0e1e485829f83200c40b87ce9f7f187454a478b8d6a299a3a1c5c90fc6205c407428f8e26210c3a1878b057a0a3a7dec0ad04f13ee67dc861915613eee0a981309f7315ec463861f04213ede30e8a950c362ae42938a9a8e171bb43854fb58d3a1c0a7d9c7dd1f6320f44184faf902e1e2a099c0c7018a008403781329f5b1d0c42187109f5720543a84fa987320f5a17dc03b045207140f642f185e219c417d46d18da20c8a7d3c2d906613e962a185410ca53e8e01c815700f53e862ae85890bcd3e7e0e281ea9f3b1a9417a4f9b845608a41394f9998720f8461d4f978df209242f34001801a00041d44f8d809a3e327cac04d045a01ea7c9c5010bcd3e4612286091f1f104c2f34f8d841e00ac1ec4f8b809e0fe403d4f8982ee0be27c3c17d05f13e162e48581101620d43ff4f83845201340e2820e9f03013411582108f6b20b43da4495892a01ea7bfc6ed0d6a0dc43894f7d880601ea7bdc4a91ec31bdc2978f609ef31bb416b86b506563d743864f778e8220fa7adc5570d2a17bc7ad4f7585b20be27b9c6f30e0d3dc62ad85729edf12a42834f6d824a060a7b5c6ed0c261034385866109e91e9e3a387a69ed30ff436f4f6782ce0caa7b2c12d03653d8e30387069ec310642824f5f8ab60ef42bc4f5d907e1e7e41a879e9eb707442b64f598dda1f743ef87490e8220c441f87010b761c2a7abc24906693d56376861504821c347a9c5c9107e0c7e41a880a863b0c7c03a831c9ea31a3c18a86ca9e9f20f441d4f4d824a0bd27a5c69d0e0d3d263a288449e8f05c47a2c50b0d0a0cda7a1c4a90a153d0628584af096200b279fc39f07b9) (ReplayFast.packedGroup 6 0x1f56666866b0ce631dc62380db0d86334c1f6814b09161f1c41087d509c1317e3358673208219ec2db85d72096194c48085e118ee169c2248ccd188e417437183db20b63304071844d00f6054462f505d88920f6c82d80e309d9416614d820c98ef32c460a86e28ee320b43b84c5f8dee1bd437c853706f630440ca8ca089db13b403d4c1582b6317a2f0c5d70b4e16542ab85e10092013c23b8c770dba305482d9058903720d440d8666a0b73334660844f17b54166027893f19a613446604c158096305263bc5e10092175c027847700961bdc37a86730cd61b8c82c8c1518ee0bf464d4c77809a31da82cc4db11e2238447288db0c1a148446f84a307923f02829c44f09a224fa825c67b0b6e4104324904b20a64164339866b0dc619f47d184c28ea31d4402f505999a632142f185d700960124026804f182a2f6c63b82b319820a0c268888ea0af1f4c3b4c82f0ed1414e33d864901de414a82ac3e909c1414e6428391188d414602f8099209b1d643a6504b8c921b7482580ef19364134642504b8dba19242db904aa09f134c229893ea097326c642904b00f60574826c393188d412e2eb80490bc60134159804b1936321460a8bdb18ee0bf41418888a093127c03d435386ae0d4a823c91106ce23b23ccc8290f31410e34a881d90522074333503d90421f523b0c82d0ec13fc681e8ff116c940f628e852716a940e61ab835d15913f0635b84d51f8215fa1a9c35314b933963e28759905e1d62658c15d18bf03b403d467b9202410433d86730bae19ac327864d0dc240e411b80f11962317c03d8f95009e163c5d8898e996340f462fc03b007a339462f8565196140f6078866b0ce61b8411b903900f63e542eb867b0ce6163c02786f917620cfc4834bb199ca31dc2be8cc09203410433d86730bae19ac81e89010b5a193c32685730dc215d411b80f1007a01ec5d886f906960d2419f885d03ce229a5d8c6f912220cf419d888303ce233a480d0410bae2ec448082370b6e193a820c6730bae19ac2da864d08021b7a480d03d0bc6175c37c90430ca6240458e8983130a01ec07582772081240637c8c85067e0e444818901188e4116077807aa08740f437c904306960cfc4f189031202403a821d03d0df22c744c1898500f60b34820c33d143d2ec681e86730cd61b842db85b519360e3c1c68c47190a19245d8503f815209da81ec6730df219ac81c903d0dc6326c0ae838f188d40f62d68319207a2c7419d8aaca07b0c642d6903b86920cfc53a50398ce619ac36f815f0dc12ec62f085d70ca633345d880ed00f63e2c0248cc108ee2f6c227894292cb259c4b2807aa06f14742908b48a06b19f433584c28ea31d4408788150ed93eae02f8fab0fad405680a874ea0630fb40a584e1091a40ae3ea901590421f1a807c2cd00f52ec666685e1007a00dc2208cb1176210a44944ff981ca01ea7fbc15f00f53fc62908b4e9fd30b147a5c61f056913263798f4a8983130433784c89fcb3efc28585e7096212bc125824700593f8e1d08399097d3f5617082df1fb53f1637a86291fe13f0e37a86c10c421c827dac6f106ce40127d6c6bb1f590a3e3798fb4840b08141478a791f86403c55b4fc38bfa1e327dbd02b0e411f3641487cc99bb12a4282483b8fe61f0a401c15f046e03c403d47a38f521e8a331c79b0bd3205c4014205840a2ae43318a79051f17f42fc89c3068a2ada102c20514f21cac19f8ab6840b33741028ab7154a20ec2e88cdd156e1bac1028aa51ff217a42e5828f152a103454d84a31f6e3ecc27a428f8a660a3a7a1c3c9197d33763318ab90e56403a102c663157214c410247418ab23f0a331c6630fbe1d0441f8cdc8cc7198c66ecaab156e3fe454d83631edd198e7ea8a8919ba198c2e88aab156e3fe437c8fc91e862a9266ecaab156e3fe40b08fc519b93f76358860d0e153f165558ab71f8a3f562fd86629fa3038c0604fbf8bba1a042854fad825a0c227cdc3c90afd33767fb880ba0063f52331ccdd02c2198c51a824f0dda3fe437c88c7118605a40b8816d154a3f4c40590149e8f19c416f84bf1e8b0ec40164cdd95562adc3318a35049e1c2437682051ff21be446388c3066a0cdc1a7868305be0b8453390050f162a947e48a891fb6179c315853695571be42fc8f4a9017101c2068f9b0bcd1d2637c8f468e0f08dc192466399ba3fdc30a86ed0df2198c55b87070e82202c7e8470786c218543768ff90e0d1c4624884768cc7198c66e816106c218547fc86ed20061c42331c6630e922adc41dc50f151218243c647498cc60d8430a86ed1ff23d1440587410e0f20fc38846638df23f8c7fc836119ba143c5448fad1186231c0b4816d1fa61c1c0b086150dda1be4388883b107e1d243a087f50fbe202c33180ad138609042f98aab080e10347df85e695573fa427e46638a1e2a247fc8443088e101c1d383bd09fa2aac32e86631fca17ac0e7856c9f5b185437690311f5a1f02383ccdd040a231c46185d30bca094c12a8707156e143c5448ffd02d200b41d88445087a05ec29c84c08e0f174c3834cdd9fba337455b4fdd84fa1c2437c834b1fb940c623f848f152a103405b8456a04f103c21e4fff87fe01ea7eec9c304920dfc19a4cdd9ff20d8430a86ed0e2220fc3a0880b19ba2a9437c8fd19e963d162f486050c0e)) (q (ReplayFast.packedGroup 6 0x1a342cb86c8a17f092419b50bd846e0c6a85dc40d09461ffc4028fdf10761f4427e8459033e136285cc2b5056e093410750b7843a19ea85ac24f066142ce04680c69ed33da476c50b18bb21412857c2270436204a856c4a9077a12fa855c6a11ee142a6247840f2037180480d50a7811a3f42852c08d0181428e247840f08e5428635e871ea13f18a439250998be21c027cdc6011f3517fe2ff828ea12f1a2c82cc5f10a1e40547d98700a063039406246058c0a0a3a80ac4a30a1e401620584f49fcb189c299871e9f8335ac0ca8d489f7b103427a4fb7820604c27cdc6a1077a3dc27bcc24306553a060c98e809ecf038c0624f4989ca155223ac5d908e93d1e78186c51e6d30561cc83d88e771cec39f483d85c23d1a41ac047213120be0179014905b1bdc7f248298092425a413c5591f8115ce2ad85728f1315643c4482181b640c240fc6b71f35206637a8fb6902f1bc47b3481586ce3de2409c5591e911d3e2ac874e9023013482c480f846e305227bc6ed09ed20360a8831a8267012c09948098c123ef23fec6ed2009159e2ab85668aff15642bf41d5806607520ebc03303ad074e01981d2875700d41d543a9806a0ea21d6c03507590276017809c813f00bc04f4099805e026204dc02f0135028601780a0825f010c09741118062044205cc041017107fe02281fe83fb01140fe4115806204521d7c035075d08060228200822700c4089410f8062043a1e6c04707990f3e02383ce8797011c1e543d1808e0f42387c6ed0e1d16062ac85808fef20d43fb4765907a1d923f9c83d0ff91f2e41e87ca8f2b20f43ca4775907a1dd23d8c8150f611df640a877c8ebb20543ae47c9902a20223dbc8150f911cf6410873c8f5f20843d7478390421e0a3b5c8210ed51ea641087b68f3b1ea43ce47798f521de207ec7f301f91f463f987d08eef1fcc3bb47f9902e203a3f8c829104d1e4e41487928fdf20a43fc47a58f4a1fba3d9c7a50f651f6e3d287da8f771e943dd47918fe21e423c2c7f10f091dfe3f8877e8fd320bc3f447ad905e1eb239dc82d0e751e0641687808ccf207c33347659032199a2e4c8130b911d5640885c88ea720342e440fd8eca03f202fc75500bd1d363a9805e8e971d3402f473f8e96017a008c73f00211cf639e8010a13b073c2b647df907e20d43ef84fca0131bb4804432b8de20caa380c6eb0e011c4e376871289f31bbc27c44fd8dde13f227ac6ef09e913ee37784fa8ad3155c2b4456b8aae15aa2b6c5570ad9423e027908ea11701248454fbb80963eea83bc6f520ed333637a8ccc9fa301247e84cc18aba3302840c491210141ee2fd907aa027182480950718bf641c22ebc6f30bad3d5e37c8f569fd309147f450078dea401a814c6f5205140be314902ea01b1bcc8064fef8ab63fba7d4c04f1f51400602590009f9f184c7e74fa78df23e9a7cfc2291f3d082e026820a841b0134106420f809a083a109c04d04250f6602783d887bb013c1ee43d7809e0f5a1eac04f07a90f6e02783da9e7f013c79f47238dea1c8a390c6f50e411c9637a87248e3f1bd438f47278dea1c9a108c04d042107ae01d81ea8a131bdc28445078dee141a19cc6f90671143637b850c8a0b1bdc282450b8dee142a66ec6f719b91c163798704839b15840e643a58abe0e92061c0490185031e02480c68b2715742c94137809604da09ac04b0269031602480c4817f012405f40c180920302057c037015d04c602581308aeb156c2ba45778ab615da2c8c55d0b21163e2ae858e8b1b15742c641e9807607a20f8c03b03e107b601d81ec83df00ec0f743bf807a0efa198c6f906610cce37c8332866b1be419a43378df20cda2bcc55b0af11c0e3798702a123012484850838dd6420a7a0c6f71e8141fe01d907e8cd717dc335505d8bfa41727dfc6f71f7d3fb60268fec9a0b097c12d8d048e771cec008509b89ca1b9a84cc3e10ce5425e05f808f212b02442f340978bbe177404b8fd2a12706240c18087015d3d2630685808f871bb430984570e263d243e1509181ca1174845508f873e0f5a846c66d0cea1b7a845c09101814226024804d0565421e296852b169d421634c85ad0dbd420e37786ed17013da678183931d2115ce34c8f690ae52406124817904ed1ba634d89008dcf1b9c33486e889db1554275c4eb09d9420630e840f08f141fe032801d03d941f66c78f0b089e3c1a717ce2f1bb6067c6b2507b8c3a124432950798ab2184435c81fb0b0141de35e8ccca0eb1af47e25073807200f427284c0a0e300dc01e8499088d41be18582f0a0db1874249847aa0d700e401b8180a0d318742498652a0cf186432744f78946147427b47c1902e1f02832c51d0e15418e36e84c099a700dc01d8cd2a0c31a14263505f807200f4260505d806e00ec162824504e9416e169830d060541362ed86528f13184435c81fb0f120a4a825c21718dd4106826805ea02b017c82680a099a7092413c406980d201b41674ccd8c361c82660c6190b1d31de30e84930c99317e25484c6988f139436f466b8ab61a642d685728baf175c33e866b188d1fee40b87fa988f00e401e890189ca13123eac6f50df20a7c1be474f8c1a15fa33dc8210e9e017a339c48b0bc3405402f45d798be19ac33990410cf616dc2eb904b0ca624042f08c77188e1f5436e838f1935) (ReplayFast.packedGroup 6 0x365c03c807507b200a40984053808a35d40238d9700a6489c0a881531f1a36246ce85870d8a369a029c2e3000a014c9138123245634cc91287d2a44f48a435280451aea011c6cb8bdb17ae489a915c05300ae054c2708d9ca45304940238d9707ee0fcc03b86a5098a12b4098497d8d8a15944be48b985d2159445c5227826200a4083858b07b148963b481109f1b01dc03a8f8ca44708b41075221838a07a290fc2df04a60cc286ac59321aa163290ec579046a3dc290dc60904f1110607480f10881486607090caa3d3190c31b85e6a26f128c27e47fd86ba1ff41889137108143368f488228caf17ac2cb90cc8cab195c2e58654a42f17ec24c864c903f156440f4fb39f6613ea90ac7011f663ef2909c15102694196359906489ff13fc3c551b7848e092c8db4f5f8d423d7a908c35d1f8d1e3e11882ce857f026415f87590f1d16ce36385b30afd483e2d186190c9948368c78fc6a41714cc87752098a621c7a903c23503e1481633b84ab0dbe480e1ff83be8d130f247e7852710861f0422a44d78cbe196432e86890f321f3418284d70616136c3715201877a19aa8ffc5951f3547f60e2820aa3f708ec19150f78d0a478487b83369ecb123c813437186e23d92866c84310821fec3f885690d92073c86651f983ce180c13951f78fee20928fac125098d47ce16e811905e947c613d827703b6092c01651ef8952448a8f6c12505e147ae0568186a3d33d3c385509d874e42728f3c1711e8144fe301913ea3cb16dc839807a83a70ba40e946d582a21b543698131020f041c0828686a3af475c39f51e381ee0442223c5cb0bb2110221fc4470ba210fa8f0c2df04a60cda8efc3df072e043c8e583a8a3bb15f40ff51db83ba476630185748f77036c3e38485089246ca3c3c151045a0c821e8c57d03fe0f443dd8786a3af1e040fe827d017d15be2b78437077d47562e985e5088518be31d862f0bcd470e1ff85fb2385474e2fb85b888f70e5c1d4447588ea11ea3c8c0470086383a3a6c74d0f220afa3d9c7b30ebd003e00781fca3a30fe41ed51cf8cd219dc26151cd8b96176422151cb8f661dba8e4c1472375471e0818fbaa38b17442f28272896f12cc25b8686a38715bc1df51a581be4692084c1090d0d470607b810ea37f126424f83bf003e3ffa8dec6dd064145c68b8810ea37703e4087477b8f021dea8dcc7590ec546de16e802ca36b01fc05c51b3810a037c06051b1846207b28bdcff322f546be3528125235b0bd417c91a9846607aa7ffc03d1ffd1bce37c89b70df21bcc8d491ab94f60cf44e251a98df21bcc8d3c347067627a28d2c085015d468e20790eca343147427a519f8d1a1aa4364882b10461fec7a78567091316ec7e344838eca208a02dc48300b612228cec3ed1991466e10b85e0a333055c17c5197a32e289419f89e6a32f0d2c19e8b26a32b1ac43868fd70e9d464e03b8322982b0fcc60a51918d621c34860918f8fe221028c6c1c303a5462e13481eaa3130a7c07182ce936f0d2c19f8349136d440e19b91030665461e35d835b025a06d48c2c44f09b1460e10782b2a303053c09a517f81c203128bec1110ed21dca8bdc6230bcd45e630a8712a2ef067c6ae516786b6459a8bac375049e3f1433c8338a2e70ccc19a86790bb61c828b8c75d0ed945be1278338a2db0aec1ca516b8d521c3a8b4c161066d459e09686bb22c9449e1ba9126813b339404e5165861a458e169830485230d7c1208290a2c30924198515f825a0c128aec6a92281456e18582f4a2b308fc19b515786e21ff28aac2d31039454e2e3832aa29f0dcc8a751518aae20728a7c6152021205e355881c86d30da41218816a29b091413b4c478d7a311a8a5c62906ea1c9a8a4c1e705f1441616c91052271451e0928f9ca28b103430b8458a2870c4436547479fe6179a333c79d0ccd172605b8409052a1d1c2e451418e023ec43875129825a04d471147238e461c9433c9128a2771a8c7b84789816e1e227bfc2d30d2644ea7acc6131efd202e7ac880aa27f079c2ba513d83f641e4331c663060544ee2ac86b9103944e616c8332a26f1fc43654291816e185c1485135826e40040828332a267179413b5131825a1aec819512f881a02dc30b8456a25b054c09a512b845a0842894c5db0661449e314824f103144960b8837aa2471a9409284c2a243130c260911f8d420efa88ecfb309f1446e0ad8322a2330ec425f511785b20bd288ac52d06c64022889ce190326366a888c14f0261443e0f386030af144360b8878aa217104c87651098c56179a883c2d90d0d441619b9103849e0dfa2f0c5e1090d13d6354868b09e9440609090c8a1ff17ac3488700a1fb023c06350fb84923e9a87cc25321ef09547fe50f5824a1302879c1db04e543c62098cdca1df1b04310871ea1db1824056844289eb3d6427a85bd0b7e1c047d8870aa1d705dc26150e986c61c3a873c7a90f8d439605b8d90a15b104c30083bd215a14e421e50e389b61b1a870c4a9097d437e1cc83d4a1bb062c26b4f45824a0b6c7a284c6a1b702dc6c450d98382155286bc18b1c114356117820aa1a70efc25f50d19fbe13d23f9c3a90f66017a2d9c7f3104515ce2d98572877318041dc8f70a19f206c41f50cd86160bca865c08d017d432607f8130a18f040c862c1510261430e23f8454a183))) (q (q (ReplayFast.packedGroup 6 0x165c83c52ff848a17f42f352fd87f20f528d1c48f234546c6304921b236209da97dc6e70a8e1952824c49d20914bc618786af0d91461e29491868b93185c2e451e58b6a47928bdc55d22f520f6342883ca4f71bb4978520587be49ea3fec6a90ff912ce2599204a37f0ff48df50bb8a4642ea96dc3f125b51a263098688a1ab188486a52a987e24aa2969c14525a54b3e1fd92cea08b012c822527187d649c2925c2172495333e2fe8ccea5f3050c087447b87c611ea97bc14123c5477610e91dc83a7087c0e950c18d564302623c72f188d12f611a84bca5eb119481852dd846a4b722b7c4030add11861fc8460a37b08ec8de527787fe49da8c6c2172319494e2e69252903f183c40f520f8bee483a8dac0cb2369462e118918aa15f1ac48574f598a5a3d62409c6b110251d3e358874e902308ac40852e581be4b92979c737201947f611491fc80a70104029523581be48d2887c6a3221d437e1f990de8baf173c2eb4fa987e63ea27cfc03b1f3d435636090d4a5e315647a9870ca5df064c0cb8d84a5970b749654fe19fb63f547f052ed86221b228a6c2c5229944be291912ea58f1af496343b98b5e0ee2975cf770e253fde11b8ff6a5d30efc01280aea5cf08c40f452a190361e5c18145778d4215da22fc3f508be0f6a25ec3ff254112d625a84bd0d0d4b9604291b30c5602fa89dc043028219ea3d9c1e9227607aa02ec6990ae9016602e805901421ecc1d552e384a20aac84a52e181ca119485252df8c3a19442e88478a5bb15c40f652db844e4b660a6867aa5af17f432852a9829a4aa2003c0350f5e19ec00383a8a5ab038c86552d385d204523f6c75d0fd94b462e585db04e54b3e01e80eb087201ec966c01f077d4ace07592b29efb08e47be52b5812a024c2f345858d424ad2230c58508c20f5a965c2db00594b2630e840f0bf6179a0b9c173005941160a79044a58f1cb481451078df2441a962d0bf1f2e4b0e0b681691fa54b0693592bf81c620a25abc66f0cee1b8a5a8c3f507ad0ade15b8b510a462d9a15bc5290a3e2d5a157c2b70bb60aba6cdcd9b09a236521b8c52b06e14af60ee81cca57703848524371a2ae0dc43bb8844902b090c40a52b98c32163295bc3c90b2e209a8e0c13b23814ad62fb8574a56710e405752b181ea043a1e8c0c1017e112413e83d08213042c08452af885a4ab603f92ac9ebf18047af52ad8196026a133c2670bcd0f2e22683ca83fb070c0fe52ab87ee01ea954c6c509c14a9e1fa846307a94a9623691b2a4df039493752a388ca0394060526f88c6030213dc40524dd09c613885d304f549be0ae926ea54315c42dc51bd82be46f294fc15f06454a761fc83d8a53707a47c681eca53303dc09d876b021d4a5e06b842901354a56040809a87970f841e55293847601ea948c4a90a154a3e2d685f70c9d4a3603c8322a0ef1cb483b528b884e0ea2944c4a90a0d4a1e3138724a50b08ec1925283802a006c03d52818026006403d527f885e026a93ec39b077d49ee02383970fe549e611d85b88113022404585e6800b19ec002810ea4ef15c41df527581b603446ad5221845248823a8c0310ea149ce018814707da1d42938c3970afa0f32912c5fd244949be01b80e700f502761f380d1085201fc04e848688bb117423385e6a4db17dc63b446988d211bc2f3526b85320a8c2f3508f87f2161c847526981f2415e0a3810f20ae1372933c46b2115499610b81c303ad498e11d82330ae9498623690a4a4bf0fcc23690de9efb03c47be525d8fee1ffa92dc38f072231e292cc38f070a322292bc08d1fa5494e2ef9252a483490462682eb17d149560668bcca4a709e49228276a4a3181c927c66d1ee5493621480d7014148fe1c78c94a0970e3c5f44cada47e32b41f38cc8989331248258c5aa4970bac8c6524981be021405f5247807600dc13c52458ab615848d8524381ba033c5e6524185ce0b945f15199863a46641914c4984420874624523f87de0fac653523da31e1c3291dc0d301b62e9a91cc2ef118948de0208bbea46b02140615233a466320410c8c6ea467089410e8c60a4630fdc89f522f80e201bc192522d85062f4a462c55b0ac22312915c0470086301a914c55b0ac208d40f65227846a09d2912c2cd0ca544fe2ae855f07b13eae1fd83be999f0b2c11d864e8b1700e42c54c83992a0e4c640497d85f60ac239fc7810e7d231611981ec917330cc61682e917c11e1e6228c990726320a36accb9199e134460745a1858a193a2c5c101010e3f4a25dc16f02d600b225bc6a3227d014e02180531a9105467d584dc80af172c2e982b480a72f6c5eb8047008a365c6ba81510b0e162c25b80530dbe1b54370405397ae2f6c0228d75008e365c0a8858b096e041c0298fbb1b39014e25d856300a601146ba87871b122f5c5ed80471b2e05442c584b7020e161c6d3857b00ae015436285a10f921f5c91581308977014c0228d750f0e36240238d9702a2161c6d382fb1ade12ec6ce86c505ca231225dc0451aea2f5c5ed80471b2e05442c584b7020e3eea25bc0471b2e01146ba81510b0e369c2c5805317b62f5c338869b0d421e1c17d8d891ade25f46ce84b70976364c45c8d329f1b180c7b84151808a35d40238d9702a2083c0138f8d026125f6350869b12fa1b146c988c5097a0ba46994151808e) (ReplayFast.packedGroup 6 0x448c5b584a122a1132e1cc83be86f31e7c7ef9152868321041a082d70d5e0d9c3cc831122bd0da63508f8c86830de454e883f0f3e21043f887990f260d9c35782d7061e1a3c1a092f1060a0c0c36583f1043a050426e87d90fa61da48e082ed06d207521bcc8410f320d9c35782d706f20c449f2830486f321043cc83670e121abc36182d7064e12a4188833d060a0c0c0f987a306f23dec84393e70a26132c09286a523de4c1c26384e70a7600f42588ee300ca0c8a265c8450eee21043e6831d1dc614ec2a1853f06763b7c7378edd152e2a74265818b23091e8e384832706f61e8c9f345139e2a4f7c28981250fd64a646dc45a18bfa187c2d053df8d864f7a9cfc61d08ed41be30c939e903b1a940928557108621043fd87f1103a128489184c709b60e9c8374489904a208c4198f4f0911438e3508f9b077a165487184bea0df15b436581cf20dd1d1e30e87468613011402183089fcf1a8426384c307763f9a091c6a5097e130c1db8122a7f3130c26384e3077d454e8a984fca6e317c49b853f7874e15b29fac5251f6942b685690f0a7e70efc26353f1954e4fbe7bd8a9684871bc430a82430ff11a7e34f8704a7db1a3c97853eb87fa131a9f4c5fb09324cd620283fd266a485a9f3c12d14194f960968b64a7c708ec32a441ba34a4d2420d84788247048c03d53e18d1a17b42b453df863a0c4477241d5838607529eec3f10cf54f6e2958b649fe33fc47da47e586220c123d1c2450c3e0b1415847a18f46211c3d087e50946147438985bf09f9343676e8ee1085a34329ecc61f05654eee254841927751dfe2fc873720d107563c2877f03fe43040ea500b821a402a9ebc6130a4e1c4a529c61514a54f5612282b2a7a717442ec864e84d7098c13585e694a7184c52953d1846a41229e7c4990ca94f3630c8590902b12642a944158c2a2052052c0a5082a110a1d9c6011fb60ecc01653cb816e14b46c743b3876610f28b1c30f22c54f2612482cea78f187c32653c1a7821c0a9e2c5fd0c9d4d5631086c126a917261b685590b914f0e11b8fa2a74f0dbc9d353c18cde14129ddc36705ae1414285851902c24eec38753bf84664b4466753bd820e04da98fd31f0f9d3ec684c8fb11f9d42e6157822f217117260fd85c8a3f309148fc53bb9eba0caa9dcc22f04214ede309870aa1bb14ac86e536f881a4dba9dac5db04ed3dc62fb8f708913122438053b387660e92286c16f083e14329d8c5fd04ed4ebe0c18189010e05d29d6c0e101814c4e1229312a75717e43948702a7531794285527b8c1a49ea148c2bd05214e9e30a8fc69f231bdc30f8f90a74b187c80f52ff8c3e4bfa9d1c22b059d4e8605582cea73f168c328539d8bf64d4a9cdc2d927293b5616282451da94e6616c8249258a20240ed8fe0a72f008403780ae9aef064c6bb539586ea42d2241c6f105ae1abc2419142a72718842c6539181c220a28a1c6af22854e3e0d68dc0a71b471c9a1538b8932442a9c4c499270f17ec2098442902f156440b53858c3e0dfa9c1c5a3096d4e063b587c6a6ff0dfc8b0537d8aca0eaa9bdd3690135461609686bb230a06da9bcc2d9066d4dde3158478a6eb1aec8af53738d7e16329b8c4090ff14dbe30b87f8a6db01340278592a6d701e4106536999ca12123e8c7c70f5e0eaa3aac6b70ab2103428d83c90fa21d52351c4190a5e14221dcc6a307714d9e2f78566a6cb02b48ea8ed4a6c74b4432853618ab2183c3fc535f8c5611ca688cd11084e343a9aed1a503014cae1bd932aa6b716549764ddf815a3a3c6ef530785b64c1a9acc6210d82163a99cc6272671491e0968dfc8b8b1bc43f087e7103a1e8c2e2832aa1770f2485d881ea437028c0c24e8f837e047c9a04ddf8c12176c8e6921b248e078424a4d699d1e35a40d68ddea60f091c9835339881e4ce29abc175020206229aac1f30b1d4d4e2479351881e110a9a7c02902e9452608481749de71a8c8a44d139de610a4689534d8ba219427c7c5fb1f1d45563579154a69701d403782cea69303a4057534782f609e29a2c237059d3a2e0ed82789ac737640d68d629bb70e6c2104d659aca376c0d68e8aa6874bbc73b8dd1035a356a977d2ef1bfa066c69c5341815a062299fce271cee068c6e8533d831637ca99dc07100de0c8a992d325156e0c34572532586224c9299cc48f08f14cde76281971bd945be1278334887710d421d85e69d870dd48b74e699d860e3c73451b9a37246d275fcebf072239ba99ac5d908794cce11b8322a66306240749092a65f2b9c1ac8a5c9ddb3be46fc84d31dd94cb65bf8b5f0a362dca995c2b11fa20ae2994c02501814c9e21f8443007a3f6a2c1c60f079242ec2c15325862a29a2991c32305ed1f463e884d8a64315e490e81e8a63f17a42c14f6f86c614ac7b7531d86c6149438750d1a0ca128c28e90d1107d4c6e2fe8652a6333ebc3cd50f3848e43ca98bcd892426352298ad0b3018e023c19b53138c3e0b142fe864f04e616540e793118bd61a442b444b1a61e12ec28385090962107c016530f895e1074282530d882602b43048444a5db1abc976511d8816143c88e90fea6174664179530980560e8486a530783b60732982c2d9217d427624c80ad23aa10fc84e8808892b126c24a4fcb8c3a3f2a981c5fd049209ca980c72f0d7a1c82331c1fb0cc6)) (q (ReplayFast.packedGroup 6 0x3a47fd42018e7e0802874c6a921d12c863988b20a30f1cc47f25185893215528bec6b50e25456e421914ea29317f49688652a25f03dc09d917ca253148480450bba63e1362858c17b088540fe35b90ba9fe3058427e4ddf8a3e4052591c60916452c9631e85e69647377c9cc4b218c36482258dc66f0cd214c48589208962717ec8fb4b0981c202fa57fc6130a421c2a27bc51d25d613da34cc4e50d361b8a2b9c6990ae52bc62d686548ae7186c35e8572958b189c2394a7787ee0f62401c3b126191b860bd84c68ae717dc2d6928f210a15cc32688030dc1291e2fe903e93cb4ad48a44907804204c2482c08d02e91dd609084c083b30edc260410b83b24bcc398873916462c9459083630d521dd45898525263a3f24578834b093217ec4f2810b014a43b48d18ff10a76031c57f837d1e7e41f23bac1d90e622c9439c8b210d520d8c9798b231ef62bfc29687752011042e0ec8731164a1ce459086a925e62c8c2778525263a3f24578834b0bf6279405280ad23d605d421f91d5004e042c1de9123236107669798b2303b22c4c8948531164a2c243598f7b15fe1dd47e7481d889e385a3bac77510821fc43758905120e0d241a58a7713ca47bc09286a5104a136c2728b1b16421a4440e86cb05a2456a3bac5f125422bc20eccb0903b22c9489492f3164613bc28c8f6f0a6e3f2457891a3069627920ecd1290a322c2425181d902c214cc57f840d09fa1f9c3bc87e10f9a4bcc5918ac5200204b41ad8e1f230a143c70b849915e107669798b2322524f0441b88310f9a3d3c3ba81d90a822c242518f6f164a14cc57f8b0903722b148c0812d230e385a0ecd129278220c43ee851925e62c8c0ec8af1202a2c220ecd3c1106e1fc49798b2303b204940c08a4709b61394590868b22862b12523c555087213020ecd3c110721f043fd92f3164629dc34981d9069a27920ecd2f316464a8448289070c12468c0568aff0302048408d93df163607641d384b90ada15540e7847f092a44bc523824527c107663048905120e10fc222847f092a17947ed912f03b2291c9f0c2c104e94f7e35083bd087e487424a52a18be617ac4f28b1b093202b495053c1a5e62c8c482890723d62bc428790ff06960d249e051eba3d60d2453b51eb824a0d2c8f589e4a7af126421f5129a7ae2b145849129025a139c71191810aa144a6584912915894a4e2019292a7af4f5c57f852916114f5e7bd8b090a3e2c4a9e8cda50326388a399c3150d1e1b2234bc5f90e661a5a9e0ca7713ca209458d53bf8a3a41629ddc6a90e154e9e3508574a4231ad4908529d88f2105c94e53a58c263f749c9c843257f1f0422c470381c64afc30e80c48d2f1a5c381538387fa00f402480e31fed4df60d18dfaa6570e2c77252f18bf6126432852a1877a10fa8dbc6090492202405683bd03ba3f8422251518d4a0be288bc51f20b1443e09291098d4a445a7dec4910c3a40b276ec24f22112e1e251851b1f792dae2fd8b6a945317f4122861f058a43cc327865304ee09cc201849f0146078403d8ffd09ce448a412c125221e454477983b5236d120e19f84828de303dc3a8448382de0b5c35783510622120c347868d0de2181c55d8edd170d1bc6979816f0de1120e0b7833d0906198e9798a2889070cec1888351104a05bc16b86af0c0e297455d8edd170e198c5c5861909062dd2412c33f1049457e9798aba8ff3102c3fc4825904a05bc979833b15752096188835102de0b5c357915f0d1a4bcc412515f86220d4430f816f05ae1abc9798b75090620965c38edd0de30cf45144483824a0c441a8816f05ae1abc24184a3170247bc26d914310461e548af44838aae0c441a8816f05ae1bc4357881b2542120c41281f309b64bb486085951716473c2c751f985964efa8fbc6f927490fae1f5937c9f1f1bdc7c74fcb89263f2a837c5f720dd42b635090aca3af1acc9eb4c478d36311a7c6c72b1f19454e02291d68caf1a4432b4f458ce23d121e8c21d07a145463018125221e079c13c8ef3076a028c965494b8b2e252c860513d8bf6193a303c60709913fc62fd861f015a0b141228275087e12f496b4fc782861d427dac4db22453e362988f8d0e064f0433485d924113e3629885cb0ba23b7e90486770a093b7625b85950b462e2c89e851314b92dee360939296f3126490b86550c3e4d2a5b5c4990ca5296611a82f094a7126440a854d27d232c22ffc72b0bfd1c16036803b007201ac19182f0868317f497f824520ba0b14844864f0ca64f448e2416fa5e60cfc382816f06824fd419e8a168f470fc40a8470586ce1abc1a08fc70b824eec19f816f06820d9c3578fc70c260cf4500416f867e0d047da851906ce1abc7e386130e1a05bc382868d0d1e4fd45bd8b7927064fc2382c33f06ce1abc1a08fc70c164e9c38687a323461c1459e8b7b14b2091416285fd092609cc8378651039e2de42ca92ed129747dc9f047a3867e0d047f8416f8c26182c2e08709064e4eec529894d12964a2412282c5096217f40b78273038a4caa3cfc2c525ad1c161a093f48a270b148fc43418a260d0439b87048a271a741a0c33f10821e641b386af05ae0d04188833d060a04b435281250d8625844af8a0d0a261a345b581e70c063bcc17886852676498c7f345138fe21abc16b86f125da450c2ca84db096e) (ReplayFast.packedGroup 6 0x4be60869406956b08ec36e8ab4a4a3011410e874aa48b1a0c33682f5248946362a58caea11309848c64f4d86ba28e2644c6950d26287a5e0c0cd01b22f02627cc4f05ca32227a1c5df0b9a503262ec03925f129f60c5818d176d2216024804d05711b6e2ae85610456083a264c0390ac2157c046810100590fe62ae8561045e083a13cc3f90ab6173436d888520fe234c92084c913420d341a182791229221636d8c5d24a2221446889c7067a13b453e4885868e0cec44284ed13d5317662e899f15760cec2768b2a98bb0d2484446db87f21a0c3368f4c87f30fe42ea855b0abe3d0c36d921718ba509403b83bea51b01dc94646db8db61ce418e541580ee01e418d46db87f23d0ca0a86db26e5505601e86810ab6157c99d8c5d282a0c8c03b806302460efa962d2c51965488e9118c38a84b17542e6908d2666193a8ced19d07e20fbc661519da33a3342a11c3e507c633429b9c68122454b16664857d18cd488e617857d188531ce6398ce2a32715742b09222994b32942b28c50a11323441a5833f25893d0e4c883f918bb057c2ea85cd09ca4ccc62e864e98e731cc2be8cbe98bb151432849918d0219b425f46e999c632bc2b28c5c84f3177c34185cd066e05ec13c44ed8bbe1a0c9b943f9a3261b641fc864909da17542ee855d0092013c4c8847712a23d0c4b144ed87f219248c986dd0db213b4076855489db0fe432491930db208ec8f2907302b613b21fcd1930b6a1b6436e855d0ac208ec10785d50d02156c2e6855f0ca62dac834849f077e0fe484486e90aba012c4788991113e07ec4b18c6917fa134463250898ab6157c8c985b50db217545b583bf0d0208ec2e68653093e177c84486e99f461ba28c9c55d0476156c8c985b8a8431014a0e541f8baa173432786530f0e08ec55a541d84724ff2653c55b0ac2495a5d1cba3085a329aa0dd2510d06156c2b091aea8330cec595541786920cfc53e54158baa156c2af8079046e4bc41df54138ab6157411d9412a58b17542ee86830b9a29f446992c5138d504e1ff85b8a8234174442540f972e30c412e8c2c84f309e44438885258550360518278a8170e3c64a8647193150261158feca7ff10349ff4bc397760e3c5e14c6398c615f4646443988720efaa03c6810cda131a807c55b0ac200ec118900f03d54eee340866d09854e96340866d0e0e057c0ab84c2a6e74b0c19b52f982fa05dc04b52b788da3ea27dfc5610abe3efa927c5cd249d4a3e1178fec87f315742af83f89f7f12ec7df5257846207aa3aac4a30ea948b6340866d23ff0ff426151a180124be286ec10324ad42b62cb8ce298df48b46374ab588064ff2557cab9155e165c55a4ff98ba6176c3274e8188023fe2717c6bd0e5e4822709c4a3234137267098dc913b9384e7098f7b13c1384e28f89de9b9314a44ef49038b6a16dc03d44d5a5e6135448844f59b32114c79144d589aa13d448a8731120513d66e48049009e135483688f509b613d429388fa89eb0124027906d11ea383439c890b0d1613d2706cf2f1e52113c6d24dc98092013c26a906d11ea012c23f85451206245429693d1251d240e024804f20da23d4389810b11f60f24413c5291e510a4e30e804f00920a4a311c4090d1113de30993ba89eb1ff446a44d58a32136c29c853d0a7613dc47a84d511fe14c448a88fb09ca242c41386130d66013c026868b0e1621043f886c70b2a13d448185b30c4513d6027804b215a23cc204920f02160f249d28e811c21135627b88f509ea1464272890b09b623ec26a8827a5e6244226ac4a30a1e23cc26a89150e26042c1e4860f256e209c8ff89028e271884360936c89ab1a2c35684a3009e0134309906510821f343f884d50d8e0f242ca8623a79a042a27bc4f50a7614e429788ff0c3a013c024847705261744479828f0a1e244227ac53b0a7a14e428c804f0092136c38988f50a5e14cc47d88ff122a128c27b810b0c464db423b86bf0ba2242c14784f512211c4e29c871311f604b446a4713809e01240258e0d1c26113c6a144f78d6e146400d80190092012c297853302ea23fc48a8e2f0c1a372438984f710821f3486e4dc9832a063c6e453198c3a174422d864c8fdb169c9b945118fda144282dc6b506ba416a955c1710d45432693588288e2313342688e2282b3056486445c1809e4aaa14acfad26320a52149c40f0e2106d6183839303690a3614985c10519426628790988f4314c4258432b8a3a128c3d08379065620fc2e08712a6ef103c9bb54058e1a3f5c40947418d6e1d02a01c4190a6a3372a00c6b10e254ffe29184f8a7fb15742ad85b8a7f7164c2c7839f25f94fd611a81eaa3330bcc1169198a7e31a9417c82f50466446a3a0c60f0e814fa6043802c9eef3ddc88a51a98d4a00ec01c82f682331a948f9811923523dd2991c6a500da00ec01c806b26454f9e3989028a56f183c95b53e19b1237fc0c98e78a7bf1cc4666502d8c3640b29e0c597103d4ea69d484fc8b671ab41e4860f0b654c5e05b812d262d4ea63f38779036d0fe61fc83d6a29b17f48a64413882610f298fc5970e9d4c3658b816f15bd16ce2cb85b2a47b0d7491e92eca5d71874239421f843e4c42950c33f15f54a3e94785450a8e3a42947cf2f0a923a0a8f5c161220947560b893a926f13f2e20c8fca8e7f3ef49ce907b2346)))) (q (q (q (ReplayFast.packedGroup 6 0x2e5c065802f07f600f42ad85610972049461e83e301062fe4268913b0282085426f81ed0d8630b49fe82211885020e08d81210162012c7db809680bf056402f8083017332a461c408382b2156c2af808307f610e41df842301722e9405886810cda08a4603804b19561bc2114d2ad0eb61dac0cf91c1184a05dc5f640b98ab6157c1fd83bf0aba123c7d4408381620564340866d0106056405c80b10bba175423b855b0abe0ffc1df85df0d061584336820d21da32bc5f693f502f2493c6288f87066e47fa05cc0b1041a02e405885d50bba177c341855b0aba08a423b8cbb17da2f7c829842302f202b49278c25066e0a2c1168b5b02160d144fe428b96b227ec1a28afc845b00c41f780d1008216642f08147196a069c29e8cb884531a043369231098502e605886810cda32cc041d231041a130a02fc0b102b214543f480830172017c106c17d195d017e04180b919920f942ee83c10baa02c423b85df0aba017c64e810d0db64b1463382b905162942086c5d50b9a194202fcbef0bba175405884770d0615742b0866d00be2044962810d191e491462982f705d22a4a086c55d128a00f4916880e80bf332402080b118fa490c112805f0226484c604405f999208940188c8f028a017c3ed8ccb0a924aa466140b98d0219b437881550972043405c855b0abe0fec1df8423255a1d5c3b091b504fa10e41e080b1007a083411481770236049404b80650cea19b4192854b0dbd08a62e6855d18f23254a048c6326a6046c4a28c5c841b12e4a1180b90ab6157c1fd83bf08464ab43ab8761236a09f43ac875b019600bc020803d0ac208348228fed024a07b4624874b235a04fc605420d808202c403282150e9646b409f8c0b01fe3172086c0b90ab6157c1fd83bf08464ab43ab8761236a09f43ad876b0eb2032c0178041016215742b08283021a31bc106822d0452085464a8c5b235a4b4c66884b917e50436340866d07ca08943a5810d087200f42ae856121d61d8c025809701fe084c5f24763887200f43b184b90236025c0268c6902822ff2875c1391f6e05dc3b1c55d0ac22f945ee820d045a04fc5f4410d821a1bc62a384c2822704ec37840b9887202e45ca81a70a822eaa05cc6810cda151c87540838782020c06580cf017210e43248b9c8107156c2af83ff077e108c1e080830eb64ab424c80b98ab6157c1ff83bf01624b62041c76b0ab60f0405886810bbe17342b0866d25b602e4004807f01064be421c8b9502ee130c5c88277156a044c9fa9240817302c41e0928f0ab6157c1ff83bf084602e43b187590136126497cc55b0abe0ffc1df92d98baa177423b8ba70bba177c341855b0ac219b48768179249e05f49fa92d8a5b7156c2af83ff077e17542ee85df0d0615843368649195e43b40bc924f02fa11dc8c592d9866e0be45f791ff18a54a3e2ad855f07fe0efc13e928f25b2319c1418c7d047217742e6844301ce43b416752d98ab6157c1ff92a189320efa8d6c3e325b11fa62ad855f18760fec21c83bf172e108c017807f0196026c3ad87570ec202e413e87e9251e30bc141864918611fa63b5804118860f943f48c3d09722f848e08bf9242630cc0a282270cf51fa61f280410d0219b426d92db098630cc91c8c2d044244ec8808bf88a2b1fa428a8c3e8fd314540ac85dd07821754058847f08ee1fa46574c57841e31225f8ca01068627725efc0b1195d1fa62ee85df0d06156c2b0866d02f2493c0be833717e2414c87691ad0ab615840f791ff18ad14562ee83c10baa02c423f847707c205642ef86830ab6158428a87e9195e05e4927817d066e2f7c82990ed235e07bc60c91ff85d646365378a97068a26ea829c6810ab6157c33691ff077d32be2ee855b0b9a157c22183bf00ce48b4655c11b18b91fa660b87e901a22e5c03f842d26f51fa62ee85d5016211fc23b803d0b9a15842af866d17922fe47b987e9129a12ec0d681ab188230d46228ba38e2e14da3f4cbc917f205ec5f085dd0baa02c423f847701a215842af8c45174612ec3f4850f23824e042424ba38bba175405884770ab615740338065009a2e8c4a292230dae16e23f4c94125864a8228ac5dd07821754058847f08ee1454340855f0ab6108c33683bf07fa130c34085dd02c2142c2ef86830b9a19b419b8f730fd22c040b38b548fd3143c57d812506862a4228ac5dd02c20f042ea80b108fe11dc1f080d10bbe1a0c2e6866d090a1f143f483371ee6145419f8ae921da0d2c4ee45158a2a059c5804ca98aba305261bc2fd11bd10e62ad855f07f610e2611ccd5196e134c6064c05998e113c65c46d58daa301426684cf180d301665a84d318152fae0a78fb69793012c08193e8974730ec61e80b10baa1774025804f17f211dc8298c38899311442298cb282b34be45f584c9184605640bb8c3682b32e8c655815903362f225d1c4c9184605645e489910a7a471c61b8193180913264c884c902b22f240d38caa899314ec657415982b2301402492f917d61324611818b174630da0acd2f917d605644c84ba399524be45f585dd0d02177c34185cd02fa05dc28584451846493c19b918d174650bc6578543195613c419f8aeca85f2cf40b38af4a85b012426453e98ac2157c01b93e8a85708ac14e8feca853020406a8098a84f01fc04c5425853e432aa06c42d0141) (ReplayFast.packedGroup 6 0xfcc23b8cb52246113c276828b03a607445f8411d8016056410681ed0452045c04f919d023a142c8c98c488a17056410681ed0a16010400581b90aaa153c3a587590326066428a8c1f17ee1c5c406910506f5145686386810cda302460692af172605ec261450b806602e4091817b18310f4601e85dd0ab6157c87683bf20a6019c08d8f431fa508b6023804518c908a60ac804900be027c3409123282907fe39a941b0649027e0ac820d03da027c0ff420d80f2019402f41ed8d02156c2b0912303d907fe00581b91786467400581ff022e4eec08e838f0082323c6498c95183a3134110817b00661d2c5cf8759255d07fe0a581491921074e2e6866d1ee64632091c033005e2e6208ec18d0015045e06d9254822315742b0874b18924964408925a817300c40198be2813f0564024805f245a50b40ac8049007a002c2b0855f023600b40dc80850309020e63e8393191d017e01e86810ab617342af866d077e130c052811b1fa5002e0ac855d0106002c02f80b90a92027c08883f30a2a08b204fc549013e152c1168125282904462a481110a9608b2088c1110b9a17541fd8650822315840248549013e05f4088855b26e607bc336803d09da17347b9854b045a01e408b9189189e1cc413c89b72071045e02480e102aa05f408893730b9a19b47b9803d1f7e17742b0855f00f20fec1678443023600b405e81310a861cc436a8a81151e09e454c8f6b15390446340912324a502e6005808302b2027c2a5820c813f15249dd405f8106002c2a4815900161664005854b0105002e041805f02b21a043368bbb0016027c323810d017208a4261410d8db2504a05cc1590106017c5dd809f00160ffc340866d01724ff436b84c2817330cc6188223187603745f081450062157c2ad83ff077e012401e85dd0b9a15841178235185e22e40228443010a00b407a81110eda1d1489f8f98813f156c2af800b07fe0efc024803d0bba17342b084b9187a027c61d844307da037c042802d01fe045c08e8bf91ffe48a40a08215047608bc11c8c2d186630bc618803305fa070c06e9152813f1914005c04901720fec072800b021a4f0c25c8c3d0aba1454005942b2446048c6168c430cea156c3368c330dca1b1404f8b8303a20494558410d81721a0433685450985002e1fd8439024630b4340866d281e043400584c2821b10e45cb8c3101aa177c2e6812304ea503c621855d0a2a156c2af83fb077e108c61f80e5185a088401e85dd0d0212e4a16809f182e142c619808102ae026c7ca875b185e488c3c181c303fe284c13e84f125ea310205cc5d50b9a194405c84b9187a30ec6218049007a19d42ae85610abe19b4a158c2f021a035c5cb8085005a03fc5fc81d318661b9436282fd15c6153c95b922283a702e4024855f0ac200f461d810d01ae2e5c042802d01fe2fe425c8c3d024630b4a158c2f0386038c62183ef046e3e8c1f98c3909a20f42086c123285602e46178045097230f46218c3b07de30b4110803303a61d143eb810d255230ca0e9c4b9187a0534619810d824a1ce49d240b9988630ec1f78be101722e5c06b810d03a605140a38c33270630f20e9c123185a50ac61781c3008a310c1108033007a1d2c3b481d32376305a0e9d42b185e038c024808d21ba2fe48a98301284a30d205ccbe10baa173405c8145028e30cc61e93830ca102e6024855f0ac200f4042802d01ea2f8461d8c43024630b40e980dd186250ac61781c3249209f437881110ece1e048ee80b88de32f841758c2c83a7310c0918c2d044230ec1f781d30092157c2b0803d010a00b407a875117c1074e02380b88247310c2ea85cd0246074c37892450ca11bc662181230ab61584a16810d231606120e9cc430246156c2b08233247207ac2ee90ed20a5048e024803d0d02156c2af83fb01ca0efc0e98233118a01ec0af812283a710e45cb81d304ae329c12f8c3083a730cc113855d0a2a30e41f280470ab6157c1fd83bf084610e45cb809f09722f84922814518620354417409f8ab6157c1fd83bf084610e45cb86810cda30f4261942d182e020404f875b207a4aa2041c05f01063112005c4b917c2156c2af83bf08462e5c01e86f10eda1d743be80a1013e03540058c3103a64e0c61946f197c201248e08bf921ba060236dc23b1f4508a621c83fb0c9208a45cb8c3101aa156c2af83bf084612e455a8be118660514050875b0ed604541719229117108a62ad856104ae4fd4a07408382b2020c2a382288a2b118c7d442298972414c2ea85dd0b9a1574221853d182a11cc28a408382b2020c114859987fe08b2041c1590b32020a2f0c5cd0baa1932116c5dd0d02156c2e6855f0cda08b22ccd08d02b21664340855b0b9a15742af866d07f610e41df84c326a615047d491010daa2d245a590ad169916662cc86750baa150438f82790a5a337a2ccc4490bba173404184b920a6110c28ad1b317ad13262ea85cd283a194a041c5dd0d02156c2e6855f0cda020c116c3bf098605f422140838b9a17541ff864c80bf056402f808302b202c4116820d0d0219b4261855d08923ea4264853d1809123e664844f197508b60ac82298ab6157c1fd92a0810715742248fa91872113c61d855b0abe0fec1df842308722e5c956875b0ed61a04336808317c2130c0c091c1238e2fe2041d03d0872)) (q (ReplayFast.packedGroup 6 0x119402f80b9032230aa05cc5610016156c8c5808508921194231805f01920644a1580050cea17542ef86830aba306c60c8c2524e2070c04b857d0f721c9c19c8c1f02161e1413c836b23b9025e14f80be80bf002c0648c29031e02fc14f8c9e80170a2c5e08049006e02147e98005074e1a04336811b098d0016005815900be12e4002843901720a2c086814320a6108c07c8769013e043c8e0809701ea43145c940f9801604340a1815900be001421c80b905160be40918595006207fc8c9923301f21d2c1f28545197d07fe002805f001606e405c85450f0d025e05c800b012e2e72091c00b000a02e40dc812303fe19143c341ff8246002c05c8c828247017c0028ab50a8a338a04fc7590ed2048a002c0b902b2017c25c90530bba173422183d103fe14540028cc91902027c1118c94800b145405c849b000a089c1128c78893714541f7849a800b14542ea85cd0172056402f84b920a61774221800b037215743c38005008e010429d8c1508e646cc5e54005821a056402f83d1001612e482981430846001428545158b9a07fc1e8815900be12e482985dd0886145436b86d5013f166402383e1013d1b5e05c855d0ac208541079232813f002c0868143013e044c6158bc918251b5628a805f02be17340ff83d102b212e482985dd0886002c086814308460ff401e80ab1f2a07b4002459982b2017c1fe913f1975001601883ef091a1f1c3b580048a2b017c0af85cd017207fc0ac84b920a6177422183fd007a157463e8cc9044a02ac7ca8c67008a142c1f28c151965142e005815900be12e41e885cd20a61774221810d0286027c0898c27179230220ffc05f02b207fc36e941283ff0f44005810d028600c405c815900be0ff42ea855b0b9a157432986d7097a16e40328215045e07fc7d4822d0a161dac33d851507c2323c9698c528a2b043462892d31919142e1e8800b0172056402f84b920a6108c3e3849b091a0f8463d83931919126e00580b901050f4605c800b01b6036463e41ff801602e40ac805f0972414c211844903fe1f1c02d808283ff17340ac805f0972414c2ee8443001604340a1803d0baa1dac17c81ff08ed0be6918805e83ff02149588fd2821b05642ae8c1502b2017c25c800b17da07fc05c8be70b9a17541c98be917ea043432841ff801602e40ac805f09722f9c0ff8bf3156a0e4c5f441ff82b2017c25c905305f22fa424d81fe85f302e40ac805f09722f9c1c9800a83ff0f9405c815900be12e45f3822508722e44005804701b2414c21181b9007a057c0ff8bb300923a041198be304ba20bc0c0813d21ba2f720ffc15900be12e41fe815f007a3e545f2857d172202e45f39053084617542ef855d01624ab414182b30eb622543c1807b23ba08cc0e18be28173056402f85cd0972414c2ee902301d215842ad918b02b210e402f83fd097200f42ea85dd0d0619b417c81ff01724e0c7fb804b009a013c23b83d10a16301c5db8bfb089e0bac456450b8016056402f84b920a6108c8e0876d0ede064c3be87a517a22ef45df924b07f30d2c28b43d180162f340c98c0884530f843a2420d87ca1d1205cc159001610e405c80db022102e60ac805f03fe002c0a185610ab6462c25c9241022a1da43b584390aba4964408811101721654a054111871e323a05cc00b247e056402f84b90172414c21183ef24a204443dd923683ff056402f84b901d20ff4005803d03fe012c7fb904a83ff002c0ac805f09722f74825800b02b2017c25c938303262eca0f6c55b0ac248cc8c58c488273038ca12400980121d42091d1a1013503e68c9822c813f03e43a8407d84763ffa02fc00b02b200f4340855b0abe19b403e83ff077e130c8918121084648a404f843902f602ac106805f27fa3e2c0258049007e013436181ff022e048c6618c55196a2f3c63483e10066113c8cd41239042309c0c58c08813f01f4340855f02b2156c89192290cda130c08d812107fe0efc00585dd0b9a110c09186490516027c63f8c4b02960fe409c821718c104e63248c7f0aba0fe40988c6117fe011460a8c7b07c6047204fc3910015025e1c98b9e80fb1a0433684c30242046c0988159013e0fec34091230ab6157c1df84390bbe158403e8097236207ba04bc00b019a15740ac8c15045207fc91584390246025c5d68ba917262e945cc84d10442054204bc1590872048c00580cd0ab6157c1fd83bf084615742b092ad0eb619ec10a8c5680fb15740ac809f182a1a0433684c30236048489184390016156c2b0807d285a04e492981ee80fb002c0ac84390d0219b4261855d182a08a41e8803d0ab601f409c907f012d01f600580d3005e15740ac83fb182a48ac2ad855f077e108c21c803d0ac20124072802d00f601f410a81ec87a32e3c5c9942d03a50a2e06c80d3173907b60ff81ec8453508c65a83f1197507fe0a5813d181507b63a5875901362e4c0e9c18b172904e6091922b17a62f3c5de8b8f176e2f2c1f8814b0442034c08ec4d102a1027e00581b902b21774340855b0b9a157c336809f0452153c2aa811d02722edc53e819517722f1c0e983bf2162130a0e9c03d0baa177403383f31f7e11dc5d14139841a1a04891880c823b002c0dc855502b208340f6822907a2027c01e85d50bba1a042ad811d0272052c09e81ff19863154605804b00be) (ReplayFast.packedGroup 6 0xb8416f82490e8d1e0e3a08fd723ad1d9613e903106e51d8e2ab869505a6206a3b0c79d060d13b634086770cfa19bc9de4445802613b416c86f90d4a0494222910f0642130c34386d304664a7a3adcfc1035606646f047558c1e1d52114c0470451027e069809e8233009c08c45b38d1a16ca3abc6af0fc905ce04981728937035c24d47518df23b7239ac5d927f51c9e307903e8e2f147c89847058d4a3e22378c13b23c5025e071809683fb085c0fe46e58d4a441a179c6a505e5014602180508caf1a9432b46d98dd64dc21b9c37327951b5e377936e89671ce497d406b806a4812006c66f0965001e0098405047232c2001c429000e1d6c04d8003001a01aa114c0db0451111600993050d4a04940b68f7503b63ff2053c013077a12b47fe8fdb014e111236ac4a309b245143e087ce8d3b387c6d081931d1919b6488899702de23b231ec0f70276477a240c3c91c1d02ce20484810166115a2efce0f089e38522ccc199032a35122c5c04f00923a0c6b3844f1cfd16262aa817d098105ce009825302e5161e7de907b047212442fd861d081e4e7421e80e9074e00147e691f7059d15e6238846b0bcd0bde35282f68a2b16ac833450b84be50a227dc0132525135e68b8d2f0d8a34a21d6c39707be0eb2265c3e7006a036c0a4874a893710b413080a088df0e5c94544398d36130a1ebc7f10f321abc18793ed060616549aa42ff802619fc7ea901e85eb0bd473e83871cf10bd61c9932a844b1ce49e741d19ce6356c2278e7080bb17dc2d6805c8227004c09286a505ea47cc3428f4480db16a4326406b806a10a41f387f28027089400940698d7a1cbc7f24013802601a445292f3067e232a034c01325e6232c1a5811310b500ee25184fa80270d24979801307ae260a009d07325e6265418a806d00d60c9417f92f30026226c01d8113110100ee009803b04ae0af40e880691d290fd668582611d2d0cae74a82611a0d0c863528f7485ff0cec486425d8c321fb2112d0730e09044e2fe8cd2807b0b4c1e840398d7e169c00a40378086044a00bc6bf0b4e1b7a009d0730025005634d84e50e721b7a009c0390026005c1fa86a125e6260c0e886a5002a01ac01d803d00da0c8412e80371d3a10bc74d403780d600dc01d806d0642097468140138026005e1a58038802700e49798013067a2432009c01325e60cac4b8895f0a3a089400b86a911d610e41ae88cb0e1e463c9f64225865600e49798225069625c2112c03d007616542bb92f30026005c35480150dda089428e84a3212e260c2ab868d11d605bc1ae890d0e1e10e442091551195089601c92f3002e257c1128439069a22c201cd2f3002e0054009803920ba22042878e1310cd00e6979905d110221b419586a50692216a00bc01707ae25ea00bc01725e6265200bc0150ac6256421180130d22417443d8017277e25aa00bc039002e12a49fc86a5069a230a0ffc40b0a1e434200ac01520e224c200ac01520e20f5c4944015a0e21a342ab80130d52417c26d81ff10461b2c185905d25e6217c49b834d002a22a20ffc91f00261bb47a787cb1f9e24647bd892303fe128c819870f0eca0bfc46b443985b24c8a1fac6a50d3a232a112c01311ee05bc46e401380260894979899e844b004c1fa88d120e608921fac013069a50421ebc03b007a1a842fb857887a3155c821432b807200f462f42f9834e067c6ee42bf9ace068c69b4013857e004c9f34015807200f435290612351004e00a8039007a130429e82f9002614c40ba906a85f300e401e84c1057e3f1429d914a857f00e401e82ab8cd219dc26342a59c5245dc6e9428b89ae1f820eac21703a9097647588cb061e2652112c99911de4c8c24182d9122507fe48f851d1245074e02680490bca176415c40bb8a5614b449f40558a4a14b44a04051817617ec05d87910bee074c0ff8e15008a37a402a80bb0bee3e7c6f1805119ee10a4430892b04ba15946f7863d1c4107fe0228de900aa02ec2fb8f9f1bc6014467b879107ea190c31d84cb1bde3884705825d0aca21c202ac5fd017501460208d45249201146f481ff1f06378c0208d45053a37bc13e80bb0ba2000c02880551822303c97f85fb234a33dc12e82be83ff01146f480411a8a0a746f780bb0ba21e446088c0f0b0e388497f85fb0bee3e7c8d28de319ee0974438856503a7382c0acc3f3099502ee0208d45008a37a43c88c11181e056407180e503a60a9415580bb0bce423c32841d3808235140ac80e501c601c40228de90f2208442c485870ca105663c880451bd230440208d4502b2074c607846f1051074e06180250046023c0488fa126d60f5a0acc0411a8a01146f487911822303c15292e308d20302091c36306aa293208bc5dd0b9a1112086c005074e264202fc005074e501a005c0d3019a017c91d8b8f00162e4c0e992e1032e2eaa005c0d300be002c91d8649175a03345c7942b173604345d2857d0246012486e8116824700142ad855d007625dc2b28b98822f034c02f8b9500be034c00580cd171e48ec08b818f1741045e14f92f503222eaa02fc0db00be002c08b80c902460e1464e4123810a025a02fc0cd00be002c3258bd6821b118c05c405f80be19b400283a70092162c34084c681f31ad416b832a80bf0214005805f1fa102e62ae855f16a1017e042800b0c92))) (q (q (ReplayFast.packedGroup 6 0x461c4fd428b94420a2c50f8449036a281a145c6c10e56482c8778fc313f614641a7840d140e128c4e9812d0d760a2c4d680b727521b540b081670782278c8f090d485171aec09684a305163f1450e89e30622059c16b830506f21e5a0dac9fb0b8a26b405b8617081a148c39787e30fc21f9c7d787c10f321de422c83c10792286c36086210b2607cc4e9836d025a1aec0da828c8e5f128c4fd840d0a4613f40b389e302c217144d680b70df6274c09686bb0daa0f041e48a1b21aa008c0138253018e04dc9bc8bb5138232243f745c5894627ec206852305162874356868b0b8a13f40b0816713c64e6c76189c1063a274c170830d0fde04b409b8c008b8b0a2c50e868b13a61f843f887cd0516287435684a30a4604b426c83c10792286c9ad8b7a851718a4251840d0a461af439793011f8a0d3c4f189d302ce0b5c09686bb09fa0a2c2e248c1940e28843988069143a14cc35d86270946482c3928a1b069e18440fd851f025a0c4485d830707821e5c8518fdf13e240549798a1e916b04b48b247ef86b60b4c37784a3025a206c3cb91648ad31a343f787f10ad21b240e7830b05e522be05b8b5e91470c3c35786ca913314bc2584879846a08ec17b486ba6da262a42bc0a3030d214e9f584c28e53091c95e45f98bf2186c394864c90a31a84261484f81ae4a52424c33723c21a0c1708746843f089c10f47ff86d645e23fcc23105e51fde30694008feb4204924939c8f3b102c84c850f1f65022604480ae8ec713943fb46e7a60a092416c8ef30c06079c9a3466b8dde1fe22b5c411074910c601780351a3e343c3628d1c844b16b4326405d8ad61d8c3ff885500ba10c42778033044a16542da85b70dce1ac43ce8aff108619ac3fd9311124d1e7639c843109de19ac4268917092613944028555037e01ea373c43109de19ac49d8069122e1c9c48e466b8e7213944028033230a06fc03d885105261e74427422590aa017401987390dce12642fd8225242e19ac7de85d90c3e473421e90ed01563ea49d187bf9d523a8c2be8e928dcf10c449385eb11961fd47a78c471276247430690648cd71ce424c8225242e4734118861f04d24e8202ec43109ca480442687390cd601742d69085100a1b9c1dd91cf04663e8a3dec69b09ca1cbc35e86e2886317c421887bf0fde232c3de87dd0a1e0d2439c8853170e405428c851d1091214e272873912aa201433585ad210a0eec37391cf10a222bc18b8fa290934b1c4a78875130d20ee119831a900b127c86c47ff8ad61ffc429833f11fa0d2445a8445069621aa3ffc7630ad613948f7833f0692212443688a28ec715ac3b1834b10f11d8e2b58857067e0d244848445118115ae979899309ca15aa2dec49f059a19522b5c99310aa15ac4ae88e90e7221d44c08f7b12de128c034899d0d621bb42de8843107e23443b1859511921fde00a870d8cee448a2dec069133a0d74386456b90aa25242b5895d11d21ce43fb8981006a311c00a899d0cee1e1c2de8899108616843fd887f1eb6448c46447f78792183c7cd8c47126a267420485270f0e16f444c88430f82115423f87390bee4f1a2dec35d23ad15ae42a89490c1e00d400280330b2a16b44c0895d079214a440f87270ffe20144b787f7107615ac2de85ed0bde116449a887f016e3e4444c48d1806600d43fd85e90ad641e42f685ef113224d443f861f058a1ce45b548bd903e3f5c7e748758b5a49b23c3c36f0f0d10c601780350816143c218485590aa4bcc4c6485590ea215419f810b0692111445e48cb806600d4348856c90eb0d2c43a48c586920cfc53648c381aa086482094289173492c175877d0eda1bc2009c01325851e8600987a08b83004c2e048b180262c8a454c013236d22960098a52904b004c412489b802628a2440c0131fcd1d1e00987468767004c1d9487b80264e62438c0132661125600984948963004c258486d80264432433c013209121860098fe090bf004c965485b80263fda25dc013097520f60098f7c905b004c8f84821802643e2408c01321ed13fe00984fe901f004c8bd480d80263d123f9c01321251fb60098fd88fd3004c40744f3802613ca3f2c01310591eee009883c8f17004c3c547b980263fca3c4c0131fb51cb60098ffc8b4f004c7c5402d802600b203dc01300f515ce0a0811c89d705dc27580e701da03bc07087850ae60dfc1bd914d065e0c841598f9f20de3e0a2b9c78509d603b407780e100c201c4039872d0caa489432985a70ba615cc190870506ee0b6c8c1457380261e1439686530bf619542b993f500560b6c1df90631f3913ae352878909d61cb496386bd0a7a1b7a275c0130f0a1e24352837f06f60c84884823302f2453439c87b90dbe151c275864d003a17dc0f547b98da6473a3c4c0130d4a1e24481831902ba3e74884867906f61cb437147898f0a16b400e8019003605e439c87b927ea45343c447b986421c141bd81750cf248223c4c739003a1a5c2d685a70b6e16d42ca834f02c20ddc1bf832102e24b1c35e8fe5039e4fd428c85fd12020aec3c88789111a236c4a1894520f2497498847898f72255c46f8789111d1ee6031879d11ca25a444a812d081a128c05b93a88f3b207c39387ff12ca1fdc988479192e625844a68727131d1e1e0fd87828f0b186c9c24095812a108233fc0130cfe) (ReplayFast.packedGroup 6 0x148428e8b4c96a72d4c2938b628b4b05642d28c14956b3444216842f1dcd0ac62e585d30561078e0f18ab481e703cc5bd42c185860b0403d4b9781a2032c6924b95a3fa084c16d82f2883f107c9484b9381ca432a5c1cb931706062c0c88e22972738cc6f081a31d2122d60cd81971a9113d645a84f51c192e4606880dd1af11b7636e89c0845708ac6b449359bc224d47484b8f81aa035c7684a0786ee1c924c3ca071d71033e0678986970737340cb8e5896f7489c03d4b5fa6762702069cdf1032a3b2a066c0cd01a633ba503c2fd1c210a561b682949327264c74242a5a2020a920a2c13b028a37fa067c0d9019d0c0618082fd1dc9253e5038b5f031a253a5afcd53031634fa38ec71d0bcd2d6e6cc8e53033e385a5acc29f1ecd27064ae89c096a32d447198de1034239f25a8cb511c9e06546e64b51831e435a5a4c46b21912c8e0c68d90932b26545918d5703263732591c18d03163522503cdd71ac2067c716495992b23b42494ca071c7908ae494822b1a8d021e04380ae887b17342ee843c8ec33e743b082f090bf217c7ce4ae399f60e3467e422b832e368a035c14900d5072e11581ca95a712a498790f127e509b6132826d0bcd1b3e2e891328d9b172c9da43f787ee0f6a32cc30d15a50e2636686590d9d0e1e1c48387072639ea1c4cec9071239aa495d28312552ad635091d8952718a4159426f869226e2133c26f04cd29f6016872d074926664cc8a7c951f01140218dce933303644cc4a7d9332037406a8cfe91af00949a743d988ea0fdc1ec42a591ae0a92529c67120c1294625684a9275d28760cd8d348c4f0e3c1c88ec087b3189c23c8475082e0f62468c04314390a9615288d11a9606ac6df4a29831606540cb8e4c944337f40c88dc0943f02a403d45178f4a145a50ec047008a379a50dc04d045601ea509c38f25dd28466bd81951a71281e736818b1be11d6e3ad8d911cfa064c70449fd81ae032c6cc499181b626424fdc38f1a0d27c669394271b310266926809900fe364a4f1d281015d274e31489e491af234446b8199032a34d24e0ce6d071e3b1a4d6c4c710a64b3403d499f933e3cc41f28f22933f0fbc1f08f2a933b08c411b82f09333266406980db1a11266667d80d71ccd261e4c38d59019633ea4cace331ad6067c6f049939b32064c70b4991819a36624c6c231046e0bda4a4c1251292451a491c3fb1245261e06980cd19d1260e0df81c100f526067638e6d07123b2a4bdcd791cda064c6f8497783463b62491c0eb124525c60af91fa92df018c191496b86f60bd2312c62526d9257e6ff8e45033e36224aec391071a39e24accef707263a124aac251212a0aca1f9c04f07e601ea4a7c1931b8d252611991509277097c050493789a2415a493c04d124d033e06780d519cd24d60d68d6a926303dc09743d5a1be0f541d0c3a1098d24ae94081748ae7010c2b949298336064c710492790be00b40e2915092474a04959491f9de60efa106c0470419247607b84cf20ad24663429146922f0aa48fe491389da44b4891490d8bf63d92484c2fd11c90d4658c835115c1240e73b838d1cd523f6134934891ef3ac410c8ec691df0b9c1758e9891d7472c1d648e9853a2376115820a86270c4c18281410d95235e6e18e290326353a468c8d1034a063c0d08d3691a30a940c6818b1a75083e15f820f031606446a248cb854e43f215fc8cb041e0afa465cd4b1b7e06b471848c19182232c69584271a41232e214842d1e41230678f8d27085e3cb245ace0d08a211346cb488599de113c691400387ce000a1facd0507e921ce34592ec852b07ec29483c9052913ee299928681f3059c07c40ef82b603bc27d479b848a156c30185e685ff1a0c17f45c78bca176c2988ede852b02dc30b8fad052a1e6c2e392be8003109c1f380d7090a1f1c3e287af0eb2000493f44778ce21a1425f42f98bba175423b420f831a0be20e5c1cb041d13861f684e0900f3bf42168ef48fc30134117807a8f9f07240f7478b835e37323a0c5d30b96221202ac055056d17166e581931aa90a2e55e82d314d906d615390910bcd004e3c58a110e82287c009880713e1004e503878b14220a2c3e789e30b8a0cbc0b086f9069e06d451088730d661474251870f107e3f7c27e8013081a4b244fd478b8f9e278c0b885c5836a28843c58a110f9e278c145834f0a4a1f84420879913a6441435a85c513811f860da87e11441201e0da8a210a4a3f243f0d15713a51e2e3e789e310e61e2a3e7c327051606d41bd47638d521cca20fc41d083e00b23b0c2db03d50a2e4e98741143e0a2c1a489c08e83274c0da8a211556278c0b7869714390a2e14581b51442278c0b78a1d10e617e639c84e50ec6201489191e506322d5a2e2c8b5140d06d639881b485170b647d38253235d06d62e28a07036a14c450841b593a61aec2e285190e12128c299828b036a27ec50d812d143e103430783c90e4e13642ca87cf0f82430c2fc472f818e0314011807104151cae13e857b03f644ac6ba90b3018e031471b802100de03840988e61031637aa2e2c5c513c6403419f8a1e8b8b274c81789ad0e1217144fd8fe50cee23047b08a108b8b40bc4d683590b8a0c448778a1b03f61aac5038741025a1d8440345c5a58e28721bcc595188d0a3671192131e050a2e51086c10516)) (q (ReplayFast.packedGroup 6 0xe5c6464cc5821a30fe61f800b19a6154c9188cd5000a33141f38cb7072e1134398848b04f21f1c3d4852b0795334e29d8cd899a3109c2464561809a156c2b0918b1771332e19d88ce977300141d3855b0aba1ba45dc4cc3a3160622659c00507be0f9c6594cb589ca0432618c00b1876037461849b7936e469c8d54cb1846a0bca131c1db04c61d1a571c2690f1d27ee4fd8ae2995f15f44ab4bdd80ce01949fe405780ae2f72655c61b192111ee97b91cb08f52c9658c939e88d711ac30e84652582194a318c631164932a62fb85fb23863eac32a4ca78e5a130a47bc6f71f25088e11188f6986b30d40cc818f1aad1c7637c832f0e39327e64f81a1032a389a64fcdd1031e37025ebcbd7193e356c0cf8dd0993f06340c58d38993b1be463286410bcd32563628f3a879b0f841e690e70915324e01180190042092c3a34c918caa474c3294c2589524482607c6550c3216e25f6cbed184a303c73a44c58cd2131263fc05f18fd3206354920d0d951f461f387d10919083610e820c984f49e432a474d87da1d3213acb6b0932186422382748a2b145410544478ba6413213ac6550bfa111c25e82748a2b14541094435886a376a5e5c5af1f3528f6018802f19e128ae26e902b091519665158315147910c66408bcb0cb10846218805c8187084c108802300e2030a5f6c14b184d23be4778daf05ca36ca3e7c7cf03922fb2647c23503d131be1ab8c6e99130fb40a84c838952130a531ca6306222a6a640cbcb152931fe21d84c098fb0c3418a8ad887bb0fdc1ee48a38d1e228a30ac6ed0c2a09047f542258bee08923efc4a30fbd19ae2ac86110cd52b7656e8a6506222a92634c6b318d10f767f183dc888712642fd844295bb0c5456e47d989ca153a0eac1d50fb11e0e30983c90f060a0c22c4c698d6a31a263dc68b15721a4c5c64add954a0c3456e4c7986222af25dfc559177d131633b84c48d8f1a2c3634c6f86c23d32634c6a915b1319e35486b31615029e7af90e303ba029a59bca6902de2ada566cb3702de2b32053c609014d0e7e1cf809487af0b4c1eb4b878c02319a371c6790dc51d0e2068743170d319e1de86a126411f7e20687de98cb093c9e44c4d8c3e1ffe162931a86d71ffc7ae836a920731344814c6384a60b7c0e64c618ba217643264c2fa6324e7a1d0ca77182a0e8260ecc1d185e39ea62fcc491c5206bc6df42238436088c756431b8242049418d4a3986be0d541ad8a3898bb08cc0f4497d98ba316c0d08d448f371e6c122897c8b63048c62d45af8b6216bc03d4c339866356a62ec1a518b5010602380411b2930766178c1c98b7363c726819f1c0d315e26083fb224131567878e1903423952628c3ff0fc1313e150837c989b0e441c78ec4985f30bc5148dcb033a370a625c5d30bb61942624c1a30352374a61ec8fd04d2008c9734c359c6635ac0d28e7c9867389c0d28e6e93f70e444fd4c2f831e062c7034c2d8e5a44640164c2b9b1e381c0c98e7a985304040164c278282309a1cec39d1f55309e0a68dd0984b052409e8df8983f3cd470f84d11e4d307671881a11bb9306e0ac906f1829306633b84be86d70dac7bc4c17895210e2608c0eb010d303e09f8dd8981b05ec2604bbb8be62eea605c68d180930263478c04980f1a2c8ae4203849a080a159c5d30565301635490cd0d912ffe9018fab0ca12ff61aa8aca97f71a6c8704bbd86322ef2337c66f0cee1b7a248d1e50dbd0e0e123802c870312441c183811cc5124675f838d1cc9099624892c9273a176c132931a97f31bdc8124bf781d602225fac35d15852fce6b381ab1bb92f963198be497e317f47fa4b198ba217643294ae195c2120c58c4bef96b240c43294bed8c024c825d3c005085e109c5d344c98baa1734264864c97d3186c98d4be782be1c1a5f2c63f0bcd2f8e7088e250afa37aa5f0cf291e7a15f475e4bdf8bf602944064bdd8c3e42e43274bd79b8235340c98e2697a3101420086508b1b18642d5858c979f2df49868b80979b101420086548407080c1594bcb86220c545304bc9971a2cac2418ae6888f17ec2234bc78092013c23a42c9858e0b2403d4bc385960b3403d4bc18c3a4d342394bbf8dda1ac48678fdc888f111c3294bbd862e01ea5ddc5eb00252ee66398978976f103c93593769767422c93542a385463d9a150c2970542179a4c0cd65130238740c98d9e975b06bc0d88d4897572eac5d681a1034a35225d6cd57035637325d5cd911c12067c7274a1d8f724d7a2e2c5c51abe37540cf8e2a8b8b17146a881931b8917160c6818b1a790afe10782bf0b8a065c50e4935881e422a45ac935116a4f42341cf151c3e06ac6d0467f8d0619fa001c0d700051d9622487648eab1bbc3aa4b9581ae50324b7d12b17290d9e032896e841f058410740f986ce03e2270c14b09c111be1ef846e8b071adc2c14ba98a664ce2498c13b12612e9620893b290eb187485146ab8e7221d21a0c61f0681195e3558656901b1a14406487b8c1221ea430c5e510c12e8e6d08e8d031a395a5d0ce051c96068c7894b9f9aee37b24c0c1970336350a091c35f02450ba66de82e91e050bd617a8980973b18f47664b9b8d46422c28442e985d23a9a5ccc04f005a1cb41cc84c6870f0e1c7628ee3071639da5a9cb5326592dee1d38005055a0a9c21d4b5396a6) (ReplayFast.packedGroup 6 0x12d61248809202608c405686f92682048424a843f076e12e425a82c10a9e155438a937e98470b840b490be9153092405688a92361307630f88670592194a609c95b0e4e25b25fcc49f24492fde963861b0d7a1ce484285390449199e28f87ca8baf1aec333429789ca0a5c6098bf90b6a16dc24c87390aaa15344c1817905263d0429b42978e722fdc35e93df0e72186c5b58c13258e175c5fc85b70a7a05f407480ad059e0a5c63f4c138e721264272918508862c6460986bd27be1ef40ad90bd024a13ac0c34c138e721264272854d270e17ec9a8853695c703a45714bf997f21ce424c8c6108860054272817d239d2fe639c8bf789323d223aac2410ea92fd6314872094b3101403d823b14b12fc66ba82fd1a912f960fd8ebc97bb04b45994bd3892614cc2a94bb99cba35c40c98de4820f041c09b4b3986fe3d5a22bc4570f82456a575c6291c5d2b361bf833495031f2c9798b388f971f2c19f8aea943f4c1437184ab0129200e3e58aeb159a24841a185f915011f2e1a48a8105b22484092910f0bf211144a4911b0abb4cec3f94091a1fa02440634479978617f4124930304ee08d450f4383a286208c3e5871684973d040b5880304960e0a200c4d1099e3bba03fc61d08f1015603f805483db307420081ec856f0adc2ae8525056d2ede352930a8d0f17f43434bb3a696495c99982f2975f17dc2d7864c974f0d2452f49bf86920d2c4df4b7f8b7219325bbc5570d2a0432333c66722cd2cc62fb8b3095070d245414b53869627825a4c35717e92d1e626879f21223fa24f7c5f30be227ba5a0c14926fd2cee28f8523169d2cce3579162812302442f345ed8bda17d40094b31847e179a597cc650da910d629584348abb14b42ae4b2d91ee22d2589d031055a06d2570cb93116929de47b8fb7116923de07290a4800b001447b446b800a11aa38ec0050e39298e0028c928c5f00143174631800a18c2131c00504c528a60029390943b001464e4a1b800a313a132c00504c909b6002826c93cb00145fb49d3800a2f924bec00517f125560028bf091bb00145db42a1800a0a82461c0051691099e0028266909300144e94829800a25520dac0050369022600280888877001421d4579800a15e23a8c0050ea120360028b1284d7001413547ef800a4b02381c0050e051f4600289e4868300141a04747800a1d1a3e7c00523ed1ebe00292b48f5300147c7479f800a4bfa374c00525c512d600284b48dcb001496446e3800a1b9222ec00508b90426002810888d3001423446d5800a47a2083c005020d1ade00288288d0f00147cb45e7800a179a340c0050d0d0f3e1cb83ce8cff174c2ed864c8ceb04dc2f0c135004201bc06045dd835e37422eacb8907922dc22e6cae116fd157e30f879e889b11342af406b8cca01aa2b9c1991be5159605b83c9272515862fe82490171157e5ba851f170115762958b468ab740043ad45158d261a4454244c986b61d5a0fbc1f70b01123e493930688fb3d9c00280e31765113629293da887b10f46b1819b032e350221ed1131d0d07b660e81ed18be28a46e144358a5a2d32200c19d18bd0fae33886e280ab0f9c02a43cd869e30d21e5cc7d14c50ea646e8514862730bc23a42f982c225f213ccbc7143908b633887ce83db064462441498bfa19fa045c08b0869045e3578312822300bc461410d8d761fba05cc6f91091020e28d86d480d71adc85d405f87c615ca005c2dd1019001600285d50b9a002c08640558852035c94b803599ca1232005c5490a8e193465a80050a92151c20284c8800b32d400283a7006a01340278bdd00aa04342a2805f00d6108c08b8c4503da002c91c8bb880d700d402a810d0a7202e40358545000a020c2178baf00aa00d40868545196a2f742e685d5009e158432740b98baa013c2ee804908fa32d45ee804b18262f4c65d904f19b501ae65a8bdd009e0134025855d19ae31ac65b8c23195d015665a803517ba013c0248005074e17542ee86810b9a10f417c864d0e62043461f853b00d61414041842700aa331a041ccb50ab61574499892f0b2e24b2035c049009e0be400283a7087a32d45ee8cc917a6109c247891a806b01ac2ea810d006a151429c84010b9a127c249864f0172139c8078a1b0baa19d438f82790bba1a042828005074e156c2ae8cdf18e61ba481b8b7680d700d465a810d0a8a5084a0f400b8016001465f806b193100d6086855d0abe29dc01a8cc5000a0e9c21e810d196a17542ee855b0b9a15740418c43187630e4213864d0a7611cc620844d16622cbc2cb8b32810700d46628005021a17542e6800b0106154c27384e30e62194480782c9281205245d3842701d2216c08841498bba17542398005074e32b421e855b0aba0524664822d18a505260028cd10f8e1ebc1d48149072e32ea116c565258a2d020a4c2790bba1a042828005074e156c0a48cb9194a40dc59d41498bba1a042828cb5000a0e5c3e883eb18b22d4c22685970799020e01a810d0a76178201accc5000a0e9c21e810d196a17542ee86810b9a50843298c310e6214ec13c8505006a30ec62083e7084e33443e387a9246211cc61c8397089a0f2c28e8b2c806b04342ae855f14ee32d4086840527fa08bc10a855d0ab6508493c8c31198a001401a8cb3045a020c2138cd10f8e1ebc33d83a90292))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9aa04ccd330096352417186f10eda1f240268d7500b235bc0278d970ac615c46d3821d0afa0f942cf4053809635240268d7519de01646b780331ad6013c6cb801d00ca364c1ef839700a60b8c35286f101321db412b825f0f6207ac0008563075610a47b886491b31014e0258d49009a35d402c8d6f00a641fa04cc04f1b2e364c1ef804b1a9204ec67780030de21d9c3b6876f0f6a1d743d887db0132151c6ce84d108f6137c1e7894b0759016613088b880a7364c0258d49027603dc0278d970ac623ac08740338372034c0198d6f019233bc0668189005e41fc2b18065003a07a412b804b1a9204f40278d97009a35d402980591b2615c425c8da71b3a087426887a280b3013c6cb80fb005e014c1cb83ad0f5a1d2c07380588193034c0198d6f00ca00740f4826907220002019c04b1a9204f40278d97009a35d403180650066085c06c8d9301ea037c69988b90192095c3b689230452366206fc04b1a9205ec06f40f581b2364c0268d75042e00cc0258d49027a013c6cb805319de033413088b91a6603ec25c811d1b3903660268d75042e012c6a4813d009e365c02983df01b233bc0668261105e039e2178da081b3036469980db80063624032831a81b301346ba804b1a92013c6cb806300c2019403388b904ae278c211863c81a7013c6cb804d1aea012c6a4806300c2019403381251a66034c06680d9132200040738d6f1172095c49180db13c5039e0278d9700963524031801900ca09a447e892301b7108c31e8d9281a70b8c0258d49024a34cc378876d0f621d743b48031027a06e40278d97009a35d400e8053041a369c06d8d6f01ce1d2c10c800101ea364c069804d1aea0864000801d00ca07ac8c5825719de192404c40f58ae2330a073c04f1b2e018c03283df07c20f8c6c98d991b3a15c48df40db85c6012c6a481251a661bc43b6877d006204f40278d97009a35d4031806500a6085c0e1908903ae08a43a28cef0ac636641ef92cf1b25000e026804b1a922fc400180e701ea036c69940fb87be0f8c6c984b91b3903d609280e7009a012c5f888a081cf007403282e305ca35bc0f480e704d20e3400040e781ce0b9c69940e785c633bc032801d05ca35bc0f48257000601340258bf11a9204fc6d0838f1ad605dc6ab81a301f6369409787730eb22e542a08d9881bf062c6ab4003809635240278d9709a2134c6ce8da50a72037c3b6804b1a92000c8e08d32800736640258d49009e365c2688d9d009a35d410d813f00a612e46c9846f0f5a000c2658cef02fa35aa06fc04f1b2e3664026804b17e2212c6a484d31b4a13446ce8d75043604fc114853d1ad5036e897893081a7158c1d640c985d61bc204dc045216d02361f189368103052c9ee407584e21b34367879a80872a642958aa88003023400091811be10006000808c806f020403a40018192000476b80431da600dc6d88ed107da38f40be8d0b171e02042168075806a026a01bc0011c7a3b5c09d80fb01923b44087876d0eba010c769854d07da415c2688ecf01a63b34213884f1a16039c9528b9100ea00da069d25f033e35e2021c0011c7a14f44bb4001800205dc6d840019dae032476880011af204ec07b80d28003032476881792576342c2248177171e36c409d80f700023b3c1f08ed7085a12149c0810e800303840bb8db101ee04ec06481791a164aec11180011d9a010c23680db171e3b442a6815d0b82043c10a85a50eda1d141f78eda81b7342c76884231dae043c3b6876f0eba1e941fc8b94800305dc6d880f70276032476880db02f2342c0008ed681b7112495d8d791dae034e06d9171255d03262a085471db23b4c0698ecd07d2032206dc1791a15034e2a08ed90a8e3b4c64280d30732036c6d881a3123a38f41f88edb0ade11843d781ad24de35e206dc0d307324a9c6bc8177033e38f2069c5411db2151c7698ecf07c6032648e8db1034605dc71e408d811a39b204fc02b25b9023606f8d0b01ea06e406d892912f6088c6f881971db24b8476880ff011a032402180d30286027c0ab8ed7085a0a9c10a82211db6099c3eb8125064a46f436184e11da50a9e33d882f0fd60fe204fc09f1dad099e3db848c8443088410e8e97122e3ab204fc0db1be236c406f8d0b037225ec0cb8ed912524b8476880ff011a0324216809f0f8a123206fc0db1be2065c76c81b912f6034c4948c8501be4b94924817b24ce498415482a71b623b3c7568465042e3a5c1338087084610ec5ce446581b637c40dc892912f605ec6d880f7032e3b649708ed101fe023406480431f8d088e018802f1b6205ec68540ff87c20f9c767925f1d99036e06d8ed9032238f408190c501eb06e44e040db826e44b401080f501fe040c71e818d031e35e476580c901b611942368ed11d9e011c90981351b623b4c03780bf0552088c93940db820638f40c685e11af1032606480db018211947684143827a050c6f891011b61169e5568aa10a1e2a122cec0890bee4ba21d7c5fd14c501d6031807500ee260a01bc13b01ee00dc08782150eda1dbc2d383f30f621f6c76d8ecd075e167482a446f9b42364c2378d98813327f44f889fd0131027677b8d171dd602746c4440188023bb22efc5df1a8912d68808188839322a41248809039209244049013046202b425a81bf1306125438ac3b7087d) (ReplayFast.packedGroup 6 0x20c46988a111760c441ae919e8497262c4c7834b10ee090c110c221117d090e031804f0092012c03282e3062a0c946fb8df5089e34e2110c01f00ce04949a09019123e1302107c7310e6e090c1258221041e258c290828f0b16153c3ec84db12b61a2c35484f710821fc41c786ca851f013c02489630a42018c032836320fa0cfc47d83491166441488784eb0645083e39b82430442013c024804b0a36177c10787370442090c28d8049009e012c2ef812d11e1092e024804f009608844d085210496177a135c25d131d092e4b0820f8a421034027804900963f3c251883f1fbe13f4107819f0a92366a121c737049626844b99289048605c4272866c84cf0f244c7424b8e6e0884125897512a60124027804b0a4e177c130c12d11c1092e9448229048712a494490f1003e019c2a78177224108a60b8833f09a90886024804f08ea25341108941251205c4111c33f11e90886024804f08ea254439c89470d5224fc28e84a3212e246c98e883f1fbe0cfc1a588f510ca43b476a84071fe22ce210bc6bf0c49084e18a8bd6841b013c024804b0b8908160bb91ce83d314b42918b8083cf4cfc51081970316390a0ebc5a326b10716188830d0105070e07580ae836714c428485070bb219dc90440a19de23c0c2698dfe800b26dc06f80fb199600143d0824712fa02820a1c61b0f5103ee06f8f7b1222028400240df81be00161bd800481bf0d2419f9403114e02864db87a10a621cc406f8377200d01f62968613016e115a002c0a106920cfc0028f7b14dd00160508349067e505c03e8a2d114e001203ec9b71ef601f2050c0a101f60cec9f789b7089201f603e8fe881f702840a1813d146e03ec54b86a302c2105453440fb828628dc467813d000b001407d41438676028207dc4b1004603ea050c0a1165503ee22480fa814329ec7bd80a1160101f637b91b300ea0b0c853908b2521001622489b7000a0914162914d23663d2a002c449000a46cc859917f03090016002807d01ff505ca0c407d86920cec05040058246146403e813d0812184c00280ff0c320cfc0858a71145a15948a7413da82e2aea07dc0c706e5037e123914d0c3e46cc08e40a195923d64420879922ce2c32002c9b70e1203ec05480a30892037c06080050962091c08e80a106fa0cfc1b98a2c800b11244db870901f602a405180c100fa17f40028245058a0dec7a5400586c614b4309870906fa03fc19f8a2d202202dc4218bc51b221b642a1813d047e001209ec2a5030503fe296840914f62a7451b91d70d6602dc4218d8d0f862f1421582428143028454b8abb00fa102407f80df136e12c408e8a3706fa0dca08ec5fd058a4f540e2827281ff184c53d83570c3e186451b8ab3153a0f248eb852710861f0405b845881f703ec08e8a7b136e45341a98a371576028454b80ff00f904764db914d00fa028419f941714de28b41b080ff81fe42cc1be80b71b1636342168cec81ff06140c3917f22020df41b98543175503ee4db914d0142037c07f833f282e29bc5168361136e453424e80fb21660df405b87650a7e364207fc47f136e453403e80a114f62a5c55d8a3706a6102429680b70f861acc54e40fb8bfa1f940c286cf0596260a03ec9b700fa4e2c545407d81be26dc46280ad221601f407ac6370d99039e4628a8a81bf233c19f88a6814326dc4be82470dee10643cf861d0bfa037c53d8a37119e1f9425881610a3214d455d80a114d1037e19f88a711310336880818681930fdc8e886de810703340418ab7040a0a3a050c2d70d6a0daa041c0c9118e21b45528205019a0a3c55b8083157214940508fc9151207243c64083918e020c4368aa4810703348938a3514ce037c8f08a9b0a3e1aec09680e70a662a5405b808307820f2486a8ab081cf299c51a80cd21de2ac41098be481bf058454d9001019a299c09684a30a3e449c51a836d118e0c741a589c303922a242058ddf27521f9c05880b70ef22a540d985331425036620c8fcb0c3a1fbc83440cda03a405c0668a8901b22a942928fc90141036e0b0900281b31cdc55b88c7067e21b453c40cd8e6e2adc066878c81a7139c3ba40cd8c0e2adc46381c901930cfc53c40a1a2ae299a04cce7d1646393a03ec24b0f5101662e1913680a71a6c2748853098219bc03e8b56806719a460c400380b20cfc02c8003006635ac029817d1a6605e40268d750096352400f8067069622e46b7809903ce4c1405684d5077e130204cc0590696000c0198d6b00a605f46998179009e365c0258d4900c60184032806713c6217421193790c7a31946c98923088d01660198d6b00a605f4699804b1a92000c34f8179009e365c031806100ca019c02c825713c6108c31e8d9312460264488937918ca111a04cc33d00b300cc6b5805302fa34cc0258d4900060b8c378876d0f621a7c0278d97009a35d400f80671172220c6b781e7015a0efc23785470981000e0198d6b00a605f469980031b1201346ba804b1a92018c02c88b9107635ba02cc0331ad6014c0be8d33000636240318061003a0194033825718ba278c6b7860505d60d2c467405381b633bc0018d89009a35d40258d4900c634cc02c8d6f00a620ec0258d49009a35d469980591ade007400f806500ce2f6c17186f10eda1d7404c81eb077e095c21180a113fa035421980010c6e)) (q (ReplayFast.packedGroup 6 0x3f48048843108220fc3f8800f029a04bc00e803f089e385c75d82fd11d900fe027804d0096261c476401d8d521fec30986ed00220124001834f009e0134025801d027e165436381eb089e0fb465e8eb9130e086c471884b0bd600fa0f5c04f009a012c7918e171d76134461b413f8c261bb4027804d0096267c9e6885512f2155c2f5821f007e385c4848eba807f0124001804f009a00fc02580d1089e112c7088eb9130e0c7c09f8289040100762f486ed00220124001804f009a0194033857b0b7208340fe820f1e46112c00e80110092000c62680b711250076027804d003a01945dd81eb00264d8412c87be841f113c2be8eba83fb07f48ca420d8b2e4c7c0fec44f1e6104be00880fb029a04bc4cb41d1877e278c460400f81f600440078151932e05440a6c04f009205340014151862223b2007c011241e03ec007898b0d16054418888e482a317dc30980490006018c030804f180a07d42ca86550c9a1c1c30f84b72689003e07d80110092000c027800f025e05361b381f4825f03ec008830b02a2225c626887d068a0d34485910f0105003e2fb834f201221043f888430bd203ec008804900060184032868b03a204bc007827d041a0b3c2ca800105065012097c613180a1654106400f802242bc1a786b10bee483c2b180490006012c1068595117a46543639405089e053470b873305fa07f475284bd1e3e003c3d583ac801f1dc43c0800f025d07f6932877b03f90836030804f009a019432a8bb118c20a8416741d1869e402442087f101f60044024800300c6013c03281d10b2a12dc19282c303eb3bdc2278ef083a30044626868b0d620124001804b0d924654a02844f1c2e0bf44448151802201240a5c0b7000503f6384834f128e25348b5884310821fec2f487f101fa250c907894502960d2c4328c4d111a41e446d414ba41e25142fb85950caa318432685db009e01342ca8bb1129a406c48d8fc912821d2450d40fd8d52013c02680fd0b2a165c9e6894481fb1a2c364931106160b940e791ed115903ee1a78011009e0134024825d01fa11d427a8f291d7a3cbc07d89450afa210c41f8be10ff620cc2d68943201a253487f86910bd6159c2138297123503f614b804f04ba0d3c008801f0092019c07e8313273e16b420385e508320efc806814b09ca1624460414b927224bc492892d15023f7434885eb094620fc5df927b1fbe0b44194913722d223ca07ec709002203f429b41158ffe2ce41be40fd803e019c2728c1717f615540bb9291077e176411240fb9fba40244a240b5809a012430f82b880231ce407d80110e6e265a008c0fb041e088414787390a323f7441f8fdf0a86018c027804900960194008852f0e6e25cc4b0939f080e179489b816102ce24449bc83250426233a008c0fb016a090c00883110e6e23b205ac73712990046110820f0a320a3c7ee88410fe20b8c07d82e70e72210c2f488450d62150c106874f1026207c364838907860f1432e865f03a2052c26e87d30ed204540a584dd0fb6018c01f8065037a054410c81f500220c8c024804b1b0e191c5cf40118326063405a80fd00210746031804f0092019419181d0841b088410787390a86018c0328323009e0134024804b03a22ee4106857d1be90b9e39b8858848703ec1078221051e1ce428c8fdd10821fc4358854300c6013c02480650e6e25344678325062a1ccc12181d1041b013c026804900962ee40c9857d1af903ee1078221051e14647ee80fb041a24fc16ac5190a5e254c1498fc91241083607d820f04420a3c39c85191fba183429d820d03fe0b5429782e712d90b564a091ef069222b2106c0fb041e0834297891b22160c32106c0fb041a101c16a891b21da0c361a5886485ab013c024939e841b03ec1078221051e1ce428c8fdd107e3f7c42087090dda150c02780490a6e0a4c499939f0d161794492884d007e012402584a3226e0584106816502ce058c4a783c700b61f1c47988170e7a0b549bc88aa81f70884107828f0e12112407d84ef0a6d03ee39c85430a7603ec186834923de22ca186c95b0a323f74173c2e7067e23fa173c34b10de0b9c37382d90cae259a07dc3c901f625b41068171067e242a07dc8bd0b2a0f2428c8fdd108617a4031806100ca019c9e080fb12ca0d2c43784b705cf0d2445b40fb8df608340b8833f23de03ea153c5d921d90a3e110828f041d0a961a18914851f150c29d8063009e012403287370e621ce44d0899b049625444b183c90a6e47bc19288d304860c540e881931af9092e28c828e8443083c28c82210e6e1cc439c824b12a2266c4d0828f8a5e0a4c147896284971ce439b853b0a32013c026824b279a18642d185950b2619a433b82a5128e253446d868b22ae463c97642a5803e019c14990d2849725144c5898f0a5e0a4c345896912ae4efc4974221841e092c15285430a761cdc4c7834b10ee0d2411042a5841e14ec28c804f009a1c4c39c82a5054e165439b86190b46164c33c867705ae1a9c17391230692234a173c68b0c2613dc6028841062a0c4447188a10bd615a216bc9a111da2614309831118150b0e18a831111410a9e027804d27990a96473812d12b50a3e49e909712e9092e10785430a76013c02687370e621ce412593cd0c3216542d185930cee00cc89183a7051e090c1a48996851f) (ReplayFast.packedGroup 6 0x124025801081a3099c4a6405591f60cfc4b0401f801e000c384801d892614da00cc019001e150400c800f0092012c29f869c8033012402589810006003c2a3854b00323ce429280bb1ef6254a00cc04f009614ac70e8f2509a23cca001c00f0092012c001853f0a96007400c8980803b126400740198032000c49e801d12ea143c39b89a0803b000c007853f0a960124025854500c6019400c843d0c8a1ce4115899b0d8a47bc19293428037013c02686452799006639880038006003c249801d003214c4590801b0a8e081200dc06314ed006600e861b001e1264249900d0dea018400d8019003e01942108175165e1a1c07d80d100a903ee026804906ea0aba068c00f0d7a41dc963871d0c76005200ec61b001e1264249900d00c2006400f801d22ea06cc2108687015e0154963854103090076007849909264034024804b01f6034415f85470366401c1bb806500c60c8c38986f50032007c210879f232e00743c8897316763d1a00ec01d067e045446a40d181a2003a07dc00f258e03462a080490096265202ac71300aa03444c7894d12c207442c140d18e2603ec49787cb10c6246c068888b0be61d5207dc5f10a1e03f409780fb111a24fc33587e31bbd03ee2ac850f0be21bbc30785230e8603ec2e488de825f1bbc024804b128a255c4728895025a185c05b8bb50e8503f607e888d0482219207ec0490a46052c07dc88f212e225a02ac97312d221bc4a0892513de238444886eb0482172201fc04f009a00fa001c055001e0124025800301f603f429c8e1b03263a2207ec05501f6012402588b481f70124001800f009615042a38e1b035a3cda02ac00f009e012c249849912a224f402a854112c61c444134055829a012426d804b12c60154287897523de234c4ca81710549034607e8a80816b25a41e4894080ab013c0258c1e807f168c9e6401186f61d6a007c011009e01240078055016a034407d812f200e00fc09f81d3273e088a09fc13f0a6a006c00c81750092012c5d5413f91b622341b288f4807f333433c806520ee1c4c033861b1922458401f412f809e0124025812f273e10641b189750a1e1a0a097c95106c222340e987410f9e0d5c47a40fb81a2003c07d804f00920a4c9cf88d903a60db444540fb81a201541ad88da81a3003c0088f0d00aa03ec6dc804f1e120f84024800301a204bc3e3848a825f012c94c8e0881f7003c0088f0d009e3c241f08049000603440258e0900aa04bc07d8f0509723c442688141145504be06884870f8a1d640cf92ad1c9e05ec68d40fb884e3c5205ac055001e00448068049009e25349cf81d3016a2534024804f273e074c44e88ed009a3ad40258e0900c6013c032830103f609ac19140b5913a0d644764055801e004402780490096000c02a81ab103a384202acf0d089e3c2201fc06100ca319405a82ce803b23ec1a28868801f00440278049001e146423a84f5003a146496380bb12a1007602780490a3213d423a893f0176254428f812f1281003e008803f01f6003c806894c801f03ec008800f003a0542007c011027e003c07d81670e260154626869703a3263c44e81fb11d90156008800f01f6059c30d82250e26018c030804f003e019403382970d2e0efc4f18961131e0f2479180490006013c227888500aa3c720b3c011029b40344d040fb807e003c00880490006018c030801f00ca019c07d814d12a202dc44f861f189a0a5c11281d11279053607d803f00224b1c0a68167064e0124001806300c2013c025806500ce14c44958b5b089e38440cf8e5082cf059c1ba8c4d069621720b3c61b044a4b1c0248003016e224c34882970a62222c447905911210536027825d128a0044026804b067e23d483a888d11b607ec6f5812d127d04fe0248003009e013475c844f1d7503ee007803f01f625440088049000602dc44f8c4d0696221a07dc03f002203ec097c12f027e24fa097c04f009214c427a40fb802200fc09780fb027f251c46d811580c6012c0328311025a0c8c6ff40fb802200fc09780fb205a165438981151826262a08ac7130b2a0454470872711c90456024800300c6013c0328323022904be024800300c6013c032895b127e0c8c46f8115862207d207dc06500ce1c4c65586f50dd60124001804f009a006400f804b084203ec4ad893f1502254c4ab868b081217c42879099107220c49b087dd047e13e4318819f17c503ee389804f009603ec48d892f0792384407ec12d11b103ee00c801f08421c4c027804b01f625044b483c904c2384207dc61b0e261bd484b9059202a251c4c5865b0d221f8c30786d9166225fa01fc00f00222f1c01f80fb0a66092c4cd40fb8022003c01f8049009e4e7c20c8313052616b407d893d12ea2624348905912c503ee2998bc6807f2f1c80685331341003e008804900060d3c031804f0096019407d800f273e101c2f28419201a00fc4cb897322d620fc7ef8961226e05840cf816712224de419293251bfd00fe1a782930092013c9cf84190c3a00fc024804f273e1064149834f22d61a2c18985950d5221043f886c901fa249441f8fdf080e18745e3870905aa44dc0b0834b022a218a07ec30b1f920c5419f88b7221e23fa01fc96d12663f247ee870f0d4e21aa007c011201a003a00ec0112019003e07d80110092000c1a7804d0096))) (q (q (ReplayFast.packedGroup 6 0x1f042f487990fba02cc2c081f70afe0c149ff81f9078604a40b2873a865f1a445fb8b06820f041c0648b0c820f041c9d542f795d6052a083c69b02950326314814b0d36156417b8e2f0d7a15ec06486f5020e0f24708812d15860de439342f7957e38bc57d822114de04343498695160217fc57e414ba01a052a0e6d2f3164d052e0a581cd05b74bcc58641dfa132077c58241cd96161a2c0e68b050a1e108c1268ac10be2426470f883702561fc416d810b15822c2c18892ed22863bfc2cd9057063a04946dd42db8fe21a2c560920b21de3f0c57c8519069e48541eb84a122863ed4538414b8e62052c0e68423049a0b6c3459117039a0d2453981fd16a50b6e5638b15025a143c70f424da20244b409b813509da130c260802900ee447a0a5c1cd08462c343988ac9025a2c5c1268b010a362c9c18882db0d4a244c0a590ef02160f74240414b8e6207f409286a50c521bd46ff928d2676052c89191cf098212ac1df859d0bee498c42482230301052e99d928d0a724a7c0a593e285b72c9c5648311161a04b453d831d0d1e04342ab8c01163a440489684ed10a109365868b271592147c09683110a6618a4398849321de4a1c5e9854d07b207040df918109c60a7c1608c271bf907363148f8d1c5e073400241df95d6037c0e6d1ef024a1a94298820f06ae337412682db03be17440e682f71fde4a7a06fc6fb01bd0ca62718048864f0ca4520832725e6292c345832f149a1cc430d834503a20d4c51f834306af0494352853123de138c5694353824a17f4352849916d6485c0569341014a001c1238292868b4bcc525834b13490d0e88b8a42865f0c9c9798a4b0d160ca43528a410d5a14ac874884310821fec3f8834b134a07440928a450bd6427451f9097148647bc26d84e309ce1b2c569824b071a14ec000432986524bcc5254329869228b2193ca4925e6292c1a4822114590c961be81231cf9091e1238e8a81fb009401080a301f90c7e880817e861b4d5c0c24301853609ca036c619093a01b217fc311262d03be22380ef1ff10bf630d8686841b08340e442e782a23242172c5db0ba6039435b42d789ce012216ac3b500590b260d98b1b0aa205dc641400380062962029c00300a5029e00180a68393000c0e442c380063072160c003175d0abe0018478854b000c5a042a180061582077c00301dd098e00182628527000c653428f80062f2a144c0030b5d09ee00193c284d7000c616426780061242130c0031779097600182c884b3000c5ef424b80062f0a121c003058108fe001841e81e7000c079422b80064c9a114c00310bd08960018a7c8447000c4c14221800617e205cc0030171087e00184448293000c0a44173800605ca10dc00305fd044e0018112800f000c003421780061b6a109c00323c9083e00187a0841b000c4584201800622920fec003113507ae001888083af000c3a341d380060eca0e8c003104905d600184b082cf000c43641518006219a0a6c00310c1052e001885a827f000c13d412f800612ea08ac003107903f6001882c81a3000c41040bb8006204205ac00309fd01f60018ffe80f7000c407400b8006002a033c0030fd9019600187e880c7000c279406180061eea02ac0030f71013e0018788809b000c396404b80063e8a016c00300590126001807a807f1cc400fc01f0c362daa00fc29700060b649ca861b0bf6007c8f09305066e0ea49a58bb30bca4ccc0eb82f304620b3c24a8441097a193200fc01f0d4a17ec30d86f5065e1ebc37285e7082200fc360873502120494493403f80061bd430d85fb065e179c20887af05b24e5443d80030bf64d2c9998f9d05e60404118802d059e12540ef807316fd007e16c93950c3641dc8038ccd21f63f0c8b98819243e19dc049853300062ecc9a583b926660f6c7ce8ba51851006e0d58dca8033065c6ae40118c36179a007cf370e223ca2001c003001e124c05d803f0032003c24c849300220124025801b1236007c94489410a1e425c79c8739128d006e01f8019001e124c008800308fe018c02780650c263f3c42187c1009a4a2402a84091ed6115405a801b04ba0c8c4708f03062225b202ac011009a4a2401f800f0932000c23f8063009e0194492840d0d1224bc00d825d0646236478183111265013600780110092012c00f403f8032003c24c84930022000c024804b127e2a047b589532512007e29f854113290066007849325e6000c4a6803f0032007a01fc52712c1007e007849925e624e4249894d0812000c309870908fe013c026870b10861f0422a801f132e258406893cd007e165416b401f809e0974068896080331acc4b04011a5e6006400889610006003c02a8499003d01564a9817100a9007e28788028023003c249806102e2004400c816100061c2400782b7003e019c4a0850f0932246a033c067001e103420484991249019e0018fcf107e3f7c007847f00c601240258065226e1a2403e89691122085c470832312da0dc418892ee803f1c2415b8973129a0d8c00f40618006004400780490096018403380bb022a411c0978c2b0a8e03f2097c0030e120dea08ac011000602ec384822906c60dec07ec04f00963c1c70384d11e1d019e7bd806180c6018403280671255007e3ef91d68023007c0b8801081f70df43ad4011801e150429f80030e12) (ReplayFast.packedGroup 6 0x37b214cc2d927e108de7218d85033e37f210bcd831dfa06b46fd41e59c824df477e417fa4920a648d982c502e71b948d2415f85660dda078c1e506ae012205ac2f304762eda006c01d0aaa049400682d91f3a007405a865510f24a7a006c01d016a195436e801d016a03c432985fb15e21a94092800c81e3007405a84470f0a3e9a05ac12505b2454405a8337049e2b8c0bf40ef8d021b4c94f40b585b23e7405a815f22a200740b6818904d22b8c9a4805704b902d62aa801d80d203bc03383c90aa2007405a91d481df01a416c849d044608dc11983371ff203bc65840698a7e192c2a5806900ce240c2499021056d034637c909101ca1f3c1b6406980ce0f2416c9103093219143528069261e320c87082ef05ed01a6319863f0df21ebc24c84930d4a01a44e980d12245019e398812505b2019c30d803f062e0f247ce928d01e21b9c343927d098903c618b806705b23e7499d9151272a03c43608677268a05cc38d845f1f4e487c2f282551ff212f41d28169005905ce0b983c90aa103c60b982d90c3600fc18b86f9260a0cdc2e980f11ff2279420189c12676085c0bf417380ce186c18b82d927e205dc08f833723c203c498285d301de3fe418c8cb10445019e16c803f07921a9437c868102e602ec06884ab0e6240a40ed80110daa32a403381770981076e22d809480cf0c5c37c86a505b21a0401f80bb0c36019c39881db0576270499d81250fe5076e16c93950df21a9434080bb062e186c0338731024a45441dc800082e702d425790291ec605cc31f85030021019e16c86a50d0e019c0ed9199260d0c6603c840307f6193c3d986d105e508ce0bb870504663e72078c2d901e208dc6324317862e0c6408f9108862f054418b910e87930b640928f9d22a2057c1198150846f08dc3fc42619f3a45441198261253d0f161189188877303c43c7431b8426195204cc3cd01310ad6125931a85671cc42f285d10586097403893d301820cbc549406382e2018a083d3e3020d027e04f927684f71f548c4829f0bfa1c0a128c25110521ba415a4263915e296a0b2c165035e06c40d48d3483ef43c4612415b8b960aca03ac24504ee173c03a413f849207dc19b815b260a05f409f831d09ca406209fc13f25a247140fb91e104920cdc170815b014619c4982867902fa3d8c13182670e3e40642a38b9908e646cc15b84f508623c0a131c1f704920cdc0ad817d04c613941f5413f84f6151c0ad8267027e195213dc15b03ee092419b817d2031099e12481f7066e056c0be82638a9240620fbc17902b505be218852315b904fe11a813e8097012c3338b3e82b709249d84157838a2e9c992406597d612d202bc5fb2669004637a801080a707dc6f9404b8a562a0200ac739002a012c7a44015802a098c2728739093e1274324827b0cde10e2025c263002a08dc39c806502b60c6c0294015809605bc0ab804b09ca00e439c8015188e19bc32a93d31ff219e48e784930a8244042828177066e0adc1bd80570b61055e131804b02b6139434d8739052e038410982670caa00cc24e849307724ca41df404b84c6139434d86970e720a5c2aa8551093e12742498261077200340ab82170096099c6238033077e00948fc92b3030a26dc0b8853687731a6c2fb908524c6012c8e7426389ca1ce434c909b239e16dc131812102a1098e1dc8739213616d41318f488773139439c8699239e426c3248f4901da05541094263844616dc259416f8b6a16dc111414984964f12021c16f089a0adc249861d078a14642a981c1037e0b045b3834b067e0d241dc8b05008605242fe931b0df2046415082630e0905be15b877f02de2d8c1e4869716c90f265b383490442010a0b7cb6715aa05bc5828aab089a0d2402182d906960ee41e3c2c526fd0f1639b844d16ce1ce45b182b70926146456a816f06922c1402183c385b2443c4a4929f2236153a1dcc3b90a4a14ac50243b99432147c50743b380c20cda1d6cbf701050eae398902c87531cc45b543a3847220148c282cf044602b41ff93d6872f164c97e858e86f317f48348be90a6d0dce01293ac86e304b4540423d83de08f21b6c0c50c3a1ada021c7090085047630f811c81b31bdc06c405380e6014a16ec127080109d614b827484b30b7412c436188e20d821abc6a106ad0d1603c834486d71cc45e94119984604621b3c5270f050d9681a8c7e86c3038c4614111808a04421abc3bb05123dc208ac007022a15321a9cee51e221b1478c43458d420eec94d857686873bfc64a8f3485cb0a747b341b588ce06d4172845c865f10143f04037885a035c01b4305885a035c9b4929485ef16147d540eb81d6012214ac23900f907e66db8dad034236aa0fbcee3035a35ea0efcc5b02cb05940d381a31a7505966a781ad1b85052e619818f0332353209ec6e306f501ae14a812d0a520f24035412999f233bc0c98d00821317f427384e30a8a092c32840ff81fe04f2083c499052e303c5b540c9881e1d42021c525008502ce12a816d0669005e398801680d3376c21083a3097d01769d7810903050036261800d0981005e0a5806902960174085869b09ca005a02ec1070be20bdc064857b0c52052c35e8721069e428428c86c300ba23e45608af9160a1ae4307850f0d32311c1858595065e077c90a8839106e20c433284a5094e)) (q (ReplayFast.packedGroup 6 0x36457b84b70b2a48f42d1810a848b2a04215801515e60a3457786a115d20dc4122810b01b22bdc7ee88410f0e22f419385950bee15d40e7828b0a260dba145c42b0d161fc43c98a6d0516142418788a30942402c176437181b22bdc2938a80851b10ac146836f8696276a146c0d915ee2ba4122810b08562a047e78787117a210c19385970ff64c4c39c8af2848b0a3406c8af715d2184c215830724220d2c42189db0ff617f412282c50a2643cc07e827315de073c34885eb0ada0e9c1fc4307918a10aa146c0d915ee0c9c57486130856484442087990fe200e4579868b070231e4976859509b6036457b836f0d6a00cc0f98371060d00ce30c8cc10b22437c019406b83f6184403540d98e6200545798a8109d22bbc2fb83dd157a31e41f4812d0ac21c6c146851f0a522bb406c8ae88ac33b949098e0887bb13a4577873108562a045908aed09460d2c4ed801515e610ac3458a810dd6074455e8c7914da0c7414583dc89d310ac39884e927be0d2c46289db03fa0dda274c01515e610ac54086c1021631e4860882b0bd24f041a58ae907d6276a0f5c36903c607ac1dd812100910fd621f85cd07ea0884554443f88ae10fc1a58a18887f0fd410f8aa887eb0d2422b426f856e3c0a0aac4e502a9090e72c8e23033e36920aac17d024a05dc25c853d02aa4a2427184e9048615240bb91730a7a151c9f386790e320cdc13785d3000e1932137c54902ee151c22383368487138c111853d048615842a3843f0a92158c11a88c107ea09ba2b1c5470a9219522b0c5490a8e14f45f3843f1182012c0ab8f02848704fc1218b3889d3151c21f85490a7a13a416185470a92156630d82b489d303fc02188c11cb223142744535856e0df478b440382ce0012137c26f085109c609282c28097012c22640eba5a209c48a491f9278a100c0754019835a0062297c24f21f9148e7bd9267214a4a42286c023004e123a284c6eb1efd033697980cc81cf4bcc0734157a5e6055a07fd2f301fd001697980048a0f4bcc2d34505a5e631ea281d2f3210d13fe97985d4889b4bcc22644f9a5e62f22279d2f3179d13b6979932e89d74bcc59b44e9a5e650ba270d2f327c9137e979932489ab4bcc84144d3a5e62322268d2f3119913369798ac889974bcc56f44c7a5e62b6a262d2f3146d12ee9798a56896b4bcc5a744b3a5e62a5a258d2f3170912be9798a24894f4bcc5a144a5a5e62d7224ad2f316e112469798a7a890f4bcc4874485a5e62df2240d2f315cd11ee9798b8888f34bcc5724471a5e62e32237d2f314b9119e9798b6e88cb4bcc5ba4461a5e62caa22fd2f3171511769798b6088b74bcc5a24459a5e621fa22bd2f3170111569798a68889f4bcc54e444ba5e62a9a222d2f3138911069798ab2887b4bcc59a4439a5e62cf2219d2f3159d10be9798a8a88574bcc57a4429a5e627ca210d2f31361107e9798a1688334bcc5064415a5e62802208d2f313d1103e9798aac87634bcc58e432f81aa4142164c2e1005908ce42b804c844f045466e421d82ba0cba0ffc227043a2ee20a1c4990c360ea411c83aa8233171c0a140db8c6a19043d740b5a5c24aec2aa4067a5e6275c0ff86f9016a272c24c85fb014a019c4e690a9121a1b941d88253005a08cc08c89b480cf02d44e591e713a2019c4ec80db002a27544e784f7081a20fc7ef913702c208cc4da81250532060a119d2f30692275a05ad2f3016a275c287816713a1057e30d873109523dec29881b305921c9466e850d09c6139c0af40db8a56273a05ad2f300ce27644eb80db016a16ec38088311e9e3dbc4e740b5a5e6019c4ec80b5139d07fe19f89c881b74bcc4eb868b002a275205ac0b5139a036c4e889d71c2607fc4ea82971395036e97989d7067e4aac4e440b5a5e6275c03389d9222a14b419f89c9069226d40b3910501b62742033d2f300ce272419f89d680cf4bcc39889d7016a449c1a489b5001a0b640338233037e07041d282cf063502d6979861b0e62275c8f08349136a003416c937900ce06fc0e0867f0582084c9fa80b483671cc40b881b28813071432c4401a5e640e45e443f98d4a049402684c685874bcc4db40578c3e2dac16393d7093217ec2c4805709ce0b0a101c61f04ba080a1f5c4930c3a1cc42998c4d140d0e1635a9164836b06d458942f985f20e121f4c35514720d6c00b8abc87cb0d6c1b18bfc86a32d241a841498c3201242d5814887c31d6c8598b508323064472143df862e37446ad81ab1cdd0f7664b85d687af3bfc77b842d1a2d0e3e2498c77253a41b20a9c153071d04562a9854d163231840ae8114879f345c77f842f1dd50f3655a8d131dd1010e295852500850f2618a8c08871f3edc18f41e9a34a313498d861d246903360f48b550a4a2d8202cc2d30d1e1bbc357812d09462ccc3cb8fdf00b2206a032c06501990ca602681eb0242046c350802d009a0ed425f921d0651065e6f98e6f032e3b8a1c0c35d06223202115c24704550be6185838f0701077e1d8802c80370be40ef801b1aa90e960bb8298831b18a47dc414b9866052c71f818d1af50b7616e8eed1bfa13346fa438587020e1475f4321993e38fc99e8e6e8633049419043179422064c2b942f380de3eda177c1911a9a390c0cd8e2683230bbc6ad81911b090bbe0c681a71ced0ace71c8ec50346) (ReplayFast.packedGroup 6 0x83400a80070df20d2400781330e623f9430d93e70bfa0bf40488519143e0c7401c80b71dfe143c0538a2e816f00541a4808302ae425c1e540a79dfe362428780b714fd00e618e8add1522436c5194017859a291a003c167000700e405380070952074409286a510a62b4c8f781870a7614f429c8189268202a44d68003133a1952003c1190072029c003833f002e088458a818703a22c4409286a506a22b0c18891910216037c0a1849302a20f544a486790b19037e09286a510a64a3448c40178072029c0c381250d4a005c42984c30286092c0a885470a8a27040f080ea802f029c2fe811900720494003833f0cfa12ac256801701be008c1d780a301fa00f41198095229a036c2878a1b18de3c520c3c125037e139c0c491230146005a0a1c5fd03a20494352824b21e64d9407e801705264fe40a180a9135a000c0f093628287235c0c341198072029c003833f0232050c1fa850f007a02b4747849927ae4d941db824a82872c3c1108b2903a22c7c09286a523de3dec26d84e709c62c0c2d98ad3021614ec29c8619244a052208cc007067e00e41108b29014e074458f86910bd643fc41c88370ff61fc484e803d02320fd48f784db22862b2a08cd117161d037e2fe80ad093208aa053c007067e0d2c4f58039014e1bfc37e80df13c247bc26d801513ce37243fe806681bf0494287803d002a12644f38c6713be096428e914722a20c2c0e780d913ba184c27b8c05108621042ca87fb0fe23e6c365801309b607ea06cc125093209648a889490bf61874854939d1eca46bc05583b7038e01242738364814f001c19f834b13d600e411089e718ce277c3458e1313c23dec2548dc913ba0d8c7d89141091200f48718bba802f049425584ad091e0132003c33f000e005c01e4007814e00e430480ad048e083c00340a78e6203b437a80390d4a0d2c19f861b13be029c01e85fb0286046490b83a913c216548c4820117521c6c4ee87d10e4e042c03682231ed9029e19f8017802e0a0a01cc0d901fe0cfc1a480df014e020c14b8a71007a14747e48fdd0072042a053c0d901fe0cfc1a480df05861a2c3548525263a210c4208fc90ff61fc453680a7207617ac84e40d9867e0d2406f82c3000a29c406c8007222e00f2003c7310c3617f405684991daa0eac5b580a5061a001c1d140d981b21a2c1d64285920e0302141c37701d908be2498c4c83f74fdc26041b383662c2c19f84948367007c5b9849503f606cc1a5822e836706cc24a422f82ce2d8c24a8a0b0dce4c141068b6902c2447454041fb80864aac21a401f892a007c0d9c3490105007e099800f230e0c3c56c8a5503662d8c398849505b205bc00f931512de2db454081fb0a1e35ca102c00f229504ce1ba80ed82661cc437a8b4717ea03b41618677213e448c29c84e309ce0974099862926021cc47e186531956195411782b082671cc419c900727be081409990b322fe2d42102c731050e14f43988283040a0a1a13fc68505c215ac016416f8e6218840078fc51fca1b8c984839723fa0c62050c28320020a12007c73101da1c6c1ba800f0aa244b42a98ae11705003e07691810e361cc413f86c10d7a06cc0508493093a151c1ed800f003a0c740b782dc814303b48c083750e361cc413f86c10d7a0c9c90c83a5051a0c742a683f709ea10c40504327838203b41ba87310cf242fc19b8307888e3fec33f42cba17e0cdc0c38255015d0a36398849307b21532145c4e704b903b6145867906720c1c39880ed050f156c04c40ed850e1cc433c87230a8203b48b082cf047219fc19842878e620a1c17a91810cf20ce418386bd051a458417a918100020a140e28409057a019a146c3a517550a1e33c8339060e1af418e9213050e0e9489c42878e621d6a142cee51b1206ac6ff4283813246045d54281a38e130a13fc28b0dea19e435e86c1051a1cc4193871b06be1c641b785fd0d0e024479f827f0976293c27a8349003a28c213fc6bd0e620c9c38d836f0dea1c6433c86c1051a0d7c2fe80910d0e3cfc1b88283080e09fc1658280850735d475c8ebd061e114c5688311035a3ac49098dea85030a0427a864905062b5c5b68311016e362418e911b00190a0e05b8d970afa369a140cb4b03f62b4213fc7310d821af4353800107524f14540859505020a14141827f17b22f5414384c703f6119a143c5f10ea620043f8828720f221cc5b6428795b21a2c1c686c8850331d46ba8eb91d7a31c4140828708a612d45a585f11f090dc69dc8f8127a50dbe37a86790d7a1b041468731064e1c6c1af87190bfa2fe435b838e86bf10644e78a0b0622030c2498553069226f49f881550a99030e4e78a09135207ec4fb80b70e563ac40618d88864f1cc4146867906720c9c183835f135243944fb435f8e621af487d831d07963b9219cc73109f50c9e1af835b14750c3e52a80b716990c1e29790b306710a3614586bd051a0c2c88783ca851b095c36086bd0696131c23384bb0e620af40fd800126963e049998eb0851719e49ca424586960d244de40df81be29ca06cc6930d2229d201ecabd15020054579828b15de31e406c8af708560d748c8810b0d22091435a86eb1ef62bb4251851d22ae1ff442084db0fe200f49768a6d0b2a43d40928159239e4ae2145c28b15e61aac122428b88560dbc183842b0d16)))) (q (q (q (ReplayFast.packedGroup 6 0x4f820f4c61d05820a540ac831283bf05fc0f441dd900a124c30f8555037e0b0481a854d08d6130402b822f002a40641df8ca900f246249f890b5058500ce0198b6a83b705dc29e91ce83af0b7c16440e788da039a0e8c9bf0895073e00184de838f00e41f541c5950610e20c7d30f03ed00660d78018831b00e4141416f80f2080a0aec50103b5053e1ba818c80871c24021404580ee0d5a020c0450081025e90f92e680a3457c2758490809f35fc6fb81931ce5011e027880c808b01449098045008e1cbc022804705ca01441548097070d0116023814f22fe011472f8047029e3d9c0638eab0042011402890c5038d053e0238051012e01140e78eb318da011c72f838b1d7a3aac320847c812f03840a78284808f011404b816f008e05740e28eb282bb0d540018486808f01140b78051008e057472f4047808a05bc0e88eb3008e063c71a41d1812e0dda0b7c05103a20aa40b741d180a2484c8c08137004e23a41c341cf808a071614f8eab038a397c02880452426071e1c98eae838b4604028416f82de02fc010813682df01c4037820b004e04c20aec0e1017e04760109110817b0aa48b74097808e014404b803922220b848814097808e011408e80bd22de0aa404b8e5f07223aaa08ec04724920c7c02840398e6200e2023c04700a204660818beb1f76153a023c05117d60114023846317263adc14e82a9218e0e1a085c36108f9041e3ad91c7013103be72c81a11c4503ae06a893a81cf0b7c13f40df9e2e36940d58e22819f13940ae85470a924ccc99d80ce81b3138c11140cf8caa0c6c4b840138026019a03ac0750585030e12d88b88153039c19d803c814f266497080ce80c30b1c12e815109c6155202bc61f00ae2dac90b80610c3e015c5b59185076e0a2a051c1bf038203c2048c0a901460ca201dc167007501ee001847080d7459c0d94069a3de151c29e822680c308e41ff8222807f2c6480d810680670e8c90b401386b20d744d94007877a4f5c06980ab051d000e1a58003000e00540198013137e285416c803f001e04cc3988fe51356019c4fc931505fe281201fc0070066005400989bf000600fc01dc069220a05b41d28125221e0f0c0c4933b007614da01fc007006600540098003137e007e00683a52209004e00f86770006004c0198349069600fc4e382d90d4a1be403d401f80260d2c00a8033007e289c345801f14060d244e380030dc6128405d80d902c21e744fa403f803e00cc00a800306920d2c00787311fca4f9c4dd89ff13ee146401f909713d900e60078fe4803f112400980390a36007a01cc449002600cc00a800306920d2c00f80390106271c84b81330e6203b44dc861b0bf6268c5f78067038a4c5a01cc0130892007c019801500060d2c01c8a27026605bc4d7806700d6288a01cc0030026112400f8033002a001c1a5868b212e0b642248067062200e429b9103074a0e0c26d801d0a9d00e616c844902661cc401f9315262e269a00fc033002a000c1a58a0f003e0914099873102de019c18880c2802700cc00186f90026058401c8521081a018457f883f1fbe44dc27e84a1048a1a9416c807ba21e2524077912280c3103429086611eee13f201cc033069600e435a8066807300e498e8003002605a40b68033002a1be41a4834b107e20cc03080830d1642644dc86e5121a094c0ef40618006004c0b68033002a0e94092910f03124cec01dc0d9015d00e60018709006600540038349069626ec29b801d0785004e00980030e124412009c34b0066019c1ae80390006478400a8349010626ec0e2868b014e184c8948c811372210c26d814d0bf62e1c40684991776004c4d180a50aae01848ac86d680731c2400a8003069200e4882808280731c2400191050d16124c1a5803300ce1ad400191e10e120d24881867105c2149498e87fd1f92136c4dc85fb014a09aa019c00300660a8401c8003041a0d2401d807b0122143c00a80830d5200cc12486f902c2149498e883f1fbe2a0489b840712a9024601c8015069200ec04186a90d1600cc03d800305420584292880a8067000c10f809100f600e43848003041a092400a8349010603ac28a86a914be055c5428a7f06ba4644290861322522a1c3fe8c05108217f426d85950f3200ca048c07b00721c24001820d002a0d243738091010603ac0ab80de81d700541a4808300f600e47b58a6106ba029a06fc68b0dce083453f85210c2630142ca80b78c061b9c61180b6814f17c42878525180d01ee01c87090006308c00a8007069200ec0418a6515ba1a2c03d8a910c2648441c0884109b61fc49768595014e180c04880b7a156078c1a283b5044600b40b6921a814f29945488613242221043cc835d0d521c241248aa123222a8c2fe8033806607cc17d830304e60b441e3407b80721c24001807b1846092437c860303ae0246301824905be487c0ee872906024dfa03dc039000e0d2401d8a6506ba005456e8003041a020c3848c2304921be45509191154617f415289550c3a453416282a100f6105c0bd8bff023a082415584690b2500ee10f80028073000c1068249002a001c1a48039087e005c10f8083151a14145359099106e1fc497691430b2a136c01d8161217e02ec33c847703d6056495c8aae807714141068a8d213220c43ee850f081600ec54f40398006) (ReplayFast.packedGroup 6 0x71400c4073a20205d401381311f7601dc0c740398d1e1a34207400d802a034c398808d001e00e4006912d2202400409b8555230a060401081c2801b1cc4006831d012e4f8201cc03902661cc430d80c51ece1cbc063807300e201bc012809d05cd023639880d3029204cc0e08541002a003c18380e90532034c0e08731029214f400a81330a82003c18380e90072460404b831d0982437c6ff8db51de2023477d40ed868e107a074c731007204cc8bf918102ee4de404b831d12bd034e07480d3037e049439880ed0dea0ddc1a082c281d3034c0df861b0e6207040ad8541058203b4074801506ee4ccc62682c70ec20b0a0adc0e901a606fc07693e70cd219dc1bb885304b903a606981c1037e1cc4076861b01d2473c260871f230e3e942a08ca90caa009462893ad02b60dda0a2c5ab0b520122074c7310c362dac07685470a7a0454329865505824f9c877821d0cd219dc1d0837727f22b141b9815a81a703a406981828203167426040d381d2034c299810123660612080c73122022654074c0d302be04040bd873101d2155437a918511ae057418680930daa4ec4138410181a6057c46b873101d21554080918502ba186c37a8163028a0622080c0ed01a61bd40af873101d215548c288d702ba18bc049817f0202070a0bfc0d30dea057c39880e90aaa461446b815d0c5e024c9ab41018f3e0dda074c1010312005408080d30a721cc430d86f501d2485c63081630ca903a629c840502fe03a411c82d682ff057c398861b16d60de45af80868203057c0bd830d0dea186c3d785fd04e1034e398815f0aa244b40bf80d30202241445a40d38e621544896881501da1bd415f8377053e034c3cf91a5030905fe3988551225a205407686f502fe0afc1bb829f01a61e7c9ae417f8e621544896836b165a154a04ec6c1072d006600c809c82c721c406ec26d031101d62e8810b01a500de8b78074803707b400d80ef0a92053c0c68c551942393478583ed006e058c0be91b303f211248e4876d0f6e122c0bf80dd1d9100de0c681ed01de152462a8ba1029e3c2c1f680371c9906360f6801b029e03840778549031a068c6108e490336391c26781410c8e18b431c83ed1c760db412880dd275a1124515418d803607b407080ed1736053c07785491742370c7018e01031a0fb41fa852b0a5a49a46d4817d060a33d20cdc0ed184207b400d80e117422e6c15b80430c3a17ec3fa88dd25e1064660a847310ea49f20a7c54b01df03bc7278e0903463c5a077c0ef0352053a0c6c1a909e22e820b2ce230a9638520b1ccf7034234620a7c78b1c9d04fe9c78d4c823724d422141038c7e0342069d091163102ee00883a28173361477181a51c85006608d80191a76066c6e9401b82ca006a05bc42d1cd102760818c2a80a7146402981b1035e34e2045c519032e06742ee40598876409c2098536802f40048c085370cea0642007c21f001d004627184e70495003e12480170bfa0724611825700b2004430d800f02ce073c18e80b70116063439893e71b1204dc6ff93e1033e06fc2a08e450ab219341cf817907fe07d404e40b780221be41b6908b0af20812045c2c5029d016600180590172059c045809f889a43a2045c8470f4e0c740e7805906c602ec0b1808b058a27046268541027d022e30f82c50bfa022c04f8c0d01a62f441578108813f0b1498186f90f3e187c2fe81c90736027c05b8bfe82c7092400b85fd0df20db459c837f26fe07dc0bd83df0ce21a1414040bb8bfa092437c93b1229a1c0c59c837f03ee01941ef40b98006059c242805906c6149405d8841107e1e647ef80b9217e0b440e781d308f102ee8ab8478817305840b384850a4a0724253840b226e06ca02cc00308e2457c0f5816708ae12041ad808b02c20164232408b82ce092400b85fd0df242fc05c8b39017619c4162879f229a022c84580d3097e294c1a082670a76058a0fbc1b922da24020f5c1670899074e9ba81b2816f1a848ed80b6838f03cc0bc855481e712a429d84e309ca139c07981c7056a092c32a91490c3208d42dc84bd0d421b82079c53d09ce138c29d8f7b0dee074c28080f283bf264c094869d085a14445ca41d38a76138c27392910bb20ad2079c2b50bfa1e7c12586550bb642cc07941c79ef646cc29e853b225a2652081c59917e5012e0c18103275d010e22680430096143c1fa41c58e620dea0b1d10102f60afa0a4c00f205101b62fe806d0291051689e8655278a304208dc019033a06c469b40f79e2e06946d2408d81ee0232087c5010a621e7c1be402d805a0f4c23a8279017d011602285f7051201249d382310ca10136149804d02360b5425f403b88da089200fc21f044200ec00f40eb81a241ba054c0b3243e02a417081d281531804052921f066605a40e94097839e0c2c3de405b84020c740e2805b045e071c1bf82a5024602a47728f150a1e137a02dc1c5063a073c0fb84931dee3bfc37982c30402112402d87c50eb2025c0878d16812f4ab4075849b1b12000475083c5012d043e3e3876b0926077c0f581bf02f205f47228db5026a058c0a2810e83d7124c0f542018b0e07ee8d182c2838b0c747bd8add193607dc0e282650b0e0b0a0fbcc9b09263bdc77f842307ae109c77581df03d607a624981bf0382187416081e902b22c920f5c555225a)) (q (ReplayFast.packedGroup 6 0x457c1a38662805b007492482c3001a0614015d2191612023c566401d8de60b0c006831d039e00b4022900105861bcc006831d039e00b4022816d049e016c1988139005601d4951827d058600b4127805b06620aa4379800d063a073c0228139005601d4053803b18c60ab403b853b003a00ba015c17323650076161824f00b60cc415486f3001a0c740e7802d008a04e401d8c6300560ab4201805f0bee00742f385790ca212f48d993d70129017e03b853b17da07c4903807900e2085497883bf214a49848d2844911a21644053821100be189a03bc6530caa17dc903403b8586093c02d8331055a1bcc006831d039e00b40228139055205a40b6840304fa011c8d28075254600ec053853b005e01dc03e832b04be096c681407d83de323c2fb865080ef000c31389fb072202dc214402f97da39747318a8f19fa39cc73a8219005e097c3a640758806073c18e800d120601d47318cfd04be027429289bf083d01d61c8933680b70b0c379800d063a073c016804502da1a1419682df03ae022c02d8e77032e06546fe405b85861bcc006831d039e00b4022816902da100c127805b00760be4320810a80770624951855500ea12e401d853680b74b948d991a508da10ec2b54045a20645bc0c18185220246cc8d28b7b010a039c0f3402d85860c740e7800d005a440c05e916f05c2444420191e1053e011403e86850ce21bcc02d85470a8206d425f81e5086e01da03ec29f0de605f48d28b7b045a3a846ff8db51d62030c000405b839e0c7477f8d171c8a00041eb850b0ebe000c28b404585c2150c2a4854b008e07948d280430566390c77a8ef91bfa3abc68a825f02820fb4088402d837e0384161816d02d205e40bb92bb0c56016c2a185490a96046c260802d00f20b1c02291cf183616340c8402d837e038411183f300fa00b45e0827b243d016e02d92ba80ef010c781406d8006019c1a3845480d3124c03f406185ee03c47d5405f906a19cc1f683e71e35016600685fb00b10106015850c806331a49db401d8bee03aa004c009003a00a600a800e803b0014006801d0052005402d8536804f003429b401d803a124c002800d056e06fc0a882150926151c00486f9004e44040bb80ef0486232c0da93ad066e17dc0128fab08ed009e2a38f3708fe070480c84c11b7a0b2c86f803102f22fac47b8f291a5a05946d280cb00bd0076004801d000a00342a680cf09ca016c0e7826e803b0b6400e8068801306fc002800d00120494013802900820adc03080690a8e054489190f510f212ac1ce80a305ed01a6092854d011a0362030c6790d0a04f41f28f16808304940df81c1092618742a68115008a138c975822302b2294c0464029824a070400685410a7a14dc89190f5206a406425581e9011a11ac0ee82cf1951009e00486a50382001400685fd03fa048c1be8f151946010c489836d1e2e2eac29b81db0c3a1f42004c005001a0b0c2fe80090a7a151c0088c4d20d2048c29a4009837e0704161806d04ae00140068027093a150424981510496085400082b707b6338479b80411e520f8c0148dbd028e0024696817923660d0472c837d01ed002601880d500120cba014cce10bfa44040be8177048603d48a68a28804f0b0c0068c4d02460df40e085fd189a328c1b6854d002a06fc002800d06f214dc38381e91dca16244608156800b01ec0b3802700d20012013c07700f6006404b80290a72054c0138994805300a4254807702ce01ec006855518ae440409089950eb60544097816f06f900a603b816700f6018400c8f7b0dee0034014802b083a08fc013853923de0b0c087879f0eb602641b1832522023b941c980010c6e0372013c09700ee059c03d84ef0aaa139c8e380270252077c4c9842d067a00f204bc07702ce01ec00680c7005200ac11f80b5003214e404b40c780ee01ec063899501a744040c140c7895201ec00c817b018e071c29c8c56818f01dc03d800d182202d62aa9125020d01de00c8f7b0dee01ec03a92910a4601c40718077093e3d2400080b502ce003494f896a818b459c23c407780320384291406180323dec006807700c2059c03d85a10b7a0df409180c51b22005413180c70a7a041a063cf7b001a018403b807b0b42059c091837d0b7a03141a9809901ca100a04cc3e1218e026203dc0190a7601ea030c019018e037c03b80c701ca034c0b5816700323dec00691ef09ce14e47dd8655214e018407d40e58032150c03440d3818e006406980df8a7647ba069c167001a034c1bd8b5081a7059c7bd800d220206048d9837b0131031e0b382c2813b000c331407780ee01ee8f7840280ef0064006853901e601dc232834b141d01de00684e5003214e4079807b09b6165435680030cc601dc4158f510712457c185910f067a118203bc00d003214e407986631ef6117420284e509ce14f429d85951f5e17a4148881f08de117c12e85ab00024a7c4ae40278d3a3edc5d14019a042003400c8f7b02ea008c9d68027037e444404e80c70a9a05440b7837d00ed031e9879021003205d401180cf02aa08a4002409d803215248108097a3de0012046c98d10f2195203bc0df175a36440d68e08803300647bd817500460304072854f236601dc25c818880ef12a403b86a523e901de810800480e700341bd401980e622d403982bf02e2) (ReplayFast.packedGroup 6 0x17dc0ac4025804a0cd4012800d0046179412a8c4b049e01a407180be804b1874011800d004a00b62e985e30bca312c3f78068804b0b8c0e7831d0032028c7708c8b1dc61b94021402389320b8c0e7831d001a008c0168025182200a4025853f0b4201f451c8ee48097008c24c82e3063a073c0168025182200a400c849f092642940259342805b152c24c8008804b008c24f849305c6073c18e80250a7e429401640258046126424f849305c6073c18e90a5049a4d0a011c02300ba126401e849f09260b8c0e7831d00e61e1402f8b59236603040688103004a32a41e7405f801e1be424e849f09322f5c17791010a7204040c0402380ba126424e849305c6073c18e800d037e152c11180730f0a01e4014825d0c9e17dc011824d12bd008e00682e3275a0aa4011823c80bb124c17181cf063a01742a5854101424eb408e814e80bb034c17181cf063a0c82026c24f27b10036171840300ba01342ca8003005e003425a8613079200540d9405d809a0b8c02e805f000a009c04280670aa619242a891bd1ed1019e026805f000a0214013805d05c606fc0e08213250a051478191d1062a3ca400184ff0949017e02e804d05c6017c161816700c646f402682e3004e021440a800702aa481c17440638932009c2a6405f893201748768c4d01762c6202ec05d000a0d24020405d8c5a1ce4026859505c6000c01780410a061acc3d4806306c61c3c42087f10676017a027c003008101360018015009a00bc359859500ba208c399804d005e013c28e847906ba459c5bb8799096221042d187f708f501760178f7b1e9e1e5404f80c4809f013401786b31ef616541718015090a1ccc411879500e101362ca8f7b002a06cc1a4802f013e463c3b14045979a43d41fd83ff0ca9010600f873900fe010404a8051008a013419d81cc809b0144027808b005e0144027915710821fc49f685951146136c16986b5058617f402e83b106d23e6c9d381e3009a0eec61e824b044604840c4405d87a2128c16d404d8bfa1a841b481e323b60eec048804d044609dc0498184809f0cec26640458a4a00ba020c0990082005c014801f008a1ce40178363012e21043cc803d0816013c23c806b0105013e39c81cf005e0d8c04b884100ba211c3d3883f1fbe1e641a384d309a21154262824f0102013c3fe865d0cbe13f40c584c8809f093c04081bd0376093c39c81cf063a0074033806d013a13249ba804e813b1994168809d09f9013e0dc812703262e7c18b804f0c8e0a6c64481ff1b0d020639c81cf00ce0e52036c64b0a7e3b12033c739003a073c18e82bb04b60e449ec92211d3e150c72d405d8fe21e643c9802f06c61114257806705a61a3c451905b17ba1d5c9f6811702560fc482b84dd03aa0bb200bc099002e0104014805d068e108202ec739005e0d8c04b88470f4e21043cc80170bf6126400f80a50052073c12780c900da1ad482d916503e6049c02e81b9275a0e5415d93d880bb1ce400b84990052007c02e802f0d6a0b4c1b1809710821e6418485fb0192211c3d3868f068e116420a86130101005e2fd801f00821ce40e7831d098a032400b40818c3e17ec10d83630846073c18e8381180a16541f8802b25e242d4027927505760a6c246839503fe02043e34017805e112c2928455089e009c00b9246808300bc1b18029003e1ce40e7831d04fa01e4020844b0a4a3b8c0158543226a0f7a020c739008201761a384ae808300bc1b18739003e0c740e7827d00f2321c1a3868f083e019c08684188063184c2068f530061007e0018739003e0104053805d082212bc0458066814f007c0018739014d017600f80c7000600bc39c833d039a0b6c266851d22d621043e68003005e031c28e81250d4a04b438b80731226381c26d8c030a861c3402e40c780061ce400f8094812f00bc8ab8096813b05840434097805e45ac23c402f805e00a404b809c805f00bc04bc015003e025a061c0570e7d02f624c85fb0c9a0a9c5bc40758052061c03a855509c6050a020c0750082442c0024075830e049424e8151049607844a492d105e24064667823b0211010603a8187024a01042fe86a50286138c42990350526294411980fd01b6002203ac187093202b403a8142811f0d8c047400d801a0332017c00d005d027e006809e808700340214017801a005a05bc00d159901460068050816b00341fa40a7801a1002051c00d07c9027600680fe813300342264097801a13e204ac00d09e5004e0068012811f0034276408b801a120a043c00d2205021600682b680ff003426a407d801a0df203cc00d06fd012e880804a80ef0034007822f06f901d624b871480e30d8c26584e1070a112a02fc1cd0ec6124201ec003007a003422d401f801a007a01ec0030079016e0928949228e3db40c483232676061c043403d88662a041ae852b00be45f4038843d007a001421c403d8a561c2407c840d00b600f2038c52b06ba017c8be88410f32459c21788450eee1f3409686b50e123dec21c84a301f2136401e83c100b644142038161036e02c4249939e80bf14ac38485bf0c2610f47bd843901f200f48ab805b908220fc3cc8fdf22ce44dc8f5842e808b000c07681d080770b0c0b6934900560c740e7802d80ca4f82015c01d001a0dfc00e802d219648bc96a82c3001a00ac17c402f8006))) (q (q (ReplayFast.packedGroup 5 0x47bc0df84e7002a005c08f801f230a406402d4017801a005400b800300a1005e0df806f0052005c09087f2802f005c00d80bc802f06fc2738017230a006e00191e70081005e0df84e7000a005c0278554802f06fc00a831d0c8a19244e04013933a088c438400f947201f41a9400d802a0b8c00b8025001e0074059800d0026108c0e7831d00364694057802d05e60f7a00dc1cf063a019401583de802700342118025002e02cc007801b00460b8c0e7831d0382150c05783d6801b009400b921f003a006c011800d007a053422180130a8605e433f80b6802700f40128017243e0534221800f05c6008c05481ef039e0c7400988ef005605ec0a54013804a003c00e8013069a023a016d24902950076012824f0c3e003c00b802305c6073c18e800d066a42d490f80b3003a05a433c81d71e960ae40239349039600f41e683992571009601182e3001a00942af82c2804b0b8c18e81cf1472005c772802180f6013a00bc023001a005c2af802900f9005e03c82e305860084201861f001a009490b8003002d009617184030046003400180410caa002401d402185c60b0c127801d0de6187c00d81cf063a021c01082e1037e150c098895e8043006c01182e3039e0c745eb9101030204d409b8059272d006e171801b004201cc03c800f0039008600d802305c6073c18e800d00420064177807300f2093c0128d7f1b0a361c6c18d4d07de13c40d180b51a7214ac6c491010a9234c49348d80804b0bbc0129111020a0cda012c237034e04fa010c01b00460b8c0e7831d001a01cc03c800f04fa00940bc817717d6085c01680211dea3c0468a8b9707de201c01a92ae805b28f400682e31afe361c6758d391a620fbc06b842d02760bac2468d6d0f8e488404d8d7080432fac0d68df708a20082012d38d0a9d00860bc8beb042e33cc8dc92ae8037008c17181cf063a009400d804b0085006e010801b004a0b8c8d9802d006e45fa016c31f03d9008600d802525760b8c18e82f88037009401182e3005a429c1718023004a00b40e7831d01c646cc8458fd105463d9c2218021058e00f41e6805303da006c11180a307fa28742a64053a20244440c0402d8032073c18e802d039e0c74025c04b0232014a025cd851dc606ac0cc8dfd17d639da021c019005b021405c40258046003430e802d004a008c17181cf063a0034021804b273a00f40518d0c80970034171831d039e008c012804303f600940bd861d00460b8c18e800d0096106c134855f147223ba025c61d25be4b5c8d240438c3a1be400786e5007a010c1e6841b234a4b7a021c6f902d2010c90f805480871b9430e84730bce) (ReplayFast.packedGroup 4 0x1040038009002e00f40089285004e3da2008c00d000a002c001844b005e14742058007002a010400080830d52005c32a93c508fe124c0a882c3088a12cc1b182bd0c461f0c26284410162081c026400f815a09d2003c003001a001c01e800b001e1394041801709c609740088be7000a00bc020844b088a13143548363081617d47aa81cf192d001e006800b001e139400b84e304ba0044002807f000e000c01780410896111420784c5089e030c2ab85ef0482147401884b2801f0014027800d002617ec24c80a50016005c00a87070106015c8c280330746176c8e6800f02f20eca009c00d0016005c00a87070106001401e80190496097401088050012004c16185510c9218dc32183b90df214641a180890b0a141c26b85ed0aae1094001802f088a131435486148033001424e804f002700242aa400b800a005c00f81250016201480c8013131a0544024855503b20022009c00b224612ac092901921ea001400f8805002e0114654804920d2023443c806300c1002e0928221000a007c271800b0026006406780750ab90066002801f09c6002c00980091381004e2fd8499014a00fc089400b89c6049411080170496004c4ce800706461d82002c0050032100c8f785390d4a12a409288530bf602949c4800b0156098200bc4e7002e)) (q (ReplayFast.packedGroup 2 0x104000802f0012182c30f861d0c3241941b184c50966110442187c106cd002600680050016000c225802f0a3a128c0208015001200f404186a9000e005c0088595250a0bd41a7870f108620fc3fd8fdf200a004c249906900ee25642fb8445084e00e49b3840e802700340058015000a000c225802f0a3a) (ReplayFast.packedGroup 1 0xd000a002c003800300820004004800f00ae111415e84c4801300340058003089e0034002800b0006112c01e840b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28290 : (runProg 6 (evenMask 217) (s28290,get4 s28290 0) p28290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h64 h78 h91 h96 h106 h107 h112 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28290 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z942,Z5146,Z942,Z942⟩,⟨(R u68 Z1862 68),Z6189,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2785 117),Z7259,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4182,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1132,(R Z5354 u107 107),Z1132,Z1132⟩,⟨Z2034,Z6486,Z2034,Z2034⟩,⟨(R u121 Z2942 121),(R Z7473 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4398,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z5540,Z1358,Z1358⟩,⟨Z2336,(R Z6792 u64 64),Z2336,Z2336⟩,⟨(R Z3179 u64 64),Z7730,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4685,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5837,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2635,Z6987,Z2635,Z2635⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z5182,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1919,Z6260,Z1919,Z1919⟩,⟨(R u117 Z2843 117),Z7290,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4256 u91 91),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1164,Z5391,Z1164,Z1164⟩,⟨Z2083,Z6592,Z2083,Z2083⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7521 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4480 u107 107),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1444 u91 91),Z5578,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2415,(R Z6862 u64 64),Z2415,Z2415⟩,⟨Z3259,(R (R Z7814 u64 64) u110 110),Z3259,Z3259⟩⟩,⟨⟨(R u15 Z717 15),Z4732,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1700 65),Z5994,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2690,(R (R Z7033 u64 64) u110 110),Z2690,Z2690⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3883,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5226 u107 107),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1973,Z6338,Z1973,Z1973⟩,⟨(R u120 Z2900 120),(R Z7349 u110 110),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z329 u79 79),Z4301,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1209,(R (R Z5422 u91 91) u107 107),Z1209,Z1209⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6652 u64 64),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z3036 121),Z7637,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4524,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u30 Z1505 30),Z5693,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u112 Z2489 112),Z6912,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3331⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z5082,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1765,Z6054,Z1765,Z1765⟩,⟨(R u53 Z2729 53),Z7177,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4143,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u30 Z1093 30),(R Z5316 u91 91),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2009,Z6402,Z2009,Z2009⟩,⟨(R u57 Z2921 57),(R Z7422 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4340 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),(R Z5487 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6708 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3100,(R Z7701 u110 110),Z3100,Z3100⟩⟩,⟨⟨Z599,(R Z4616 u107 107),Z599,Z599⟩,⟨(R u32 Z1562 32),Z5752,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6940,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3382⟩,⟨⟨Z901,Z5107,Z901,Z901⟩,⟨(R u4 Z1825 4),Z6110,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),(R Z7201 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3797,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z956,(R Z5160 u107 107),Z956,Z956⟩,⟨(R u53 Z1874 53),Z6210,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2789 117),(R Z7264 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4196 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1141,Z5360,Z1141,Z1141⟩,⟨(R (R Z2054 u48 48) u56 56),Z6498,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z2946,(R Z7482 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z430 65),Z4409,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1367,(R Z5554 u107 107),Z1367,Z1367⟩,⟨(R Z2345 u110 110),Z6823,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3211,(R Z7781 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4692,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u32 Z1612 32),Z5866,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2658,(R Z6991 u64 64),Z2658,Z2658⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z5192,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,Z6282,Z1937,Z1937⟩,⟨(R u117 Z2847 117),Z7298,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4266,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1172,Z5396,Z1172,Z1172⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6614 u110 110),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3000 57),(R Z7566 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z499 15),Z4490,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u30 Z1452 30),Z5585,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u15 Z2419 15),(R Z6877 u64 64),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u120 Z3292 120),(R Z7831 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u15 Z721 15),(R Z5064 u107 107),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1734 u42 42),Z6010,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 Z2698 120),Z7044,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3910,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),Z5232,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1977,Z6350,Z1977,Z1977⟩,⟨(R u120 Z2904 120),Z7365,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z334,Z4305,Z334,Z334⟩,⟨(R u120 Z1218 120),(R Z5429 u91 91),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6666,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R Z3074 u64 64),Z7657,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4545,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5719 u107 107),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u112 Z2499 112),(R Z6916 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3341⟩,⟨⟨(R u65 Z845 65),(R Z5088 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z6070,Z1782,Z1782⟩,⟨(R u53 Z2736 53),(R Z7184 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4156 u107 107),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1114,(R Z5325 u91 91),Z1114,Z1114⟩,⟨Z2016,Z6430,Z2016,Z2016⟩,⟨(R u121 Z2930 121),(R Z7430 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4361 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1302,Z5521,Z1302,Z1302⟩,⟨(R u106 Z2282 106),Z6719,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3104,(R Z7708 u110 110),Z3104,Z3104⟩⟩,⟨⟨(R u78 Z631 78),Z4632,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u15 Z1567 15),(R Z5804 u107 107),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2582,Z6944,Z2582,Z2582⟩,Z3413⟩,⟨⟨Z911,Z5113,Z911,Z911⟩,⟨(R u4 Z1833 4),Z6126,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,Z7224,Z2753,Z2753⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z968 u91 91),Z5166,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1903 117),Z6224,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2819 53),(R Z7277 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4224,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1153,Z5365,Z1153,Z1153⟩,⟨(R u120 Z2059 120),Z6514,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2951 57),(R Z7487 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4416,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u32 Z1401 32),Z5560,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6833,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R Z3235 u64 64),(R Z7790 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z709 15),Z4708,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5958,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2662,(R Z7008 u64 64),Z2662,Z2662⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3873,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5199 u107 107),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1949,Z6302,Z1949,Z1949⟩,⟨(R u120 Z2892 120),Z7304,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z281,(R Z4278 u107 107),Z281,Z281⟩,⟨Z1177,Z5409,Z1177,Z1177⟩,⟨(R u121 Z2128 121),(R Z6628 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3010 57),(R Z7587 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4502,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1495 u94 94),Z5658,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u112 Z2430 112),Z6890,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u120 (R u112 Z3298 112) 120),(R Z7842 u64 64),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨(R u15 Z725 15),Z5071,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u106 Z1743 106),(R Z6028 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u120 Z2705 120),(R Z7117 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3938 u107 107),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1065 117),Z5263,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1986,Z6374,Z1986,Z1986⟩,⟨(R u120 Z2908 120),(R Z7382 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u4 Z341 4),Z4310,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,(R (R Z5455 u91 91) u107 107),Z1235,Z1235⟩,⟨Z2198,Z6682,Z2198,Z2198⟩,⟨Z3085,(R Z7677 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u68 Z580 68),Z4552,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1554 32),(R Z5724 u107 107),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6925,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,Z3355⟩,⟨⟨Z882,(R Z5094 u91 91),Z882,Z882⟩,⟨Z1790,(R Z6086 u110 110),Z1790,Z1790⟩,⟨(R u117 Z2740 117),Z7191,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4167,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1123 u94 94),(R Z5331 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2023,(R Z6445 u64 64),Z2023,Z2023⟩,⟨(R u121 Z2934 121),Z7437,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4368 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1335 u94 94),Z5527,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2299,Z6737,Z2299,Z2299⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7717 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4642,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u15 Z1572 15),(R Z5814 u107 107),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2602,Z6960,Z2602,Z2602⟩,Z3422⟩,⟨⟨Z916,Z5132,Z916,Z916⟩,⟨(R u4 Z1838 4),(R Z6154 u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2761 53),(R Z7237 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),Z5171,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1911 117),Z6238,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7284,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z249 u14 14),Z4245,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1158,(R Z5382 u107 107),Z1158,Z1158⟩,⟨(R u120 (R u112 Z2070 112) 120),(R Z6530 u64 64),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u121 Z2974 121),Z7513,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4470,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1436,Z5565,Z1436,Z1436⟩,⟨Z2401,Z6853,Z2401,Z2401⟩,⟨Z3255,(R Z7796 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u15 Z713 15),Z4726,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1689 65),Z5974,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2670,(R Z7026 u64 64),Z2670,Z2670⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3877,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5208 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1963,Z6322,Z1963,Z1963⟩,⟨(R u120 Z2896 120),Z7332,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z304,Z4291,Z304,Z304⟩,⟨Z1181,Z5416,Z1181,Z1181⟩,⟨(R u106 Z2177 106),Z6642,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3014 57),(R Z7617 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z546,Z4508,Z546,Z546⟩,⟨Z1499,(R Z5678 u107 107),Z1499,Z1499⟩,⟨(R u112 Z2485 112),Z6906,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R u120 (R u112 Z3307 112) 120),(R (R Z7850 u64 64) u110 110),(R u120 (R u112 Z3307 112) 120),(R u120 (R u112 Z3307 112) 120)⟩⟩,⟨⟨Z758,Z5076,Z758,Z758⟩,⟨Z1750,Z6038,Z1750,Z1750⟩,⟨Z2716,(R Z7144 u64 64),Z2716,Z2716⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3966,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u30 Z1081 30),Z5290,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2003,Z6390,Z2003,Z2003⟩,⟨(R u57 Z2914 57),(R Z7396 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4324 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),(R (R Z5478 u91 91) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2215,(R (R Z6698 u64 64) u110 110),Z2215,Z2215⟩,⟨Z3096,(R Z7686 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u68 Z587 68),(R Z4610 u107 107),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1558 32),Z5741,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6934,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3373⟩,⟨⟨Z891,(R Z5101 u91 91),Z891,Z891⟩,⟨(R Z1815 u107 107),(R Z6099 u64 64),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2744 117),Z7197,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4177,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1127 u94 94),Z5337,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2027,Z6450,Z2027,Z2027⟩,⟨(R u121 Z2938 121),(R Z7443 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4387 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1339 u94 94),(R Z5533 u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2319,(R Z6763 u64 64),Z2319,Z2319⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7724,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4676,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5826,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2611,(R Z6981 u64 64),Z2611,Z2611⟩,Z3467⟩,⟨⟨Z932,Z5140,Z932,Z932⟩,⟨(R u68 Z1854 68),Z6174,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7243,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3789,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z944,Z5147,Z944,Z944⟩,⟨(R u68 Z1863 68),Z6200,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2786 117),Z7260,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4184,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,Z5355,Z1135,Z1135⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z6490 u64 64),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u121 Z2943 121),Z7476,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4400,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1363,Z5541,Z1363,Z1363⟩,⟨Z2339,Z6795,Z2339,Z2339⟩,⟨(R Z3205 u110 110),(R Z7731 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4686,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5854,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2639,(R Z6988 u110 110),Z2639,Z2639⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z5184,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,Z6262,Z1924,Z1924⟩,⟨(R u117 Z2844 117),(R Z7291 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4257,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1165,Z5392,Z1165,Z1165⟩,⟨(R u57 Z2095 57),(R Z6600 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2981 121),(R Z7551 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4482,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5579,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u15 Z2416 15),(R Z6868 u64 64),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3260,(R Z7822 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u15 Z718 15),Z5057,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u65 Z1703 65),Z5998,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2693 120),Z7034,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3884,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),Z5227,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1974 u110 110),Z6342,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u120 Z2901 120),Z7350,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z330,Z4302,Z330,Z330⟩,⟨Z1211,(R Z5423 u91 91),Z1211,Z1211⟩,⟨(R (R u106 Z2185 106) u110 110),Z6654,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z3052,(R Z7639 u110 110),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z557 4),Z4532,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u30 Z1507 30),Z5705,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u112 Z2490 112),(R Z6913 u110 110),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3335⟩,⟨⟨(R u1 Z814 1),Z5085,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,Z6058,Z1771,Z1771⟩,⟨(R u53 Z2731 53),Z7179,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4144,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1103,(R (R Z5318 u91 91) u107 107),Z1103,Z1103⟩,⟨Z2010,Z6406,Z2010,Z2010⟩,⟨(R u57 Z2926 57),Z7423,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4348 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,(R Z5500 u91 91),Z1288,Z1288⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6710 u64 64),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3101,Z7702,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z612 15),(R Z4620 u107 107),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5793 u107 107),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2560,Z6941,Z2560,Z2560⟩,Z3384⟩,⟨⟨Z903,Z5109,Z903,Z903⟩,⟨(R u4 Z1827 4),Z6114,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),Z7212,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u91 91),(R Z5162 u107 107),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1879 53),Z6214,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2806,Z7269,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z208 65),Z4208,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1146,Z5361,Z1146,Z1146⟩,⟨(R (R Z2055 u48 48) u56 56),Z6500,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z2947 57),(R Z7483 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4412,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1394,(R Z5556 u107 107),Z1394,Z1394⟩,⟨(R Z2346 u110 110),(R Z6828 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3232 u64 64),Z7784,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4700,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u32 Z1614 32),Z5868,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2659,Z7003,Z2659,Z2659⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z5193 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1938,Z6286,Z1938,Z1938⟩,⟨(R u117 Z2848 117),Z7300,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4268,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1174,Z5405,Z1174,Z1174⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6618,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3001 57),Z7575,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z505 15),Z4491,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1473,Z5586,Z1473,Z1473⟩,⟨(R u15 Z2420 15),(R (R Z6880 u64 64) u110 110),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u112 Z3293 112),(R Z7832 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u15 Z722 15),Z5065,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1735,Z6018,Z1735,Z1735⟩,⟨(R u120 Z2699 120),Z7050,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3914 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),Z5233,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1981,Z6354,Z1981,Z1981⟩,⟨(R u120 Z2905 120),(R Z7366 u110 110),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u4 Z335 4),Z4306,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1221 120),(R Z5430 u91 91),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2193,(R Z6670 u64 64),Z2193,Z2193⟩,⟨(R Z3075 u64 64),(R Z7659 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4546,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5720 u107 107),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u112 Z2500 112),Z6917,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3351⟩,⟨⟨(R u65 Z851 65),(R Z5090 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z6074,Z1787,Z1787⟩,⟨(R u117 Z2737 117),Z7185,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4157,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1115,(R Z5326 u91 91),Z1115,Z1115⟩,⟨Z2018,(R Z6434 u110 110),Z2018,Z2018⟩,⟨(R u121 Z2931 121),Z7431,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4362 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u30 Z1305 30),(R Z5523 u107 107),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u112 Z2285 112),Z6720,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7711 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4638,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1568,(R Z5805 u107 107),Z1568,Z1568⟩,⟨Z2583,(R Z6945 u64 64),Z2583,Z2583⟩,Z3415⟩,⟨⟨Z913,Z5114,Z913,Z913⟩,⟨(R u4 Z1834 4),Z6138,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2758 53),(R Z7226 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3809,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),Z5167,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1905 117),Z6226,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2820 53),(R Z7279 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4232,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1154,Z5368,Z1154,Z1154⟩,⟨(R u120 (R u112 Z2064 112) 120),(R Z6518 u110 110),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u57 Z2953 57),(R Z7500 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4418,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1404,Z5561,Z1404,Z1404⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R Z6835 u110 110),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3237,(R Z7791 u110 110),Z3237,Z3237⟩⟩,⟨⟨(R u15 Z710 15),Z4721,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 Z1623 32),Z5962,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2665,(R Z7015 u64 64),Z2665,Z2665⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3874,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),Z5200,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1951,Z6306,Z1951,Z1951⟩,⟨(R u120 Z2893 120),(R Z7306 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4280 u107 107),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1178,Z5410,Z1178,Z1178⟩,⟨(R u106 Z2164 106),Z6630,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3011 57),Z7602,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4504,(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R Z1496 u94 94),Z5660,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u112 Z2435 112),(R Z6900 u64 64),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u120 Z3301 120),(R Z7843 u110 110),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u15 Z728 15),Z5072,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1744,Z6030,Z1744,Z1744⟩,⟨Z2706,Z7119,Z2706,Z2706⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3942,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),Z5266,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1995,Z6378,Z1995,Z1995⟩,⟨(R u120 Z2909 120),(R Z7387 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u4 Z345 4),Z4312,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),(R Z5461 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R Z6688 u64 64),Z2207,Z2207⟩,⟨Z3088,(R Z7681 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z581 68),(R Z4592 u107 107),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1555 32),Z5729,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6926,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,Z3357⟩,⟨⟨Z885,(R Z5096 u91 91),Z885,Z885⟩,⟨Z1792,Z6094,Z1792,Z1792⟩,⟨(R u117 Z2741 117),Z7193,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4168,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1124 u94 94),Z5332,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2024,(R Z6446 u64 64),Z2024,Z2024⟩,⟨(R u121 Z2935 121),Z7438,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z384,Z4376,Z384,Z384⟩,⟨(R Z1336 u94 94),Z5529,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2302,Z6753,Z2302,Z2302⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7719 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z644,Z4644,Z644,Z644⟩,⟨(R u15 Z1573 15),(R Z5815 u107 107),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2607,(R Z6967 u110 110),Z2607,Z2607⟩,Z3424⟩,⟨⟨Z917,Z5136,Z917,Z917⟩,⟨(R u68 Z1848 68),Z6162,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2762 53),Z7239,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),Z5178,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1913 117),Z6242,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7286 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z250 u14 14),Z4246,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1160,(R Z5387 u107 107),Z1160,Z1160⟩,⟨(R u112 Z2071 112),(R Z6532 u64 64),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7514,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4472,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5572,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2412,(R Z6855 u64 64),Z2412,Z2412⟩,⟨Z3256,Z7798,Z3256,Z3256⟩⟩,⟨⟨(R u15 Z714 15),Z4728,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1692 65),Z5978,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2674,Z7028,Z2674,Z2674⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3880,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5213 u91 91) u107 107),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1969,Z6326,Z1969,Z1969⟩,⟨(R u120 Z2897 120),Z7334,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z317,Z4292,Z317,Z317⟩,⟨Z1182,Z5417,Z1182,Z1182⟩,⟨(R u106 Z2178 106),Z6646,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3015 57),(R Z7622 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4509,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5681,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u112 Z2486 112),Z6908,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3317,(R (R Z7851 u64 64) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5077,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u106 Z1752 106),Z6042,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2721 53),(R (R Z7169 u64 64) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4126,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u30 Z1087 30),Z5311,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2005,Z6394,Z2005,Z2005⟩,⟨(R u57 Z2916 57),Z7400,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4328 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),(R (R Z5479 u91 91) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z6702,Z2242,Z2242⟩,⟨Z3097,(R Z7687 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u68 Z589 68),(R Z4612 u107 107),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5745,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6935,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3375⟩,⟨⟨Z895,Z5103,Z895,Z895⟩,⟨(R Z1816 u107 107),(R Z6100 u64 64),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2745 117),(R Z7198 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4178,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1128 u94 94),Z5338,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2028,Z6466,Z2028,Z2028⟩,⟨(R u121 Z2939 121),Z7458,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4388 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1340 u94 94),Z5534,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2320,Z6781,Z2320,Z2320⟩,⟨Z3158,(R Z7726 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z683 78),Z4682,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5830,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2613,Z6983,Z2613,Z2613⟩,Z3488⟩,⟨⟨Z935,Z5142,Z935,Z935⟩,⟨(R u68 Z1857 68),Z6178,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7244 u110 110),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3791,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z947,(R Z5157 u107 107),Z947,Z947⟩,⟨(R u68 Z1864 68),Z6202,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2787 117),(R Z7261 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4186,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1136,Z5357,Z1136,Z1136⟩,⟨(R Z2052 u48 48),(R Z6492 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2944 121),(R Z7478 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4402,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1364,(R Z5551 u107 107),Z1364,Z1364⟩,⟨(R Z2342 u110 110),(R Z6805 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7775 u64 64),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4688,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5860,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2645,Z6989,Z2645,Z2645⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z5190,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1933,Z6266,Z1933,Z1933⟩,⟨(R u117 Z2845 117),(R Z7292 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4258,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1167,Z5394,Z1167,Z1167⟩,⟨(R u57 Z2100 57),Z6602,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7556 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4484,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R Z1446 u96 96),Z5580,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u15 Z2417 15),Z6871,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3261,(R Z7827 u110 110),Z3261,Z3261⟩⟩,⟨⟨(R u15 Z719 15),Z5059,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1706,Z6002,Z1706,Z1706⟩,⟨Z2696,(R Z7035 u64 64),Z2696,Z2696⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3885,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),Z5229,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1975 u110 110),(R Z6346 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u120 Z2902 120),(R Z7352 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R Z332 u79 79),Z4303,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u120 Z1212 120),(R Z5426 u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u106 Z2186 106),(R Z6658 u110 110),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3072,Z7640,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z560 4),Z4536,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u30 Z1509 30),Z5707,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u112 Z2497 112),Z6914,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3337⟩,⟨⟨(R u65 Z840 65),Z5086,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1777,Z6065,Z1777,Z1777⟩,⟨(R u53 Z2732 53),Z7181,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4148,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1105,(R Z5319 u91 91),Z1105,Z1105⟩,⟨Z2012,Z6422,Z2012,Z2012⟩,⟨(R u57 Z2928 57),Z7425,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4352 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u30 Z1299 30),(R Z5506 u91 91),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6712 u64 64),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3102,(R Z7704 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u15 Z614 15),Z4626,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1564,(R Z5794 u107 107),Z1564,Z1564⟩,⟨Z2576,(R Z6942 u110 110),Z2576,Z2576⟩,Z3408⟩,⟨⟨Z905,Z5110,Z905,Z905⟩,⟨(R u4 Z1828 4),Z6118,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),Z7216,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3805,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,(R Z5163 u107 107),Z966,Z966⟩,⟨(R u53 Z1885 53),(R Z6218 u110 110),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2817 53),(R Z7274 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4212,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1150,Z5362,Z1150,Z1150⟩,⟨(R (R Z2056 u48 48) u56 56),Z6506,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z2948 57),(R (R Z7485 u64 64) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z440,Z4414,Z440,Z440⟩,⟨(R u32 Z1395 32),(R Z5557 u107 107),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2347,Z6830,Z2347,Z2347⟩,⟨(R Z3233 u64 64),(R Z7786 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z4701,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5872,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2660,(R Z7005 u110 110),Z2660,Z2660⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z5194,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1939,Z6294,Z1939,Z1939⟩,⟨(R u120 Z2890 120),Z7301,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u78 Z274 78),Z4272,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1175,Z5406,Z1175,Z1175⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6622,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3002 57),(R Z7577 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4492,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1485,Z5655,Z1485,Z1485⟩,⟨(R u15 Z2421 15),(R Z6882 u64 64),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u120 Z3295 120),(R (R Z7839 u64 64) u110 110),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u15 Z723 15),Z5067,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1736 u42 42),Z6022,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2703 120),Z7065,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3926,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),Z5234,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1982,Z6358,Z1982,Z1982⟩,⟨(R u120 Z2906 120),Z7367,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u4 Z339 4),Z4307,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u120 Z1224 120),(R (R Z5445 u91 91) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2194,(R Z6672 u64 64),Z2194,Z2194⟩,⟨(R Z3077 u64 64),(R Z7666 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4548,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u30 Z1518 30),(R Z5722 u107 107),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6921,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,Z3352⟩,⟨⟨Z859,(R Z5091 u91 91),Z859,Z859⟩,⟨Z1788,Z6078,Z1788,Z1788⟩,⟨(R u117 Z2738 117),(R Z7187 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4158,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,Z5328,Z1118,Z1118⟩,⟨Z2021,Z6440,Z2021,Z2021⟩,⟨(R u121 Z2932 121),(R Z7433 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4364 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1312,Z5524,Z1312,Z1312⟩,⟨(R u112 Z2287 112),Z6722,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7713,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4640,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u15 Z1570 15),(R Z5808 u107 107),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2585,Z6948,Z2585,Z2585⟩,Z3417⟩,⟨⟨Z914,Z5127,Z914,Z914⟩,⟨(R u4 Z1836 4),Z6142,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2759 53),Z7227,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z5169,Z970,Z970⟩,⟨(R u117 Z1907 117),(R Z6232 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2821 53),Z7280,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4236,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1155,Z5370,Z1155,Z1155⟩,⟨(R u112 Z2067 112),Z6526,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2955 57),Z7501,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4420,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 Z1407 32),Z5563,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6836,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3243,(R (R Z7793 u64 64) u110 110),Z3243,Z3243⟩⟩,⟨⟨(R u15 Z711 15),Z4722,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5966,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2666,Z7019,Z2666,Z2666⟩,Z3572⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3875,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),Z5205,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1957,Z6314,Z1957,Z1957⟩,⟨(R u120 Z2894 120),Z7329,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u15 Z296 15),Z4281,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1179,Z5411,Z1179,Z1179⟩,⟨(R u106 Z2171 106),Z6634,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3012 57),(R Z7604 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),Z4505,(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨(R Z1497 u94 94),Z5661,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2441,Z6901,Z2441,Z2441⟩,⟨(R u112 Z3302 112),(R (R Z7845 u64 64) u110 110),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5073 u91 91),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 Z1746 106),Z6033,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u120 Z2709 120),(R Z7127 u64 64),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3954,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1069 117),(R Z5282 u107 107),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1998,Z6382,Z1998,Z1998⟩,⟨(R u120 Z2910 120),Z7389,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4316 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1244 57),(R (R Z5473 u91 91) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2210,(R Z6690 u110 110),Z2210,Z2210⟩,⟨Z3094,(R Z7682 u110 110),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z583 68),(R Z4597 u107 107),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5730,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6929,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,Z3359⟩,⟨⟨Z887,(R Z5099 u91 91),Z887,Z887⟩,⟨(R Z1813 u107 107),(R Z6097 u64 64),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2742 117),Z7195,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4169,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,Z5334,Z1125,Z1125⟩,⟨Z2025,(R Z6447 u64 64),Z2025,Z2025⟩,⟨(R u121 Z2936 121),Z7439,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z387,Z4380,Z387,Z387⟩,⟨(R Z1337 u94 94),Z5530,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2316,Z6755,Z2316,Z2316⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7720,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4648,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1594,(R Z5816 u107 107),Z1594,Z1594⟩,⟨Z2608,(R Z6970 u64 64),Z2608,Z2608⟩,Z3460⟩,⟨⟨Z921,Z5137,Z921,Z921⟩,⟨(R u68 Z1851 68),(R Z6166 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2763 53),Z7241,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),Z5180,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1914 117),Z6250,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7287 u110 110),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z251,Z4248,Z251,Z251⟩,⟨Z1161,(R Z5388 u107 107),Z1161,Z1161⟩,⟨(R u120 (R u112 Z2073 112) 120),Z6578,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7518 u110 110),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4477 u107 107),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R Z1442 u91 91) u96 96),Z5575,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2413,Z6858,Z2413,Z2413⟩,⟨Z3257,(R Z7802 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R u15 Z715 15),Z4729,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u65 Z1694 65),Z5982,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2681,(R Z7030 u64 64),Z2681,Z2681⟩,Z3579⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3881,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1018,(R Z5219 u91 91),Z1018,Z1018⟩,⟨(R Z1971 u110 110),Z6330,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 Z2898 120),(R Z7342 u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z323,Z4293,Z323,Z323⟩,⟨(R u32 Z1184 32),(R Z5419 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u106 Z2182 106),(R Z6649 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z3026 121),(R Z7631 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4512,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5685,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u112 Z2487 112),Z6910,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3321,(R Z7852 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5079 u107 107),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u106 Z1755 106),Z6046,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2724 53),(R Z7171 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4136,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,Z5312,Z1088,Z1088⟩,⟨Z2007,(R Z6398 u64 64),Z2007,Z2007⟩,⟨(R u57 Z2917 57),Z7412,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4334 u91 91) u107 107),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),(R Z5485 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6705 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3098,Z7699,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z590 68),(R Z4613 u107 107),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1560 32),Z5750,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6937,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3376⟩,⟨⟨Z897,Z5104,Z897,Z897⟩,⟨(R Z1817 u107 107),Z6102,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2747 117),Z7199,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3733⟩⟩,⟨⟨⟨Z175,Z4180,Z175,Z175⟩,⟨Z1129,Z5339,Z1129,Z1129⟩,⟨Z2029,Z6470,Z2029,Z2029⟩,⟨(R u121 Z2940 121),(R Z7460 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z410,Z4389,Z410,Z410⟩,⟨Z1349,Z5536,Z1349,Z1349⟩,⟨Z2321,Z6782,Z2321,Z2321⟩,⟨(R u30 Z3177 30),(R Z7727 u110 110),(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩,⟨⟨(R u78 Z689 78),Z4683,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5835,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2623,Z6985,Z2623,Z2623⟩,Z3493⟩,⟨⟨Z938,Z5143,Z938,Z938⟩,⟨(R u68 Z1859 68),Z6182,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7245,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3792,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z950,(R Z5159 u107 107),Z950,Z950⟩,⟨Z1871,Z6206,Z1871,Z1871⟩,⟨(R u117 Z2788 117),Z7262,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4188,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1139,Z5358,Z1139,Z1139⟩,⟨(R Z2053 u56 56),Z6497,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2945 121),Z7480,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4404,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1366,(R Z5553 u107 107),Z1366,Z1366⟩,⟨(R Z2344 u110 110),Z6818,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7779,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4689,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u32 Z1611 32),Z5862,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2649,Z6990,Z2649,Z2649⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z5191,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1935,Z6270,Z1935,Z1935⟩,⟨(R u117 Z2846 117),Z7296,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z264,Z4260,Z264,Z264⟩,⟨Z1169,Z5395,Z1169,Z1169⟩,⟨(R u57 Z2102 57),Z6606,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2999,(R Z7565 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z493,Z4489,Z493,Z493⟩,⟨Z1447,Z5584,Z1447,Z1447⟩,⟨Z2418,(R Z6873 u64 64),Z2418,Z2418⟩,⟨Z3263,(R (R Z7829 u64 64) u110 110),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z720 15),Z5061,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1712,Z6006,Z1712,Z1712⟩,⟨(R u120 Z2697 120),(R Z7036 u64 64),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3886,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),Z5230,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1976 u110 110),(R Z6348 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u120 Z2903 120),Z7364,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z333 u79 79),Z4304,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u120 Z1215 120),(R Z5428 u91 91),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6662,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3073 u64 64),(R Z7642 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4544,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5717 u107 107),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u112 Z2498 112),Z6915,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3339⟩,⟨⟨(R u65 Z843 65),Z5087,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,Z6066,Z1779,Z1779⟩,⟨(R u53 Z2735 53),Z7182,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4154 u107 107),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1108,(R Z5324 u91 91),Z1108,Z1108⟩,⟨Z2013,Z6426,Z2013,Z2013⟩,⟨(R u57 Z2929 57),Z7428,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4360 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u30 Z1300 30),(R Z5508 u91 91),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6716,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3103,Z7706,Z3103,Z3103⟩⟩,⟨⟨(R u15 Z615 15),Z4628,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1566,(R Z5795 u107 107),Z1566,Z1566⟩,⟨Z2581,Z6943,Z2581,Z2581⟩,Z3412⟩,⟨⟨Z908,Z5112,Z908,Z908⟩,⟨(R u4 Z1831 4),Z6122,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),Z7220,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u91 91),(R Z5164 u107 107),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1900 117),Z6222,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2818 53),Z7275,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4220 u107 107),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1151,(R Z5364 u107 107),Z1151,Z1151⟩,⟨(R u112 Z2058 112),Z6510,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2950 57),Z7486,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4415,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1398,(R Z5558 u107 107),Z1398,Z1398⟩,⟨Z2356,Z6831,Z2356,Z2356⟩,⟨(R Z3234 u64 64),Z7788,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),Z4704,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5954,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2661,Z7006,Z2661,Z2661⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3868,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),Z5196,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1942,Z6298,Z1942,Z1942⟩,⟨(R u120 Z2891 120),(R Z7303 u110 110),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z277,(R Z4277 u107 107),Z277,Z277⟩,⟨Z1176,Z5407,Z1176,Z1176⟩,⟨(R u121 Z2126 121),(R Z6626 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3003 57),Z7585,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z517,Z4496,Z517,Z517⟩,⟨Z1487,Z5657,Z1487,Z1487⟩,⟨(R u112 Z2429 112),(R Z6883 u64 64),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 Z3296 112),(R Z7841 u64 64),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u15 Z724 15),Z5070,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1738 u42 42),(R Z6026 u64 64),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u120 Z2704 120),Z7086,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3930,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5259 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,Z6366,Z1984,Z1984⟩,⟨(R u120 Z2907 120),(R Z7369 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u4 Z340 4),Z4308,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1229 u96 96),(R Z5452 u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2196,Z6678,Z2196,Z2196⟩,⟨(R Z3078 u64 64),(R Z7672 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4549,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1553,(R Z5723 u107 107),Z1553,Z1553⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6923,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,Z3353⟩,⟨⟨Z864,(R (R Z5093 u91 91) u107 107),Z864,Z864⟩,⟨Z1789,Z6082,Z1789,Z1789⟩,⟨(R u117 Z2739 117),Z7189,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4160,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1121,Z5329,Z1121,Z1121⟩,⟨Z2022,Z6442,Z2022,Z2022⟩,⟨(R u121 Z2933 121),Z7435,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4366 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,Z5526,Z1328,Z1328⟩,⟨Z2295,(R Z6730 u64 64),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7715,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4641,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1571,(R Z5809 u107 107),Z1571,Z1571⟩,⟨Z2598,(R Z6958 u64 64),Z2598,Z2598⟩,Z3420⟩,⟨⟨Z915,Z5130,Z915,Z915⟩,⟨(R u4 Z1837 4),Z6146,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2760 53),Z7235,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),Z5170,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1909 117),Z6234,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2822 53),(R Z7282 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z225,Z4244,Z225,Z225⟩,⟨Z1157,Z5371,Z1157,Z1157⟩,⟨(R u120 Z2068 120),(R Z6529 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2973 121),(R Z7511 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4469,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1435,Z5564,Z1435,Z1435⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6838 u64 64),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3247,(R Z7795 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u15 Z712 15),Z4724,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u1 Z1663 1),Z5970,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,(R Z7021 u64 64),Z2668,Z2668⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3876,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),Z5206,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1962,Z6318,Z1962,Z1962⟩,⟨(R u120 Z2895 120),(R Z7331 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u15 Z301 15),Z4284,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1180,Z5415,Z1180,Z1180⟩,⟨(R u106 Z2176 106),(R Z6638 u110 110),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3013 57),Z7615,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),Z4506,(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨(R Z1498 u94 94),(R Z5677 u107 107),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2453 u79 79) u107 107),Z6902,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨(R u120 (R u112 Z3304 112) 120),(R Z7847 u64 64),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨(R u15 Z731 15),Z5074,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 Z1749 106),Z6034,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u120 Z2710 120),Z7142,(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3962,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1076,(R Z5283 u107 107),Z1076,Z1076⟩,⟨Z2001,(R Z6386 u110 110),Z2001,Z2001⟩,⟨(R u120 Z2911 120),(R (R Z7394 u64 64) u110 110),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4322 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),(R (R Z5476 u91 91) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,(R Z6694 u110 110),Z2212,Z2212⟩,⟨Z3095,(R (R Z7684 u64 64) u110 110),Z3095,Z3095⟩⟩,⟨⟨(R u68 Z586 68),(R Z4604 u107 107),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1557 32),Z5731,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6931 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3372⟩,⟨⟨Z888,(R Z5100 u91 91),Z888,Z888⟩,⟨Z1814,(R Z6098 u64 64),Z1814,Z1814⟩,⟨(R u117 Z2743 117),Z7196,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4172,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1126 u94 94),Z5335,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2026,(R Z6448 u64 64),Z2026,Z2026⟩,⟨(R u121 Z2937 121),Z7441,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4386 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1338,Z5531,Z1338,Z1338⟩,⟨Z2318,Z6761,Z2318,Z2318⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7722 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4674,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5823,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2610,Z6971,Z2610,Z2610⟩,Z3465⟩,⟨⟨Z926,(R Z5139 u107 107),Z926,Z926⟩,⟨(R u68 Z1853 68),Z6170,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7242,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),Z5181,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),Z6258,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7289 u64 64) u110 110),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z253 u14 14),Z4252,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1163,(R Z5389 u107 107),Z1163,Z1163⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6590,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u121 Z2979 121),Z7519,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4478 u107 107),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1443 u91 91) u96 96),Z5576,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u15 Z2414 15),Z6861,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3258,(R Z7807 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u15 Z716 15),Z4730,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1698 65),Z5986,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2689 u56 56),(R Z7031 u110 110),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3591⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨Z1023,Z5223,Z1023,Z1023⟩,⟨(R Z1972 u110 110),(R Z6334 u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 Z2899 120),Z7344,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R Z328 u79 79),Z4296,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1205 u56 56),(R Z5420 u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6650 u64 64),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z3027 121),Z7634,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4520 u107 107),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5686,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u112 Z2488 112),Z6911,(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3327⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z5080,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1761,Z6050,Z1761,Z1761⟩,⟨(R u53 Z2728 53),Z7173,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4142,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u30 Z1090 30),(R Z5315 u91 91),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2008,(R Z6400 u64 64),Z2008,Z2008⟩,⟨(R u57 Z2918 57),Z7420,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4336 u91 91) u107 107),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R Z5486 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2266 u42 42),(R Z6706 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3099,Z7700,Z3099,Z3099⟩⟩,⟨⟨(R u68 Z592 68),(R Z4614 u107 107),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5751,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6939,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3380⟩,⟨⟨Z899,(R Z5106 u107 107),Z899,Z899⟩,⟨(R u4 Z1822 4),Z6106,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),Z7200,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4181,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1130,Z5352,Z1130,Z1130⟩,⟨Z2030,Z6474,Z2030,Z2030⟩,⟨(R u121 Z2941 121),Z7471,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4392,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1353,Z5537,Z1353,Z1353⟩,⟨Z2334,Z6787,Z2334,Z2334⟩,⟨(R u30 Z3178 30),(R (R Z7729 u64 64) u110 110),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4684,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5836,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2634,Z6986,Z2634,Z2634⟩,Z3495⟩,⟨⟨Z940,Z5145,Z940,Z940⟩,⟨(R u68 Z1860 68),Z6186,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2784 117),(R Z7247 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28290 ok28290)
