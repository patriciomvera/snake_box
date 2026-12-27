import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s24972 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026933973798649934) (lf 155653) (lf 155653)) (node (lf 91277957943849737030778894) (lf 1116994970223034426) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134154915823812) (lf 1130507972691607612) (lf 134154915823812) (lf 134154915823812)) (node (lf 2056411) (lf 1153030369411907652) (lf 2056411) (lf 2056411))) (node (node (lf 9731940491) (lf 918836589168787514) (lf 9731940491) (lf 9731940491)) (node (lf 32439015923739) (lf 9298276025712291807322) (lf 32439015923739) (lf 32439015923739)) (node (lf 140751985574048) (lf 1153011673955860492) (lf 140751985574048) (lf 140751985574048)) (lf 3195163)) (node (node (lf 12550627467) (lf 1026922976333217836) (lf 12550627467) (lf 12550627467)) (node (lf 11953940559313576148996) (lf 882783598934523918) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811051) (lf 8191291199919214952470) (lf 811051) (lf 811051)) (lf 3342673)) (node (node (lf 1368103) (lf 981880382318886958) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 1044959918857977888) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 1153043561538371622) (lf 974931) (lf 974931)) (lf 112160790339660))) (node (node (node (lf 106501) (lf 1035953267681312868) (lf 106501) (lf 106501)) (node (lf 3288703017) (lf 927853679196356684) (lf 3288703017) (lf 3288703017)) (node (lf 16711885001) (lf 140750105829436) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902529086) (lf 1153043564356943952) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6420178585566483398790) (lf 113260301566030) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33539064504365) (lf 138000521257008) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108474179749) (lf 6789077437138304417806) (lf 128108474179749) (lf 128108474179749)) (lf 3309863)) (node (node (lf 1548429) (lf 1135020364117164076) (lf 1548429) (lf 1548429)) (node (lf 98531217785703672605851654) (lf 828744801452490774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501029) (lf 6789194540624220913696) (lf 8389501029) (lf 8389501029)) (lf 3514795)) (node (node (lf 7046766631) (lf 927843783054671924) (lf 7046766631) (lf 7046766631)) (node (lf 52232238784583) (lf 1044959919126413348) (lf 52232238784583) (lf 52232238784583)) (node (lf 9224480056518695862450) (lf 1153030368069730352) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 112159246352428))) (node (node (node (lf 598021) (lf 1144050653854679160) (lf 598021) (lf 598021)) (node (lf 11363464596172608782372) (lf 8486529206778466173004) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9224371956382669815962) (lf 1022435875957178438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162371)) (node (node (lf 10805715087) (lf 1135026963469008986) (lf 10805715087) (lf 10805715087)) (node (lf 17114325179) (lf 1022408384273760268) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 1153024868229808142) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277113)) (node (node (lf 105014031999119) (lf 1135043453861691436) (lf 105014031999119) (lf 105014031999119)) (node (lf 7047028805) (lf 828747000475746330) (lf 7047028805) (lf 7047028805)) (node (lf 8523735119) (lf 7231979448788838760480) (lf 8523735119) (lf 8523735119)) (lf 3457387)) (node (node (lf 15637881001) (lf 1144027563506122804) (lf 15637881001) (lf 15637881001)) (node (lf 8191291231262545068174) (lf 140752723427366) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147479) (lf 1153040264211398712) (lf 8121147479) (lf 8121147479)) (lf 1135002772669693998))) (node (node (node (lf 2885902347) (lf 918829992099020846) (lf 2885902347) (lf 2885902347)) (node (lf 1107989974287270038) (lf 9298276019115222040654) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 140202699612319) (lf 140752723837016) (lf 140202699612319) (lf 140202699612319)) (lf 3195149)) (node (node (lf 10604437638) (lf 981880382318559276) (lf 10604437638) (lf 10604437638)) (node (lf 3825606689) (lf 1044912086344032268) (lf 3825606689) (lf 3825606689)) (node (lf 15638257833) (lf 1153049057485979662) (lf 15638257833) (lf 15638257833)) (lf 3260741)) (node (node (lf 11208532131) (lf 8043618181331607306286) (lf 11208532131) (lf 11208532131)) (node (lf 6107537483) (lf 1022413883174158368) (lf 6107537483) (lf 6107537483)) (node (lf 15906513073) (lf 7010555471708161441828) (lf 15906513073) (lf 15906513073)) (lf 3391869)) (node (node (lf 33538393350157) (lf 1144052852273938484) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027432137) (lf 1044959919931719728) (lf 14027432137) (lf 14027432137)) (node (lf 13872496542763149099064) (lf 972880879779774524) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 102263641784378)))) (node (node (node (node (lf 286731) (lf 1144027564110495822) (lf 286731) (lf 286731)) (node (lf 97318524477583) (lf 9150566947541339553850) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232641372183) (lf 1022425979681292348) (lf 52232641372183) (lf 52232641372183)) (node (lf 68726792364093) (lf 1153043563551637572) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1171471) (lf 1026922980225876026) (lf 1171471) (lf 1171471)) (node (lf 94905178115550791936065562) (lf 9371981942711529554020) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 811043) (lf 6936804511016068513804) (lf 811043) (lf 811043)) (lf 3211553)) (node (node (lf 120409073901723) (lf 927853678659469356) (lf 120409073901723) (lf 120409073901723)) (node (lf 13758963909) (lf 1022435872199081998) (lf 13758963909) (lf 13758963909)) (node (lf 1941731) (lf 1153018271965249562) (lf 1941731) (lf 1941731)) (lf 3178841)) (node (node (lf 10847144907794660253702) (lf 9150566940944269787182) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 59929625468941) (lf 1022413883442593828) (lf 59929625468941) (lf 59929625468941)) (node (lf 111830139851395718072385586) (lf 8191183127821809025072) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 119857371365383))) (node (node (node (lf 122887) (lf 1144039658134208517) (lf 122887) (lf 122887)) (node (lf 11879702673) (lf 9150512914241415659596) (lf 11879702673) (lf 11879702673)) (node (lf 51133398278171) (lf 1022425980218163268) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204310257855) (lf 140753058463836) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1187857) (lf 1117005967889727566) (lf 1187857) (lf 1187857)) (node (lf 8389107765) (lf 138003205611608) (lf 8389107765) (lf 8389107765)) (node (lf 9003056068993060733092) (lf 1153006176531857422) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440941)) (node (node (lf 122606352326811) (lf 136347495612460) (lf 122606352326811) (lf 122606352326811)) (node (lf 927851487757353094) (lf 1022425977131155478) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8389500973) (lf 8191147090228696973344) (lf 8389500973) (lf 8389500973)) (lf 3359079)) (node (node (lf 3825606697) (lf 1135009369000722484) (lf 3825606697) (lf 3825606697)) (node (lf 52232104501263) (lf 828753597545512998) (lf 52232104501263) (lf 52232104501263)) (node (lf 8121131061) (lf 1153043562209460272) (lf 8121131061) (lf 8121131061)) (lf 125353386082348))) (node (node (node (lf 598057) (lf 102265185058860) (lf 598057) (lf 598057)) (node (lf 11363716799950966136868) (lf 9372062994310682837068) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 52232909938767) (lf 1044959921408114758) (lf 52232909938767) (lf 52232909938767)) (lf 3416479)) (node (node (lf 11879456909) (lf 1135032461027147876) (lf 11879456909) (lf 11879456909)) (node (lf 17114325167) (lf 1022418279878557708) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 891790797719519246) (lf 1908841) (lf 1908841)) (lf 3473723)) (node (node (lf 7010483411371519295630) (lf 918829986595897390) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13490512069) (lf 1022424877887946778) (lf 13490512069) (lf 13490512069)) (node (lf 2089199) (lf 8191210140623480274976) (lf 2089199) (lf 2089199)) (lf 3359091)) (node (node (lf 3154468899) (lf 1026940568519524404) (lf 3154468899) (lf 3154468899)) (node (lf 8781650092016033906830) (lf 846773493613166640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114800375) (lf 7674701321951836094524) (lf 17114800375) (lf 17114800375)) (lf 9060401204))) (node (node (node (lf 13624254603) (lf 1026916383156109358) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 1117012562409111638) (lf 1515577) (lf 1515577)) (node (lf 14967054497) (lf 140752387334238) (lf 14967054497) (lf 14967054497)) (lf 3162383)) (node (node (lf 3825475609) (lf 1144009971319816236) (lf 3825475609) (lf 3825475609)) (node (lf 1441185969377509408) (lf 693632414584619022) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 136904835899593) (lf 7305739397988488773654) (lf 136904835899593) (lf 136904835899593)) (lf 3227975)) (node (node (lf 8338730055520019054755) (lf 9297996778346138517550) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698520779) (lf 1022420480244023328) (lf 14698520779) (lf 14698520779)) (node (lf 17248690353) (lf 1153030367264423972) (lf 17248690353) (lf 17248690353)) (lf 3539325)) (node (node (lf 90673421238059478307651596) (lf 8486421110491804434490) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712273) (lf 1022420481854636088) (lf 1712273) (lf 1712273)) (node (lf 141303956054201) (lf 140750105575484) (lf 141303956054201) (lf 141303956054201)) (lf 1135009369739460666)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523990) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959783715651750) (lf 9298185936127558189114) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 1022435875286089788) (lf 1777753) (lf 1777753)) (node (lf 14020088513050138345532) (lf 1153040265150922822) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 81605370723237347941498886) (lf 1144016570537721914) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9224227824150620029082) (lf 9298276032309361573990) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859747) (lf 1153025967607234572) (lf 1859747) (lf 1859747)) (lf 3178789)) (node (node (lf 10805797005) (lf 1035940071326973996) (lf 10805797005) (lf 10805797005)) (node (lf 1630279) (lf 140754333843470) (lf 1630279) (lf 1630279)) (node (lf 1958115) (lf 1153025968546758682) (lf 1958115) (lf 1958115)) (lf 3391835)) (node (node (lf 11745419427) (lf 9298185929530488422446) (lf 11745419427) (lf 11745419427)) (node (lf 130306155323533) (lf 1022420480512458788) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007219) (lf 7305757426680649449520) (lf 2007219) (lf 2007219)) (lf 136350046150776))) (node (node (node (lf 1171591) (lf 1117019160485757030) (lf 1171591) (lf 1171591)) (node (lf 3959840803) (lf 1026932871938097228) (lf 3959840803) (lf 3959840803)) (node (lf 104576584825608357357895706) (lf 124807723843652) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249067261)) (node (node (lf 5435957263) (lf 125354929586262) (lf 5435957263) (lf 5435957263)) (node (lf 16912982202) (lf 1022399588180606988) (lf 16912982202) (lf 16912982202)) (node (lf 108203214782563847118798918) (lf 1153009475066789902) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457327)) (node (node (lf 122606352326799) (lf 1035947767908483116) (lf 122606352326799) (lf 122606352326799)) (node (lf 1035941177349128326) (lf 1022439171270885398) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941709) (lf 7305739403486046912544) (lf 1941709) (lf 1941709)) (lf 3178857)) (node (node (lf 11879653543) (lf 1026932871938015284) (lf 11879653543) (lf 11879653543)) (node (lf 122609573945547) (lf 855775195309785126) (lf 122609573945547) (lf 122609573945547)) (node (lf 16980582645) (lf 1153024871048380472) (lf 16980582645) (lf 16980582645)) (lf 138546786959365))) (node (node (node (lf 1646727) (lf 119857371365420) (lf 1646727) (lf 1646727)) (node (lf 16577405079) (lf 1117005965339312206) (lf 16577405079) (lf 16577405079)) (node (lf 1576329145188302926) (lf 1022435876628267088) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3383707)) (node (node (lf 14027202705) (lf 1144040759793533030) (lf 14027202705) (lf 14027202705)) (node (lf 4228358193) (lf 1022424876948422668) (lf 4228358193) (lf 4228358193)) (node (lf 66527500738633) (lf 936826793993306126) (lf 66527500738633) (lf 66527500738633)) (lf 3375425)) (node (node (lf 8191210140627843072142) (lf 1026916379263402030) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14027399365) (lf 1022435873004388378) (lf 14027399365) (lf 14027399365)) (node (lf 16040911055) (lf 8560181050895361425440) (lf 16040911055) (lf 16040911055)) (lf 3252619)) (node (node (lf 12550791339) (lf 1117018059967332404) (lf 12550791339) (lf 12550791339)) (node (lf 1513254010252492816) (lf 1022424879364341808) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2089207) (lf 8560145037491505184828) (lf 2089207) (lf 2089207)) (lf 138546787024901))) (node (node (node (lf 13624369291) (lf 1144009973467955246) (lf 13624369291) (lf 13624369291)) (node (lf 8120639513) (lf 1117019159478976598) (lf 8120639513) (lf 8120639513)) (node (lf 17248755921) (lf 140754334580840) (lf 17248755921) (lf 17248755921)) (lf 3293455)) (node (node (lf 50031738707979) (lf 119852807651372) (lf 50031738707979) (lf 50031738707979)) (node (lf 13356277955) (lf 747675610113163278) (lf 13356277955) (lf 13356277955)) (node (lf 909421) (lf 7969840199041750106134) (lf 909421) (lf 909421)) (lf 3408207)) (node (node (lf 88253503491431971867082756) (lf 9298077843139431333934) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893197963) (lf 1022425977802244128) (lf 13893197963) (lf 13893197963)) (node (lf 1153052362329948336) (lf 1153018272770555942) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 3441023)) (node (node (lf 26941189349391) (lf 927843783591706682) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698569923) (lf 1022431476971077688) (lf 14698569923) (lf 14698569923)) (node (lf 9445854497302812229816) (lf 8560181067388035842110) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 981896878013235276)))) (node (node (node (node (lf 1335435) (lf 1117012563415990362) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 9371981919621785370682) (lf 1450033) (lf 1450033)) (node (lf 12691900403601495359512) (lf 999902478013808700) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153060609606910140) (lf 1153049061244076102) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 113810124972175) (lf 1035940075085283404) (lf 113810124972175) (lf 113810124972175)) (node (lf 1548349) (lf 137998105337868) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280612) (lf 1153035863212032012) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162407)) (node (node (lf 12684845197) (lf 113255469662252) (lf 12684845197) (lf 12684845197)) (node (lf 56630151012419) (lf 738672808904917014) (lf 56630151012419) (lf 56630151012419)) (node (lf 1859755) (lf 1153043560733065242) (lf 1859755) (lf 1859755)) (lf 3277149)) (node (node (lf 1384489) (lf 9298276001523035996206) (lf 1384489) (lf 1384489)) (node (lf 1062962225558880396) (lf 1022431475628900388) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056419) (lf 8191210149419573297200) (lf 2056419) (lf 2056419)) (lf 139648580960261))) (node (node (node (lf 204807) (lf 1144040757645852679) (lf 204807) (lf 204807)) (node (lf 1466531) (lf 1144026463994560588) (lf 1466531) (lf 1466531)) (node (lf 1126021967331868874) (lf 1044959921273897028) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 17249050873)) (node (node (lf 3288604689) (lf 139648580960342) (lf 3288604689) (lf 3288604689)) (node (lf 8523341871) (lf 1022405085738827788) (lf 8523341871) (lf 8523341871)) (node (lf 128108608413863) (lf 7674674275065304383502) (lf 128108608413863) (lf 128108608413863)) (lf 3375413)) (node (node (lf 122606218076311) (lf 1117018059967332396) (lf 122606218076311) (lf 122606218076311)) (node (lf 5973286983) (lf 1022405086678351898) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 7010609512704666730528) (lf 1957999) (lf 1957999)) (lf 3309929)) (node (node (lf 12416524453) (lf 113255469662260) (lf 12416524453) (lf 12416524453)) (node (lf 122609439695047) (lf 1022435873809694758) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007269) (lf 8560181064089500958776) (lf 2007269) (lf 2007269)) (lf 927837189810274350))) (node (node (node (lf 1138699) (lf 138549069316140) (lf 1138699) (lf 1138699)) (node (lf 16577454231) (lf 9298140911126400680014) (lf 16577454231) (lf 16577454231)) (node (lf 17114587343) (lf 1022439175700070488) (lf 17114587343) (lf 17114587343)) (lf 3260681)) (node (node (lf 1237015) (lf 837765192095219756) (lf 1237015) (lf 1237015)) (node (lf 4228259873) (lf 972854491970469900) (lf 4228259873) (lf 4228259873)) (node (lf 15638257893) (lf 1153040261392826382) (lf 15638257893) (lf 15638257893)) (lf 3424579)) (node (node (lf 1319071) (lf 1144009971319865390) (lf 1319071) (lf 1319071)) (node (lf 15638077641) (lf 1022407286104293408) (lf 15638077641) (lf 15638077641)) (node (lf 16040714415) (lf 1153040262600785952) (lf 16040714415) (lf 16040714415)) (lf 3449251)) (node (node (lf 26941055131685) (lf 1135033558256894004) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858316945) (lf 972874283179769904) (lf 114912858316945) (lf 114912858316945)) (node (lf 66527500640313) (lf 8191246184813662093372) (lf 66527500640313) (lf 66527500640313)) (lf 139646432870407))) (node (node (node (lf 9887652990688889487364) (lf 119857371365428) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1531963) (lf 1144052852273938518) (lf 1531963) (lf 1531963)) (node (lf 140752388292816) (lf 6493947545257412608012) (lf 140752388292816) (lf 140752388292816)) (lf 3227927)) (node (node (lf 1270064576834265098) (lf 139646432870444) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 8338874188302428700867) (lf 828740403405979662) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 892971) (lf 1153025968278323222) (lf 892971) (lf 892971)) (lf 3178833)) (node (node (lf 125355601207458) (lf 8412643134799017001006) (lf 125355601207458) (lf 125355601207458)) (node (lf 1679437) (lf 124805307924512) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 8191246172719034187814) (lf 958563) (lf 958563)) (lf 138547525812229)) (node (node (lf 25841409253391) (lf 9150512904345811009594) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443449541) (lf 1044936275599843384) (lf 16443449541) (lf 16443449541)) (node (lf 1007707) (lf 999903577189875774) (lf 1007707) (lf 1007707)) (lf 1135019265344110668))))) (node (node (node (node (node (lf 90119) (lf 1035941173053407310) (lf 90119) (lf 90119)) (node (lf 105015240155307) (lf 1135009369000951866) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232775721031) (lf 882808887701962812) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056379) (lf 1153035866970128452) (lf 2056379) (lf 2056379))) (node (node (lf 13758472331) (lf 927843788423544890) (lf 13758472331) (lf 13758472331)) (node (lf 94905178124558541550665770) (lf 9372063002007264231514) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 827491) (lf 6936768482219049484300) (lf 827491) (lf 827491)) (lf 3244315)) (node (node (lf 14698111115) (lf 1035930175722176556) (lf 14698111115) (lf 14698111115)) (node (lf 11953940561512599404548) (lf 1022424877082640398) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 614443) (lf 1153035863883120662) (lf 614443) (lf 614443)) (lf 3408215)) (node (node (lf 10846892702916925472774) (lf 1116988373153267758) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 59929625501773) (lf 140752723378208) (lf 59929625501773) (lf 59929625501773)) (node (lf 974899) (lf 1153049059096592422) (lf 974899) (lf 974899)) (lf 113260301967438))) (node (node (node (lf 303109) (lf 1117018059967332359) (lf 303109) (lf 303109)) (node (lf 3288702993) (lf 8043708269816829296716) (lf 3288702993) (lf 3288702993)) (node (lf 1794139) (lf 140754334220348) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902398014) (lf 1153049061915164752) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7600770206283894702214) (lf 981897979068366926) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 68723570860085) (lf 138001326563388) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229124) (lf 8191029986742780477454) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326247)) (node (node (lf 103364831690892) (lf 1144027563506122796) (lf 103364831690892) (lf 103364831690892)) (node (lf 98531217821732469624815622) (lf 846759199962005526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693645) (lf 6936768493214165762080) (lf 7315693645) (lf 7315693645)) (lf 3391845)) (node (node (lf 3288670245) (lf 981886979388424244) (lf 3288670245) (lf 3288670245)) (node (lf 44535523106831) (lf 140752723410980) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007157) (lf 1153035865627951152) (lf 2007157) (lf 2007157)) (lf 113258757996588))) (node (node (node (lf 204817) (lf 1144052852877934716) (lf 204817) (lf 204817)) (node (lf 93091568025198314593337380) (lf 9371972922318135263308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725718605901) (lf 124807858061382) (lf 68725718605901) (lf 68725718605901)) (lf 3195139)) (node (node (lf 11879456911) (lf 1144034162723766362) (lf 11879456911) (lf 11879456911)) (node (lf 105015911243935) (lf 792710506875322380) (lf 105015911243935) (lf 105015911243935)) (node (lf 8781695141208057757862) (lf 7674701296663068655630) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359035)) (node (node (lf 122606218043535) (lf 1144050653250650156) (lf 122606218043535) (lf 122606218043535)) (node (lf 5973352521) (lf 1022418280818081818) (lf 5973352521) (lf 5973352521)) (node (lf 8523735087) (lf 7305766425083811184672) (lf 8523735087) (lf 8523735087)) (lf 3506539)) (node (node (lf 1400875) (lf 136347495612468) (lf 1400875) (lf 1400875)) (node (lf 8781587041621250719886) (lf 140754334040102) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800679) (lf 140749837140024) (lf 8523800679) (lf 8523800679)) (lf 1144009971924451374))) (node (node (node (lf 9597722763) (lf 927837191353778222) (lf 9597722763) (lf 9597722763)) (node (lf 1107986675349635222) (lf 9372062995410194464846) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1144036915530023070) (lf 124809468690524) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3244301)) (node (node (lf 2214797335) (lf 1026916379263352876) (lf 2214797335) (lf 2214797335)) (node (lf 1441185969646010416) (lf 1044959917515800588) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 16712016101) (lf 7010483406417541988374) (lf 16712016101) (lf 16712016101)) (lf 3293509)) (node (node (lf 11476967587) (lf 8412553062806469427246) (lf 11476967587) (lf 11476967587)) (node (lf 6107553867) (lf 828750299010629664) (lf 6107553867) (lf 6107553867)) (node (lf 17248886993) (lf 1153018272636338212) (lf 17248886993) (lf 17248886993)) (lf 3416479)) (node (node (lf 33538124849165) (lf 7600977394952135344186) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712333) (lf 140752723509296) (lf 1712333) (lf 1712333)) (node (lf 141303956299961) (lf 8191327249606954909756) (lf 141303956299961) (lf 141303956299961)) (lf 981886982408585274)))) (node (node (node (node (lf 548875) (lf 119855827861590) (lf 548875) (lf 548875)) (node (lf 105015240155279) (lf 9298140900131284402234) (lf 105015240155279) (lf 105015240155279)) (node (lf 103367511432038939215151174) (lf 936852083230507068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675347548) (lf 936857580318883910) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 43433863553039) (lf 1035930179480633402) (lf 43433863553039) (lf 43433863553039)) (node (lf 105016045559979) (lf 9298276031209849946212) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876195) (lf 1153022669072302092) (lf 1876195) (lf 1876195)) (lf 3244321)) (node (node (lf 120409073868939) (lf 112155958018092) (lf 120409073868939) (lf 120409073868939)) (node (lf 15369576645) (lf 124804099964942) (lf 15369576645) (lf 15369576645)) (node (lf 2056429) (lf 1153022670011826202) (lf 2056429) (lf 2056429)) (lf 3227993)) (node (node (lf 10847144907794593103878) (lf 9298140893534214635566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939109294114947140) (lf 828752498033885220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023669) (lf 1153022671488221232) (lf 2023669) (lf 2023669)) (lf 119857371734106))) (node (node (node (lf 188423) (lf 1144039658134208519) (lf 188423) (lf 188423)) (node (lf 97318457376912) (lf 9298086866831360507980) (lf 97318457376912) (lf 97318457376912)) (node (lf 51133398212635) (lf 1022431477776384068) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445881521099734106334) (lf 1153049062854688862) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1140973581) (lf 1135020366399242318) (lf 1140973581) (lf 1140973581)) (node (lf 8389107757) (lf 639588119544446988) (lf 8389107757) (lf 8389107757)) (node (lf 9003074083391570215076) (lf 6789122473134578204686) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457325)) (node (node (lf 88521357582479) (lf 138546787303468) (lf 88521357582479) (lf 88521357582479)) (node (lf 8486430125394151096454) (lf 1022431474689376278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315497005) (lf 1153018272367902752) (lf 7315497005) (lf 7315497005)) (lf 3408231)) (node (node (lf 7046832169) (lf 1144016568389681204) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644900102929465414) (lf 1022418281623388198) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566565) (lf 1153049059767681072) (lf 8389566565) (lf 8389566565)) (lf 126450682658821))) (node (node (node (lf 79791760605869320014184452) (lf 112160789856300) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416606359) (lf 9372081008709192351820) (lf 12416606359) (lf 12416606359)) (node (lf 69825364451415) (lf 140750776721478) (lf 69825364451415) (lf 69825364451415)) (lf 3482023)) (node (node (lf 14026940557) (lf 1144039660281905252) (lf 14026940557) (lf 14026940557)) (node (lf 17114325151) (lf 846753702403866636) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755045) (lf 8191246159524894654478) (lf 66527500755045) (lf 66527500755045)) (lf 3506491)) (node (node (lf 8191075032088930599054) (lf 927837185984856110) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14027399367) (lf 1022425977399590938) (lf 14027399367) (lf 14027399367)) (node (lf 1958095) (lf 8560145022098342395936) (lf 1958095) (lf 1958095)) (lf 3391859)) (node (node (lf 3959808043) (lf 1117012562409111604) (lf 3959808043) (lf 3959808043)) (node (lf 1712209) (lf 1022420481317765168) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 7969849227131725791292) (lf 16712130791) (lf 16712130791)) (lf 119855827861556))) (node (node (node (lf 10403045515) (lf 1035923582410866734) (lf 10403045515) (lf 10403045515)) (node (lf 3825639449) (lf 1135026961187029078) (lf 3825639449) (lf 3825639449)) (node (lf 17248805073) (lf 140752723886174) (lf 17248805073) (lf 17248805073)) (lf 3211535)) (node (node (lf 5972959257) (lf 102258474123308) (lf 5972959257) (lf 5972959257)) (node (lf 1441184869865881632) (lf 720654012348891150) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 16712016073) (lf 7674674279463350894614) (lf 16712016073) (lf 16712016073)) (lf 3342663)) (node (node (lf 1351717) (lf 9371783754641110941742) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 1022421579755667488) (lf 13758980235) (lf 13758980235)) (node (lf 1153052362330144976) (lf 1153035864822644772) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 3359103)) (node (node (lf 90673421238057828838834188) (lf 9150503897146556252218) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107619411) (lf 882806688678707256) (lf 6107619411) (lf 6107619411)) (node (lf 136904835801273) (lf 1153043563014766652) (lf 136904835801273) (lf 136904835801273)) (lf 1144016568994218042)))) (node (node (node (node (lf 1138823) (lf 138547525812310) (lf 1138823) (lf 1138823)) (node (lf 8781442908838841073806) (lf 9371972912422530613306) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526426882121) (lf 103360737542204) (lf 66526426882121) (lf 66526426882121)) (node (lf 114852565098911132447113276) (lf 999907975236386886) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 9961593105863934074886) (lf 927853684028194892) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 9224227824150619963546) (lf 9372063008604333998182) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 1153029266142167052) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 12684894363) (lf 1117004865827602476) (lf 12684894363) (lf 12684894363)) (node (lf 47834058006599) (lf 693636812631130134) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958091) (lf 8560181047596826542106) (lf 1958091) (lf 1958091)) (lf 3473755)) (node (node (lf 15503515811) (lf 9371972905825460846638) (lf 15503515811) (lf 15503515811)) (node (lf 1062963875027697860) (lf 882795693562429476) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023651) (lf 7969840213335401267248) (lf 2023651) (lf 2023651)) (lf 138549069316101))) (node (node (node (lf 1237127) (lf 1135033558256893957) (lf 1237127) (lf 1237127)) (node (lf 3959840787) (lf 1035940071327055948) (lf 3959840787) (lf 3959840787)) (node (lf 104576584816600607743361050) (lf 999906876060319812) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 17249067261)) (node (node (lf 2214731789) (lf 126454441230422) (lf 2214731789) (lf 2214731789)) (node (lf 1564735) (lf 693631315072991244) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 1153011674090078222) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244337)) (node (node (lf 122608365609119) (lf 1117012562409111596) (lf 122608365609119) (lf 122608365609119)) (node (lf 1646665) (lf 1044917583902171158) (lf 1646665) (lf 1646665)) (node (lf 16980484325) (lf 7674674284960909033504) (lf 16980484325) (lf 16980484325)) (lf 3211625)) (node (node (lf 12416524455) (lf 1117004865827602484) (lf 12416524455) (lf 12416524455)) (node (lf 122609573945543) (lf 882796793074057254) (lf 122609573945543) (lf 122609573945543)) (node (lf 16712114405) (lf 8191210153817619808312) (lf 16712114405) (lf 16712114405)) (lf 138546786959367))) (node (node (node (lf 1384593) (lf 125354929586220) (lf 1384593) (lf 1384593)) (node (lf 12819259543) (lf 1135020364117229646) (lf 12819259543) (lf 12819259543)) (node (lf 14967070927) (lf 124808529150032) (lf 14967070927) (lf 14967070927)) (lf 3178761)) (node (node (lf 7674638256168252850316) (lf 1135043456143425656) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228358177) (lf 891789698677653516) (lf 4228358177) (lf 4228358177)) (node (lf 66527500738601) (lf 8191291195521168441358) (lf 66527500738601) (lf 66527500738601)) (lf 3408193)) (node (node (lf 8191210140077751713934) (lf 1035923578652360750) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14564270277) (lf 1044919782925426714) (lf 14564270277) (lf 14564270277)) (node (lf 16040911023) (lf 1153030366995988512) (lf 16040911023) (lf 16040911023)) (lf 3375481)) (node (node (lf 11745452171) (lf 1135032458745249844) (lf 11745452171) (lf 11745452171)) (node (lf 1513254010118275088) (lf 891809489886953520) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2023655) (lf 1153025970828460092) (lf 2023655) (lf 2023655)) (lf 138546787024903))) (node (node (node (lf 7453250302387237781643) (lf 102265185058868) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11511308765289616048152) (lf 1144040757645852758) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564335777) (lf 5903597691702104670220) (lf 14564335777) (lf 14564335777)) (lf 3326223)) (node (node (lf 1270046982567772170) (lf 125351036878892) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 13624713411) (lf 1022408384407977998) (lf 13624713411) (lf 13624713411)) (node (lf 893027) (lf 8191201127926667378710) (lf 893027) (lf 893027)) (lf 3440975)) (node (node (lf 88255274378863047984037892) (lf 9371864819434403758126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698504387) (lf 1022431475360464928) (lf 14698504387) (lf 14698504387)) (node (lf 1153052362061512880) (lf 1153022670817132582) (lf 1153052362061512880) (lf 1153052362061512880)) (lf 3473791)) (node (node (lf 34637904994343) (lf 8043708259921224646714) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564352197) (lf 972878681226281016) (lf 14564352197) (lf 14564352197)) (node (lf 9187586568371679461560) (lf 1153030369009254462) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1026932874287022156)))) (node (node (node (node (lf 1597579) (lf 1135026961925505114) (lf 1597579) (lf 1597579)) (node (lf 3288719405) (lf 9298276008120105762874) (lf 3288719405) (lf 3288719405)) (node (lf 1549304248486395928) (lf 1044938474623098940) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1139548161054703804) (lf 8191327260602071187536) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 96217938911371) (lf 1117004868378099788) (lf 96217938911371) (lf 96217938911371)) (node (lf 4094124085) (lf 137998239555598) (lf 4094124085) (lf 4094124085)) (node (lf 107598678058756990325784612) (lf 1153040261258608652) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3211559)) (node (node (lf 1319053) (lf 981897974504865836) (lf 1319053) (lf 1319053)) (node (lf 56630687883331) (lf 747680008159674390) (lf 56630687883331) (lf 56630687883331)) (node (lf 1663147) (lf 6936714450018637217824) (lf 1663147) (lf 1663147)) (lf 3162463)) (node (node (lf 2751782949) (lf 9372062977818008420398) (lf 2751782949) (lf 2751782949)) (node (lf 1062963875027648652) (lf 1022435873675477028) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859795) (lf 1153025970023153712) (lf 1859795) (lf 1859795)) (lf 139648580960263))) (node (node (node (lf 139269) (lf 1144040758250029158) (lf 139269) (lf 139269)) (node (lf 12550824099) (lf 8412697194487219961932) (lf 12550824099) (lf 12550824099)) (node (lf 1126021967331868826) (lf 140750642503748) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 17249050873)) (node (node (lf 5436088337) (lf 1026940572411920474) (lf 5436088337) (lf 5436088337)) (node (lf 69823216705583) (lf 738667311346778124) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407143297191) (lf 7969822180245194080270) (lf 131407143297191) (lf 131407143297191)) (lf 3424565)) (node (node (lf 105014032031887) (lf 1135032458745249836) (lf 105014032031887) (lf 105014032031887)) (node (lf 7047028807) (lf 738675007928172570) (lf 7047028807) (lf 7047028807)) (node (lf 8523735143) (lf 7969840204539308245024) (lf 8523735143) (lf 8523735143)) (lf 3342697)) (node (node (lf 15637749925) (lf 981897974504865844) (lf 15637749925) (lf 15637749925)) (node (lf 122609439694991) (lf 124805710577702) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023543) (lf 7969930289725995352120) (lf 2023543) (lf 2023543)) (lf 1035923578652311557))) (node (node (node (lf 1006739467) (lf 139648580960300) (lf 1006739467) (lf 1006739467)) (node (lf 16577257623) (lf 9371927887421373104206) (lf 16577257623) (lf 16577257623)) (node (lf 14966972575) (lf 1044953867785887832) (lf 14966972575) (lf 14966972575)) (lf 3293449)) (node (node (lf 1252013892092182534) (lf 918829986595848236) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 4094107697) (lf 1022435872064864268) (lf 4094107697) (lf 4094107697)) (node (lf 128108608659625) (lf 999877188910809102) (lf 128108608659625) (lf 128108608659625)) (lf 3178821)) (node (node (lf 1319057) (lf 7527109347266800336942) (lf 1319057) (lf 1319057)) (node (lf 15638143177) (lf 747685505717813280) (lf 15638143177) (lf 15638143177)) (node (lf 16040730801) (lf 1153043561135718432) (lf 16040730801) (lf 16040730801)) (lf 3187075)) (node (node (lf 33538124898341) (lf 1144040757645852724) (lf 33538124898341) (lf 33538124898341)) (node (lf 1712335) (lf 1022435874480783408) (lf 1712335) (lf 1712335)) (node (lf 13872496543863466164312) (lf 1153030368875036732) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 139647037456436))) (node (node (node (lf 9887797105876965343236) (lf 136350046027828) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34638710399003) (lf 8486529214475047567450) (lf 34638710399003) (lf 34638710399003)) (node (lf 122060287901856) (lf 6936696424625011425292) (lf 122060287901856) (lf 122060287901856)) (lf 3277079)) (node (node (lf 10671579275) (lf 918836583665713196) (lf 10671579275) (lf 10671579275)) (node (lf 1613893) (lf 1022418280012775438) (lf 1613893) (lf 1613893)) (node (lf 909411) (lf 8191246163922941165590) (lf 909411) (lf 909411)) (lf 3211601)) (node (node (lf 125355601207458) (lf 9150512897748741242926) (lf 125355601207458) (lf 125355601207458)) (node (lf 51132727140427) (lf 999887084851019808) (lf 51132727140427) (lf 51132727140427)) (node (lf 958547) (lf 1153030367398641702) (lf 958547) (lf 958547)) (lf 95668115922990)) (node (node (lf 34637770711055) (lf 9298086856935755857978) (lf 34637770711055) (lf 34637770711055)) (node (lf 1777861) (lf 1044959920468590648) (lf 1777861) (lf 1777861)) (node (lf 1007675) (lf 140750239793214) (lf 1007675) (lf 1007675)) (lf 1144026464598868044))))) (node (node (node (node (node (lf 548871) (lf 1117005966346223694) (lf 548871) (lf 548871)) (node (lf 97318524510351) (lf 1144016568389910586) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232775720983) (lf 1022424880169648188) (lf 52232775720983) (lf 52232775720983)) (node (lf 2072701) (lf 1153040265016705092) (lf 2072701) (lf 2072701))) (node (node (lf 13758505101) (lf 102265185288250) (lf 13758505101) (lf 13758505101)) (node (lf 94905178124558541550665754) (lf 9372081016405773746266) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843875) (lf 7010555458514021908492) (lf 843875) (lf 843875)) (lf 3277083)) (node (node (lf 14698373275) (lf 1135009369000722476) (lf 14698373275) (lf 14698373275)) (node (lf 13758931139) (lf 1022425976594284558) (lf 13758931139) (lf 13758931139)) (node (lf 109412288176133264657432618) (lf 1153040261929697302) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424599)) (node (node (lf 88859811084653856798556166) (lf 1135002771931185198) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140365) (lf 1022408385884373028) (lf 51132727140365) (lf 51132727140365)) (node (lf 811059) (lf 6936804530807277813808) (lf 811059) (lf 811059)) (lf 10604306518))) (node (node (node (lf 565253) (lf 1117018060974129252) (lf 565253) (lf 565253)) (node (lf 11215841098488869093392) (lf 8412643151291691417676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52233044189259) (lf 882809987213590590) (lf 52233044189259) (lf 52233044189259)) (node (lf 14093884496544365527102) (lf 140751984623704) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7600842263877932630150) (lf 1026933975342153806) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570860077) (lf 138001460781118) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003074085041039229092) (lf 1153003977508569102) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260715)) (node (node (lf 88521357615255) (lf 119852807929900) (lf 88521357615255) (lf 88521357615255)) (node (lf 127007486189767) (lf 882787996981035030) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693613) (lf 7010555469509138186272) (lf 7315693613) (lf 7315693613)) (lf 3424613)) (node (node (lf 3825541157) (lf 1035930175722176564) (lf 3825541157) (lf 3825541157)) (node (lf 52232238784527) (lf 792724800526483494) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389599349) (lf 1153040263674527792) (lf 8389599349) (lf 8389599349)) (lf 9060401196))) (node (node (node (lf 598033) (lf 95668115193900) (lf 598033) (lf 598033)) (node (lf 11363716799950966136882) (lf 9371981929517390020684) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 191323345494092) (lf 999907975571947590) (lf 191323345494092) (lf 191323345494092)) (lf 3227907)) (node (node (lf 14026940559) (lf 1035953269224816740) (lf 14026940559) (lf 14026940559)) (node (lf 140200551866527) (lf 1022413881831981068) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076843046387410583718) (lf 1153025967741452302) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391803)) (node (node (lf 122608365592727) (lf 1144052852273938476) (lf 122608365592727) (lf 122608365592727)) (node (lf 7047094345) (lf 846761398985261082) (lf 7047094345) (lf 7047094345)) (node (lf 7449731119) (lf 7674701306558673305632) (lf 7449731119) (lf 7449731119)) (lf 3285391)) (node (node (lf 3154485291) (lf 138546787303476) (lf 3154485291) (lf 3154485291)) (node (lf 8781650092566125297806) (lf 828759095103651888) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523800663) (lf 1153043562746331192) (lf 8523800663) (lf 8523800663)) (lf 102263641554996))) (node (node (node (lf 10403029131) (lf 95668115521582) (lf 10403029131) (lf 10403029131)) (node (lf 1107989974287171734) (lf 9372081009808703979598) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14967054545) (lf 127558583386204) (lf 14967054545) (lf 14967054545)) (lf 3293453)) (node (node (lf 3825410071) (lf 1116988373152940076) (lf 3825410071) (lf 3825410071)) (node (lf 1441185969646010400) (lf 140752723214348) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 15638241481) (lf 6936768487716607623190) (lf 15638241481) (lf 15638241481)) (lf 3342661)) (node (node (lf 12013838499) (lf 8486340039101441851438) (lf 12013838499) (lf 12013838499)) (node (lf 13893214411) (lf 1022418281220735008) (lf 13893214411) (lf 13893214411)) (node (lf 17248886961) (lf 7010609514903689986084) (lf 17248886961) (lf 17248886961)) (lf 3441021)) (node (node (lf 90671650296583557193433100) (lf 918836584336949306) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027432081) (lf 140754334122032) (lf 14027432081) (lf 14027432081)) (node (lf 136905775325369) (lf 1153040264479834172) (lf 136905775325369) (lf 136905775325369)) (lf 1026922978682372154)))) (node (node (node (node (lf 286739) (lf 125353386082390) (lf 286739) (lf 286739)) (node (lf 131404458762415) (lf 9371927876426256826426) (lf 131404458762415) (lf 131404458762415)) (node (lf 103367511432038939215151126) (lf 1022431477239513148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675347516) (lf 1153035867104346182) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 9961448974183116652550) (lf 1116994972773449786) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103916399648939) (lf 9372063007504822370404) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892579) (lf 7010609501709550452748) (lf 1892579) (lf 1892579)) (lf 3277089)) (node (node (lf 981886983952621706) (lf 981896874993221676) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 15369609413) (lf 1044959917650018318) (lf 15369609413) (lf 15369609413)) (node (lf 1941707) (lf 8191201130125690634266) (lf 1941707) (lf 1941707)) (lf 3277145)) (node (node (lf 127005338443943) (lf 9371927869829187059758) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724082829) (lf 1022418281489170468) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 7010609521500759752752) (lf 2007267) (lf 2007267)) (lf 125354929872996))) (node (node (node (lf 319495) (lf 1144039658738401380) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 9371873843126332932172) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961290) (lf 972885278296047684) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 9445881521099734106302)) (node (node (lf 2214731791) (lf 1144027565653999694) (lf 2214731791) (lf 2214731791)) (node (lf 68723570810925) (lf 1022395190134030348) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 7010483402019495477262) (lf 1892455) (lf 1892455)) (lf 3522861)) (node (node (lf 105014166282391) (lf 139646433148972) (lf 105014166282391) (lf 105014166282391)) (node (lf 1035937878814244998) (lf 972859989528608790) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941733) (lf 6936804522011184791584) (lf 1941733) (lf 1941733)) (lf 3424615)) (node (node (lf 7046897705) (lf 927853678659469364) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929465358) (lf 846767996055027750) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566517) (lf 7010609525898806263864) (lf 8389566517) (lf 8389566517)) (lf 126452897726508))) (node (node (node (lf 1187975) (lf 113260301500460) (lf 1187975) (lf 1187975)) (node (lf 12819308695) (lf 1026933971449725006) (lf 12819308695) (lf 12819308695)) (node (lf 69825364451407) (lf 140752723689542) (lf 69825364451407) (lf 69825364451407)) (lf 3514795)) (node (node (lf 11879587985) (lf 1117019162029260902) (lf 11879587985) (lf 11879587985)) (node (lf 1144019321196232862) (lf 1022421578413490188) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500755017) (lf 8560181040999756775438) (lf 66527500755017) (lf 66527500755017)) (lf 3522875)) (node (node (lf 8191210140627843104918) (lf 95663283404846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14564270279) (lf 1022431474957811738) (lf 14564270279) (lf 14564270279)) (node (lf 1958063) (lf 1153025968949411872) (lf 1958063) (lf 1958063)) (lf 3424627)) (node (node (lf 90067113590792198824411146) (lf 1135026961187029044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396576851988690042896) (lf 1130506872374657072) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2040055) (lf 855787289467928636) (lf 2040055) (lf 2040055)) (lf 126450682724357))) (node (node (node (lf 11476787339) (lf 1116988375703683118) (lf 11476787339) (lf 11476787339)) (node (lf 8120639541) (lf 1144034160575987798) (lf 8120639541) (lf 8120639541)) (node (lf 14966988961) (lf 140754334498910) (lf 14966988961) (lf 14966988961)) (lf 3244303)) (node (node (lf 5973155865) (lf 112155286732844) (lf 5973155865) (lf 5973155865)) (node (lf 4765294659) (lf 1022405085873045518) (lf 4765294659) (lf 4765294659)) (node (lf 16712016041) (lf 7010609507207108591638) (lf 16712016041) (lf 16712016041)) (lf 3457357)) (node (node (lf 29140078370853) (lf 918829987267182638) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893198019) (lf 882793494539173920) (lf 13893198019) (lf 13893198019)) (node (lf 1153052362330144944) (lf 1153049058962374692) (lf 1153052362330144944) (lf 1153052362330144944)) (lf 3383707)) (node (node (lf 90673421238059478307602444) (lf 9298077849736501100602) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1794259) (lf 891813887933464632) (lf 1794259) (lf 1794259)) (node (lf 9445854497302812360920) (lf 1153029269497610302) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 927853682484691020)))) (node (node (node (node (lf 1335431) (lf 139647037456470) (lf 1335431) (lf 1335431)) (node (lf 8781505959783715651726) (lf 9150620990736868098106) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 66526426882073) (lf 124807186972732) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606975724) (lf 140750776664134) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 9961593105863866925062) (lf 112160789938252) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9224218816401005428890) (lf 9372081023002843512934) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 8560181039900245147660) (lf 57731139018789) (lf 57731139018789)) (lf 3227941)) (node (node (lf 1269901) (lf 1135019264605519916) (lf 1269901) (lf 1269901)) (node (lf 56630151028807) (lf 720658410395402262) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958059) (lf 1153030366593335322) (lf 1958059) (lf 1958059)) (lf 3490139)) (node (node (lf 15503581351) (lf 9298194936729743179822) (lf 15503581351) (lf 15503581351)) (node (lf 936861435992506508) (lf 1022424878559035428) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023635) (lf 8560136023695180660784) (lf 2023635) (lf 2023635)) (lf 138549069316103))) (node (node (node (lf 1368199) (lf 1135033558995271782) (lf 1368199) (lf 1368199)) (node (lf 11289668610479358230546) (lf 1117004865827684428) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 104576584825607806998102042) (lf 1022439174357893188) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17249067257)) (node (node (lf 3288473613) (lf 136350046027862) (lf 3288473613) (lf 3288473613)) (node (lf 4228341807) (lf 1022401787203895308) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563297027211302) (lf 1153012773601722382) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309873)) (node (node (lf 87421577519247) (lf 1135026961187029036) (lf 87421577519247) (lf 87421577519247)) (node (lf 4899528773) (lf 1044959918186889238) (lf 4899528773) (lf 4899528773)) (node (lf 15906676941) (lf 8191183119025716002848) (lf 15906676941) (lf 15906676941)) (lf 3228009)) (node (node (lf 15637749927) (lf 1135019264605519924) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 1022425978204897318) (lf 114912858267791) (lf 114912858267791)) (node (lf 2040053) (lf 1153025970560024632) (lf 2040053) (lf 2040053)) (lf 139647037456428))) (node (node (node (lf 1646761) (lf 126454441230380) (lf 1646761) (lf 1646761)) (node (lf 12013854871) (lf 8486484171881704013902) (lf 12013854871) (lf 12013854871)) (node (lf 17114587355) (lf 1022439175163199568) (lf 17114587355) (lf 17114587355)) (lf 3211529)) (node (node (lf 1812127763) (lf 1144050655398183032) (lf 1812127763) (lf 1812127763)) (node (lf 4228325425) (lf 1022425976460066828) (lf 4228325425) (lf 4228325425)) (node (lf 13282128667113555558440) (lf 1153035863346249742) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3522881)) (node (node (lf 1318945) (lf 1116988373152989230) (lf 1318945) (lf 1318945)) (node (lf 15638012101) (lf 1044959918455324698) (lf 15638012101) (lf 15638012101)) (node (lf 17114718415) (lf 8191291205416773091360) (lf 17114718415) (lf 17114718415)) (lf 3408249)) (node (node (lf 12550758563) (lf 1144039658134208564) (lf 12550758563) (lf 12550758563)) (node (lf 14027448525) (lf 1022425978875985968) (lf 14027448525) (lf 14027448525)) (node (lf 2039929) (lf 1153029269363392572) (lf 2039929) (lf 2039929)) (lf 138547525812276))) (node (node (node (lf 1155085) (lf 113260301500468) (lf 1155085) (lf 1155085)) (node (lf 16711622825) (lf 1135043453861691478) (lf 16711622825) (lf 16711622825)) (node (lf 17248755873) (lf 1152999579327774732) (lf 17248755873) (lf 17248755873)) (lf 3162391)) (node (node (lf 1270064574753816586) (lf 136347495333932) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 13624729795) (lf 792711606386950158) (lf 13624729795) (lf 13624729795)) (node (lf 1007725) (lf 1153024868766679062) (lf 1007725) (lf 1007725)) (lf 3457359)) (node (node (lf 88255274414891845003001860) (lf 927837186521940014) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698504331) (lf 972865487086747680) (lf 14698504331) (lf 14698504331)) (node (lf 1153051262549885104) (lf 1153024869840420902) (lf 1153051262549885104) (lf 1153051262549885104)) (lf 3506559)) (node (node (lf 26941189316623) (lf 8412643141396086767674) (lf 26941189316623) (lf 26941189316623)) (node (lf 1777875) (lf 1022435875017654328) (lf 1777875) (lf 1777875)) (node (lf 1024123) (lf 1153035866567475262) (lf 1024123) (lf 1024123)) (lf 1035940073541779532)))) (node (node (node (node (lf 1597603) (lf 1144034161180262490) (lf 1597603) (lf 1597603)) (node (lf 3288719401) (lf 9372062984415078187066) (lf 3288719401) (lf 3288719401)) (node (lf 1777865) (lf 1044959920737026108) (lf 1777865) (lf 1777865)) (node (lf 2089087) (lf 999913472794525776) (lf 2089087) (lf 2089087))) (node (node (lf 113810124955787) (lf 1135019266887614540) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094124077) (lf 137999447515168) (lf 4094124077) (lf 4094124077)) (node (lf 107598678076771388835266596) (lf 140746884349964) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227943)) (node (node (lf 1548449) (lf 1026933971449659436) (lf 1548449) (lf 1548449)) (node (lf 56630687948871) (lf 1022408384944848918) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023323630321834) (lf 6936723457217891975200) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3277151)) (node (node (lf 3288670247) (lf 9372080992216517935150) (lf 3288670247) (lf 3288670247)) (node (lf 1695823) (lf 1022439172210409508) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 1153029268558086192) (lf 1859763) (lf 1859763)) (lf 139648581034110))) (node (node (node (lf 204805) (lf 1135043454599921784) (lf 204805) (lf 204805)) (node (lf 31339638579237) (lf 9298140910026889052236) (lf 31339638579237) (lf 31339638579237)) (node (lf 1126021967331803290) (lf 140752723673156) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2105597)) (node (node (lf 5436219409) (lf 1035947771666677850) (lf 5436219409) (lf 5436219409)) (node (lf 12819325103) (lf 1022407284762116108) (lf 12819325103) (lf 12819325103)) (node (lf 135805189808295) (lf 828740402936217614) (lf 135805189808295) (lf 135805189808295)) (lf 3473717)) (node (node (lf 122606218076303) (lf 1144039658134208556) (lf 122606218076303) (lf 122606218076303)) (node (lf 5436416069) (lf 1022407285701640218) (lf 5436416069) (lf 5436416069)) (node (lf 7449927759) (lf 846764697050382368) (lf 7449927759) (lf 7449927759)) (lf 3359083)) (node (node (lf 12416589993) (lf 1117005965339246644) (lf 12416589993) (lf 12416589993)) (node (lf 122609439662223) (lf 1044926379995193382) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523817079) (lf 1153035866164822072) (lf 8523817079) (lf 8523817079)) (lf 1035923580867362862))) (node (node (node (lf 1812045835) (lf 95668115243054) (lf 1812045835) (lf 1812045835)) (node (lf 855785096216887446) (lf 9298185947122674466894) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 17114587295) (lf 1044959922616074328) (lf 17114587295) (lf 17114587295)) (lf 3326217)) (node (node (lf 10256777027746147745798) (lf 927837185984806956) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4094107681) (lf 999876089734742028) (lf 4094107681) (lf 4094107681)) (node (lf 16712016103) (lf 140747018567694) (lf 16712016103) (lf 16712016103)) (lf 3195205)) (node (node (lf 2617548835) (lf 7600896323561772761134) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1022408385615937568) (lf 1663051) (lf 1663051)) (node (lf 17248919761) (lf 1153012775078117412) (lf 17248919761) (lf 17248919761)) (lf 3219847)) (node (node (lf 33538393350181) (lf 1135043453861691444) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027448465) (lf 124806381666352) (lf 14027448465) (lf 14027448465)) (node (lf 13872496543863466164280) (lf 936852082760745020) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 918836587625283642))) (node (node (node (lf 9887797121270128132100) (lf 138549069316148) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33539064487979) (lf 9371972930014716657754) (lf 33539064487979) (lf 33539064487979)) (node (lf 140752388292768) (lf 7010483400919983849484) (lf 140752388292768) (lf 140752388292768)) (lf 3326231)) (node (node (lf 12550660251) (lf 927843783054671916) (lf 12550660251) (lf 12550660251)) (node (lf 11953832472922519257092) (lf 846754801915494414) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909387) (lf 8560181045397803286550) (lf 909387) (lf 909387)) (lf 3244369)) (node (node (lf 15302172834) (lf 9298086850338686091310) (lf 15302172834) (lf 15302172834)) (node (lf 51132458688525) (lf 1022439171941974048) (lf 51132458688525) (lf 51132458688525)) (node (lf 958515) (lf 1153035864956862502) (lf 958515) (lf 958515)) (lf 10604306484)) (node (node (lf 91277957943850287122169894) (lf 981886979388653626) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 2007257) (lf 140752723574840) (lf 2007257) (lf 2007257)) (node (lf 2072827) (lf 1153043563148984382) (lf 2072827) (lf 2072827)) (lf 113258758062158))))) (node (node (node (node (node (lf 155659) (lf 1135020364855738446) (lf 155659) (lf 155659)) (node (lf 105015240155303) (lf 8486484160886587736122) (lf 105015240155303) (lf 105015240155303)) (node (lf 48934106488855) (lf 891816086956720188) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329235005) (lf 140750642446404) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 112159850864778) (lf 981886983952089146) (lf 112159850864778) (lf 112159850864778)) (node (lf 94905178124558541550600218) (lf 9150621013826612281444) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 811075) (lf 1153018271025725452) (lf 811075) (lf 811075)) (lf 3178785)) (node (node (lf 102815008776331) (lf 1144016568389681196) (lf 102815008776331) (lf 102815008776331)) (node (lf 15369543875) (lf 1022431474152505358) (lf 15369543875) (lf 15369543875)) (node (lf 1958125) (lf 140747555438614) (lf 1958125) (lf 1958125)) (lf 3473751)) (node (node (lf 10847144904496058220550) (lf 1144009971320143918) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 51132458639373) (lf 792723701014855716) (lf 51132458639373) (lf 51132458639373)) (node (lf 679987) (lf 7010591507102250238000) (lf 679987) (lf 679987)) (lf 119857371365381))) (node (node (node (lf 1105927) (lf 1135032459483644004) (lf 1105927) (lf 1105927)) (node (lf 11879702697) (lf 8486430127586663841868) (lf 11879702697) (lf 11879702697)) (node (lf 52233044189211) (lf 891820485003231300) (lf 52233044189211) (lf 52233044189211)) (node (lf 115457101795695841518534718) (lf 140752387293276) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7600842271574581174406) (lf 1035941174596911182) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4094074925) (lf 138001863434308) (lf 4094074925) (lf 4094074925)) (node (lf 8707908163813707907236) (lf 6789095451536813932558) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3375405)) (node (node (lf 88521357615247) (lf 125351037157420) (lf 88521357615247) (lf 88521357615247)) (node (lf 127007486173379) (lf 1022424877619511318) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389501005) (lf 7969786161343779700768) (lf 8389501005) (lf 8389501005)) (lf 3457381)) (node (node (lf 7046766629) (lf 1116994970222805044) (lf 7046766629) (lf 7046766629)) (node (lf 43435743043599) (lf 1022413883576811558) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121131109) (lf 140749300269104) (lf 8121131109) (lf 8121131109)) (lf 119855827861548))) (node (node (node (lf 335897) (lf 10603626540) (lf 335897) (lf 335897)) (node (lf 11363716799950764785700) (lf 9298276018015710412876) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1826911) (lf 1022439174492110918) (lf 1826911) (lf 1826911)) (lf 3260675)) (node (node (lf 10805715085) (lf 1117018062517633124) (lf 10805715085) (lf 10805715085)) (node (lf 12819226783) (lf 828739303894351884) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 1153029266276384782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440955)) (node (node (lf 122608365592719) (lf 837765192095268910) (lf 122608365592719) (lf 122608365592719)) (node (lf 7047159881) (lf 882790196004290586) (lf 7047159881) (lf 7047159881)) (node (lf 1958119) (lf 7969849211738563002400) (lf 1958119) (lf 1958119)) (lf 3482023)) (node (node (lf 3959791659) (lf 139646433148980) (lf 3959791659) (lf 3959791659)) (node (lf 8781650092566125265038) (lf 1022418282294476848) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798679) (lf 7231979464182001549372) (lf 7986798679) (lf 7986798679)) (lf 113258757996596))) (node (node (node (lf 11476770955) (lf 981880386882322478) (lf 11476770955) (lf 11476770955)) (node (lf 1107989973884518550) (lf 1026940568519524438) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 17248805081) (lf 17181728860) (lf 17248805081) (lf 17248805081)) (lf 3326221)) (node (node (lf 5972893719) (lf 1135002771930857516) (lf 5972893719) (lf 5972893719)) (node (lf 1441185969645944864) (lf 1022399588314824718) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 15638241449) (lf 1153018271696814102) (lf 15638241449) (lf 15638241449)) (lf 3162439)) (node (node (lf 11476983971) (lf 9150422825756193669166) (lf 11476983971) (lf 11476983971)) (node (lf 13758980291) (lf 846764697520144416) (lf 13758980291) (lf 13758980291)) (node (lf 15638077617) (lf 1153024869706203172) (lf 15638077617) (lf 15638077617)) (lf 3473789)) (node (node (lf 90673421238059478307651620) (lf 8043699252721969889338) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712329) (lf 846777891659677752) (lf 1712329) (lf 1712329)) (node (lf 141303956185273) (lf 999902477678247996) (lf 141303956185273) (lf 141303956185273)) (lf 1116994971229945914)))) (node (node (node (node (lf 548883) (lf 126452897726550) (lf 548883) (lf 548883)) (node (lf 131403519221903) (lf 8486529196882861523002) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511432038389123694614) (lf 972880880249536572) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020088513050675216444) (lf 8191327255104513048646) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 9961593089371192508422) (lf 1135009371282964538) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9224227824150620029098) (lf 9372081021903331885156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859779) (lf 1153024868095590412) (lf 1859779) (lf 1859779)) (lf 3326241)) (node (node (lf 1319067) (lf 1026932871938015276) (lf 1319067) (lf 1319067)) (node (lf 1026932878649893058) (lf 140752723230734) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1941675) (lf 1153024869035114522) (lf 1941675) (lf 1941675)) (lf 3359067)) (node (node (lf 15503532199) (lf 8486529190285791756334) (lf 15503532199) (lf 15503532199)) (node (lf 114912724033677) (lf 846766896543399972) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 7231970450385677025328) (lf 2007251) (lf 2007251)) (lf 126454441500774))) (node (node (node (lf 581639) (lf 1117019159478976517) (lf 581639) (lf 581639)) (node (lf 3959857203) (lf 981896874993303628) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961242) (lf 1022435875822960708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9408965512754617893054)) (node (node (lf 3288473615) (lf 119857371365462) (lf 3288473615) (lf 3288473615)) (node (lf 16980091067) (lf 675616916563476492) (lf 16980091067) (lf 16980091067)) (node (lf 57731273252903) (lf 8191075022739054264334) (lf 57731273252903) (lf 57731273252903)) (lf 3408175)) (node (node (lf 122606352326807) (lf 1026940568519524396) (lf 122606352326807) (lf 122606352326807)) (node (lf 1035941177416278150) (lf 1022435872735952918) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2072813) (lf 7010591498306157215776) (lf 2072813) (lf 2072813)) (lf 3457383)) (node (node (lf 11342766245) (lf 112155958018100) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644899552838074382) (lf 1022420480646676518) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852564533) (lf 846777891189915704) (lf 7852564533) (lf 7852564533)) (lf 136348502523948))) (node (node (node (lf 1384583) (lf 10603905068) (lf 1384583) (lf 1384583)) (node (lf 12416508055) (lf 1035941170838683726) (lf 12416508055) (lf 12416508055)) (node (lf 69825364418639) (lf 140754334302278) (lf 69825364418639) (lf 69825364418639)) (lf 3547567)) (node (node (lf 14027071633) (lf 1135033560538775654) (lf 14027071633) (lf 14027071633)) (node (lf 4228358201) (lf 882782499422896140) (lf 4228358201) (lf 4228358201)) (node (lf 66527500754985) (lf 1153030365788028942) (lf 66527500754985) (lf 66527500754985)) (lf 3350935)) (node (node (lf 8191210140627843104910) (lf 981880382318608430) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15638012103) (lf 972862188551864346) (lf 15638012103) (lf 15638012103)) (node (lf 17114718439) (lf 8191246169420499304480) (lf 17114718439) (lf 17114718439)) (lf 3473779)) (node (node (lf 11745452195) (lf 1144034160575987764) (lf 11745452195) (lf 11745452195)) (node (lf 12396576851988690042896) (lf 882802290632196144) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783975) (lf 8191210156016643063868) (lf 17114783975) (lf 17114783975)) (lf 136348502523956))) (node (node (node (lf 13624270987) (lf 1135002774213197870) (lf 13624270987) (lf 13624270987)) (node (lf 8120639529) (lf 1144039658134208598) (lf 8120639529) (lf 8120639529)) (node (lf 17248805025) (lf 140753059471464) (lf 17248805025) (lf 17248805025)) (lf 3260687)) (node (node (lf 1269787) (lf 113254932578348) (lf 1269787) (lf 1269787)) (node (lf 97322144410151951708749891) (lf 1022407284896333838) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9150634525732254580904) (lf 7305757412386998288406) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490125)) (node (node (lf 55528894341157) (lf 9150503890549486485550) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698537163) (lf 1022424878290599968) (lf 14698537163) (lf 14698537163)) (node (lf 1071986469257216176) (lf 6936768496512700645414) (lf 1071986469257216176) (lf 1071986469257216176)) (lf 3408255)) (node (node (lf 1433647) (lf 9371864826031473524794) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 1022425979412856888) (lf 1728707) (lf 1728707)) (node (lf 9445854497302812360888) (lf 891817185998585918) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 112159246434380)))) (node (node (node (node (lf 1597575) (lf 1035947770123173978) (lf 1597575) (lf 1597575)) (node (lf 8781505959233624260750) (lf 9298194943326812946490) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549287205854838808) (lf 138001326506044) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1153060609606975676) (lf 1153043563685855302) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 96216999387275) (lf 981896879556739148) (lf 96216999387275) (lf 96216999387275)) (node (lf 9224227823600260169882) (lf 9372081032898448162936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 1153030365653811212) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309861)) (node (node (lf 1548443) (lf 1144026463994478636) (lf 1548443) (lf 1548443)) (node (lf 47834057990211) (lf 1022405086409916438) (lf 47834057990211) (lf 47834057990211)) (node (lf 1859787) (lf 1153035864151556122) (lf 1859787) (lf 1859787)) (lf 3539291)) (node (node (lf 8486285992611741450374) (lf 9371981913024715604014) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062963875027697804) (lf 1022425978070679588) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023603) (lf 1153024870511509552) (lf 2023603) (lf 2023603)) (lf 138549069406332))) (node (node (node (lf 1630343) (lf 1144040757645852677) (lf 1630343) (lf 1630343)) (node (lf 1532083) (lf 1135019264605601868) (lf 1532083) (lf 1532083)) (node (lf 122610245066907) (lf 1044942872669610052) (lf 122610245066907) (lf 122610245066907)) (lf 2105599)) (node (node (lf 5435957261) (lf 138549069316182) (lf 5435957261) (lf 5435957261)) (node (lf 8523341883) (lf 720652912837263372) (lf 8523341883) (lf 8523341883)) (node (lf 135805324288199) (lf 1153018271159943182) (lf 135805324288199) (lf 135805324288199)) (lf 3277107)) (node (node (lf 105014032031895) (lf 1144034160575987756) (lf 105014032031895) (lf 105014032031895)) (node (lf 5436416071) (lf 720660609418657818) (lf 5436416071) (lf 5436416071)) (node (lf 16980484301) (lf 1153022670414479392) (lf 16980484301) (lf 16980484301)) (lf 3260777)) (node (node (lf 11879653541) (lf 1144026463994478644) (lf 11879653541) (lf 11879653541)) (node (lf 122609573945487) (lf 1022431475763118118) (lf 122609573945487) (lf 122609573945487)) (node (lf 2072821) (lf 1153029269094957112) (lf 2072821) (lf 2072821)) (lf 837765197262700590))) (node (node (node (lf 109962438246534) (lf 136350046027820) (lf 109962438246534) (lf 109962438246534)) (node (lf 12819161239) (lf 9150566958536455831630) (lf 12819161239) (lf 12819161239)) (node (lf 14967070879) (lf 1044959922079203408) (lf 14967070879) (lf 14967070879)) (lf 3227913)) (node (node (lf 3422773267) (lf 1144052854421438588) (lf 3422773267) (lf 3422773267)) (node (lf 4228325409) (lf 1022431474018287628) (lf 4228325409) (lf 4228325409)) (node (lf 108807751456828358694338600) (lf 8191327224318187470862) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3547567)) (node (node (lf 158331889188880) (lf 1135002771930906670) (lf 158331889188880) (lf 158331889188880)) (node (lf 14564335817) (lf 738678306463055904) (lf 14564335817) (lf 14564335817)) (node (lf 17114718383) (lf 1153035864554209312) (lf 17114718383) (lf 17114718383)) (lf 3424633)) (node (node (lf 12550758539) (lf 1117019159478976564) (lf 12550758539) (lf 12550758539)) (node (lf 14027448525) (lf 1022431476434206768) (lf 14027448525) (lf 14027448525)) (node (lf 66528440295481) (lf 7969885255928744820796) (lf 66528440295481) (lf 66528440295481)) (lf 139646432870405))) (node (node (node (lf 42334217707533) (lf 10603905076) (lf 42334217707533) (lf 42334217707533)) (node (lf 16644513960) (lf 1144050653250650198) (lf 16644513960) (lf 16644513960)) (node (lf 17248690337) (lf 1153003977374351372) (lf 17248690337) (lf 17248690337)) (lf 3211543)) (node (node (lf 1270064576834265106) (lf 138546787024940) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 14161600707) (lf 1022413881966198798) (lf 14161600707) (lf 14161600707)) (node (lf 893003) (lf 855766398747000854) (lf 893003) (lf 893003)) (lf 3490127)) (node (node (lf 11275640994) (lf 8043708253324154880046) (lf 11275640994) (lf 11275640994)) (node (lf 8043708269824413548682) (lf 1022435873407041568) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974965) (lf 1153025969352065062) (lf 974965) (lf 974965)) (lf 3539327)) (node (node (lf 34637904994319) (lf 8486430117691059191866) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728709) (lf 124806918537272) (lf 1728709) (lf 1728709)) (node (lf 1040507) (lf 1153040264614051902) (lf 1040507) (lf 1040507)) (lf 1117004866834595916)))) (node (node (node (node (lf 106663500660870) (lf 1035953265466703877) (lf 106663500660870) (lf 106663500660870)) (node (lf 3288719377) (lf 9372080998813587701818) (lf 3288719377) (lf 3288719377)) (node (lf 2040025) (lf 140752723607612) (lf 2040025) (lf 2040025)) (node (lf 14093884496544902529118) (lf 140751447752784) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 113811198828687) (lf 1144026466142371916) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107771) (lf 137999850168358) (lf 8389107771) (lf 8389107771)) (node (lf 134705812644005) (lf 1153049057351761932) (lf 134705812644005) (lf 134705812644005)) (lf 3260711)) (node (node (lf 12684894349) (lf 1117005965339246636) (lf 12684894349) (lf 12684894349)) (node (lf 98530627489893313900199942) (lf 792716004433461270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 7010510433512864399392) (lf 1941613) (lf 1941613)) (lf 3318163)) (node (node (lf 3825541159) (lf 918836583665713204) (lf 3825541159) (lf 3825541159)) (node (lf 44535523139599) (lf 1044925280483565604) (lf 44535523139599) (lf 44535523139599)) (node (lf 1728691) (lf 8560181059691454447664) (lf 1728691) (lf 1728691)) (lf 9060122668))) (node (node (node (lf 335877) (lf 1144050653250650119) (lf 335877) (lf 335877)) (node (lf 33538930286629) (lf 9371927886321861476428) (lf 33538930286629) (lf 33538930286629)) (node (lf 1126020317460381850) (lf 1022431477910601798) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2105593)) (node (node (lf 9731956877) (lf 1117012564959494234) (lf 9731956877) (lf 9731956877)) (node (lf 12819325087) (lf 747674510601535500) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394310) (lf 1153022669206519822) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227961)) (node (node (lf 122608365592731) (lf 1144040757645852716) (lf 122608365592731) (lf 122608365592731)) (node (lf 5973286981) (lf 792718203456716826) (lf 5973286981) (lf 5973286981)) (node (lf 7449927727) (lf 1153024869437767712) (lf 7449927727) (lf 7449927727)) (lf 3391851)) (node (node (lf 15637815465) (lf 1135020364117164084) (lf 15637815465) (lf 15637815465)) (node (lf 8781650092566125297862) (lf 1044959919260631078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 972878680756518968) (lf 8121147495) (lf 8121147495)) (lf 1116988373152940039))) (node (node (node (lf 1812062219) (lf 837765198806204462) (lf 1812062219) (lf 1812062219)) (node (lf 1107989974287270054) (lf 9371981930616901648462) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610245034143) (lf 140751984681048) (lf 122610245034143) (lf 122610245034143)) (lf 3178765)) (node (node (lf 1252047977019793414) (lf 95663283355692) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 4094042145) (lf 1022439170599796748) (lf 4094042145) (lf 4094042145)) (node (lf 15638257865) (lf 1153043559927758862) (lf 15638257865) (lf 15638257865)) (lf 3227973)) (node (node (lf 3422871587) (lf 837765193974366254) (lf 3422871587) (lf 3422871587)) (node (lf 5302231115) (lf 792721501991600160) (lf 5302231115) (lf 5302231115)) (node (lf 17248919729) (lf 6936768495413189017636) (lf 17248919729) (lf 17248919729)) (lf 3375485)) (node (node (lf 26941055082509) (lf 1144050653250650164) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448465) (lf 1044931877553332272) (lf 14027448465) (lf 14027448465)) (node (lf 13872496543863466033208) (lf 1153035866433257532) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 927843786880041018))) (node (node (node (lf 9887797121270329483268) (lf 139648580960308) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33539064422427) (lf 9371981937213971415130) (lf 33539064422427) (lf 33539064422427)) (node (lf 140752388227232) (lf 7010501415318493364236) (lf 140752388227232) (lf 140752388227232)) (lf 3162395)) (node (node (lf 14698143899) (lf 981886979388424236) (lf 14698143899) (lf 14698143899)) (node (lf 97926681079912863791333380) (lf 1022420479036063758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909355) (lf 1153030366324899862) (lf 909355) (lf 909355)) (lf 3260753)) (node (node (lf 15302197413) (lf 9371873826633658515502) (lf 15302197413) (lf 15302197413)) (node (lf 51132727140421) (lf 1044923081460310048) (lf 51132727140421) (lf 51132727140421)) (node (lf 974947) (lf 1153040263003439142) (lf 974947) (lf 974947)) (lf 102265185689658)) (node (node (lf 91277957943850287122169870) (lf 1035930175722405946) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2007237) (lf 855787289937690684) (lf 2007237) (lf 2007237)) (node (lf 2089211) (lf 1153049060707205182) (lf 2089211) (lf 2089211)) (lf 981897977524863054))))))
set_option maxRecDepth 524288 in
private def p24972 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14ec74ac217032a275a71cc3d70785022e045887a9c6b0aac6fec21b05cd34661b283929a1b0d5402b4c698c22149c4d9873f86d238da35fc60308560a5471c823b1d811ac6343867f8eb619fa325c659009510ae301851b03aa075c71a408b88561dcc32586b10ede1924388876b0ca21b4415f82370572150c2fb82c51db2180c22d8457137a272c4e183630b8a0fac21a80ef052e0a440e1829911ea086c74c8e4503fe0b9c0cf80e90116055c139868b0ea21afa215c5431de50b166fe85151dfa10ac4ef82c510f510ae77e8e6b13963b646fe85390a2a17e43018ebb0ede192439f8e6b13963b646868e271dfa34642158eef13ba31a46fe85390bf223d42948505038a15344aa4dfd9bfa0af46fe81d10c063a5443d4dfd9e3a277c4aa8eaf1a1a3b6415c8dfc881b0fac2064f1d9a1a180c2e8862a9e3714c42b54f198b2e0a3a777c2af1ddd3c5e3a085049e2b15243154eef9a1a3bba789c3ed087139ae0828e6a9e2317d42e286229d7f180c2cf823b1d7e110277cc6030876167c14b4d0d9a1a272c0828d0d1cd6272a3b0c6490ec139ae3018e6a9d5b0f8c1cb4de78bf20d842938eac9a1b18f447a8d0d136614ac1b085f91db227742218de7053218443af86510e1e3bde77c842c9bcf3b641558de69a1b17e468680ef0c6e277c47a8f0f0a623bda787ced90c06122c24685190b3a27444eb82950a4a170c29d8299055e187c4ee876b0b563c36328875f0c193bde47a863d13ba14a431b89df1e1617e43e782ab07c63bcc3b586510ebe3c1430682191dee16ac4aa89d10a9a0c342b7839b09ce139404280569e17180c29c85410a8626f44aa83651e13074428e4f058a521a9c3af860d0b4616ac4e8830d073612ac03a816b03d934366868ea58c6e277a686cd0d0c3a3a92686cd0d05323b6431e89dd088626cc1f1853111ea14a44e185c507d63c1430f85390a82150c4de895510f60d94783c09f07893c162fc876b0ede1944324875f0e22183421a85ab06ba2744781c30d07253c0607e82909a1b343477fc63d13b9343676c88f50556343477ec0fd10f53bee21a8ef987d6270a77bc21b11e93bd63b6870e9d4b3b6431e89dd1dce17e44ef8eb70e1e19443af8ef309e23a9275bc5f9086210bc27e8eb69de73b64758861e8c4b17dc3124ef1855e3bbe30186178b6e185a776c2bd12a93bae2a086249dd31d843b186d29dcf17d43b5876f0ca219243af8711086210bc27b857b0c153b960eb81071d713b8e07e8eb9857e180c75c42c58c060b1475c42918c0608dc15f82909dbb0fbc00f4ed99db2075c0ea851b088e180c3e78edd139604147194edd9dba277c770c44b13853b7e0df822a9dbb3b6428a86030582111c7164ea59d4a184276cced910f53b6e08289ca9db3180c7578e949daf0dc41b6801e9dab17dc3058ed39d4e3b462fb85c30a76188225ac48509693b3e318862c9d9b0b243164ecb891a12440cb4ec99c9a187a763c6510e7a141238ac5050ebe1db439e464d8c9a1c52762c527088611342fb8ec50c161d7c328870f0ed61b52762c44d06c615042fb85770af6187c738842c9d871d8c3884ec186ea3afa038c0711d7f0dcc00f4ebd86d60d9c00f4e719ce21c42750cea10ee13aee31282b31d7308dc14b4eb78b02187a759c48f0922007a29bc5370a6a277475989d09d6b1714227861e8ddb1d1c3764eb38b561832758c5c513853abe15f887a9d5b1dbc32487110ed619443af84430c1615ec2164eab8bee1882754c1051366110c4e54e93846e180c15f81d11d253a9e747876a9d4b0aac47a4ea38ab226f274cc5f71d313a863ac872c9d3f072c0fe4e4b9c96141274ec31d09691c1e39787470e0d3a660e282b91d313a6e28287130e8e1d0274cc6270ee6192c358821b03f9187e2fb861e9d2f16dc30a4e95846e3a4e07e82969d231c3c747c76d0ebd3a363a386b09d171ac43a387728d83012c36086598e8a1962744c2f106553a1e0d78e8681f31d7434440f781f2001c07b4e318ba638c2743c16102f13a1601b82f506ca0ca21dcc3b905ea0ca2717ce2f1d060cbc19683b305e20e4a741c34906960e4a717c3b91c5d3a0601a81b300ad39fe1b4851c9cfb00dc1a780568d271d7434946e78eb61b9a73dc35900ad39e63af86510d861d2414185010b111b1e27984f90b120a0c3a687590d8d39de1f68e678c02114c73346ef8dde141432687429ceb15641e44e738eda1b0a738c6490edd38ce7198440893b120c2d78525093939be24584a29cdb08640f44e6b87da10ea36ac5f70a820d8c30f85810859193e32786d49cd30d4c2f64e6786de10e2732c48b061a12aa731c5ad0a520ab43064e618c06397e11b828e9cb317dc72f46c58bee3964328875f1caa1b14324876f1cbf188c312857709e2183272ac2850afa395272ec76f1cb71d8c3624e598bee1b0c3b582850b06188a72bc22f050512760b7849c9cab0a1c27c860c9ca717dc38787110ca219243af876f0c1613c430f4e5189921772727c5f70a8607143108e4d8a0a1dbc725c7630e7d39262d285270c19391e2d4826d0bbd391610d854305720b8c3108e438da239063b6876a9c7f14a415586109c7b0af41474e3b8c9a1dd271cc43f0b3e0a5271bc3ed087d38d621f8e3387e2007a718c48d0aa606542634e2f85ea0cc2716c5d10c5d) (q (ReplayFast.packedGroup 6 0x131a070c03301c1029e01880a6814300c405040a38062028a252c48b094912a624584a8898b123426244c3891a130a260c48d098112fe24684be851f180c14742938c060a4a14ac6030529398e2fa8e62894f122c25344ab891612aa30dc5fd0c3518662fe86188c2b17f430a4e698bea39a239fc6010e7d3b2e3008f0a9c7700d47654c8183c2077464046418c820042037c0a100da01bc28e42f7865a123c17b85a080e7146428b80731d6512ce29d84b28def17dc2a083ad0c4e38ec37b4f4d8b1a164c2f64f4b80de028a7a4c1d1057a0852799c48d032a3cca7a3c8ab089e22da7a2c52502de079a734c5f90bee2a126adcdc505c2356a6bbccc503ea35da251c5b31cd2128a4cac5430a7626527a1c54b06ca0f127a0c27500ad3cfe2e684ed04ea17ba79ec04f002a05ea79dc54b07ae15c2361c5f50d85397e2fa8e5e9e7316ac290860d8bea1832355c7470d553cde2a583db078d3cd672182e48c1f17d43074e578396395a799c4dd0b963c92798c54b07b615c2747c2c11e4d10be1f5844b085d397e3068e8f1cbd1bd63a386f49e1b112c30f46c39e1a1b0a797c7690c9e0b8a769c5f51da61832354c16f0d511c9611782428d5316bc241852504360714153849903ce1c943ac86a89e3f086c78f4f2d8a2a15c2795c19b177d1986330804a9e53012c330807e9e4f15243164f258a8e1302791ce730da13c862a583db0ad53c7e0e281fc8e5b1cb43ac86f28e4f1d1c3934f1d8a7612c232bc7510cae012a347c70102ae1b3c3474f1987a23a5e74b804a9e1f1c943ac87648cd319a43ad8f058d0e055a77dc207032d1c2638486758eb619d23a5c7630e96162252cc15714b219e2330cc710ca903e607c86609def0fa402b4ef3806600d41334eef8b5e1d363ac874d0b111c2e3a8870a9dcf1a1c770c75b0cd129ae3858a598ea21a2a3b5ca590ed629aa52cc44b089e2962383c5c708161c1c2584ed98df631c63ae8660989f033402b4bc398e22f0c2578c4e9dab0d5c2f64ebd819e015a75bc44b089a2932758c41b0cb3012c32c870c9d5f012c1e98e979d2e195a754c34301d6106c1e98e9d8e163a5e3a886fc9d2b00c410b46958ea21a5272cc82d00ad38de062805698d3390c171476b889a294a387c54d0429142e143850b08691b3617b83288ca30384133455d85ee0bc4200453784763af2285c6cd0dae1c5a230c5ff0b9e153c31642c58bfa3a5a045c55d08c2269c0458ef113b9022e72c89cb0bf211844d3808b13be0b1428582990a6214dc4d9875f0ca20d843b6870f1cb2272c2fc8461134e3b6477b450b88c2269c04589df0aba143c285850705823c6431647058eb21c12230c4610a5e2772390c7210ded1d060de873d81a2015a397c6d70d99194622184551395118623088f48c931d1c39745378a3e143428585310a5a26cc4e885ab0c26110c4e583ed08aa10e2230c87b08c21db43af82a50bf6147c32485371366110c4e5845718d1118643d8651139611844ef876b0e7a117c71b89c31d6a26f239ec65118d2272a230c46110f51b5610d81fe8ca321ec36a89df08ba194236ac1c70bf6143c36a82b30576255439e85411d5e027c4de473d8e7a0acc3a0853113651d0628f850f0a0e0d847628505137a121404f8e948dab071c15286c30bf60a0c2c1876b1dc2188a2aec51f0a1e143428386d513be17dc04589a71cb2272c2ae85310abe14bc29689b311ea27744e88361038e110c76284830c9226f43b3875f0e8e1db43a0876b0a0a150c4aa8eb110f6027c1e28215088e0acc3114e5f8ed61b0c310c5f70c42160c1414e378a8238dc4de4e5987da14342858ee7087138f6739875e88c311843284c698a1a142c07f843c8ca3142c28386508dab142c283887b08ba19461658e2c8c9317ec28f8611054a23d229cc4851d39022e04589bd0a8214e438886490ede3bca045c5390e2219243b7870f0ca21d7c72f89dd011625540e88ed90c063bcc36a8e59053208dc71e46d5856621ec04f8eae8a73397c4ee85f7058a3b6436a89b30a723bcc27e8541137a31a47548ef713953aa629c8ef30a8226f41628e3788be21ea634c44308a6272a29cc6d5136631a429c850d1cbe277476c86031bce38dc4e54c699cbe277476c80ef18d23ada751c5c30a76187a634ce5f13ba3aa436ac5310a71168e06180a28a73397c4ee808b12aa07443018eef1df6168c29c848b091a16744e889d7052e16ac29082b31da914e62fb8eef05323bec2d18c6913963b64301808b12aa0744751842d0b0215ec72f89dd0f9e183c3af86510ed61b547798623137a14e4159851d052e0db41b8823b003d31a672f89dd011625540e885f70c063c14779876b0ca21d7c6344f0b8a2e166c21f4f058a72150428e836f1379168e2d189cb1dfb0b14773c45710f53b6e18e84b08b470a6472f89dd011625540e885f70c061f3c22189b311ea14a47878f0b1de61dac328875f0c1a168c2d589d1061a12ac25181bb02ee006411d8161052e0b0c2a683e30a3a3c141cd83650432021405182129d6f3b6c7738eb69ddf3bbc77dc0ef011625540e885f71db2180c3e781050202272c7598ea31df53bb62c8823b08020c1400f4ea386ba0d8c751851c9cbf0abc045895503a2180c72f808b1dd93bbe045895503a2180c15e82929d7706f413b4eaf8a72) (ReplayFast.packedGroup 6 0x19f21e0c3c1078d1ad632a86b504493fae06d8fe9801a060a6a2c34f065d350e2838513072d350619d865684cb174c2a9819509810976132859704b90fe620380dc87e70fcc1fc85a087bb350c6a0833d07ba35127eac4090f093efe05f8fbe87bb0f747ea8d469fcf094412585a09fcb09542d04fd982e6199634b86649a870f741fd8d468e3b0ed419443dd8672350c19f8d4107ba1d8a26dc66f0e390f7619983431a8a0ce46a1833f1a820bc401b83471a960f7419983391a860cfc7ec43dd87aa0f7418784db1a193f8e1d983289fc30f8c1874fdf8cba1a427eec65d030d3f4e02d8fd29fb731c43354fd99eca35027ebc05b01213f4e0478fd30cd53f562388d4c8d07035407a80dd0cf21a0a7e9cc7100f51b4e07a867f0cbd028e03180bf014518867208e730c411b4636986d11cb639043104fd18b3a164c1314fcf8bf63f3438086c90ee618827e6c57f0b0a3f2e7558fc99cba0a0a7e3c5cd04bd3f161a180bb1e313f0e4d4829d11ed3f06153829b12093efe03180869f7b1b942ee4f0f9e1e125a7ddc58305053ee606a80da9f6f017c0474fb58cf2036a7d9c5d3098d3ec61a18c569d2f066c74b4faf82ba061a7d6cc41177212bc62e4fab8d2e19527d4c1bd04553e9e2e18ed11d421ce27d2c1cb03fd1d8e1a487629f471b943b84fa18416030c1154f9f8a4214a449348eb85560a7c15488ea9f3b14a43084f91846e3e42053c0c1014d3e6e2a186269f331aec1224f97834e192a7cac5a50c1d3e4e117829b05093e4615e81d1052d3e3e38484189f1b16f43114f8b81de0a527c4c5270c213e1e11b85a09f0b05bc2d784989f070a8c39d47438ba2155c3a1407f816601fa174c21d05d1184e2d685290c253d3e2938f4e8c270ab4309476d8a8a1db2149c1d705253e0632d875e9eff13ec30f46bf820a1afa7bec29d038e0a1a7bdc5590a393a5e74b83ce9ef319343ba86229eef14842d5860a9eeb07540eb8edc9ee70da47854ea78a520aac3064e539ca610b427b84fd0c163a9c30f4f718dae1bf27b7c4f10c3d3db6720842d09fa187a7a1c3690a6a0c347a1846507253dae1f684009ed33a9c3064f6782ca05da7b2c2f106513d8e0ad84809ec30c3c2004d539aae354c1d18cb09ebf32fc67085d919b11c7e761842c8d9f0bf4367804a89d31c7c3a944a389d2128a7aec74b0edd3d6e03580a0884316d421085f09eb31d843aa4f578b4e132c2ee4f558caa1a840c14f5383a20a3a6adcd5b1b513d4635282fc9e9f3a443094f4b835a067c2594f4387da0c342004f298c8619aa78ec5b91cdd3c5e1ea83651e0714d47814efb80d6028a76dc3d506ca0efa767c5270c1538fe29a8e3e8a6714cc1624ecd8b4a3aa629384431d1e3a443054e99818a029a747c3eb0886395e1b0842c9cab155422c862a9c8b0d8c2164e3f8b720c3473746f38de638ce382840a9c5f030c053476d838a1c021e0c51307811d8e178832c8ebb132c2ed475b80423ca2285c5fb0a1501be018806e8e0f121438346519de61942363c6011c6513d627a86c68eb317d472a47578bee3912251c48b09451d4605d8ea88e9f171c76d47498a863a623a3c0371c5d12ce24284b28e8b17fc74747438bfe3b3239dc5fb1cad1ce62428f1c8e6f00d477d442f8bee10ba39ac5f51c7d1ca62ff8ece850f17ec14344978906125a258c485096105ce011817282eb008c0ba4171804605c2181c02506050bfe01282fe85fb009417e4301804a0c0203ec02100f901e6010807880f7008403d407f804201fa06ec02b01b9037e01580de81b700ac06d408d80520232048c0290121023e014808e812b00a404a40938052024a0c2c02d0309061e0168186830700b40c1418b805a062a0c4c02d03110c860178320864700bc191431f805e0c7a311c5f70c451c8e3b187228cb71db432d471f8eda1ca20e6c745039900463a280108dc31d14370469f8e8a1a7a38dc7450e6d19be3a2866e8dff1d1437f46458ea21912374c7510e691b7e3a886de8d3b1d4434e46798ea219e236bc7510dd11ab636b86ac8e031d1c78b42ef8eb20bba372c7590ead1aee3ac86ba8d9f1b3c37246eb8d9e1cea36ec6cf0e011b6636786ea8d6f1c7c39c46b58e3e1ad2350c71f0d411a5e38f86968c871d7432146a58eba1b72340c75d0d0119063ad86408d331d6c38d465d8eb61a622c4c74f0b11196e3a485888a0b1d0c28242ef8db20bba11ac6b70469073635281cc8097197402546558cb6012a329c6550095191e329804a8023191c00846458c8a0042321c64300211c463b787630e2210d2775c5f71dd50a0e2fd8282850b17ec14242898bf60a22305c5f50c15184e2fa86128c2317d43084e498bea3922313c5f70c4d10c62fc8430886b17e421a442d8bf210b2219c5f90865126624184988937120c24d4f3b80623d2a793c5ff1e4d168e01885a29e4b12347924f1587ae3d0a789c5311e751b3601b86cc8c2f17fc78a45fd8bfa185a744c0371d113ad62a08eb4877300dc1dc4197806a065a196c03706590cc601b8330865700dc1954329806e0ca2197c037065d18b62ff862c8c5717fc315462f8bfe18ba716c5ff1c5910f6300843c8877180421d42978c060a5a220c601088110e63008438887f180421f4f0b8c023c4a0b4c49102d10be624782f8814b00c405244c7891a))) (q (q (ReplayFast.packedGroup 6 0xd2474450e78ab2027c10b50e5890a393476847258b521c92871c3eb0b821d32791c2b51e464162870c72f0ed2183a86fce73050510c62268430a1bb13c427c8fcaa1b706f402b50d9836e05da254c5b909511c6e38d870c87670d2c1d9832ea1230d54848471987a61bfc38c4efb87ee0ffc2d04135826a3bea74cc1431d31435e01580e70cad43562d984a4865712e419550d3818a0edc868c13d1df5433e250817aa19b06b4865c0ed0cad106e076841a800b009436f8657000a0bf2864c0c31eb50f2628a851b0791431e065838f00ae005c18750c5818a029273dc1bf1cf5430e2dc90a6a18301a404350bf8a960d94298851c8717149c1b0844307151b8637082fca17b0aa41368f391eb23d5a85dc1011d6542e610280c300dd42de1af838aa16b0d2c19550b3917222b422488c2a16314bc16250af8eee18927a9c5ad0ae9386e11b8f529c1f16942ba4cd799ae386c1d18e0ea15b151c25f50ab9c823ad2854c31d09961c1a853c52d094942961c290a380b6428a732c5351cc942560fd9094a14702ac03d431f87420c7a850c15d0305427e012833d0c9542761ab805681f303e403d509b80be417220dc5d908351c761a5871ca133192c84bc68d02ad42562578188a1271a240ab5091894213ba370c6e1082d3f8e1a58fe2a11f0d3c19644db81620e94213808f09b61142846c0b7070201ea845c05d00f50c7e19b831ea113038c52c80dca10f070402b508587da10fa841c05b210302ac047507f89c614b42b6507d84a609642d0507b869a0ca283cc14101c141de0dd8e7ca0e331c43529070a0eb0fb421d479d8f3a015a839c3f507fa3f9a838c38705fa002c03d4d41805e3502837c01300ad41b619b83a1079941ae1c3807a85e70bcc1875069805e0bb43675067838213ba832c2f10ec60ca4831c551098101a603380690a3941861d2808ea0bf07ec0465027835e409a82ec3a3011d416e0fa808c827704ec7ad505985360ad439d4f218b4a1832310c2b7038e188222fc52d1e41083e22f8438840b0814107851c827304e407041ed81960e34034808683cb079427c81ec94d7055c5358416893f127c7435057805a0cec25790558caa1a840c34f978046039c01583471f2d414e07180d514b2036a1ddc3bb1e7541460cd815d02e9413e0628357076a0294132832ea09b14c41cc406d80da081405243bd86920ef47b24e7b81a239ea825c05f01192f2e8258bcb05c22fa2825c2dd05be2f1a821c06b1d653cae01980351fa12c1e0568b069873410c61c833d18ad2e165c28f2b1741412605f80630141411e059904580ba01e25c2c1a703422e12821c345068230aa820c0b301762b5a579c02d00522bca81fc063014933861a68ce0a07b1c043648288a077014c13b503983ea2c3281bc05504ed1c2606e8709082d40d6055864aa06702cc02e807901f303e40ab5031838209da32cc48b09221962817c0e301b940b6017802b165140ae63085d917f940a604c83c49fcb122c2488f8f837605ea76ac6b70ca93386246848f06593166065857096632fec1708be0907f2de45fb82e117b9208e2c9858d06b23b523dfc65d0c8d19660dc817a897b2e0c5fe82e117c512ee6238c59080e2cc2032c0651d65040e081801e88c309dc2ea8f8f01b90e6e015839b1949108632c8416873700bc0168ccf196a108425c84bb097a20fc23085ed073617ba230cb0f162200b465a802f199e108425e883f0972208c2308cd904aa063c1f99027095111860168cb5049e32fc2108257198a11843df4823805a32d41278cbf161e2c440178ccf084212f441f84b91d0e338466c882307ee3f92670c02d196a2c3c588802f199e108425e883f04aa0fd42d0483f805e333c0168cb5084212e467085b9049e3a1c65f883f196510860168cb50066096c12a824f197e00b465a802f199e10842da85b91d0e32cc8148ce1107f20fc1fe8cd8a05306d48144421805e333c3b18cbf005a32d458882f700aa0d341a7842119b2409c411cce1198e32cc2548822a0530d3c277483f8b7216d441183ff198d208e2ec849510451b86370870c8f7f00b465a802f199e12e40ca8ce10bb220fc15c87bea04f05840bb49518b5a16ac4a85025847607541475023895606ec737502181823d6a363c5610ab614720a9c0330062054a220c10908821b1a80fc36908791b1e08486c7052d11062cf84408d8f146c0ea81d70d8d4076077901b87d610d27f9cff30ea5406633786849e9f10d432687751d693a3e74784431e9d15d67b4861e8ae715d42838572a02f14c41f1856a8e9f12143a744378b3e10dc215c42b052d405674884328c17182c809cf590bb53afe7ac85de888311041ba8ebe9e1b171478650118b9a3e1a807c2fb092d3e1e3018f869ccb16e4732500d86de0efa391c52504da05bc391500b836e08aa274c4e90961402675584ff05051c961368724a00f13642a3856a9f473e8c755500588aa18aa801c1bb02fd40061aa830e9fff0adc0e38fca9ffb0c7475a844f0ee61bd41d54f239e460b8a7fdc1c705053fe62648e3e9fef0f5468c4ff5860a0be2391c4990bba1c8c3aa4ff39c82187a7f8c5ad054618327f7c1050e7d17962768056873717ac2f2824f09810e561cd850d07291a3e05d868f07993fb6001807a8db3143c28d83968cfb14b427743c78db2) (ReplayFast.packedGroup 6 0x26947318902a3bb16f430f51db8b721292891c1cf22453fae33c869d1fd5185602d808c8b6316c430a51d9821246b28ebc2d91b69475629883e30add474e18683948023004434280f28a6f14c487f859d0a6e3c228e8c3d70a963c6a7bdc1d11ef539161f584491c89473e03a8e6c80031c240008420a39314c48e451a586c21c02895c5f922553c263018f0885ff0d0417f4d93857e364a891c601224539fe3008e7ea1eb0f6c87a505b815e416a8b3c52d22cd3d0e2dc8f42a2a317148d244b58b8612d27c2c51922a118ce2928f848b1f18cc2c7446181ce11828e6c4d91c7d163e22a91cd0c2a163c2c585132009473622a85070a1a472e8028595087147261f18570a36f0f8c8d08479236e313a8e3c4f31fe1471631985328ddf0d7c37751c380be1a0a8e0c0ff029546fe0e58282a37b0bc418751bb8a960f0a8b3c54722cd403e2b783930992403a384c0e70e1105860b090cea287149c8a14f439e863dca8dcc3db08b611fa8dbc53107c6442e1ad83532216405a8d3c0ef029539c68d3844d1ce146d64679007119146ce07f91ac8933169c2918498a3631cbc3bb86cb0c9a0fac225862709fb13f421a51af8a9a084a8d6c45720e946ae1ed8453227246a6089847ea34f15042268626a34b15042278626a3471434289856ca3430f8c23f4083810603ec091519f81060dac1cb519da1ba3da22c7c58f0c29464e2a39192a33700cc01881489f333e643b2458f8b1e10e2394c58b0e51464e2969192a323072c8c84dad8bf6071c1af8daca333150430f44bf8ba612fa8cbc22f0b7a3f2e15d854303963f2a8cac089042d464e26c856ca32315141af8ec68d830d8c360518f8ba642b2719ce330ee146362a18e0e9cdf14b473750099c8239cc804518b8322168a8c4c4cb096512d629d84b4a1c30a8c8704f81845e3e047f842398472007a362c2b70d89461e29786310c29461613685bd22e946062959180a307396c2c28e4aa30315041af8fcea2ff0ae48bd517d8a7643920b8c2330462190434881709ef3152c1eb856e885f112c7bc842ea2f7150c75543f19d960fc421f50fd858e43f28bcc5d31e4945de0828f90a2eb0a9c3ab4e719ce239127e6c5011f9945ce1348756a1c3438439d4f098a9a3c228b8c52905563da28b7c1b1045544ae2428363225518b616585d10c5945b62e8916b85963c9a8b4c0850455459e26c856e87e30fc489b851ca2cb14c488b4e2d859638b285bc21b1e451bbe37790b6a2c7013400f5161856a21c28afc5a3032201c28aec53122b70da41cb511b8a523a9c10d81c522361d9a8acc4850a7a0d8c38051578ba6097a8aac4d904c9454e03a8122a2a3164c11b82bf1d72041c7798eb2a29f02e48a6c1ab2131452e7538e3d1dd945267398584a21f116c88744bf8aa212fa1dcd0f1077243da2c2c5010b0a0a0a17fc49505fd451e1a29098a27b44f403d510f87aa443a2e5c5cb097d45161619102a2870d7c38051418d3a061a360c5450e0109ce3608272a27f00d401b84c68d3f060c34f867aa27b3b641e640f980ba02cc07c513b8dfa1b7c17f4d87890a361a366c2390d9944e61b78453087944de0e981cf003d44d617d8075072944ce208847aa2633f4c0f4512f8a4a125a896c4850a7a1c02895c53d1d8d44a62e984c4a24f0b1c05151258866140c14351238ab20dbc28e51218b821772392c29b0e49447e15982e2a23b02ec829511b8d5607a288cc2c72205407e22b80ff203d361e2e3874c8aab15541b28d868aaf155c1648e2ca22f0f5488ac365072d444e447829d10b139fe2988e7ea22303240434dad8a561c026c3c3d5078934be6d68d8705be34ba887c3651e0d4436283910b8a260e4a70dc2bd1c35442646a826d10fd364e07e845d1b263ae2274c4e90bb9441e019803102a13be677c851b0879298e5418a63089229da52fca7f14e6112452f5105a07602922d1c2110b46085a6c9c5151c59349e6c982d31a4d440e22d809f029d408e255902302ed440611b8f9102160fc43288191003d3c1e2ac8f06a1ff074416182968e3f3c341f5844b0e3e1dba87ec1950ba6099412f84c904d2177287dc15902451b360e7819102d10ee61328e31069e1b341dc843ea1f314842d58498a1ef0fc41b98438a1eb152c22983c4a07b17ec81e50f3854e086c0e28f44a1bf1d7c27f90dea1e338c413290ef869e0ca27fdc23705291ab635687689ed33da47554ef787ce3bda7c1cff11c7a3e0a776c22f05423fea2f2c4eb0bc9167e2cf8eeca1cb17dc87246e1867e1b82535c0eb14d541a619a9068a0af068482b47238b5e1c8a7e2c0eb1f890bde01b82f69e470a6c79150cd868e4332310c29d0c41422606a9088a12b068484a44db80be136a707c5bd1c1d41c60599070a0b7017c82d50ed81c6055a7fec5411ff93f3627d8fcc88370d1c20d50c786a2431a75ec0331d79426e058909aa0bb02c482e506181624182832c34920c90fe607383f8a1d7038c8194fd381563f4a7abc5bf1ead0bbe24382eea12306ec8484e99876e3a62195c34f0655433e0dd90ce841f0dbc107474f8a7a1d3a803c52d200d3f5e0558fd6a1d306dc0bc4f4b8b863d2a259c5c309651ce62e187388e6f06c439b47298a921ca23a2c5d10e8940fe31e90b080db030c036439b80520e6a05fc0bf207d3d961a48f649d13)) (q (ReplayFast.packedGroup 6 0x34484e44d18e7a12344119241247e2a4c2908f2b04c2490c14c8f210eca1c1406c85930a22145c2ce85990b1a15a4268841108ce1074785805714e60bdc53f80c30b8210341e18a5e89a312344119241247e2a4c2b4873d1e5648849218299107220dc2c9859d0922134412f922b032d13462908f210ed2193c26984d10432123424882b30e6e3f442ec827117362ee462882e702ba02ec82a524389161234854826d05522fa291fd2412442490c246873d0916491c91f8b90a48f0ac42658f8511a9490e265848d091642a40b78942a483132428485112485208e26485110b36122c284848f0b1a208c2b792410ad949164a184cb127d490e2b6856f0b36122c247858d248347541f38f6188e23d8291fc2a92151208e4118ebaa47b122c10c8229132624f475382ab0ed2193c17182b514263e144654823843209a439e88232477164c2ce848b0fb620b477982a905663f467978f389047132431f88229e7f42ec14a48238a2214242b5882301a23d0239ec4c90a22122c284848d0b1a2a3c4218a9509962a5c7e8856b0ada3cfc411873c9fa3122c547848d152a132c31f8a9684c3164c2ce848d0922098439b8fd0a473046c0878072a46f0a845c85235951e05bc4a241038922123c081523382860382918c59b0b1a1002121c22f0546090a5f1c16f17412b965d18be303be2b92917d0b318d548b60da8e3a9d970f54744410382063b2a915d2252453045c0908072a44f0abc44552258b261674105820904bd2f2e5e58b6916ca0b6c5b0522189161244874421584ae085281cc4cb18dd2efe81c8bbea43f0d647e450a993be275426589da9ff3143c28a856c9e9315347a44fbd819a3ea271bc3571c6d38767de8764896b3a8c75084b49c2714a479047c5853e18422e5d03f215200c401b85cb0f8a487c3ef87e908221f8491087e30892107c3f38ff919b7387466d83a31c2548862e58f730f8942a601880370b961f1490f87df21521dfc3f08449203e1f8a854c471006200dc2e587c5243e1f7c713877f203e42a43f1521f87aa0f023e2c7c50fd1487666a83a91c191f162e587c5243a1faa3e2c7dd244200c401b85cb1e6e1f7c90f8031006e3cdc3ef85410a4e488c31f87e71c1e0aa43e252239c42385c1d18cdea44300c401b85cb1e6e1f7c0198473243a1fac76287e323821dfa90fc44f0fc148762e8920aa437152c01b80311c7148661af8ffc8ebb16fc3ae51dd8a82477239ac1f91c95172e2e587e308ae1dfa2e5c5cb0fbe1cd422390a9883e1f9c20887e11ff240fc3f44ff987d6110c3ee92190fd6153c445831d0a7a42a43838ff90fc9153e2a785cf227d48662d285c107d600dc01a85411e1a1dc438286e50816176c18e84c92252222a39ac7350b961f7a39ac77f08ba115c3f587e10be21f8a2e5c45b0efd0ec62a5850d076215aa26ec4dd0b9515fe0e285290572150c2fb844306c21cd43b3875f0e0239042bf917a8dab071436a4f299e52023a90bc1052271485616f82d91ba5484e06480d10db148461b7843ca32b06048ca51e7856e3bb271cc3651c7146c615281c705763d6e2a187749da317148d84ecf8a76071c29590e48527110c76740a181423d6c14944b39da23a8425945398b8e14e2313c5c30c4d452677690ef9cba454238ac5fb0c1a1d9c3af914923cd1b0e24185210e2a3ce2144c6c305113f26246848b09dd397e0e382a5056e1dd672f87750afa3f223baceab0aee397a260c64d0eea1c5c3978fba85eb131c26082f521dd08ee11d81d5052d483e1b389e889fb390477a83eb089613f4786519d83be2ae229cc53d0a71394e2e285748b030fac22585c51ca510c61b184308af7161c2c0857b053e437e15b90dd233a437c306520d8ebe18321ecc3d9205138f671e91bea41718dc30b50a98a7a42a2904c6371e4d3c6e2a48f1aa40f132c3a74e359d4e3ba471a476d89061db28c8c5fb23214816159825ea40714c41f1920186d20e4a8ffc51b072547f66ce84951ac547ee061820922dd47e62658738a3ef15048fac29f056e3da24c0c981089e25da87cc1a521f147ce0ac814ea3e31c142064f6d9dea3db28f5c5bd23d51db6292876ca3df15042a1895ca1eb0dbc87a51eb853e3ce43af8e4123d51efe8e891651e26032476f41898f7e06228f6c5bd23d70adc3114fbb856e3eea8f4c5430572189278cc345016e3c627ddc6250c4613fc7dd51e783961b0250ac637142947961f18480a2d718dc8b551e188b60f0283fc44d1dd5286614f8e48942f00bc01684b4942b152480249e98a623c223a0c541089a187a2f8c36313d116ce20f85b50be1128e2d985490b92128a196c34d065918e631c90b0894714b4271907f094615ac3a085ee941f09b41714a0787c60e52481c359210d222e445903f120527fe13685a90bb927de31d853293d3150438f420f87da083a481ca171206286431b890322da28624d2c4491d51240e8f089e91206407c5034965883e1202481c90312ca27da481c9ff0b8a285450785ab089614842a0857512060ab44d2496593fe171450a8a0f0b56112c8f089e90a42443c4b289030a860aac2ba51e388963b328f0d1e1142a283c2d589ff23bf112c7544a1593fe477c4fb845b1cee281c2258f1713d2110c713863f1d9a28528f0d1b3140d477e4ff8541089e171430f876f0ec2) (ReplayFast.packedGroup 6 0xe4c7df4bd580b612342479061210230ac1ce83a9216a30a25e5cb4901aa2c9c5e0c03300e503ee07d8eb2975f16bc2d6893a97572fec5d0823f18392e9e284858d0c3508562888519042a48b257bc0ad01722bda5d1c02f171a2fd457d8bf10046069c1d18fc4971300c401a8216820f041c01a85110a320b0c74a81078b3a041a598cb31187d2bfe57f8b7096d32da41a3834518a12da67d88c5c966b0cec19c8c5c9663315c2578bb695ff2d742578b80932f265c6374ae5985212545cb4997978212bc6264107820e43fa41fcc6f187a12545d14107820e3aca323c5190b3a3cfa2f7c34307a50196032863d21620192268c35b066512f628885090ada15c425e81c1243d0cce0df8fc884c32b441c28c2a819b09b4791406589a209841998843019a019409085ef13c1033632390310199191e199884304c2033428885090c8e179c2f280c918b1191e19989e1108609842688065024217be28c859d183a0a5414d8a1e8667098406684d10a32167441f8115132e2b941f385ef0666191c60e4ae584ea14442cd848b0a121634572856f0ada431c2f4840095cb09a410c80c924763d024cbc0cd04c220fc13a859b0916123c2c684eb0bd61004863830f0bde032419985e51cfa00c43ed921b055220246068c0907462bfa41fd0310a22166c284858d107e09dc0de856f0ada11c42004647852a191a41fc2770a22122c2478055037a475418745ef8a2214242b785e70ae10cce064811905623e447d4426184c20ccc2f74647853e0aac48345ef819a134432c9031056217bc323433389a203341308659066517be4758c1c866717bc158894511d60cca2f7c2b10c8e0aac199cc1d0bce307a130c0cd0a321674199804d2076196413090bb052a17bc57280cd0cb2134424585e7107e2e840ef8be08bdf0134061807284c3033426885ef066640ec0aa85190b3a265c0688261052e093431f8b350bd612024cbc5110a120fa431f857086672da42f780cd04d21344245848d17563ea45d783330436265c4c94333891612342488be1158a07049168f8f09de0d3c1aa835b004202cc5d38b8906660d645ea8bd117b600b40cd8bd705da03ac32983811ea1265e292899d132e266c1558b30975f03347d484d1091619645d787c3132625642f28be2975f033413a84d10916086c5d78be109d639625d7c4d10d52086c3ed85e517c12eae2f780cd09a214642ce87b504c20a5c1268b350bca40c259acae3166a43ac5aa4b698b26167415e8ef321763e42598cf211eb23d5a2f7c5ef10533e4408b8e1a8e6f2ae45b081df16b117be39b80cd0a321674414829502022cc42f78fa915722da40f08b608bdf040459880cd09a217ba598c491091e458a414c11d105117be7de848b0bde070481884eb0bca39643ed86a90f8520a606684d1170240c42f38b828e6f3e1442d42618f6a42ea066c0cd04c21cdc79584d11051297e2df90bc907f0a641588f91107e297c54786a91339297e73185ad0ece446c3938633132520fe4ea89e112b216ac88d48299796145c2848121020620fc4148945126e110c7568916905320fc25e8517091614244148a5f17c22e245628563072e2f5c1c28a4302de26da52fc2e1233a2d62411c1b5032d098606684d104c2208c5c085651705208e41182dd17f615945fe426184c20ac241cc1b11c750986130851910723ae407048399e5642ea066c48d092220e406681b1032e297c15881131f21297e41c80cd04c2095c39b84d10a32398432388eb104730742b28c1e8c8f122c4a2882313c1033641c8261019a3cac2c9859d04be04b452f822b0e6e167441c859304be13447958261025a297c08e80cd03de489470d80571dee191c579c8eb128a0a7450f464786662bcc60e8b9117d22ebc57f8c0d06b6008c0d2815d030602c4608865d01da191a52fc5190b3a089c16690bb023a0a5241ccf2b0b26144428b859b0b3a1424598857114be20e4131812d08da3cc421c922e966318fc2c9859d1662097c131812d01c12cc62cd84750bde1634245848d036a13bc1aa840094bf3cac2c9859d04be20e6288848b0a1212342b8856d06b2033c0da85e509dd20a65e38b8d03be2b22411ca1f246a48da39ecaed15f60b7457f473789a2122c24892211f1e2cc45c085ef8a2214242b684770add13462c9858d0992208c268863f0bdd1a5e5d584af17dd16661c7830e89a70aac88d44d18992142428884d10ade0f9c26484d10a1214442b6856f0b36122c247858d23aa3d82268c73d0916134454685a5091a2a2426784cd1046164c2ce8219127a0aac75387690c9e16640d884d304be176488f4599891613444118a8d1e561cf428c859d0b32490c15890bb052d166639e882309a2122c546848d1512133426785990456490c15e82b08b33122c2c9859d045224f41558e3b240a12342458a89132614fc10c85a5105620a449e822b0a523a9c0e280a9247a1d9c138826d0d563a3432a81e71e3e1a5c82844d3843212342458a890b7e169441588290b26167411381b1127a264c12f852905563a9c88d81c50a7e0acc3b387651c6a1aac74686e50166079c78f85df1c8e41441388faa89a3208c39e848b091a1484920923f1526490c14c8f210ece1aac2688227248a265c87990a889a3123491f8a930992208c9208f2b0a221424268856b2056)))) (q (q (ReplayFast.packedGroup 6 0x984338c0550c7e09da060c0c108ee0982060c0c10a1214441a8856e818311dc13080c100aa4894115466796a22d542ec8b428be701f40cb820b08ee199a26dc0d50e110246105807d09b601f423b819680fb065c048820b15da122c247807d06aa0c3c01885170a1212442f986dd072d17ce2b1807d80621a5c1a880c50e16436c1fd8b77091a08543858c1d15fe19c45ac8b810b26122c2c68b650be6176403e8a8702de275a385c37b15722d8405a86710e6e2e04246821516e20cec017848b091e0d44187837916f203145ac81a70a2e166c1fd8c1f16ee01f459c843f16ca01743ad807b1d02039c3318b5d15fe2c5c34e815d030a24c40f784271d322df234bc5110a1215bc5b980310922123c34b80b715721b76031801e8d2f19c460e80c300622d7401683fb16ee2e045b9834516b2069c01186970c961c3436e841b16c91b765c08b5916ba008c34b815d037a015c1a4905716e11a5e1fd8b7701da2d9431f8eba8cf31444284856e8ce3122c248817c80fb122c2478351061e0de41bd8ab916ee307c59c805d00fa198c385841a832f02445c1820b07f6065a10ac3b51d11065e1058197042a136e1aa8260832f065c20cc5090a2215aa130c517091614242478418832f3d34105819709161424246848f06a20dec187911708da3a2458784db04c22934527903914a1136e09580e0832f122c246848f073a3a240cb8351061e136c5878c1f0e7e164c288846d0c5601946268c6118d6100c2268159115d136e23981968667144428483330ae1065e28b848b0a12123c0cb8419861e046c1cb41978a1214441aa856a8123082c04881970416022420c86668977315c1d18c488833082c10ac48b091e0d447f04197891a0e747448b7107462dcc245848f06a20c3c1bc837b1572428c331870b06f62ae4055802106a2122c24883fb16ee0ce40cb8b17080e435c0738199083205ec2ea8b591f92069c5c041978d3a2ae405580210112122c248817d0dba2d645c08567042a2d845ae81a303ea4282048c20b0122065c25d8b70832f082c245848f032e0d441bd830f06f2136c7e98ad489b7122c2478351061e1234765419784160224333409594ba247415289f48123022410584db11de024404a8666818f106c628409587f6031c04a848b091e0d4418783792146197c7708fd703de0dec1888089032e19c40878073009e164c2c6827708ee17b2338c509091a2f1c5fd88390d2e445c4019238832f0fec59a80950916123c1a8830f06f2428c32f8ee11fae07bc6388663015600840148491032e3af471d817b170a194c49080e5165d065e044804f2471031e04a848b091e0d4418783792146197c7708fd703de198c63880ab004200a4044848d092207d40638bbf032e06cc0cc8bfb12420fec62e40c7867606ac329837b021e2f041bd83fb00e600d45dc80e7163902561bd8095158a043c057837b156a19c45588fb70cda19e4063467181122f021e2c6a10ce102561bd8ae3021e0dec19d83510916123c1878509091a02540f78839158212bc0fd8acd078a04b488b88a6878b2ad418883c48d07109c2048682878b2ac406a846d08e609841e2409586f6022455a805f012a19b433c80c717822ac2048c091015602bc568837b0ace2b12063c0d507f22c0a048c09100b6017c568837b021e2ad2048c0c70916123c1aa830f06f202443358c7100f60f8c5684b0387f62b6a568c11b15ad031e245848f06aa0c3c0f7922d15a22edc0fa8bd7037e145c2848397018e08aa568c48b091e0d547f049218672432a477c48b091e2dcc1a8837b061e2ae41bc802100b602ac03d86630cbe3b8404881ef11de48b45ae81f50ace2d82477cb810dba0fec5bb46dd86761a7401490cd16ca19645ac81a721ae2c5c126824f16d642545ae44db89b62de410580890796199a2ccc921054623f226dc08907960cdc10584db0b32199e08d86668ce726844df82a511dd199e28b848b0a12123c1cb830f00a248e22cccb39022a02c455c805b070a44f226dc05f066e02c482e86730dba0f4225dc48d0ec50f16558870915b50dee245848f06a2166213fc2bb00c9098625d826108061014594426198821024597420b84162d24130810f16dd09861308c3504162d243338b03015a045c08a8c0515a22e5402d8bd51fb601e2130c20b16920454130420ba4622c9c9188ba71862082c3338b03186a109c5e5859b0a2e03bc21f805f0a2214242468c2b07260f1483083a509b619ac4518a2314aa14ec340814f02420e0c1bd80f70566301413f90e4979730c4568866701de2f2c581805f04c230d42138bd5203203d2130cad10cce2c0c9188c3108ca3384615826118520e8c7e94667a462199c61a8b2788ce30f2333cc2f1856199c05d8c588ccf199c5938be10062410c5a4908918b3082c5b74667985e30ac0189231186248cc7598c3500b2018c5688261016e01ec33386dd20da33846144c2fa4622e9e2388c3c8733101c844420b9862145c2cd85190b3a142408d810f023a056421f8399169230145d382950416098444e8c3d08de30d4213829f13cd307e0189042972b078c0f08b94983b06c41048e3a97fb077c5f4c05d016a01e25f1c05b00f1082e23b8c3c8277082c09d4bd18176055a5cacb9524422f425f0c48d091e10142048c2f065a30a25edc5170a12) (q (ReplayFast.packedGroup 6 0x428239bc2ed066a0c02210c0e7084109d613a8fc68e5b12c439683aa8e1b113c45742a1854208bc0b785af0eca1aec123470b8e16353416a8d368e170b848eb46dd81ce037234fc6cb0e5e19343b4843309ee184233ccd3319560e8c69846738a5a138c86a46718066015a1f0c5310a8e0f84333c4df0ad519660128381067a1b3a328cdff03f6360a323c6370e8918be1f584328c4b1b942d4826d224117ce6cb8c8703c6358a2f6c21b06f714941bd45e18a960f6c229900c8b430a7c2cec2bb0b3913762a384dc8b3b072c7ad4599854a1dd22c6cc690c4915662da841f0c7e17b22abc44b1d1d14661b084430e3d12ae0e88237032a174c8738650879315042ba43c78a5a12aa1ccc4831ddd05460a8805686f7120c76386a71e8909867ac85e0829b05640a64151888e155c130803100661e74163815902a10d2601a80310a36144c10b4261806200cc223826104fe0b1c0a8815904ff1e14227878284e71e0c226878a84c300dc01a8031088e156473a836f0792085c163878508961e2a105c349237906f601080292069065e1fa83fd0b4105ee2e88e548123015417d923080e7101426d4063808a015405980ad0122018c8208aad0ace30745718ac102f62b5417684af00e62ac460f8ab501aa065c19183c7205d065e0bd8ad50812101c56f846515b501ce0598063015a2ab4018904300e6018c0598091015a2ab460e8ac12082159c571817b15aa12bc02a848b091a488455e8495032e050446241978b26144428c859d091612345668297111623140a1809b0c5e09fc4c7406380c619e402a82fb17b5018e0568063012215a4587417b876a04ee246848f2169040e1ea8fbe81f7010c06d40958d3e036a048c58d15ee018e01880631d65015610583fb00a9020e5f882dd181901f6061813a80e700cc759405580fa082c245848f00e60d5418783791fca020c1bd8115010a01540488fc91cfa00cc0188027006a17540bd8679012a31445cd8c4116122ee419b802307463a5a04ac751169a30fc1cc8b2a810701cc10583550a12122c247830f0a2e3ab2039c07d0416164c2ce809506a20dec0818033010601cc05480b90166015c5568ac5183a06f483c825e80e7082c04a837b06a2040c041848f092200cc00f805909160c3c1bc807d091a01cc02380eb04e62c2456d8659049e085403d8b9b17723eb4331815d228101ce04a8103010600cc130807301f60382039c48f041600cc2458351061e0de41bd807d091a01cc062821500ae065c0cc848b0b323a1c3859099005e2d2c07c8ad48b33164c2ce825f0cb21c2c31d909884c300cc105837b00fa0554126826120f201ca130cc1f022e1cf2041c20b012a0d442478491020600cc00f848b061e01f40aa80892452020c0704103812a122c248810302fa01f4056848d04161d8c0cb817b205a0dec385826115c62b6c5588ad5157a101c0d3842084c3082c1bd870b00fa02b4245848f06a20c3c1bc805b2146198c32f86571dc2199c0f7808c8207123410580950ec60dec03e848b0922098460f817d0205098603e820b06f612343b181970b32122c13081031e7a01ca130c07d01660084246820b06a21d8c8168031018a015c0cc82608b332ab456d8ab115aa307c20384db1569163605c80b3158909860bd9098832f2cd46208347189105ee07580e3165d040e385902d161a2c245778aad15ce2c141a380eb034e02cc063c4070841025603e820b16d201540bd81970cf219c404a8b0915de16340758023034e426204ac07d02aa1204105805502f6065c06385110a2e122c2848491091e098407580e30be631445cd8b2f0066007c0818091233e0d241e18c4124520e8c6088647012a19cc0b7859884c319c403e8155090211ec105805502f6065c33c8b690a22145c36e870d170a069c01a8b3d0206024407d834907860982386c20b00aa05ec3868029213201f2386c0230e16045459e467180fa065c33c820b00aa05ec5b48b0d18ba2e8401480eb0046055c343868b1dc2195c5c28667006a07bc0488093069212ea31dc02f005a2ed20cbc20b018e00c4048807d0ce2065a2f9c63b04ed065e0aa8480818f082c02a817b032e031a02ac055009e02420bdc48b092205ea063c07d0cf209cc5b4820b018e2c3457d8aef035a008c84c858d805e009c58283490121031e03e867904e62da401486dd0b1a031c5a88b55167a06b4011864b0e1a106a063cb6900fa09cc33c86dd0b1a031c0148117022a2eac38581ad0c961c3416e841b182116360148bf117ee2fec5a18b8d034e04540118653159231c4852427381d603a45fa40c7805201f433c858d16d2082c28885170916142424786dd04e6045c08a861b072e0c3c0288349020642ec1e1870b0be619cc25d81a70c961cdc3868ba30746031a39bcc0905ba2fba339c5090b1a186c4d68673137e26ec2218c148be72e645cb85f317211c2e011802115791b76014807d0416123434b815703de1a1c3468ee11f6e0e7474486670c96008c5cc909b172d199e0cc8e3b170909ce0148b551686199c59e81ad004609ca34bc669209519e605d8b068be70e8c33942618c6e118a0cbc0310416024402a81971f4219e20cbc5930a221674284825f183a15ba060cbd705c22fc2048c48b0a12123c187919f1d6501f6105819700fa02442f980c108ee) (ReplayFast.packedGroup 6 0x14542b742db85b634e45b28d2c986b48546cb82d31b3517be37f85ee98633b9c7db4c2f9c4a341c2038e1498570fac1b18f4e8803165420043f18a9a0fc25d7c529175d30a62d48c1f8b7a3fcc2ee4c158b4e17721ccc5fb073130462da8f6a981b14ec604c5291cbd0b6e16d82d1059e348216dcd2f05b63492602c16b0ce52fee7368abc97eb1434289857097e30ae479a917e97c3006436680a495af01541c3837f15ad0cce2888509066615aa5edce171c5612bc6c042898a520a225ebc5411c1d0a260e3828897ab14ec8fa4bcb8e5e42ba5e3c031006e0f020c9c193003d2f06113822900ad2ad615a8ab4977f0adc15c885e977317dc2e18f5d1d452ede2988f78976b0ad48df4af79cba2bda5d7c52105452eae4cb8820974f3cec102420da1463f6c30a42038406083428e45918b22097a0fbcd7703e607dc65a4ba3815a055a001c0b700052b8e1ce8ae2974317e48ac4b298a422ca2419c54b10651c36226870c9737066c7d7455588b215525cbc5eb20612e562a58eda884300ac210400181ce0002396c2bd22011c2e29e872c87e318041f840d38e16034a0b4c51b02d23b5a5accb591b1236cc16c8d3494c7298c5ca844d089629425caca57089e29a25c8c0bb015a334a5c6cec121090d4e1a98e0a8c6b18d490e9222971302d405b8da286a70ea4668420b86a6082c17983c2970b02b40598c7497072e0c6d54b1781722c5a5c1cd71095e36825bbc3fb02420e52004c0af00112dbe152888a96d747f46d546b18d6203d2593cb271b450026072800896d3142428b839296cb0b5469145a385a60b5c6d7434d837e168a197c34d065d2d761bf865896b32d6416a82e11a912d666cc82d71a512d560e3903c96a341bc0864b4d855223b25a5c01f1dba0be2002c38700091b3e28791fe801702ec01580e3213e425a002c0051696009432b8663070e41ac00586ce9697198c7f641b1806a06c402b4b49a1063edc63c4b2f81762cba2d1c0310b452d0e8378086967b2cf4711833b1c192cf61a283371c312ce665c82d719852cd60718550965f02b466a4b2b82b6015a069cd8b1a560b5c6cd40818102034a594cf390b563c3a2a9c553227d2c9e6de82e11aad2c760ac80e0962f02bc05a8c72961f14c47fb4adb9ae606746c542618b4a0aa413682611e4100260fa8008950f2a1c56d8c9d06fe324a56dc381070a381a543ce0319320e1c70f493d996e0e8c6d04635a4460e941d08cce80070cf400145f38be6320456d44a38c6a128a49dc0cf120516660e3859892730b547a2492f8a5246c2493c51b0a2a11548e5490f806238da0b1c16302ed240628b8511078523ce06280311205238e2fa8f8090a708bc14d85ad150d1ea637289fe8b47030c02b45078942400a255c033006a09720bec035036a015a0b2c16502f90b2e2878507171109ce13990b285470a8c48082cb057e214a215c5bd13fd0b2e165903f127616b447942cb859624f481f893b0f520a8c4808237085624bc49385c50b02112c221890f095624e442980fd1dc623cc7c882a90a2a09b44718543057245fc2c6877104321b948ea84c913fd12ae3d482a312022974429442b820a10aa151d03f12760b2c49e88f3175e08bc1518a87124d0b2e31b81950596214a0cac5d11e4d01ae2a981d1057a06547c884ab0b4601ac10b4a5d857e2972584c33f06010646163851b1dae06448734b07a27e20c21ccc22f07312c1626c8e6e813f065404f4b038ba61d8a57fc1df208d2bee02e80f2821707447c882bd0692042a04ac1ad21f100260ce8feb0cda02340038009012919a609780e08aa302ac3348614813f15447d98327013e0b1c89b821695ef0aec7cd42858b0e0a12313c53b0c4d20de15a883695db3c54824916493ef0d841498443202920de14f871490670f7c814482f831e13848bc481f8bf246923e6c4e30ad51eee1b0871e8f5735b46b484af1ab91af629d8f0c8c6331dc64d8407192d186e1f48f628b6f17342ac45af8e9e3a8475a41eb83d620cc2db85af0a5e186a2d7c7cd03d620cc31885a90b5e20bc4fb881e8c630a640f58833004618c4123822f244d18c60f588330d7a1ae43938e730f76207c29982af0f56222c8f38631106d1eee012849d0f5507ae57687ab0a522bdc3b386ab0042008c0f581c50f76071c414888a95ef1eac73187cc95df04148424aed85561eaa573c1f71589198605a819d0cc22fa2379c5c7063a14f4224836307d61bcc1d54ae3889e42ca56fc96d0436242a56dcc8f03be359a0b8c02302e12b5605990ec8d8717d43614ad18c063dea121c5ad04850bd628982f487b30d941ec4acd8556384a255c2bd09552b260cd90a0958b02b48254ac1891e483a30ac0ab0c29049e0939020957b14c48074171845e05c255cc5f522852ad62d690e08d8317e43604659804a41a224fc35b037e313a001c381000a198c03d80030016196217bc49f09720bda033d11103da019c3634ab1a2260a7c1558848955b34fc16b8db0950f171486f4a5d8b6a3e1477280fd202208ec76e410b8216144c1b7915e949f138c41649f58a0e14341e149d78c721e424c7c0eb01d2177a498ccfb07463402490c0370062355465783a31a9d247608d848091df0d5418684ee918b0514070477581d6055a34bc0ad0d2d1d466458c9f0bb2326a39ec1a303e6))) (q (q (ReplayFast.packedGroup 6 0x21a6587830524360d941cb903f0a9614c4196896900d3180c28e806903aa007a196cb0f060a21a422d8b9506ca14c4741883307aa2f1c0ac847b065a20bc02b486990d2289681f886e90d33c5c42282a510d23ce4150885c8c17169430549e99a0e084a4cbc44b10ed24064b989b7148643cc48b46d7a1661b5c859870d0896228241fc2030ae120e6294852712191cb6291852b05451c2e6408cc319e1171e2e3870a8dbf2bdc28b46d78e1a228a02ac0551a6516d602a85b48d8f015462846c580aa448a101c05504051a7e02a90c080cf0154033466180aa2b4232bc05513d118ee02a8fe6832f01540cb462b80aa41ca2cdc0552171166602a8f088b27015473f456d80aa3bea28ec055217d01a602a8068840b0154102451780aa1b1a288c0551f0d0fce02a83f280df0154037450980aa1472268c5290a4e245a267c2b922e112f628785150ad512ee548831d14e912462df826f099e1772247c8b708962302246c8bd00d6219a245c5ad0b5626c221bce2f00aa030c5d34421856e221a20cc8b51d6a22a21e8c26511150ec6427844f10990e862de85c511690e062de8e1c86af015483e4083867a020a199c5430d3d0c862a18bca863f150c65c42ff87620f02142c29f05090bde8b28c4084e710dc77c41b58b2a1cb209dc29f0d8903060108660812710142104091869e0bda031c5290b31015602a85110a12018c0484083870202dc84680659db20f4a031c47508e615ac6a7805508ea11cc1ad833280ab0154031809108e2353c62c85090a2200dc248856c80ab353c0318c59006e00c4019805505f6144428b859b0a122da4480856b0c6e0244049846700ca10e40418ad706fe045462a814b04e5020e6a7848b091a1fdc3fa84cb0fe5019601880371202015417d8b691a9e316462b8b0d06fe12ec3f6406381061444048806308e211941ab850907d20f6c2b6813b244206c428885930c56019428b859b0872015417d848b091a31ac4cb883f1d6e29ea041c0631a9e024423884d10979018e048848d091e0cb406083d100aa0bec5b480911a9e144428b848b0a1212340318b8116e62dc41bf856b08ce0efc5be83a1144e28942658a2880c703041e88055012214442848063036a11fc20e86370ade48845e0883905fe2b5c1bf80c90242436c04142ff8a2e14441df805505f630e45b4848b091a0bfc62b831f17310bfe02a8bab0dfa1b7c17e82ff05da312218fc4951662290217fc0650a2e166c21c805505f6122c17f8c4715ca3adc51d42ff8a2e166c21c8d4f00aa0bb469082ff173a298c1d084cb064106d6060809108ce1062060c3d100aa0bec5b480911a9e144428b859b0a1213442b88b610c6e119c032843901822dcc5be833d06fe2eac37e86d719c20efc5b882ed07420c7c2258a2281830244246848f065a353c048835b1f9206d40cc848d091613448338b6107a201540128c3f0c7603041bf8bab0dfa1b7c32b82fd01d20bb45f743d18122024e246848f16f2018c5ee8bf7065a318c632805518a60cf4288850918860bb41d0856f07a20c8437c84af1dc22eec41c8c1d03de024c5854bf788ce319a5eecd4f09161234268835b17ba419c1708bf697570dfc1e94491806a122c24890e917553556068835721b52eae02a82fb0916123441f8baa987f015419a833d187d353e20f80909a93113c22587fe96c3018c5b980bd16c123ae4758fc11f8534de1a390d698b301440278fc88cfb152433e4adb98b22b6a69ac52d204534ce3018af70abe1472394c729230d34c62ec8e2886430cdc1908f7107a119f62b9867d0ae134a62de8fa30bbd348619e913b07a532b60fa8cac8d671a7435941ff8a8607fa0fbc1f71b3635c40fd8cb69a0f143c7964d018bd23aea67dc4b9104533262728e3e882f105c74e83d0800300ac000435386a60e841d28cc899e7077c0b94cf19bc6101c6794cef943a0ad44cd4bf184da16f45f844ab809e09dc2554c9b8572326c721917a97970aec5e591be86630cbc1984cd38bee150c0e28ec899a3169480947cd8a5a1f32661c403081233c2388c3eb0e2126061b1876c92eb2604225844d12e932e615c917b1d163c7a29fc4850a7e207a4e1c5c70b822a4a193c5a50b5a270a0c9c5d3097e418c1938192866315741984caf8a5232ae10d81c503cd0e5e1f18531072d327e18e86f50c920ebc8ca8538993b15348e4410988ae042264dc2b91bf9326620f847a992f3e747ca8f89122516d62da8edd2021324e2d289df0b5a2a5a5dcc09f11151d662428bb88d3f072c15d8fce864b137c19245538b4a176a04fc5d30aa6027a142c57b056e1a7c3ac8e9105092ed62de917a8d931b245da4c819bb2375c2028cee98f339cc15a8585232114d62278f52888316e47374285850a4492161c5350881041e08382c313d20d2429b4c4f86c63a6c7224441861a16e48114153857e08dc7c28c4f0b9a3bca084c10902a6110263bcde519ea10146f5470b863a1c2a639cf390c1a14a41514c6f8b5a394a471c5ad11c50c9619284be8e230d8c3884af783a208aa39dc2bb15ee1cea630caad1ba5317628685130ad50ec61d891ba98b3067c0d48d7098a31584101822a989f16d480882371eea0a5a21bc437087d139e0dc817689cb139c2728056989b017402f8c7498833d94742904c987b0d540be4b658a1e) (ReplayFast.packedGroup 6 0xcc652823f19820474090811719622e148448ca880ff00cc6528037199e102466f840719b200d465a819f01ca01fc66a846919ba32c459783fb16ba331a03fc033194a00dc667840919be101c2328cd880f70d0c076865480b3094c0cb401b81c63ee2007c0eb068e4262006c00f19ce003400d8da501d62c74695401b801a01fc69580e91b16003c6738be50c5500360078ce700f6369403f8d2b001a342409c847f075204dc4e480d2801b01fc695800f19ce01ec6d28da7027a11946d48427001a051c65b83a90282366c00d805902ae1a1c33f869901ee0adc228401b875201fc695800d028e006c65b40599a560f5402c43a9801e03846734147815a30c45d1400d801e339c070839d001a006e0078ce700f6369403f80ef027a11946d48da7084e006c48780c5028200cc5f281470496093c1288903037213145c18be1171a0fcc2548b6b14f5051e03f80d28037050483d801b209e23cc069400d873a369c03d8da5027a11946d4842701de01fc695800f19ce32dc0a7805f17460ea43438da10cfe197419780f5095a095c126800d1ae22b6c0c3413d80fe34ac6d3800f19ce368c23f80bb17a21a3437f813d073a03840a1893d1eca36741bf833d07a504f603f8d2b1b4e368c5e886871dc204a464380bb08fe3edc65b89b10d1e0de47df407f801e2c74673407b801e339c58e8d2b001e339c208847d01c204e446281431a12366c65b869703f635c412780d280e70d640be4059816602b4039400f80b2003c0878da700fe36946d183431a12046c6438b8900ba0e14032807a80ff369c0878d0901aa003c6d184691b52109c519811b190d01ce6438fbf196d003e23684731b5236946d380e7080a01fc6ce833f00e63424384800f0dc20e1c0888c8680ff01fc178871d08da36a42398da5080a039c6d38cb7021e342421391c280ff043c2368da908e636946d08339080a136c68440599a56016409e846500fe36945178d9c80ff016469580e31b4e11946d2807f196e02b40ab86891442321c08a90531a1101fe02c84651b4a34ac86983b71a1226bc64380a3028e048461a40599a56038c0158da71b5211f423f8059079a32dc06283fb1b3a009408a8117121e321c0cc80b315aa0e1c84c868906820cd46388dab1b4201fc83b85f2879b038c6d380ad17461a1c3448ee118e20454643805b210641ac1ce83a91b3a3d946d0413d9a56038c6d38da308fe2f443448c710d06342409e8cb7214a279209ec0e31b4e2f4434686ff017604f44d883cd0146321c1c283d2879b26c40718da717a21a3437f80bb073a0f341c289e48d0734ac88e8da280b3342406a8d2b1b4e11946d4842700b2321c56a805d0d61016623291a11a5634246d384651b52032c07183db010e006c02c907b0d063682519cb8900ba1b4e1c286d300f528be5178c87022a34244b68da1067228c620384da945f03ac05989af02ae342434390d31dc232dc841839d1eca3684514c339080e29aa4d7cda701d602cc0ab868914423674343867500ba28a467380d507f226ba514c0eb02ae1a1c7708be5118a03846cd8143196e417c6b8825b04aa15b2510c33f20e1279608a8c8693932724673824d022e30d24e4c11507f6321c6ce89c90d122b524e4cda7070e31c483890a3068232dc4798daa93630cdc19e8da1077a36724d7cda112db0bc47f1493193a6272422189b08d0b24c465145eb8a9a3bdc5e0857084f717248b5414587d21b7a098c14504f613ac276863f165604c20a2c68504f618fc1f1804d243605142d985eb072e11e48ae8bf502b2118c3a18fa88b67173431f85b28d0b18fc08d8130859f0324805427b828a18fc1f18c5d02360e5a0a2c63f02630f8c4b2412f8176451a094c38501f103ce0798cfd025e05146a882d31be103ce16786750d0e03cc6a882d301c637c40a38ba3199903ce16786770d0204cc09481311be2344c666827b01aa017c07942cf859e36e44d78c9512da35440998129026237c46898ccd04f60b4406a80ab15f6367c342866f209607bc7de49af823635444b6c2d301c637c409f8fb91a250b3e16e82cf1aa204cc6f8490b87b6116423f48d9931e09c41724315862a13347d346ad8a52147435681e6912b33445664837843615fc15591308d9339cc720829f089a3eea2bcc29f039620dc2bc857d0d821b22434c2810869167626c8f25204e429a25fc0ad01760eb20c9c4bf006e064a251c063207e28da031c895094627945138a3900c628cc29d886880c7128c4f2860500c646cc517829f144e28e404f8f3322aa288451a8541089a3e7c70744a3944e28e43f780fd1f2226bc4b6890b230a297451a40cd9dd23ce2031c9e512da28dc0318a310a420a7c2ce8a390a92236444a4063946e25b44f28063146a2b7c06689ae80c725b425180631471128e3f784a2944f18dc8b648d988ba38b2434cc091215018e2a182bb00c6242a156c5ad1cc60ab47cc418383ea060c30ac3c50c291476294860c86f71714786844b07d638ca196c54506f50c162d4826d1a5101a63df851d161e0c141b28397065a236490d854b0a6201a228ecb0f060a486c1b283970a9614c41968f170a3a01a44b1451d961e0bec1b2839700ea18dc1968e770a4a21a41558f3916521d9c3af84c90d5639045db821903d2070c27f851d0c0625844b58f0d12bd)) (q (ReplayFast.packedGroup 6 0x3cc22d863d0f2d03ce1e9815f066603cc31f84471d461dc437287730dea14ec2e1846f006e009c018804f0c7a1de440387d50b5209dc248826d13fe07347238679099a039c3cb909908ae12fc1b1881a87a7057c19980f30c7e111c751876f0ec20f4c21d8461088e114c405921b1bce1fba21dc3d302be0ccc079863f088e3a8c3b787610a7612a428c84c508a610ec40c44c5900a392415487c689530f4c0af833301e618fc2238ea30ede1d84254845308c112a60af80f30c3a12a4231921b0f0112a61e9815f066603cc31f84471d461dbc3b0803700624784230c80508132b343d143d38666057c22380f31d461dbc76187710e0a1dcc37a853b0b861024762836308c216bc1f5831d1ffa406c207837b075e0d1406a80e701620f4c7da86fc88c318fc408815f066603cc2238ea30ede1d8423044098c7e111c751876f0ec210244088461959a1e9221dc76f0ec210ea204c4091032115c3c844098b5e13242238ea30ede1d843b98649240e102421dcacd0f4d102622b878d1c7e1e043be82a91c910f364758e4881e70ccc0af804d009e014431e86370c7e210c42083a9102a03cc22b879c81e7207440488410b4a00544d284630ff60b0c18e8841095a00dc027805109de20b490384cb0a421cac07987611e410ea622383a88667057c22383330c7a18dc31f83cd1012210442183a988a6486c1d48814879b18fc31e839b100620c441a84532436169440b880f23be1fd211ac5a504690ea63fd8ecd10390cce0af863d0c6e18fc1cd8447107620c441a91dd0b4a1dbc3b082359d4e1eb20e6c037006200cc027826d04ee33ac67483a31941057e31b863d079a10241d4815f102a11347628063039a248423d8c99082220442d285bd23ba1dc43b786e50ec2177c2ed84c91c7e203416e8f38839b05643c2415f8c7a0f3420483a906c617e401b8035006200cc22483eb0d0a0ccc21d85411d6a17143b78ec320360354230847519ae101c6658c451af2047402f870b0c0e182414f82ab05521d2c725815f046a07e40e64461806200dc019868512422e44829443b8c7a0ea41e6863f1082170421e847b082210ec18e8451873620ea21dc44907d60d8c02680310066013c028840b0e061e74761843a887b0134027805102b21e7221dd01d029510261d48843089a0d8c018803310263ad41f5876f0f2e3b0c0ac91a708690f3631e83cd103646cc3cb4401863a20d21e6c63d07520f3440e880b089e1e2c018803302b2052c07780fd02761f8a1e6c63d07520134027805107e60f343af8e410f3a3ad43c243cda0ea041420085cb083e3dcc1e687fb143221021e6d07508020fcc01b8031078209fc1e64401a0ea043c23d43f3806200cc0ac91c0879b03bc082813b0b950ea601880370782202440383a90ffe46cc83a827f01de041409d87de875300c401b83c1101218fc40287fd08963b343f683a9082211ec1dbc1590f050ea62de839b10063a8c3b886e50aa613242658e3f10010e6e01b80350a8e3eca1a9c54118110cce1a98cda85db2e543b18b0e858b0b8c7748e48855f110c64b42538196021a11fc3472299066e0ac91b882ef104c84c415d88aa10f421d85130b2a40120a3c5490b2504f62e88a14811704f40a389dd01160b120a3c13d028e277c8b6887a828f05744aa8605028e269c09e829f056e21ec16382b11ba505760a389a7125e23d20a3c13d011605744ee817713be23d443d80fd1dfa272c7718f910a3625542bf89b3028e0e5a0aec2af0c3105061b790f50a96166c798413d91ea3a9443d819b027a26cc0ae89a70282272c11f89dd1d8a26f443d80fd0afe05648a28954847f057415789a6827b04f4752419b82ba3c044d341779b2621ea0aeceff053e05740a089cb10f6056431b89df027a26cc1b08ec50a4e0ccc4de911912a9057607786370282272c4ef813d050a110c4d94141a36621ea09ec141027a272a0a0c63d13ba0f8c47a82ab02823ce44e891d3028f0aac0a08f3913a21f3c0428cc8828314a43e787670ebe1aac7468e4110f605044d380fd0a6e255415c821b038a07fc83f8836828321ec49786c912aa443c4de413da03e21ea02cc25900b104de71e860c81ef16e400f83071a69031e10d81c50d5901fe2c584008017002c660811d0016330401b8ccf006a32d40198ca516220e6c65880e300fe048408b8c75195203dc00d8021018e19ec659819b0c9501fe5c280b9165e0034033c3e300cd002e0058cb10236002c6588037199e00d465a8033194a0054027839b18ea00840878ca919ba313406a807f198e0cd4176838705fa1b6c320815d026d01fe0198ca5001632c40878ca901aa01fc65f8037199e013c07b83fb19b2101c230400b802a013c0058136818f013c00a81768017002c66380c7006e333c0198ca5022a03dc1fd8ca914623362063c00b198e00d465a819b004600cc65280e3006e333c1cd8b8501ee0fec0638cd8801700d465a819b006632940718037199e0e6c19a800b18ea2e140f1875b070e3372005c035196a066c0198ca5027a002c66a413d822a0a642fe8035196a066c026804f00a22d0c0aa8033006e333c65280e316220de432c80b9001a0134027838d072208ac36f820323362ac207bc3350672331c1fd8cd880ff03dc03f87c881ef005402780f7026f05dc65940f780fe) (ReplayFast.packedGroup 6 0x2e00a804d006200cc02780510016004c2358477102a04343fd80170f3a0fcc883814b103a0acc07780fd06c20fac21987eb0e2e1cbc7c987da821b0f8c00a40178026002c3fd8017103a110c31e8842802f002c00a846b009e0134028801307e61e72009c6370017002c8b6813d002e004c3a2810c802f1d1400b80958ba2185a00bc015002e11b4158801507c6004c1298122802f163c8e2854f0bfe00540268013002e013c02883db07c6152431c852f0e520ddc28484ef0d8e3fe2005c133002a013401b80310066013c028800b012a10f40a984651c4a34147088d5901c602b40ab879d0d12116c22b8c710d4a202440e881508860c4c18b87fb21460bf4318838f1c09054e21e8095002a01340188033009e014423e8815083e1e7442083f30296169440e80ef07d627dc1f187fa826700541f187fb012a1044026804f00a220540728443103a46cc3ce40f3902e0c743ff40e5806e00cc61740dd8efa1e141548c6e804f03f40a9401581e6005401380e5032a00dc01880dd10120ae43dc83490596166415b87de81cb00540798df5006e37cc19b8031001602c40198cf9004e04cc0728ded07f637dc20380e7082d04ce05883cf0df21bec7708c711f6e428c6888115192103961bf8dfa81bb46ec1a489f50a9615c4026804f0455009e00a80e505960d242cc80f30062002c01b813302be009c3cb87e922da0adc06e40e5806e03cc00a8031001604cc07281fb02be009c3e0415f802a03cc0728031001600dc09981fb02be1dec3a1813682bf45b40728031001600dc09981fb0c6a111c0ac8457233603bc07e815f039a070c0bc87e30fd6172c76291e50fb905e62fa82b7102a20743da8363203614a4389912d08a1057e3e182b70f6d04de026804f00a21e743bd83490596166415b877e826737d41d18df2806b071429f401581e6005401b8031088e18d41e083b708fd005600a803501ba03cc013916d0f2d03760798095a162210a01ac015009a013c02881330f3a04cc06e809501e600c400582b30a9217243e6878301ca057c14f878d0a4216ac0bc8fd104d21d0c159803500661dec131822d026d05e601a8031043207d44f4877a82bf1d143bf413381e645b406e8095002a202416380f301ca00c401b86350266354c597813f001600cc3e181f9057e1fac14f815f006e137441d853d0062002c01a83a3074e0f4c3618a4f1c450396018800b006e00d46bd83a31af9037600a80dd009a013c028879d006e03cc0188015012a03744048635026604fc01880f3101200dc6a98b2f006603940afccff20a63452072c03101e62cbc00580330746340c8298d1681bb03cc02780510a9e19f4027804d0e8608aa04ac01501e62f1c04a80dd08b20ea442040dd81e6005404a8031006e46ec1b782ff2436138c06e87fb103a20b42d58ea91029037622c8bc6812b2f1c858845910850056079827d002a2f1c858809508b61e5a04ac2b3243600c401b91bb06de152c04a8031006e46ec1b7921b05663e342d282ff099216f43b886e50bba03743b78761159a1e8206ecde704da1f2a04ac8190fee379c75186230b762c1a00ac0f321620052013c0f32161005613e80f30062002c159804f00a20c3c77587730ede192406e815f046a0054413839b09de0d7441a40158ec21c9c07982b3009e014400a8027073613ba013c7610a8217dc018800b006e00d459e912903d620842418f390a4202540138e0d1afa0e9c72581f90f7a0af410b40278062002c01b8035004e00cc05883a3073e33fc6bd8e4b01ca07e40c440158b4a19242fb80f30062002c01b8035009e014425684ef06ba0ccc1e98e0d073e31cc01b8035002a013c5d78179054644b40ed87aa87a70e8c2578d7c86670ccc7d3435d899647e4199c3a31c4508d613e835d1079057e1598eeb0ede1d843b886e50a8208d441e815f104a16ac29085c323ea1f9c15f8790846b0acc01b80350b7a08d42d28c1f099215cc89482190b1a2b3414f87ad1eae1f9415f878c846b00dc01a8827182a3d5c26491291069037607980dd200e20d429683330b5e204a06ec0f3200e0acc775876f0ec209f406e8235106103762a0827d01ba1e4415f87e718121eba1aec2b31dd61dbc3b0827d0f5e080e731808a81bb14b41598eeb0ee21b943b9864904fa03cc018800b009a013c2d2835d01ba07bc101822b099200340fa84b286bb150460f83338992080a06ec0f31e960acc2e1852d200e124c018800b0066080c26485af1f4e154c25983a301da340c4ff83331ad6424470180dd0db61cda06ec6750cba3fa406e4333a0a23f7c5644203809a00dc01a804f0ae62f0c62e820304550c3e1598805100e3e343b78761081109f615980f3006e00d401884dd04fa0f0431a8e171b0238841998803095e1dcc3b78bdb0e4e1d8427188012162201c7bb85ab0a42125c1bf81310fd909f6098803709ba0acc0798017006201441e982ff2376138c1ae851b06de0c3c858827d083e10ee48e8a8684fb1fe43fa87f10fe6128c2e1853b1d4616ac29083eb0ede3da43ac917d1d860a64116827d20363e2c3ee43d38c3a03cc1e9846302b225921e9c01700a2107c6088481021e421418785130f990cce7518eeb1005085e5b787ac839b00d4018854d042d057e1cd883081e718fc1e980f30c7a20f2079c3d302be))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9401e8c0f090e120c5844003807a303c5518487090a120c127825504b62f9c2b68c03067e0c0437186db0d4a1adc37386890086306c00180e10122301c1918403183219a40a18b6715fa02b43ba4003807a303c1278be70906121c12a825b154615b4601833f06021b8c35b80431836095c5ff8b8f034a000c16b8b66800700e408d8c131596001400180a900e6302a021c485090617640d6834709ad00f65518489090e1214241803d00862d9c60982ff02360fec5d68acb1806061c1c3869b0d4a0c0a01ec03d17ce2a8c0cf82ff1759010e01e8be715460b5c02c8bfe807b2a8c3154039954600e45b380eb01d2038c6078be70c562c8a01cc043008e12242428039181e039c0768b2317ce043c125824f04a22d145d681870d3631c4551811b18262b2c02e906b0ada300a01cc1251646010c01e80390912121c087811b18262d1456580d500ba190432f906b06670fec601431780ba0c3e08d8aca825b017c095c10f168904960218047091212140708125025a04ac5a28bff15fa017c1878bad030e0f1482f430f95460bfe12a825b032d082610490c885fb05ac657401f9e16007c83a42d5a13203ac071840c8597017405b86d2850b0adc0e3829d230109fe23d811b072909f615489ff1eb23922083c0fd020d09ee16a81e684e7195c56081d10a9a0af41b5918b002d098e1b286608473265c43c42358892220a10bc53d225a070c64f41f98b4a3afc75341eb83d625ac31b85490c5a217a0f5c1eb128e09b42d4895f03f2258473b821712ba47bc4ad844f23ba307c7a187730992258c32492071116174c9018f652159085e0fc896103d6257c73b895d089e47743b78761207e0f344b441f983f240fc4b441f992be112c0f5894704da16a42e082a91d52256c03491ef183e15d426485211c7e258a0f5c96703d618e44b441eb92ce07ac4af81f912ba25ac75a876f0ec2251c2d682a90c1a149c098895a83f3259c42f845b02b2107c31f847c83d709ec42f41c9838219c2030c5bf1489004603081cb039200420edc54707ce199a0e6c2a5038e1ab20c8c3db08b60644783415d8afa15dc14e8ffe81bf111c14c8e0e814b038c52c80de80df01bc0528143077d03de0ae810f08f9002e00580f6836b002c2f54191801606420c4c00b1aa905e6005893a82d3002c664415f801616d20a9c00b09c9054600582728297002c1f8413f8016436a09bc00b178104ce0058168821b002c5a540ff80162caa079c00b093d0396005908681bb002c2f24071801646da031c00b0471015e00581b480a3002c35f404f80163bda026c00b1cf500de0058d0c8067002c7a040318016167a00fc00b00e1005e005801e802b002c02b401386ee145a005c00b002a0f6c0188013089609fc22791b30ffd004e0188017002a0f8c1ed801300661fb401b846b08ca03943c1844308ae1ffa01bd0750ffe110c7668e270c7e2012019c031002e00541ed801300160f2c2a08eb50ee61bd40199075009a0d7c762803707550136009803320ea00c400a83e300160f2c0264033801600c400b801507c60f2c019878108ae01363f883631ffa0e6c3fa403380163ad43b986f50a8200541ed83cb0a4e0d7c76283ab006600de1cd80f28067002c8d980dc8063005c00a83e307b6002c3fe84a31d8a202c8d98784802f00541ed903f0016201c0198017006100ce2278812806300541f1903f0ff20f6c403835f001615041e5861f0ee61bd41d58813073600ca00bc5c51025004e81f80170026013401b80ef0016013c3fe844d006203f43c2404f806e03bc005880b07e6041413f8030806f00541ea8813006e110c031404d802a0f6c02680fd020a004c077800b0c3a005436b8797009e1ffc22183e30fd9013e0058eb50ede3b0c027901b0f15013e00a836306be0f8c3f8404d802e01341f9804f0f2e005c1f9800b04fe03bc09d877e809f39dc026c00b01de00541ed8d49009d005e077800b088e005c22d80ff01fa0134018804f809e0adc09d881b00a2201a027c7e318561f7a026c01701fa04fc07f845b002a11ac22380ef001614cc026804f05720adc3db82cb0b6212aa027c04f0ffe1f8c3e591490f4d013e768804f0fbe01463889150809f3e4c7be879e809b202c3f087fd0f921e9440683630a8208bc14d84830a4a2d5200bc017002500ce200880680631f8409d8812802f0054235800b0c3a0134027805100662d443c58ef10f2e110c3c083d508c5004e009801708ae00ca00bc01301de002c00b878b08b603f43ff87e310160adc877810c802f0054009846508d600c400a801308d6116c09f80fd0016005c00582b71bf500ce22380ef001604143bf82b702761e5c019872f0eee3e344eb40379cee202a009c10f002500c60728784802f1f7c2f887e08027002c30e8013002e0acc15c8136802f004c077800b0c3a013401b804f00a2005c3c581050efe00c41668e3102a21e3c313876f1cb600ce7c9877c806300dc0198df919ee3f546f7401780261e1400580150b8a0fac73883db0f05004e0058015220e03fc07e82b300261f8c3f085c507d639c41ed87de802703fc0778013207e1cbc3b486cb0c9a002c00a803700623cdc1f1801710361fc429387c4802f10c400b4013a20e0acc009810d9efa1e9a00bc285100d004e00580131efa1e92009c5c5085d) (q (ReplayFast.packedGroup 6 0xe655386870cbe1dd457f8c2d17263d9c0cb402f805201740108489090e011406a865f0c864114335821b15890096000803f004a00bc5678bcf016a00e4616811d16da010c08b8b47008e2c940718058808f2a9c3154043979e047401d8b6c807300e401ec11d16d900e661b834703562b3c242848301d600e45f58117168e00f426b85d5207609dc81b8e8103722ecc5c9802d03be030201ecc37035602d401087330dd631c40258aff005a2e4c8138bb2807303ac1a38411159e02d401082690086024402380a50e6600b40148c2718e22ecc580834b018a0ed400a8135035e2d1c57f8b92805f000401f8025005e2b0c01c803d158e04741708ab6807b2b0c08e811715662a6455b80b9007a2abc029c3ff07ee18ea01ed089080a101c56e896d15a500e601f83fb15b100be000803f004a00f4076802f00720fec5f9403987fe0fdc1fd8aa90c7500be08e802f07ee0ffc01c8aa10c7500e61fb83ff0072012654e863a80730fdc1ff82d9049a2a9431d402f88220d4408e8bc517f22d8c1a381ab009200bc00a80c515f206f43468124805f2d8c05a81ab082201241a38021090a120c26a805306a21bac025802f005a00e45f68ba9031e0852076c0ed023a008408b813f016a04b45998b1516260d1c0d580eb206642640ef802d1632409c58d412d816a008401580e7025a2cdc11f8b52825b039c01580b500421224243805d008a035434386430eea04b45bf413f96be2cfc58f80b30eea0114343412d868e06ac32940ed823a0fec5ec8b2d16ea02d40718117169e01660228f04807b000401f8025007a016408e83fb16e90166096802106a203b408b811d166e2dfc5af8043016a1ccc02c8c710052411457581df018a2d5c0d78014807b0fec170815504d22f645ef85d9035a00f2096c12d174a04741708b5a825b0084016811d07f604b45af80b5027d04b6059812c827f2dfc5ba80ed00b104b6016802101d2032c02c82e117bd032e1708bd8804b009423883fb18750096012811d0ad2032a01ec347090a120c26b86e90d1600f4092412b96064192092cb6301661dd2065c47d187625b462540a597d62c940158059868e0242022c02b004212242438058804b0114068802515c230dc62d8bf900420d4407680cb014a02cc08e8b7e819706940cf8b9f204e2ef2052c339005e122424286550d4206c40c38bbc804b01140688489090a011c1a88025014a2b1c56c81ad00861cc432e81b1030e2afa052c04901a2008405980a5005e0cec04884890362415c5d440a58ad2317a024c0e901d62fca012c02500f60084052804901da02ae08e8b62814b012419d802f023a2d8c048c1ad1daa010a012c02500f7047455b402581560094024c11d16e9009619d8487090a04745b18aeb00861cc43738323004a100c58a80e102862dea023c33b005e121c2428acf17d630b401081ad01da010c39886eb0dce012c19180250166100c5928b6d0cd230ca022c0d10912045c09f818906a20d2c6168acf186e2d1c6138021023a2db405980eb20a6415c592824f176501060fa8184807f0484000403b85c22faa01cc02d00522be47408af08013068c0b940018012300c1fd8001181d000e068813e800300e40018b2300762b2c0008b6701660292000c03b159604ac01c800100062c8c0158489090e035402e86430cee1b7201dc03900062c8c08a8b450076046c5b3403ba112011426d4039807200246018003008e2c8a000c0390012300c0018b23007e010401d83fb181e0004023c405080e30644b68c06807300e460780090665006e3218677003500e601c8b6700062c8c02380d50255011e01c8b6700922bf4023807b021e0c5c5a2404780062c8c2028047183101ee0018b230056122424386dd0cee01ec3214049981600e45b3812d009201ee010830e809302c40048c0300062c8c0158049073a0e8c7b28c06809312242438f28808f002460180031646101c1de8c068073302c0aa841108f602ec1a180091806000c5918a6b080e301c1de8f6515fa0e7401c8ee10d0e1dd201ccfb7210600e45a24025890e12142038322801300246078483090e00945844009804a121c241800918360d041804009804a121c24183010912120c024833d066a302c603804d179200245b3807b019e1a6c83b8693171e05cc0ef830e801301345e4800915fa23cc0234009809a2f241ad800316460244072817d17ce00245d64091891212140658acb01222eb40fa8615030902461ef84b9065d00e608a8aca804b1b6c01c8b45004a2d9c352868900062c8c08a8ad5159500e633a8003164600e47dc407b890a0cf41a083351816306c60380cf00e641dc5d68b9b171d009636d802500062c8c0158489090e046c0878acb168a016602e80d50c81011e1708be6807b010c38d841a8007000c601805904a2092c551856c800701641268bff00062eb401e8c0f0912121c2428483067e011c0d0819d18362f2418086e30db61a84373818b03f62bf41a6834f180e0c8c20192331831016601e8c0f17ce12242428003175a067c0c386a30dd6010c60d869b18e22a8c0238c0306aa0fdc1ff835717fe0b5c5b3810f02362d14565802100b206fc0dd8bc917fa2e3a02cc489090a000c5d6819f030e1a84016803d181e005475e80a900f6302a023c489090a000c5d681870d36) (ReplayFast.packedGroup 6 0x33e69382d9019d040e295803481db0b6c076810305ae0b846c640a9977e02a2062c23b018a0a5a0b0c4c909960f420aec5f71c823dfc32d41438d8a073c8c54141856e0ae40f5413f8a9a20fa07cd1b3126503d60b7849d226a079206bc8451c362122056c29d0b7a3aac3b78e5b050608c47be80d723ce1dcc74686d10c421d4c0ae88d90d4e3f3410d8fa50eae326c02f826f015a055c34386891dc219fc3498fb701ea0a1436080f90a4a05d40f2413b84da30a202bc057021610e209cc3d103d504d68878068825b31a431141278542232a092c88d0af21d0c4364117815e1ad208ac22f0b521d32086c29f0b4a17ec27a8e791e41040e134829905ba0b6a07dc26d139903b616d8d2f05a60b646c240e58bce40c2068c0ef0275033e1688d3a8197250c10d899a818b075c00b40c18a36075c0ea810c817f03448054005867e001205bc44d183d02ae4bb8a571236296c8c289ba8153458444840a581fa048a048c5312215023e4cd898d12e6261c766899c80f7123c46b40798946112c44b4073870a0832019c03300e616da019c5b3083e18fc24083e907ce00ca039c4eb09da03fa032c325105e03fa02ec85b10a2112c427405b80620a5202cc5c507d63db43af861109e213dc38f40538c6e3c6a026c6372391012e0df861b045500f63a1845d10de11743a1804d07d200f424184851192233c417822b232500f6223845d0e8a22dc02585d124120acc2a4803d1139013622e88b70096174490482b30a92111c3a2889d009a00f642c821b111e072c2a283610bf2444c42c852b18f21a9c0f491830d5e1bc474f8181007a0e141d58311063a131c467404d890612148da404b88ba11644554049856223ac00340478c020502022c29f1f7500be2dc802e8087169c3ae40418c6e242a01fc3671fe900f62fc8c4e807714c41c94039936a27b439d8970805f0c2c0a98e6e805336d46fb85d91bfd00962c585908037370c6988e248013059c67d4007800e009400d8cf501aa00a4004802f1ba900260048ddf003633d41fd8de50dba0fe463b896d1bb500be003811b191e01746f48029003633d406a802f0cbe19fc07a84271bd600246ef846d000d00be00d8cf501f641aa014c6770d02006c67a80d50012377c003811b191e01746f480f5084e11b46f540098012001c2348de9003633d40148d0f01aa001c6f5842702360b2c64740099bca0d0c0148d0f1bd200246478385016e01948454029821e001a012c10f1a1d002608d8007800e006c67a8d3f01c600946f48009191e00a41fd84651baa377c19e9071212500a66f48d3f004a111c00d8cf501c6379424083cb0052434c687908901f2101c1c38ddb12da3752014c01b19ea34fc0718c210002330459a805b02ae1a1c3448ee118e2023c851807906be15141c481c50a0a1c8451483aa8013002469f80250036414c67a4009822a343a003cd3f004a11f400d8cf501c6055c34386890cea31c482980db1a1e001c08a8de9191e41ac004401b80362c74014825904a23182014cb1d184600bc1fe83f5005100be611824b032d009605d8ddf016602b40128c8f02063302014c35718c1006e58e801b08f9009661180b9016602b46cb8c8f19823efc05f838d0722081200dc6690036308c4628dd30c562ab200dcd3f1bca03ac07088c50272050c6e98d0f19821a5c0fd8d75049e2ab2004c3fb1ba9000e01f8001004a00bc0148003009a00245e28aa100a50026001801b158e02ac0048af9018a00dc0dd8b8b00720162004c03b016a1224242805b00f2198c34a869d00122e2c0b08041175100262448483001100ee0ef807a80370d640728179018a006c01d819d05b209341278bb080770fdc1ff824f091218ec54d8a9903062a7a00dc3f707fe0122001c3590912121c241803b0056000c00d803d022e03940bc8b37018a2adc02e804501aa2bac01086450d2219b482d8b5b02c22d5c0d18cf2807b006c244848509062b1c5b180cf00e600dc5d4819903762e2c0ef81730d2219740228185168207bc0fa812715f1006e02381790079000e01d83590086000c00d804a80f7141c5c5404b809a141c5c340039586000c563401b804600ac2448487022e013459f805d01aa006a023c5671789010e24484830172010c01181a3008e077c01c81730d2a198c0258059822e2d02025c359022e03940628090808f00ac1ac8489090e2b1c08b80e51566031406a8aab00be006a021c35900862b1c55d80e50942433c00e83e52001010e07181170096141c59d4041833a010201dcb21155e045c0bc8b13009a2c5458f80390a0e2c6201cc4890906068c0ef8fd915fd00a60178029009a00e408e8b5e8073122424181a900f600e4283803b03be05cc3328be8807704745ab4029807603a42448485016600a402682e1174a067c0ab8fdd0d0d00a602c8161008602cc01080e90912120c0268c3d018a011c08b802903be05cc34a8663208e02465f18ae880532bd4014877521321a1c19c8ee117a62d24178839d0655011e0268161008d010e026804280b30fec02680ca809702cc02c404785c22e1a021c1a503522e1a01ec56716bd00ee1708567158500e608b811d166d00be567802f0ace2f3a017c03d00760d6408b80e502f207045a3804d015203145b68bcf160200bc592825100723b84573824d1849))) (q (q (ReplayFast.packedGroup 6 0xef62de854106f6176c188831d0992463c48843bb9266246c41c8bd687630e7c1db83b508b6115c22382a9076224cc1dd891a87630edc1cf83b508b6111c15483b1125224641ddc54107750ec61cf83e3076e0ed422d844705520ec448f8169054606ec8f588fc876317143a0854107620eee7078169175d0ede1da839f08b6115c1d48943018e248c49685a5134a245c1f1839f009206ee77181070376484c68343b587520ed41db839f2366031c2d281592342245c49691b9134a248a1dbc3b5073e0edc0ac91b3124a0b048dc875f2156246a1dbc2a9073e0edc0ac91a12372128c7628918876f16942ab8159234211f48dc847f082224241e5804f0de620bc48843b585520ea41cf8943236624cc494844b00b205648d0844312250ec63b787611e720a8c1d88de702d2244a1d8c44b12510ea6513839e85830aa479c82a302d220e479082c085ef021417b4169861a281c0428168874f18dc2a490170992472402982a916520bec0489169140d0b3e732830d01220b3c503439f864e0cae155885a864f1874154884f0b8a0cac425839f10a2017419388570b4a0e9c42685410aea2ebc71f91cd099216bc42a43a7873e214442782a90c3a017419388570656212c78b8365175e0a8c70791eb0a86212432b8844873f211c195884b109e214c7f788488657213c2e282a90a4e0cac1f68e67108e21341d8839b8b5a0f22195c84f0c3a214402e844300b10c9e2258059088604c442542c1806624ca155c637032a0b0402442a9857a0aa41558846857b0e1c14c8f0084f723c422188ec84eb282450e844d13f1099e31b817a8237398c3b387650ebe1aac35d8e7302363bb2121c4e30ab1010e79c8f590085027e195892904ce29dc1218a0118120cac1218a0104ce29dc494892f1306150429d8a5114e2027c45a42678c6e45b445a42438c8e29dc1958243130622d41938ee323b224a428d8a690afe134c2518075072d090e74988b4839f16e42ce401387c6004a0cac637032906ee6838edf0979059675382ab04363cba0afc881037605fc0af816513dd06ee0e7815f13de06ec107c5c50945073e0e785ad133d06ee0e7815f13de083c30f876f0ec23a9c47d41658946113c0b2417f93ce057c4f781cf006627ac2de85a502fe22040dd820f0aea14a447d420f82be27bc2a085430a76278c5dc81ea83cf16f43b287711ede3c820ddc15f13de112c251417f839e0aac47d4165841e278a03fc5471e4a130c7b2807e82bf289c440410f819245ba063c9cf126e0934154815f0ece1d943af86ab0d7639cc0638a0d047e071c0b29059000229f44c688c3021e012208dc1c70a520aa413d8242821f455453f824d0322296c0bc853d157228fa080c07521f5031e0af87650d761d9c35580c7131a43cc0808a7c818f273c49b815f0ece1aac4e7893702be1d9435d810f14fe04041268a7d14be031c541410f83a23b8c0354101926e09340808a83159a1d94372810f14da17044ff84c92185043e1268a8304da0aa42d6816b0491040649b815f0ce6043c08d9027131a173411b81d104ce3b8c07040c7926e057c3b286bb0ebe39cc3b386ab049a29f40b280c7020228320b2c16f0552071c77689390485057e731824c82031d9c355810f131a1b347c8810102bd046e3b386ab021e0af44c640c7926e29f40b7824d055216b40bf902702ca09d4159811b141a0af4063898c823709342d6914a821f093429482a9043643cc0e28a7d180a079a079c11b023a043c1fd839f070e107407f80f308e60e5423a83a703762a1c2f9839a874f11cc23a857281e711d423980f3097a3fea1cfc475000d0e6e5a681ca872739dc1dd90d1210903ee81f80fa80f740fc03d4391a07e3d1a047d03f011d00f681f803c807340fc01c438fa07e24c21c6d03f19250e2681f84ba870f40fc4754377a07e2ac21b7d03f15e50dae81f899486cf40fc734435da07e1daa1add03f0f290d6681f879286af40fc3e84355a07e1f4a1a8d03f151d0d3e81f898a869b40fc4ab434ba07e22da1a4d03f13090d0e81f89fa867f40fc529433ba07e22aa19cd03f137d0cde81f8a8a866b40fc4a04333a07e291a197d03f14c10cae81f8a74864740fc4694317a07e286a187d03f14050c2e81f89a8860740fc5404301a07e230217fd03f14150b8681f888e85bb40fc46742dba07e2a42168d03f13310b2e81f8a96856340fc4be429fa07e267214ad03f14f10a1681f8a1e850740fc54a4273a07e299212dd03f1495096681f894484af40fc3d94255a07e1ec2126d03f150908fe81f82b0844f40fc4f04215a07e21f2109d03f1389084681f89cc841b40fc47b4205a07e27620f2d03f1455078e81f897083bb40fc44e41d7a07e28f20ead03f1369073e81f89ec839740fc48a41c1a07e239a0ded03f126906d681f892a835f40fc42c41ada07e24120d2d03f1191068e81f8990831f40fc4e9418ba07e28420a8c23b02a20dcc1ba8016831340fc46b4187845e17d43b8876f0e9a1d848e3405387c6152402681bf00a5051e4938146830b39dc45f4049a07e0122048c54d2392089c50383e30a62247404881b48307041c1394179861a38fc732854d0ac615941ca86cf204e084c893821082eb05d40bc8c8503ba31fa0bcc1e303c235820bacd651b1a077c64641738a0621a20b3c5430159) (ReplayFast.packedGroup 6 0xf40c480570a823ad43b9803b0a1a14b40d781a5090636b457782e0807700ec2a3834b007a062402b8eb50ee21b943b986f50ede15041af83910c0216f42fb837903b6011c0d284830a46169c72581c30a120dcc1798329009a15ac26485db082210ea026c03d031215042fb84831d6a1dbc1af85231c961dc437287730dea1c9c1ac835b07960fa41d583ad062601342d385bd0992159c60f85db093200340d4841503b207c408b404da34606c48944047807a06242a0900709b20f2c1d58311231d00ee1a5803d0312015c75a87730c921bd43b7854106be0e4430085f705ba12142d79219063a132c29c84c907960ebc0d284bd18ba14b428485b90662153470a8a2507061cd201bc10d006e0774180853107c64804023834b05f6015c01d8f43034900ee01e81891d6a1dcc32487270b4e481c16e8547202e132489781ae806f0434051889700760f8c298810d009a00dc02b86d708c63d94636847f0c6a10dc64e80a6806f0f8c2988f1323a206fc88a80c9006d013658788af118616f41f1805708c63ad43b886e5009a13248869016809b154c20884788077225c1f185a50a920654029804d1e363e8426485550552046409181350b9e0f8401d413580ae22bc2e084c90f0e1e2445e8d45063a14f42748ccf1c1a09bc13880b1067a3aba091c549009a0f8c0ca853100a63e842aa805705523c6c2648e03198e2ca41d283a31176382470090070e8d046617d8b29061a22ea051c5a50146048c298814707c60da48ad80750552001c08c80430296134c4384123814604f444f40a39cee028c02b81230ebe390475a84a28247028c15485a50a3a212a051c0570a8216f41f1853122b6028c9008f650c6a111c30f876f0ec22b34193410d864622fc091889b0a62051c1f18369008e235408684190ede1d8479c8f03118d048e45f813d021a001c46a83230a4e46ac02b85410646022c04f83a10a6904361548322807700ec1ca82f5019206c2083c2c9032903e63b681ae81ef0c7416e40718096405a01ec637007a1d14170403d84f201c431b813d0ba200f41804071832a0acc1a5863705c215242ff81310a620f8c02981472392405c1808fa100e20fac2aa84470c52015c1b181af06ee071c28580ef019a024409f820705ea23ba066c07107c6012c1158469010a2ddc091403d807a482a04ac0571e86230c1b188b907d638fc26484630dae0c34468831d0e0e171c20883cb04fd015e02b8411067600cc454809511260aa472487650dca22842e08e4710e9025619d82a90a620f8c01988a900ae22842e0841d08220cec04a88ad020e45fc431854d026a04dc233856f1ee6132436b85530dca079a04ac33b0c6e152402682cf074e229202bc33b00ae224c04a8637032a152402691e5056608641678155114a0aa406682e6812b015c449833b006622a42d288ad0b7a025407b917f10c615340e885930552043471f8c730ebe1b5c07c410d80ae224c4568033115216f407b917f10c604d419d82a9012a13242b2810d140e028c7a4410d86760bec186810c826b0cec154854d0122405c17d830d0992043659488a481ef00cc45480f7020f1dbc3b0833b0b4a147442640f785520cea04ac8ad110600cc45485bd06760adc2bd810d045e21d202bc8a10676149c01988a90b4a170404a8637115a0aa48ef860d11461d7c720917f10c603e422390f700ae43c44418bd5114d025604a80f7115a00cc454833b0a4e169415480070c1a1d7c07c844708fa044c83a40f788aa03da04ac33b006622a42d288a31d52111c04a86d681f339047398ea323d23eec453886300d6220a03fd1331c8d01568bf874110c5010e01983a9073e056407c82a91286169409a83e302d20a8c63987650dca015423d8411083a24b402185c1127e176c2e9882f099242b417b801480ab0aa407c89430b4a01fc09a816918e61d7c77a87650dca1d9c32482a309062ebc1f1839f020e111c22d8923125a0d8c90385c107d6406c49f80ef11f2151c4a1839f11c627fc48384c91d724754417851b0db2032402a413581f2250c2d28107122e04d42238ea9125904d607c892d01f2250c15484d11e421d7c77a87650dca041c48b8443073e05642e08e4512460f6c23d84111c8e23e2083c0f9073e0aac8d980c681f30e7c0838135006603e209ac10702fe1d7c72081351d6a00cc4944135820e05fc3af8e41073e056409a85431e1a24a431f91b9123105fe1548f39054605fc0b482af122505fe2e68242826b00cc48f819111c9041e1cf82a90b7a0ec4160817f0ebe3904739874122fe09ec1da813508962374022810711f909ee2de87410b4a09ec2ab83b59232064446f427b9212064446d417f87620b041548e49076a0e7c251844b1e4213dc1f584f11e1a1dbc761843501de169427985bd0bea079c3a68f9518e60ef40bf822f04f50ef615f83bb9dca0ede11d800a876b0aa42d2816918e50ec68d9839e858316f41cf82a9058220e4790875f1c8245fc47089251d6a064448d42c18b7a16941cf82c102d21d7c5d78e4122fe238409a8107123647dc47f407f876e0e7c1da845b08ae111c15483b1077601fc48f890923c6246203fc2a9076a111c1cf845708b60edc1d883bb02b2150476283631226128c2d281e71c1e1b945d783bd082212041e58ffd1222136403f90272185)) (q (ReplayFast.packedGroup 6 0x43140a740839916020c6db402b86a209640b78226800b025c1c3802b01da31ec6918093000a00ac6918c7b016a03b481b903b04ee3a040cc81b91a3a346c0f9873d0d66089204bc02b000a03b413c8e61012e31ec6918f01014a035c0ef8d1b0372058a052c2b904360caa04bce1b000a3c0415480970572028601e8188812f0aa4512409383be346c0dc827681230e7c0d7402b81da00ac128824b000a0b64169800701ca36541278d6f034200b464180b300422f340cb800f019d00ae00282d305b2001c0768ce501ca3654071800505a60b6464180b302ae1a343458021000e03b401580cf1a6e3e5c048402b81c6055c345802b0bd209dc0cc882f213235041a08d910ec6363a048cd5f0342409c6b7407f81d6055c2f7868c800b01fc04882df1b9a024c0038c8d180202e407680e51ba206ac0218175037209dc7b385e30bd215b46e58dc701d60012049c07f01220b7c00380ed1b9a323405c80e51ba2024c6e584711b920d1404b4093835637346468021180202e40758347000a371c1ff83f7012e37242358dcf012618ec6764097870a1c6422240919b1a0aa40768387204a02942738175035d0206780838680ff03b463e8d251a7201fc6a685e71a9606ac2f48d470baa02d40f083dd0552095c1c3808119c63c0407040818042039c758407f9a4a31f40f082a901da09dc1c3903b03663c0470d80a11a3e32b40e0405d8a9a02448e48309026d005e04580cb00ba01fc16582a9008a28742d6822f1fe21d9435d85b9048e05ac36690c3078e15942b18153060e056c00b80970101032e16582a9008a28745468f3901160a844a1407f8596149c2908a4902d22a3202ec04519de266c1658a1d008614a47c1808a808b01144cd8e9311a90116165838d055207bc46a8ee30386010c06586ad0a3a1d94022808b0596010c0b78a8d02d60e3411e852d046e0b2c2fa80fd057e476404f80c707d6361c54984d90ba642b425382f10189011604582cb0086266c0e280cb05520e34356816f151a059415988d501fa0eea01ac6371cee230c1b0844307b6149c2dc852d008a1d7c77a87670d560aa42d28ecd0c5e03bc01a88d122ce136410c84a502d6017444881cd0085017629684a502d60174655807e806b18dc73b88c306c2110c022875f1dea18bc07785270ece045c7c88871006a010a08bc6371cee230c1f584850b82149c44888e310fd011615486371c923c8479c889f008a3c5c465410ba2aa099446584c922123052083c0df0a92010402b80470a3e14a42938baf0ae20b3c42540df85520474003405991aa0aa41d0809f00b222fc06f84190ede1d8479c88c71e86226c293860d020b16b404540df813e0e840c280598552112c06f80590886226c2988169118e14842d58f3900ca15d43b3854b06ca445427f87270d5601d45fd885681bf0f8c1ed889b1d8a015a053c0650552015c0238f210ebe390445c80a3889a4772032c05706c6108c15480470bea2b8c1f5803300ca3c842e08ecd0ece1d943af8ef51c82406c3a080ef113e05a446580a311220e6443f40a39196216c3b6807f9f2221c2032c04708462b8c46a85c51d8a150444d857502d216ac4634047806618dc0238647006e01942248ecd00fe057c0b483a7111101fe0198637006e011c323806507d617040ca82b305523c843af8e730af21614471810710b9019644285790e862192023c0330c6e00dc3238124808b148429384f1113e232c8e68094803f175421180370c6e01140c48e77003e147c2938521113e011c465404d959a010a023c3e3061a4802022d2170baa108c01b80450696007c294839e808b015c75a87730ede19243b0804d00ca011c0228a2480cb015c2ea8423006e147c296801f034a2894903806b05b901360268051835e461410a404d80ae3ad43b78761008b2b341cf401f85521694306876700ae18dc1f6801f008a3d0c2dc889f06be14b42fa85110ba62344896804710e207141cf404782161662022c057008a18dc3b3864900ae22e490388d10d5601ac43f887121e60e7a00fc2a90b4a18343af8e4100ae16f42a08eb522fe47747b4844705663c2c00f850d0a260dd40a18864808b1d7c720863711963ad4458403b806e0aa431b88c30076015c2a080450dae383a01dc03b008b14a4428403b806e18dc46185bd05521694306875f1c8245fc43383db091a386c7c88ea3088e044c15485a50c1a1d943728637118616f403f8878806f043401b803b0a4e011c02b8e77008a05ec46185270b4a0aa4306875f1c82001c45785c107b645fc433848d1f223a8c22391a8808b22bc2e083db0b4a221c154860d0ebe05ec7208e73118601148fa84470a7611fc03288bc808f00dc01d8527021a169402688af0b82011c443805123ee230a028c8870b4a1d0c4338527055231e49064047821a00dc01d804d008e1d1446140478a4e15043868046809b149c0518541009a39ac06f8050809b1504293804d0a8216f429385a523ea2212051c0a3027a22e2051c13d0092028c1f485270b4a0aa430687690c9e1d9437287990f3617041f68e6b020a11b41c9885b087e054488481ed05660b140fc8b1705ca236411081768147149c2d28049055218343b286e50b820fb4082843f2212394462e4053854a0a22026c44f008f0aa4707403b806e04341808e770696) (ReplayFast.packedGroup 6 0x1dcc37a85bd0922236401e83190c86194c25f82e7017a02bc1d6403d8eee193c3b986490dea12c425a83ab075e04bc04b82e6805f05ac8614011814200cc19185bd0bee0d2c02880ef002213ec2a18541144a015c7c882e100f61dc473b830107d6045410a4011807a0b74017801100a203bc01983230142007c1dc821505c228941c39196807b00bc050834b0022015c75a87710d761dcc32480330646481c2d7801f034a1324170852d23b605ac3928214805f004402b834b005e03dc0088057069600bc188830106c6028475a87730bee174c71890ad144a136407c81a4805f00f4008834b00660c8c0178413082a1044050839100ae3ad418083eb06c6118c3bb864f0ee21c143b986f500a216f41ad8359081e0eac1d780d501b60f2c02f80b10cf611ec337864b02aa023415c826f05d100be050801100ae0d2c75a83010ee21b941bd8311063a0b742e980a100660c8c2de90ad099213642ed85a70349004604e81dd00a203bc1a580a100660c8c01e835b06b2026489c830107d60d8405a81a50022146c1b8836d00c600bc0618a25015a0b8414b81af042a0acc08e40ad814200cc19182bb015a06ba061c0a11f22455417082dd056e3b3c0d7402f805e28947c882e1038e06ba017c50109f2028401983230b7a00ba05ac361014200cc19185bd0c3e1dc43b980ef0bee120c2d385230e9a207c14082e11f222894017ccd3035d00461a5809d03ba028401983230b7a00f402880ef0132187c89c830107b60fac1b087710dca1c143b98e8d06b60d642dc852d005e0c44205840f082203542ae80b50ba6455426c8b0522ce289483182fb04320ae40c082ef002207f2017c3db0a9600bc1e140b5a11e1d8c78e402f8a5a00cc19180a1005e0854061842b099215ba017c02f0a5a054c00a91db036e15ba04ec05101de0d2c0508033064616f42fb803d1e2e069424185a70e7e0264180861f07d61dcc3b887270c921b943a6809d05ba174c2a583d700660c8c2d38365072e2c3c17d81af225e14942648abd04ca043c831409d8a960144077873f060200cc19185a706ca0d2c1ad80a123f2132c8c48f5706220c6c0cf8e39072e2c3c82482fb1f2244bc24d82e101e205c2028c07b00a20284170876f1cb60adc7be809080a300cc191801f069601ec028809d0ede3b0c180901b06c20d8c0ee8057011e14c457691650a961d1c8248e38813b028404e839080a302840358a2500660144191407b814200cc19185bd016a0b8403d8ea30c3e0b742a1806b144901ee050834b1d6a015c01e921700f502d6050834b1d6a015c04e80a1006647b4191409d807a39dc03d4099888e484403d408f8a62098c0c140718b4a0412037c071239100c6013800880170f5c5db91cf2229002615f8031001208640918043055214a408481591b2603f4039876700161aac77181c30a3601b40f4814f00ea111c1cb809d011e16940374073959a080a005c00b0062002475d82190246010c154852901fa1d9c3b486ab0c9e0bac0758eb90432070c03681e90aa232fc6538cbd0ad204a459c400b8062002475d82190246010c1548529021205646c980fd1dc6070c0368149029e0364223800b0ad2119c04e804d0ece1aac04c81e9197636ec0398dbe813309b404c8959014a225204ec99b011625ec052839a8133013413685d70eca25348f8894e810709c4135808a8017056407e800900623b8c036814f088e3b9409182a9047604246c980830132356404981bb097a023c26480a5001604d204cc2d701d2344434b8cc48107056407e800900623b8c0368ee51d76342c6e08cbf0126017c6de81bb22220fec04140318012056407e845b029e030c11581bf0336157c8fd83db0a963aec11d90d902460aa40848d93046e097c01281330b76429c1df895118e604ac3b28d190dca11ec2088031016a177c037c26d129a253c2ab8948806301147238958801300240ac80d320623fe477140098246010c29481591b2600c422d83db1dc62d942648009008a2564899826080133b8c0ac80fd08b6053c1ed80cb05220264072809d0a96048c15481090c06143c28d8b65051a01bc00483110992029412f8153096e2c0c4a88c731a321d9c3b280b50c921b9439c89ff12a5039681b8ee303922d92018c123008603f411d81091b2603940228959071a26344c3897f04da26942e0844912e607e4096853107c6467c20884c900622d9414b40e58212056407e897501ca053c5ac8ee5220903960848975014a048c15480fd08d603942cb829716ca13241de813481cb03f475c846b088e03f411d81091b26048c5b284c9046e3c0414c812d014a04d426c882301ca097a09ac951175e31cc2ba87670a821c9c46e894b0c6625e2096c04512b223a44c3808f0b820b0c39189928247070401380fd024646b41a741238246364c14f412385a20d24771851b02463ad478682b106d6116c4198325024b20bc00a4123869a16a413682a701fa1dc435d83bd034605bc124411d8b5209b42e082a70c4604b43b887770442088c372864f1c8e23640bb82e4823321c42258864822f16b40c340e785523b4a071c2a903cd035e2c38172819f17144e1403f87de00fa065c45b029902e61b08363145902d604f896f0aae2622052c5bd0b8a027a02cc0590645025e0ce80af03ea3d52049c3db08ca)))) (q (q (ReplayFast.packedGroup 6 0x16f41aa8357032243f419c82050a820d8c01e40f780560adc7e590dd069a064419c854106c63f3c0e3820c817700ac15b829b045e02ec2de85a904da402435c8244817700ac31f83030176112c04f40bb80560a6c008822f056e18fc19082d103220cbc83f876f1cb63bb419a407f817601fa073c169066d01562a083631c9a015206ac1c7056e059a03dc07b05c503462258f108197150c2678042818707ac44580e70322108205ec11313e502c62df80e4815f16941c08e48815b150429d8a5480af20a402f402b80ae030c2fd80cb015a08bc01b80af07d600cc06a85c10b52043405880f70056120c32d86b9048d02d62e981ce8163015c06180b1038e0434056803301aa16a406585c1006e02bc1f5822f0bf609b411f90b702d2000406880390b1245541b0852b002202f489681910169045e2a583d9024a0bb2032c05d0f7d015e0198037016202bc084811701ee046405a8363015a015c0088e931dc6002403281c306590466056811701ee02c400880d51dca002435484c90996064c05e411780223b9407e82bf076d04560ac804682273ad44fe406585560192030c2ab00c1015e155805680830aac02040b9855602e200bc2ab002d00ae155802a808b0aac02240c78556031a087c2ab04e902a615580a881570aac05540cf8556033a086c2ab06dd042e15586d682130aac1b3410785561f62082c2ab0fad03e6155882a81ef0aac1a840e985562812072c2ab14e5038e155898681bf0aac4e340db85560b3206cc2ab12b1035615582ca81a30aac14f40cb85560a52061c2ab050902f61558282816b0aac13940b185560962057c2ab049902b61558226814f0aac4e040a18556276a04ec2ab13550266155893e812f0aac5094095855629ba048c2ab13a902361558a8880bf017c008407ba29e0b9203cc30301160cbc19a83370bf20d8c2a285ec80d30fec1ca806880d700240084069950e00e2032c25904360a7a031c2410afa0922030c35d04e60a5422480c680bf018c0a04031806207aa01cc05f00720aac12d405f802200e415582a900be057c0198a49009a1d9437287670d56134448b89b71d2600244808cab02d60aac01c85b9214e132426c806113fd017e01982ab007229244db8917045e09b41564039802200e402f8e930062083c8bf40398072017c1548e9300621dcc3b786ab0ec201942d6848b00e223b417e867280cb00e4154851d0085018e15c803080bf128c01c805f0a52010a02fc15f0072214c02f85a11291017e02f803700c6128c225844f0322288a031c05f006e01e202fc01100be46cc0af803900c6288c1a9890c80c70b1c0ac815f00c600e202fc2c702b2057c01c805f00c70344881405f80be057c01c84a30b8a0fac4d689090b5a08bc731815d0ebd017e019854102be00e403882a9094617141f58eb50aea045c29488ec807300440e584a32366075c225805f02be0adc14e803903c60b1c0ea823f2292373c22d81e48073017c0af829d0946112c2e281ef0071017e25185c5046e00448d982bf1d263c040eb81e303aa0a640e5844b230a1d24199818122e63f1a02bc2a9044e0a9c12c4055814a4662028c23722ad011e15584628083010c12c403b82b2004201bd1b3002100d62d485a7031d00be038860e802b138426f801480133a4c004401f8b4a16a41854011806600d40088033012201cc3b386ab006e00ec020802f00d6174c00f887121e6011a00fc4ad002200cc039875f1c8200dc038918500a2219400f806910ce477c43040518b7a00dc02a801f0919011e0e788ca80830044019809100e61d7c720803b10fe16f48bf885d006e45dc7c8887901de13f443b403b8c8e00de020803b112200cc44680110c6e099c4428037046a3b34023815e80770104442804100662234028844f0896015c73b803a80a300440208873006622342de80e30dca10ac26480510ede01663b0804c80a345fc75181388077004401d8886808f0f8c08340418122014431b80110a52011c02b80df00810146028805f0ba6004402b835300660164566887f039e049a02fc01100660164566875f1ce639041548e7700be479c11c8fba80bf0144008803300b22b343af8e730eca1b9413c88b90b82042c0548eed10fd0146008803300b22b343af8e731c82017c15488d100a23eec02b8e77117a112c459405f802230342568033005e21fa028c01100a202440e38acd0ece1924294839d06a6017c46884850a7a36b444f80951172481c465405f802218dc01b8ba10af21d0c43540518022024429488cd00a2223460688d50c6e043404f80df00820192028c64700b100be0178035802202442948059008e099c02b402f80220244731875f1c8216b4294802f006a007c01d88b30b82029c13388d122fe477c435808f113100d600880911cc61d7c73980491116479c31b88d0805f00440488e630eca1b942df8a5f13fe132401a80490c6e0044731875f1ce639042d68529005e479c29d80e7111222142208eb51e1a1d8c02b85e1084100be0088891119600bc08d40358022024473187650dca16fc4ff84c904da07e42088a5f0a52007c01d80a707b6099c02888cb1172117c78b8035113d014600880911cc61da4327875f1c820aa48bf8ea3088e046411b8f9103a211ec0aa811305ca0acc147403d862a1ddc32787710dca) (q (ReplayFast.packedGroup 6 0x3a4c1638159047e03b2001c003002600ac00780e3156a03a2007c003002600ac00891b3018e003c11f808c802700448d98003018e00ac00780591dc63b9415f802701fa00240cd80410a2a12f47fc8613202e0fa48628af70ece1d7c01c80b923e620bc0818ef5088e020c0724003801e00440ac80590006004c7718ee5057e009c07e84bd1ff2027c0498ebb0035000e00882bd0006004e00780488007003c00891b30212016430182371dc60afc01380fd0012066c0e185150a3612f47fc854300da405c1e583e907ce004c1158ebb036247cc01c882f004a097c1d980c5214e165417c872d05f6000c37787bb0155003e058805f016218fc00891b3003e0af401787650b5a042400b80c7001e0024018823f0169003e00891b3003e0104294863f002e02c415e802f0ed2193c3b286e50ece1aac2d6805909a6086c879826d1956008403a82eb02d605b405980b7012a003c00c40958b82391c4c78176801f0044771851b00b2430c1cb80950072170404c800f1c8d02de86180f8816b0064000822f21c502c631f80112366007c15e802f0ed2193c0588031016a005c020821b141d02d600880b1006218fc8d9801f057a00bc3af8e41014a45ea058c63f002246cc00f82bd005e1d7c7398eed008502168d9801f00863bb48d9863f010a00c200ec05f018d006607482b501c5004e1ed81b721b2058c00e8019002502b623d856908f901f603e820904b902165da8a0881070fac216407b83a246ba030c5ad00d5016601b808300f6132402c802b00c20cfc2a0813b0159016604184c9010a02d404f80b709b2016421580b113fd02de0418085016a027c13682a90b5a01ec26480b70c1a1d9435d86e513fe160c12240b789e2148404a8a4d016e299a05ac15b07d218fc4b2408581060214056c033013d0216041808509920164215408582a6005404a8a5f01c9020e03d8083006e02d4023810b010a11fc2b3847d172e356a042c07b010a00dc05a810b008e00e4041815b01ba40c400a8dc51a8a033c1368e17015a0e2419740ad8b5a149c75482a9018e02b42ba40b580f6020c02480270136159c1f383e900123a4c0be82bf1dca43140fb409b80923a4c0ac8481013606fc11580c900d1026e05d8048810b020c03d83e3009200dc042809b1d2603f405a80bb9a0e3b8a05ac1bf0199026e03d804701e64682042c3e30902045423c4083810618fc2648039006e007c2d6809b0b8a477c04280b4813700dc00f80390c7e132400b80998b8209f2042d1df0131020e31f84c9002246cc00f85ad0106002404285c5019502168d9809b003d020e00891b3003e18fc2648085002246cc00f863f00f6132442980431cc61d943af86e51c8210ac75a89f880b301643aa407b80f600e40418010813704c4042c0170082170473187a90ec901ee03d84c9010a16b4019809b0176110c14985810eca189400b40bb80f6021401985ad1cee132404c8e77018e171405ac85304fa282204dc3db0136028e01d84808137104403d80850066149c2d68e770992012404c84430b0201142e0860a8133031c2e2806b819601aa046c5ad0b0204340034085802239dc00f819a810714c47fb9165010a152c22d8edb002a1d8a03dc07b0336004203dce770992007c008803307b6056422d847b0822107403d8117007101ee04f852704c101ce3af8baf2256026405082a1011901460e9809b0e1d00fe29881c7001500f6082810700e61d9437287670d561bb429482a900e2056401e80a707b6116c0c8847b01b2104420e84d3195607e42ed811702d6069c04184c90072430c78c8091092a0e2a01ec3630dca192406f89a507d600e40b480910906481c3b6874d0142036411690fc805b007c31f80730ebe39042de917f0022002401680a3007a268415b80d1137100f600f863f00e61d7c72085bd22fe0044016801f0322017c068894c805b18fc004801f1346253c1a981911375007e31f802b003e00b401c803d0b7a00fc108820d06c214ac0088e931dc60afc00482bd00be070c18f875722fa060413480510409018e106852b06c200ac72781030906081405a818e807f007c414803d005609b401f81bd036a112c12a82570b52017c0e08f8d0a861ddc1828c1f0c9e0d1c20a8011057a01ea01fc02b0c7e007c01e918500d500f60168039003e00ac31f830301160cd41b0852b00223a4c77182bf0012017c0e180a522ea0c7c8be82690302014416d402d803e00ac31f802d01160cd4052863f011e0b4410d82a707c600ac8bf87730e4e1aac07a80e6805b007c047802b0b7a00b410881bd069e03ec8ba402d805616f400f808f00be18fc0088ee300120af40e1854322fe1dcc3b88e8d0e0a1b9401e808903fe080436a821f043a00b41068255036a391c5f8844b08260b5201ec3e31dc61b3c15f80fd02b208dc0a7845b018a3d9401f40238046018a00fc63f007a0c2c18b801f05fe042400880bb007206b41b0826d005616f42959175006215340c882c70686150422691dd183e1dcc2648139042e0c3a05dc01104da00ac2de82ff035a45d40188191068615042268c1f0992058471f818a807b0e1c015863f0176022c2de8211002203dc01e844b042500f61188233045a15f401582b709823e3406b876f1cb60a1c078803d069a0354106403d80563e343b886e50022) (ReplayFast.packedGroup 5 0x120c2d3837d001e00ac106834d0b7a334a007c001011600dc2218005018d001e0008009026e00e4019808b006e007c15480711c92010c3b3802d018e036408180a1105e03fc0568447000d002601c803707ce028c00f8565007600041548033011639243af8e731c82149c0568447001e3eec8c68ea30022002409c400f888e00cc0388007800200dc0638ea901bd00162de806a8003000414c80810021000e05480db005100060008049006e003c301800100b2000c0338004800700040038013001e00cc0018ebb046e180c02c8019003a0f6c1f480bf0a2e05148b790c3038620bc12e802504be0cc42dd80e10182002400b804500c201e200ec059000b12f400240198076180c145851700d2120200bc397007600cc75d823700b2005c2a583db0336117c25e848101c20a5c03e820a802f00140198ebb00b212f403683e922de0fec0088f5f0052002432881fb1afe17646b940138a360012007c00100b23fe4002cee30021000e00088290091000601b8003003e000411f8005088600e400883e31dc6048436c40058066031c0218e630ebe39040088009014a45fa000c0011e020042000c01f001e010c001801f088600e400085ad021200cc2948e630ece1d7c3558e73000a005c0098011003a08bc0298eed085200642e088e2803b00c4879801c8027000c221803900b215348ea82190026004200ec169012d004e73187670e4e0f8c35580f50a5216b40ac8191002608bc02981c701de454c0f4401382f2025a002ce630ebe390400184430072000402c801303de15348ea8219000a04e42e186bd0e8200440c889f08027398c3af8e730ece00448f386ab0a52000c22180390a6200cc02c80310a86071438086c1001610948c689f8801f007c06380431cc61d7c7208e73001e00740428010801f398c3af8e731c8214a4063805903de09948f380c70b5a030c05e40059cc61d9c35585290b5a08bc02981c7002203bc08081e8800700440018e93000a0e1c11f82c702b2004c2b4800f06f2373469e8ddd0b4601fc6808de0801f0014009855f0022000c7498387047e08a42a6800f182e1a7a009c01100063a4c024400f807200440018e93047e00cc1c3800f0026005c1368dae802700448d9801f00063a4c1c38f890ebe3904739800f0eca1b9435d87670c92010c2d68159047e00cc0c881ef00b2479c09c8a170b863a8c087826d015e07e42488c891a5a008c1a380eb00ee4262007c00500663aea002c01100063a4c163854d02b2016402891d5001e004c31f903b047e021c002401380b20044001854d23aa0b1c0288e9302b215cc11f825300660012007c0110006))) (q (q (ReplayFast.packedGroup 4 0x2240c6807a800b00440008043006e00cc00280c70116042401e85c101bd0016000808b00e20014000808b0086000401b802d0091000e00080370006107c04580070086002c01680090091002e0008003000e010c20f808b006e042406380df0b8200f400840098002001c001841f011601c400240078002001c01c8003083e022c20e8137006e00ac108834d0b7a017c8bf80630ee5001e0008003083e107409b8037021205a4003802b003e0844106818f069a084c03284830a4a071422580550671001e00081690006107c045841d026e01c402680430ece001c0328049000a000401b8109018e024406c8981014d001e00080030086107c038808b083a04dc01b8565005a00240054003800200dc019808b000e05a4001801f0aca0aa40388009175e01340218767005a1aac063809d001600fc0e380a704ca01ca005c001055205a401b80c70122027406c85211e720ad438a8767014e1aac01f80428013000401b801f055205a42988baf009a010c3b3802d0d56031c0488483011e03640e2800b0d82029a001c001000e14c41f1919f00663aec045805d23ca01bc02581590a2a350c001811f0222016a003c00100663aec04580370072002409b80070c3600ec051804908fa159c2ad8561017e180c223801b0d3e430c1c787510e5a) (ReplayFast.packedGroup 2 0x2c9c296820d06fe00d4897818e801300040198037000a0844015844b011616f400f8003007600e4003903101a60acc31187730c92356c2648339008e1d3c102801507d2026a003c001006e0014108802b08960d840018033003e003404585bd0ae60f2c1ed804f0092083419c80570436486437b834d040a)) (q (ReplayFast.packedGroup 1 0x1e00080050426000401b8005042200ac22583eb003e00cc01d8039011616f40018007099240c406982b30c461dcc3b787271d86395c00483db1e62) (ReplayFast.packedGroup 0 0x80370006001400f800d000e0174106821b0699))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24972 : (runProg 6 (evenMask 217) (s24972,get4 s24972 0) p24972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h74 h78 h86 h91 h96 h106 h107 h112 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s24972 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4532,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1155,(R Z5556 u107 107),Z1155,Z1155⟩,⟨(R (R u106 Z2183 106) u110 110),Z6536,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7802 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4967 u15 15),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1464,Z5835,Z1464,Z1464⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z6805 u64 64),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,Z3443⟩,⟨⟨(R u78 Z633 78),(R Z5109 u86 86),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1736 u42 42),Z6069,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2732 53),Z7280,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3696⟩,⟨⟨Z917,(R Z5277 u107 107),Z917,Z917⟩,⟨Z1937,Z6342,Z1937,Z1937⟩,⟨(R u57 Z2921 57),(R Z7631 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4076 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4676,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 Z1193 32),(R Z5654 u107 107),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u106 Z2282 106),(R Z6567 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3233 u64 64),(R Z7841 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z328,(R (R Z5003 u15 15) u107 107),Z328,Z328⟩,⟨Z1505,Z5906,Z1505,Z1505⟩,⟨Z2602,Z6906,Z2602,Z2602⟩,Z3505⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R Z5146 u86 86),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1788,Z6189,Z1788,Z1788⟩,⟨(R u53 Z2758 53),Z7423,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3763⟩,⟨⟨(R u4 Z980 4),(R Z5329 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1982,Z6394,Z1982,Z1982⟩,⟨(R u121 Z2945 121),(R Z7672 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4144 u86 86)⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4728,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R Z1309 u10 10),Z5693,(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨Z2347,Z6634,Z2347,Z2347⟩,Z3317⟩,⟨⟨(R u68 Z365 68),(R Z5034 u15 15),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1592 91),Z5978,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2661,(R Z7000 u64 64),Z2661,Z2661⟩,Z3585⟩,⟨⟨Z748,(R Z5190 u86 86),Z748,Z748⟩,⟨(R u4 Z1834 4),Z6249,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2820 53),Z7453,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3806⟩,⟨⟨(R u68 Z1016 68),(R Z5372 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2025,(R Z6446 u64 64),Z2025,Z2025⟩,⟨(R u57 Z3002 57),(R Z7726 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z4925 u15 15),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u91 Z1390 91),Z5750,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2443,(R Z6686 u64 64),Z2443,Z2443⟩,Z3373⟩,⟨⟨(R (R (R Z541 u73 73) u76 76) u107 107),(R Z5065 u86 86),(R (R (R Z541 u73 73) u76 76) u107 107),(R (R (R Z541 u73 73) u76 76) u107 107)⟩,⟨(R u32 Z1623 32),Z6021,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u120 Z2699 120),(R Z7036 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3637⟩,⟨⟨(R u65 Z840 65),Z5227,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1879 53),Z6302,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2901 120),Z7503,(R u120 Z2901 120),(R u120 Z2901 120)⟩,Z3874⟩,⟨⟨Z1090,(R Z5417 u90 90),Z1090,Z1090⟩,⟨(R u120 Z2068 120),Z6486,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3078 u64 64),(R Z7759 u110 110),(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R Z4388 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4552,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1161,Z5563,Z1161,Z1161⟩,⟨Z2207,Z6542,Z2207,Z2207⟩,⟨Z3178,(R Z7816 u64 64),Z3178,Z3178⟩⟩,⟨⟨Z281,(R Z4973 u15 15),Z281,Z281⟩,⟨Z1472,Z5856,Z1472,Z1472⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6829,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3470⟩,⟨⟨Z641,(R Z5127 u86 86),Z641,Z641⟩,⟨(R u106 Z1749 106),Z6082,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2738 117),(R Z7342 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3725⟩,⟨⟨(R Z942 u27 27),Z5289,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1944,Z6354,Z1944,Z1944⟩,⟨(R u57 Z2929 57),Z7640,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4091 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4689,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u120 Z1218 120),Z5660,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2302,Z6602,Z2302,Z2302⟩,⟨Z3256,(R (R Z7851 u64 64) u110 110),Z3256,Z3256⟩⟩,⟨⟨Z334,(R Z5009 u15 15),Z334,Z334⟩,⟨(R u32 Z1513 32),Z5934,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2610,(R Z6931 u64 64),Z2610,Z2610⟩,Z3530⟩,⟨⟨Z735,(R (R Z5162 u86 86) u107 107),Z735,Z735⟩,⟨(R Z1813 u107 107),Z6206,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2762 53),Z7431,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3784⟩,⟨⟨(R u4 Z987 4),(R Z5338 u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1995,Z6405,Z1995,Z1995⟩,⟨(R u57 Z2950 57),(R Z7686 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4168 u86 86)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4907 u15 15) u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1314 u10 10),Z5706,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2412,Z6646,Z2412,Z2412⟩,Z3331⟩,⟨⟨(R u68 Z372 68),(R Z5045 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1597 91),Z5986,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2666,(R Z7018 u110 110),Z2666,Z2666⟩,Z3594⟩,⟨⟨Z752,(R Z5196 u90 90),Z752,Z752⟩,⟨(R u68 Z1848 68),Z6262,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7458,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3833⟩,⟨⟨(R u53 Z1036 53),(R Z5391 u90 90),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2029,Z6453,Z2029,Z2029⟩,⟨(R u121 Z3026 121),Z7735,(R u121 Z3026 121),(R u121 Z3026 121)⟩,(R (R Z4280 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4931 u15 15),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1394,(R Z5793 u107 107),Z1394,Z1394⟩,⟨(R u112 Z2487 112),(R Z6705 u64 64),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3382⟩,⟨⟨(R u4 Z563 4),(R Z5072 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6037,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2706,Z7241,Z2706,Z2706⟩,Z3645⟩,⟨⟨Z859,Z5233,Z859,Z859⟩,⟨(R u117 Z1905 117),Z6310,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2905 120),(R Z7551 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩,Z3879⟩,⟨⟨Z1100,Z5527,Z1100,Z1100⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6494,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨Z3097,(R (R Z7765 u64 64) u110 110),Z3097,Z3097⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4612 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1177,Z5575,Z1177,Z1177⟩,⟨Z2242,Z6550,Z2242,Z2242⟩,⟨(R Z3182 u64 64),(R Z7826 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z304,(R Z4978 u15 15),Z304,Z304⟩,⟨Z1496,Z5866,Z1496,Z1496⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6855 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3488⟩,⟨⟨(R u78 Z680 78),(R Z5133 u86 86),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1765,(R Z6100 u64 64),Z1765,Z1765⟩,⟨(R u117 Z2742 117),(R Z7369 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3735⟩,⟨⟨(R u91 Z954 91),Z5301,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1966,Z6362,Z1966,Z1966⟩,⟨(R u121 Z2934 121),Z7645,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4112 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4700,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1253 57),(R Z5674 u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2319,(R Z6614 u110 110),Z2319,Z2319⟩,(R u120 Z3292 120)⟩,⟨⟨(R u4 Z341 4),(R (R Z5023 u15 15) u107 107),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5962,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2634,(R Z6945 u64 64),Z2634,Z2634⟩,Z3540⟩,⟨⟨Z740,(R Z5167 u86 86),Z740,Z740⟩,⟨(R Z1817 u107 107),Z6222,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7437,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3793⟩,⟨⟨(R u68 Z1002 68),(R Z5357 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2005,Z6413,Z2005,Z2005⟩,⟨(R u121 Z2973 121),(R Z7696 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4181 u86 86)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4913 u15 15) u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u91 Z1377 91),(R Z5722 u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2425 u15 15) u48 48),Z6654,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3341⟩,⟨⟨(R u68 Z379 68),(R Z5050 u15 15),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1608 32),Z5998,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2680,(R Z7023 u110 110),Z2680,Z2680⟩,Z3614⟩,⟨⟨Z756,(R Z5202 u90 90),Z756,Z756⟩,⟨(R u68 Z1857 68),Z6274,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2844 117),Z7472,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3854⟩,⟨⟨(R u117 Z1064 117),(R Z5405 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6462,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7739,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R Z4305 u90 90)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4936 u15 15),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1413 32),(R Z5808 u107 107),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 Z2497 112),(R Z6712 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3388⟩,⟨⟨Z619,(R (R Z5080 u86 86) u90 90),Z619,Z619⟩,⟨(R u65 Z1689 65),Z6049,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2721 53),Z7252,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3682⟩,⟨⟨Z885,Z5256,Z885,Z885⟩,⟨(R u117 Z1913 117),Z6322,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2909 120),(R Z7577 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩,Z3883⟩,⟨⟨Z1132,(R Z5533 u107 107),Z1132,Z1132⟩,⟨(R u121 Z2126 121),Z6510,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3101,Z7780,Z3101,Z3101⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4640,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1182,Z5580,Z1182,Z1182⟩,⟨(R Z2266 u42 42),Z6557,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3208 u110 110),(R Z7832 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z316,(R Z4997 u15 15),Z316,Z316⟩,⟨Z1500,Z5874,Z1500,Z1500⟩,⟨Z2582,(R Z6873 u64 64),Z2582,Z2582⟩,Z3498⟩,⟨⟨(R u78 Z686 78),(R (R Z5139 u86 86) u107 107),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1777,Z6177,Z1777,Z1777⟩,⟨(R u117 Z2748 117),(R Z7396 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3746⟩,⟨⟨Z970,Z5310,Z970,Z970⟩,⟨(R Z1975 u110 110),Z6378,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2939 121),Z7657,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4117 u15 15)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4707,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5679 u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2342 u110 110),Z6622,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u120 Z3301 120)⟩,⟨⟨(R u4 Z351 4),(R (R Z5028 u15 15) u107 107),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1562 32),Z5970,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2649,Z6986,Z2649,Z2649⟩,Z3563⟩,⟨⟨Z744,(R Z5180 u86 86),Z744,Z744⟩,⟨(R u4 Z1827 4),Z6234,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2806,Z7444,Z2806,Z2806⟩,Z3799⟩,⟨⟨(R u68 Z1010 68),(R (R Z5364 u90 90) u107 107),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2014,Z6430,Z2014,Z2014⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7716,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,Z4212⟩⟩,⟨⟨⟨Z175,(R (R Z4919 u15 15) u86 86),Z175,Z175⟩,⟨(R u91 Z1386 91),Z5730,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u112 Z2435 112),Z6678,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3355⟩,⟨⟨Z493,(R Z5059 u86 86),Z493,Z493⟩,⟨(R u32 Z1614 32),Z6009,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u120 Z2693 120),(R Z7030 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3625⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z5207 u90 90),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u68 Z1863 68),Z6294,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2848 117),(R Z7482 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3861⟩,⟨⟨Z1077,(R Z5410 u90 90),Z1077,Z1077⟩,⟨Z2060,Z6473,Z2060,Z2060⟩,⟨Z3072,Z7751,Z3072,Z3072⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R Z4944 u15 15) u90 90),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1447,(R Z5816 u107 107),Z1447,Z1447⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6767,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,Z3425⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z5087 u86 86) u90 90),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1706,Z6057,Z1706,Z1706⟩,⟨(R u53 Z2725 53),(R Z7264 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3689⟩,⟨⟨(R (R Z913 u66 66) u86 86),Z5262,(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨Z1924,(R Z6334 u110 110),Z1924,Z1924⟩,⟨(R u57 Z2916 57),Z7615,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3966⟩,⟨⟨Z1141,Z5539,Z1141,Z1141⟩,⟨(R u106 Z2176 106),Z6525,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7791 u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,Z4508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4536,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1157,(R Z5557 u107 107),Z1157,Z1157⟩,⟨Z2194,Z6537,Z2194,Z2194⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7807 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4968 u15 15),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1469,Z5836,Z1469,Z1469⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6819,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3445⟩,⟨⟨(R u78 Z634 78),(R Z5110 u86 86),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1737 u42 42),Z6070,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u53 Z2735 53),(R Z7282 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3718⟩,⟨⟨(R Z938 u27 27),(R Z5282 u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1938,(R Z6346 u64 64),Z1938,Z1938⟩,⟨(R u57 Z2922 57),(R Z7632 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4080 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4683,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1196 32),Z5655,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2295,(R Z6568 u64 64),Z2295,Z2295⟩,⟨(R Z3234 u64 64),(R Z7842 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z329,(R Z5004 u15 15),Z329,Z329⟩,⟨Z1507,Z5914,Z1507,Z1507⟩,⟨Z2607,Z6914,Z2607,Z2607⟩,Z3506⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5147 u86 86),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1789,Z6193,Z1789,Z1789⟩,⟨(R u53 Z2759 53),Z7424,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3776⟩,⟨⟨(R u4 Z982 4),(R Z5332 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1984,(R Z6398 u64 64),Z1984,Z1984⟩,⟨Z2946,(R Z7677 u64 64),Z2946,Z2946⟩,(R Z4148 u86 86)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4732,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1310,Z5697,Z1310,Z1310⟩,⟨Z2356,(R Z6638 u110 110),Z2356,Z2356⟩,Z3319⟩,⟨⟨(R u68 Z366 68),(R Z5035 u15 15),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1593,Z5981,Z1593,Z1593⟩,⟨Z2662,Z7003,Z2662,Z2662⟩,Z3589⟩,⟨⟨Z749,(R Z5191 u86 86),Z749,Z749⟩,⟨(R u4 Z1836 4),Z6250,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2821 53),Z7454,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3808⟩,⟨⟨Z1023,(R (R Z5387 u90 90) u107 107),Z1023,Z1023⟩,⟨Z2026,(R Z6448 u64 64),Z2026,Z2026⟩,⟨(R u57 Z3010 57),(R (R Z7729 u64 64) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4926 u15 15),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1391 91),Z5751,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2453 u107 107),(R Z6690 u110 110),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3375⟩,⟨⟨(R u4 Z551 4),(R Z5067 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6022,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u120 Z2703 120),Z7193,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3639⟩,⟨⟨(R u65 Z843 65),Z5229,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1885 53),Z6305,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2902 120),(R Z7511 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩,Z3875⟩,⟨⟨Z1093,Z5521,Z1093,Z1093⟩,⟨(R u120 (R u112 Z2070 112) 120),(R Z6490 u64 64),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨Z3085,Z7760,Z3085,Z3085⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4592 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1163,Z5564,Z1163,Z1163⟩,⟨Z2210,Z6545,Z2210,Z2210⟩,⟨(R Z3179 u64 64),(R Z7819 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z291,(R Z4974 u15 15),Z291,Z291⟩,⟨Z1475,Z5860,Z1475,Z1475⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6838 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3471⟩,⟨⟨Z645,(R (R Z5129 u86 86) u107 107),Z645,Z645⟩,⟨(R u106 Z1752 106),(R Z6086 u110 110),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2739 117),(R Z7352 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3727⟩,⟨⟨(R Z943 u27 27),Z5290,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1945,Z6357,Z1945,Z1945⟩,⟨(R u121 Z2930 121),(R Z7642 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4092 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4691,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5661,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2304,Z6606,Z2304,Z2304⟩,⟨Z3258,(R Z7852 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u4 Z335 4),(R Z5010 u15 15),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1515 32),Z5953,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2611,Z6935,Z2611,Z2611⟩,Z3531⟩,⟨⟨Z736,(R (R Z5163 u86 86) u107 107),Z736,Z736⟩,⟨Z1814,Z6210,Z1814,Z1814⟩,⟨(R u53 Z2763 53),(R Z7433 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3786⟩,⟨⟨(R u4 Z989 4),(R Z5339 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1998,Z6406,Z1998,Z1998⟩,⟨(R u57 Z2951 57),(R Z7687 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4169 u86 86)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4909 u15 15) u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u91 Z1370 91),Z5707,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2413,(R Z6649 u64 64),Z2413,Z2413⟩,Z3335⟩,⟨⟨(R u68 Z373 68),(R Z5046 u15 15),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1598 91),Z5989,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2668,Z7019,Z2668,Z2668⟩,Z3595⟩,⟨⟨Z753,(R Z5197 u90 90),Z753,Z753⟩,⟨(R u68 Z1851 68),Z6266,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7459,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3835⟩,⟨⟨(R u53 Z1038 53),(R Z5394 u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2030,Z6454,Z2030,Z2030⟩,⟨(R u121 Z3027 121),Z7736,(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4932 u15 15),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1406 32),(R Z5794 u107 107),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u112 Z2488 112),(R Z6706 u64 64),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3384⟩,⟨⟨(R u4 Z564 4),(R (R Z5074 u86 86) u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6041,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u120 Z2709 120),Z7242,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3651⟩,⟨⟨Z864,Z5234,Z864,Z864⟩,⟨(R u117 Z1907 117),Z6314,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2906 120),(R Z7556 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩,Z3880⟩,⟨⟨Z1101,Z5529,Z1101,Z1101⟩,⟨(R u57 Z2095 57),Z6501,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3098,(R Z7767 u64 64),Z3098,Z3098⟩,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4616 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1178,Z5576,Z1178,Z1178⟩,⟨Z2250,(R Z6553 u110 110),Z2250,Z2250⟩,⟨Z3183,(R Z7827 u110 110),Z3183,Z3183⟩⟩,⟨⟨(R Z306 u15 15),(R Z4991 u15 15),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1497,Z5867,Z1497,Z1497⟩,⟨Z2560,(R Z6862 u64 64),Z2560,Z2560⟩,Z3489⟩,⟨⟨(R u78 Z681 78),(R Z5135 u86 86),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1770,Z6169,Z1770,Z1770⟩,⟨(R u117 Z2744 117),Z7381,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3738⟩,⟨⟨(R u91 Z958 91),Z5302,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1971 u110 110),Z6369,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2936 121),Z7647,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4113 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4701,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1254 57),(R Z5675 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2320,Z6617,Z2320,Z2320⟩,(R u112 Z3293 112)⟩,⟨⟨(R u4 Z345 4),(R (R Z5024 u15 15) u107 107),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1553,Z5965,Z1553,Z1553⟩,⟨Z2635,(R Z6958 u64 64),Z2635,Z2635⟩,Z3547⟩,⟨⟨Z741,(R Z5169 u86 86),Z741,Z741⟩,⟨Z1818,Z6225,Z1818,Z1818⟩,⟨(R u117 Z2784 117),Z7438,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3794⟩,⟨⟨(R u68 Z1004 68),(R Z5360 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2008,Z6417,Z2008,Z2008⟩,⟨(R u121 Z2974 121),Z7702,(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4183 u86 86)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4915 u15 15) u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u91 Z1379 91),(R Z5723 u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u112 Z2429 112),(R Z6658 u110 110),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3351⟩,⟨⟨Z384,(R Z5054 u15 15),Z384,Z384⟩,⟨(R u32 Z1609 32),Z6001,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2681,Z7024,Z2681,Z2681⟩,Z3615⟩,⟨⟨Z757,(R Z5203 u90 90),Z757,Z757⟩,⟨(R u68 Z1859 68),Z6285,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2845 117),(R Z7473 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3858⟩,⟨⟨(R u117 Z1065 117),(R Z5406 u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6465,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7740 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨Z225,(R (R Z4938 u15 15) u90 90),Z225,Z225⟩,⟨(R Z1418 u27 27),(R Z5810 u107 107),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 Z2498 112),Z6716,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3390⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5082 u86 86) u90 90),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u65 Z1692 65),Z6050,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2722 53),Z7254,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3683⟩,⟨⟨Z887,Z5257,Z887,Z887⟩,⟨(R u117 Z1914 117),Z6326,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2910 120),(R Z7587 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩,Z3884⟩,⟨⟨Z1134,Z5534,Z1134,Z1134⟩,⟨(R u106 Z2164 106),Z6513,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3102,(R Z7781 u64 64),Z3102,Z3102⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1184 32),Z5584,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6561,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3209 u110 110),Z7834,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z321,(R Z4999 u15 15),Z321,Z321⟩,⟨(R u32 Z1501 32),Z5878,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2584,(R Z6877 u64 64),Z2584,Z2584⟩,Z3500⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R Z5140 u86 86),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1779,Z6181,Z1779,Z1779⟩,⟨(R u117 Z2751 117),Z7401,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3750⟩,⟨⟨(R u4 Z973 4),Z5311,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1976 u110 110),Z6382,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2942 121),(R Z7659 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4119 u15 15)⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4708,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u121 Z1279 121),Z5681,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2344 u110 110),(R Z6625 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u112 Z3302 112)⟩,⟨⟨(R u4 Z352 4),(R Z5030 u15 15),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1568,Z5973,Z1568,Z1568⟩,⟨Z2658,Z6987,Z2658,Z2658⟩,Z3566⟩,⟨⟨Z745,(R Z5181 u86 86),Z745,Z745⟩,⟨(R u4 Z1828 4),Z6237,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2817 53),Z7448,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3800⟩,⟨⟨(R u68 Z1012 68),(R Z5365 u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2018,(R Z6434 u110 110),Z2018,Z2018⟩,⟨Z2999,Z7718,Z2999,Z2999⟩,Z4233⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4920 u15 15) u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u91 Z1387 91),Z5731,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 Z2436 112),Z6681,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3357⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z5061 u86 86),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u32 Z1617 32),Z6010,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2696,(R Z7031 u110 110),Z2696,Z2696⟩,Z3632⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z5223,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u68 Z1864 68),Z6297,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2895 120),(R Z7487 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩,Z3866⟩,⟨⟨Z1081,(R Z5411 u90 90),Z1081,Z1081⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6474,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R Z3073 u64 64),(R Z7753 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R Z4312 u90 90)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z4949 u15 15) u90 90),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1450,Z5823,Z1450,Z1450⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6783,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,Z3427⟩,⟨⟨(R u78 Z627 78),(R Z5103 u86 86),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1712,Z6058,Z1712,Z1712⟩,⟨(R u53 Z2726 53),Z7275,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3690⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z5265,(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨Z1926,Z6337,Z1926,Z1926⟩,⟨(R u57 Z2917 57),(R Z7617 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4056 u15 15)⟩,⟨⟨Z1146,Z5540,Z1146,Z1146⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6526,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7793 u64 64) u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,Z4512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4544,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1158,(R Z5558 u107 107),Z1158,Z1158⟩,⟨Z2196,Z6538,Z2196,Z2196⟩,⟨Z3158,(R Z7811 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4970 u15 15) u107 107),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1470,Z5837,Z1470,Z1470⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6820,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3446⟩,⟨⟨(R u78 Z635 78),(R Z5113 u86 86),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u106 Z1743 106),Z6074,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2736 53),(R Z7286 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3719⟩,⟨⟨Z940,(R Z5283 u107 107),Z940,Z940⟩,⟨Z1939,Z6350,Z1939,Z1939⟩,⟨(R u57 Z2927 57),Z7633,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4088 u15 15) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4684,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1205 u56 56),Z5657,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2297,Z6569,Z2297,Z2297⟩,⟨(R Z3235 u64 64),(R (R Z7845 u64 64) u110 110),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z330,(R Z5006 u15 15),Z330,Z330⟩,⟨Z1509,Z5918,Z1509,Z1509⟩,⟨Z2608,(R Z6916 u64 64),Z2608,Z2608⟩,Z3522⟩,⟨⟨Z732,(R (R Z5157 u86 86) u107 107),Z732,Z732⟩,⟨Z1797,Z6201,Z1797,Z1797⟩,⟨(R u53 Z2760 53),Z7425,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3778⟩,⟨⟨(R u4 Z984 4),(R Z5335 u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1986,Z6401,Z1986,Z1986⟩,⟨(R u57 Z2947 57),(R Z7681 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4156 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4904 u15 15) u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1311 u10 10),Z5701,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6641,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,Z3321⟩,⟨⟨(R u68 Z367 68),(R Z5042 u15 15),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1595,Z5982,Z1595,Z1595⟩,⟨Z2663,(R Z7008 u64 64),Z2663,Z2663⟩,Z3591⟩,⟨⟨Z750,(R Z5192 u86 86),Z750,Z750⟩,⟨(R u4 Z1837 4),Z6253,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2822 53),Z7455,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3823⟩,⟨⟨(R u53 Z1027 53),(R (R Z5388 u90 90) u107 107),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2027,Z6449,Z2027,Z2027⟩,⟨(R u57 Z3011 57),(R Z7731 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4928 u15 15) u107 107),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1392 91),Z5752,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 Z2485 112),(R Z6694 u110 110),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3378⟩,⟨⟨(R u4 Z554 4),(R Z5070 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z6026 u64 64),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u120 Z2704 120),Z7228,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3641⟩,⟨⟨(R u65 Z845 65),Z5230,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1900 117),Z6306,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2903 120),Z7522,(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z3876⟩,⟨⟨Z1097,(R Z5523 u107 107),Z1097,Z1097⟩,⟨(R u120 Z2072 120),(R Z6492 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3088,(R Z7762 u64 64),Z3088,Z3088⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4600 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1164,Z5565,Z1164,Z1164⟩,⟨Z2212,Z6546,Z2212,Z2212⟩,⟨(R Z3180 u64 64),(R Z7822 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4976 u15 15),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1478,Z5861,Z1478,Z1478⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6839,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3472⟩,⟨⟨(R Z651 u73 73),(R Z5130 u86 86),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R u106 Z1755 106),Z6094,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2740 117),Z7359,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3729⟩,⟨⟨Z950,Z5291,Z950,Z950⟩,⟨Z1954,Z6358,Z1954,Z1954⟩,⟨(R u121 Z2932 121),Z7643,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4100 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4692,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1235,Z5662,Z1235,Z1235⟩,⟨Z2316,Z6609,Z2316,Z2316⟩,Z3259⟩,⟨⟨(R u4 Z339 4),(R Z5011 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1518,Z5954,Z1518,Z1518⟩,⟨Z2613,Z6937,Z2613,Z2613⟩,Z3534⟩,⟨⟨Z737,(R (R Z5164 u86 86) u107 107),Z737,Z737⟩,⟨(R Z1815 u107 107),Z6213,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7434,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3787⟩,⟨⟨(R u4 Z990 4),(R Z5352 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2001,Z6409,Z2001,Z2001⟩,⟨(R u57 Z2953 57),Z7688,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4172 u86 86)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4910 u15 15) u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u91 Z1373 91),(R Z5719 u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2415,(R Z6650 u64 64),Z2415,Z2415⟩,Z3337⟩,⟨⟨(R u68 Z377 68),(R Z5048 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1603 u96 96),Z5994,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2674,Z7020,Z2674,Z2674⟩,Z3596⟩,⟨⟨Z754,(R (R Z5199 u90 90) u107 107),Z754,Z754⟩,⟨(R u68 Z1853 68),Z6270,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7460 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3837⟩,⟨⟨Z1044,(R Z5395 u90 90),Z1044,Z1044⟩,⟨(R Z2052 u48 48),Z6456,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7737 u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R Z4293 u90 90)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4934 u15 15),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1407 32),(R Z5795 u107 107),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 Z2489 112),(R Z6708 u64 64),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3385⟩,⟨⟨(R u4 Z566 4),(R (R Z5076 u86 86) u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u1 Z1663 1),Z6042,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2710 120),Z7248,(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3675⟩,⟨⟨Z875,(R Z5249 u107 107),Z875,Z875⟩,⟨(R u117 Z1909 117),Z6317,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2907 120),(R Z7566 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩,Z3881⟩,⟨⟨Z1102,Z5530,Z1102,Z1102⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6505,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3099,(R Z7775 u64 64),Z3099,Z3099⟩,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4620 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1179,Z5578,Z1179,Z1179⟩,⟨Z2252,(R Z6554 u110 110),Z2252,Z2252⟩,⟨(R Z3205 u110 110),(R (R Z7829 u64 64) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z307 u15 15),(R (R Z4993 u15 15) u107 107),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1498,Z5868,Z1498,Z1498⟩,⟨Z2576,Z6867,Z2576,Z2576⟩,Z3491⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R Z5136 u86 86),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1771,Z6173,Z1771,Z1771⟩,⟨(R u117 Z2745 117),(R Z7382 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3739⟩,⟨⟨(R u91 Z961 91),Z5305,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1972 u110 110),Z6370,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2937 121),Z7650,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4115 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4704,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1256 u27 27),(R Z5677 u107 107),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2321,Z6618,Z2321,Z2321⟩,(R u120 Z3295 120)⟩,⟨⟨(R u4 Z346 4),(R (R Z5026 u15 15) u107 107),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1555 32),Z5966,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2639,(R Z6970 u64 64),Z2639,Z2639⟩,Z3550⟩,⟨⟨Z742,(R Z5170 u86 86),Z742,Z742⟩,⟨(R u4 Z1822 4),Z6226,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2785 117),Z7441,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3795⟩,⟨⟨(R u68 Z1006 68),(R Z5361 u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2010,Z6422,Z2010,Z2010⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7704 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,(R Z4188 u86 86)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4916 u15 15) u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 Z1381 91),Z5727,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u112 Z2430 112),Z6662,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3352⟩,⟨⟨(R u1 Z398 1),(R Z5055 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1611 32),Z6002,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2689 u56 56),(R Z7026 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3619⟩,⟨⟨Z758,(R Z5205 u90 90),Z758,Z758⟩,⟨(R u68 Z1860 68),Z6286,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2846 117),Z7476,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3859⟩,⟨⟨(R u117 Z1067 117),(R Z5407 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u112 Z2058 112),Z6466,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3052,(R Z7747 u64 64),Z3052,Z3052⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨Z228,(R (R Z4941 u15 15) u90 90),Z228,Z228⟩,⟨(R u91 Z1429 91),(R Z5814 u107 107),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 Z2499 112),(R Z6730 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3422⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5085 u86 86) u90 90),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u65 Z1698 65),Z6053,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2723 53),(R Z7256 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3684⟩,⟨⟨Z888,(R Z5259 u107 107),Z888,Z888⟩,⟨(R u117 Z1917 117),Z6329,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2911 120),(R Z7596 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩,Z3885⟩,⟨⟨Z1135,Z5536,Z1135,Z1135⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6514,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7786 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4648,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u32 Z1187 32),Z5585,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6562,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3211,(R Z7837 u110 110),Z3211,Z3211⟩⟩,⟨⟨Z322,(R Z5000 u15 15),Z322,Z322⟩,⟨(R u32 Z1502 32),Z5894,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2585,(R (R Z6880 u64 64) u110 110),Z2585,Z2585⟩,Z3501⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R Z5142 u86 86),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨Z1782,Z6182,Z1782,Z1782⟩,⟨(R u117 Z2752 117),Z7413,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3754⟩,⟨⟨(R u4 Z976 4),Z5312,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1977,Z6390,Z1977,Z1977⟩,⟨(R u121 Z2943 121),(R Z7666 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4120 u15 15)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4724,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1290,Z5685,Z1290,Z1290⟩,⟨(R Z2345 u110 110),(R Z6626 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u120 (R u112 Z3304 112) 120)⟩,⟨⟨(R u4 Z353 4),(R Z5031 u15 15),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1590 91),Z5974,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2659,(R Z6988 u110 110),Z2659,Z2659⟩,Z3568⟩,⟨⟨Z746,(R Z5182 u86 86),Z746,Z746⟩,⟨(R u4 Z1831 4),Z6238,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2818 53),(R Z7449 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3801⟩,⟨⟨(R u68 Z1013 68),(R Z5370 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2021,Z6441,Z2021,Z2021⟩,⟨(R u57 Z3000 57),(R Z7722 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4921 u15 15) u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u91 Z1388 91),Z5741,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 Z2437 112),Z6682,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3359⟩,⟨⟨(R Z515 u15 15),(R Z5062 u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1618 32),Z6017,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u120 Z2697 120),(R (R Z7033 u64 64) u110 110),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3633⟩,⟨⟨(R u1 Z814 1),Z5224,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z6298,Z1871,Z1871⟩,⟨(R u120 Z2899 120),(R Z7500 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z3868⟩,⟨⟨Z1087,(R Z5415 u90 90),Z1087,Z1087⟩,⟨(R u112 Z2065 112),(R Z6478 u110 110),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3074 u64 64),(R Z7755 u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩,Z4376⟩⟩,⟨⟨⟨(R Z253 u14 14),(R (R Z4950 u15 15) u90 90),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1452,Z5827,Z1452,Z1452⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6784,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,Z3430⟩,⟨⟨(R u78 Z628 78),(R Z5104 u86 86),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1734 u42 42),Z6061,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2728 53),Z7276,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3691⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),Z5266,(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,⟨Z1933,Z6338,Z1933,Z1933⟩,⟨(R u57 Z2918 57),(R Z7622 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4060 u15 15) u90 90)⟩,⟨⟨Z1151,(R Z5551 u107 107),Z1151,Z1151⟩,⟨(R u106 (R u74 Z2178 74) 106),(R Z6530 u64 64),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7795 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,(R Z4520 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4548,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1160,Z5561,Z1160,Z1160⟩,⟨Z2198,Z6541,Z2198,Z2198⟩,⟨Z3177,(R (R Z7814 u64 64) u110 110),Z3177,Z3177⟩⟩,⟨⟨(R (R Z277 u66 66) u86 86),(R Z4971 u15 15),(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨Z1471,Z5854,Z1471,Z1471⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6828 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3469⟩,⟨⟨Z639,(R Z5114 u86 86),Z639,Z639⟩,⟨(R u106 Z1746 106),Z6078,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2737 117),(R (R Z7289 u64 64) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3721⟩,⟨⟨(R Z941 u27 27),(R Z5284 u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1942,Z6353,Z1942,Z1942⟩,⟨(R u57 Z2928 57),Z7634,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4089 u15 15)⟩⟩,⟨⟨⟨Z88,Z4688,Z88,Z88⟩,⟨(R u120 Z1215 120),Z5658,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2299,Z6601,Z2299,Z2299⟩,⟨Z3237,(R (R Z7850 u64 64) u110 110),Z3237,Z3237⟩⟩,⟨⟨Z332,(R Z5007 u15 15),Z332,Z332⟩,⟨(R u32 Z1511 32),Z5922,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2609,Z6921,Z2609,Z2609⟩,Z3527⟩,⟨⟨Z733,(R (R Z5159 u86 86) u107 107),Z733,Z733⟩,⟨Z1803,Z6202,Z1803,Z1803⟩,⟨(R u53 Z2761 53),Z7429,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3780⟩,⟨⟨(R u4 Z986 4),(R Z5337 u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1990,Z6402,Z1990,Z1990⟩,⟨(R u57 Z2948 57),(R (R Z7684 u64 64) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4160 u86 86)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4905 u15 15) u86 86) u90 90),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1313 u10 10),Z5705,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2401,Z6642,Z2401,Z2401⟩,Z3323⟩,⟨⟨(R u68 Z371 68),(R Z5044 u15 15),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1596 91),Z5985,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2665,(R Z7015 u64 64),Z2665,Z2665⟩,Z3593⟩,⟨⟨Z751,(R Z5194 u90 90),Z751,Z751⟩,⟨(R u4 Z1838 4),Z6261,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7456,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3830⟩,⟨⟨(R u53 Z1032 53),(R (R Z5389 u90 90) u107 107),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2028,Z6450,Z2028,Z2028⟩,⟨(R u57 Z3013 57),Z7733,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4272 u90 90)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4929 u15 15),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u91 Z1393 91),(R Z5790 u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 Z2486 112),(R (R Z6698 u64 64) u110 110),(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3380⟩,⟨⟨(R u4 Z555 4),(R Z5071 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6034,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u120 Z2705 120),(R Z7237 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3642⟩,⟨⟨(R u65 Z849 65),Z5232,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1903 117),Z6309,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2904 120),(R Z7530 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩,Z3877⟩,⟨⟨Z1098,Z5524,Z1098,Z1098⟩,⟨(R u120 (R u112 Z2073 112) 120),Z6493,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨Z3096,(R Z7763 u110 110),Z3096,Z3096⟩,Z4412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4604 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1165,Z5572,Z1165,Z1165⟩,⟨Z2215,Z6549,Z2215,Z2215⟩,⟨(R Z3181 u64 64),Z7824,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4977 u15 15),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1495,Z5862,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6847 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3475⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R Z5132 u86 86),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R Z1761 u66 66),(R Z6098 u64 64),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u117 Z2741 117),(R Z7361 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3733⟩,⟨⟨(R u91 Z952 91),Z5298,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1963,Z6361,Z1963,Z1963⟩,⟨(R u121 Z2933 121),Z7644,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4104 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4697,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1242 57),(R Z5672 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2318,Z6610,Z2318,Z2318⟩,Z3263⟩,⟨⟨(R u4 Z340 4),(R (R Z5021 u15 15) u107 107),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u78 Z1536 78),Z5961,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2623,Z6943,Z2623,Z2623⟩,Z3538⟩,⟨⟨Z738,(R Z5166 u86 86),Z738,Z738⟩,⟨(R Z1816 u107 107),Z6214,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7435,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3789⟩,⟨⟨(R u68 Z999 68),(R (R Z5354 u90 90) u107 107),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2003,Z6410,Z2003,Z2003⟩,⟨(R u57 Z2955 57),(R Z7693 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4180 u86 86)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4912 u15 15) u86 86) u107 107),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u91 Z1375 91),(R Z5720 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2418,(R Z6652 u64 64),Z2418,Z2418⟩,Z3339⟩,⟨⟨(R u68 Z378 68),(R Z5049 u15 15),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1607 32),Z5997,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2675,(R Z7021 u64 64),Z2675,Z2675⟩,Z3613⟩,⟨⟨Z755,(R Z5200 u90 90),Z755,Z755⟩,⟨(R u68 Z1854 68),Z6273,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2843 117),Z7471,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3839⟩,⟨⟨(R u117 Z1062 117),(R Z5396 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2053 u56 56),Z6461,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3036 121),Z7738,(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R Z4304 u90 90)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4935 u15 15),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1412 32),(R Z5806 u107 107),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 Z2490 112),(R Z6710 u64 64),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3386⟩,⟨⟨Z599,(R (R Z5077 u86 86) u90 90),Z599,Z599⟩,⟨Z1680,Z6046,Z1680,Z1680⟩,⟨Z2716,Z7250,Z2716,Z2716⟩,Z3677⟩,⟨⟨Z882,Z5255,Z882,Z882⟩,⟨(R u117 Z1911 117),Z6318,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2908 120),Z7568,(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z3882⟩,⟨⟨Z1129,Z5531,Z1129,Z1129⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6506,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3100,(R Z7778 u110 110),Z3100,Z3100⟩,(R Z4480 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1181,Z5579,Z1181,Z1181⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6556 u110 110),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3207 u110 110),(R Z7831 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z310,(R Z4994 u15 15),Z310,Z310⟩,⟨Z1499,Z5872,Z1499,Z1499⟩,⟨Z2581,(R Z6868 u64 64),Z2581,Z2581⟩,Z3495⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R Z5137 u86 86),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1776,Z6174,Z1776,Z1776⟩,⟨(R u117 Z2747 117),(R Z7387 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3741⟩,⟨⟨Z966,Z5306,Z966,Z966⟩,⟨(R Z1974 u110 110),Z6374,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2938 121),(R Z7651 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4116 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4705,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5678 u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2334,Z6621,Z2334,Z2334⟩,(R u120 (R u112 Z3298 112) 120)⟩,⟨⟨(R u4 Z347 4),(R (R Z5027 u15 15) u107 107),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1557 32),Z5969,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2647,(R Z6981 u64 64),Z2647,Z2647⟩,Z3559⟩,⟨⟨Z743,(R Z5171 u86 86),Z743,Z743⟩,⟨(R u4 Z1825 4),Z6233,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2787 117),(R Z7443 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3797⟩,⟨⟨(R u68 Z1008 68),(R Z5362 u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2012,Z6426,Z2012,Z2012⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7711 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,Z4200⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R Z4918 u15 15) u86 86),(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R u91 Z1384 91),Z5729,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u112 Z2431 112),Z6666,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3353⟩,⟨⟨(R u1 Z404 1),(R Z5056 u15 15),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 Z1612 32),Z6006,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2690,Z7028,Z2690,Z2690⟩,Z3620⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5206 u90 90),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u68 Z1862 68),Z6293,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2847 117),(R Z7478 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3860⟩,⟨⟨(R u117 Z1069 117),(R Z5409 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u120 Z2059 120),Z6470,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3061,Z7749,Z3061,Z3061⟩,(R Z4309 u90 90)⟩⟩,⟨⟨⟨Z244,(R (R (R Z4943 u15 15) u90 90) u107 107),Z244,Z244⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5815 u107 107),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u112 Z2500 112),(R Z6763 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3424⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z5086 u86 86) u90 90),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u65 Z1700 65),Z6054,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2724 53),(R Z7261 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3686⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),Z5260,(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,⟨Z1919,Z6330,Z1919,Z1919⟩,⟨(R u57 Z2914 57),(R Z7604 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3886⟩,⟨⟨Z1137,Z5537,Z1137,Z1137⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6518 u110 110),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7790 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,Z4504⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4673,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u32 Z1190 32),Z5586,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6566 u64 64),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R Z3232 u64 64),(R (R Z7839 u64 64) u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z327,(R Z5001 u15 15),Z327,Z327⟩,⟨(R u32 Z1504 32),Z5902,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2601,(R Z6883 u64 64),Z2601,Z2601⟩,Z3503⟩,⟨⟨(R u78 Z692 78),(R Z5145 u86 86),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1787,Z6185,Z1787,Z1787⟩,⟨Z2753,Z7414,Z2753,Z2753⟩,Z3756⟩,⟨⟨(R u4 Z978 4),(R Z5328 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1981,Z6393,Z1981,Z1981⟩,⟨(R u121 Z2944 121),Z7671,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4128 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4727,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1299,Z5686,Z1299,Z1299⟩,⟨(R Z2346 u110 110),Z6630,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u120 (R u112 Z3307 112) 120)⟩,⟨⟨(R u68 Z361 68),(R Z5033 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1591 91),Z5977,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2660,(R Z6991 u64 64),Z2660,Z2660⟩,Z3583⟩,⟨⟨Z747,(R Z5186 u86 86),Z747,Z747⟩,⟨(R u4 Z1833 4),Z6245,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2819 53),(R Z7452 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3803⟩,⟨⟨(R u68 Z1015 68),(R Z5371 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2024,Z6442,Z2024,Z2024⟩,⟨(R u57 Z3001 57),(R Z7723 u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩,Z4243⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4923 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u91 Z1389 91),Z5746,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2442,(R Z6685 u64 64),Z2442,Z2442⟩,Z3372⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z5064 u86 86) u107 107),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u32 Z1620 32),Z6018,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u120 Z2698 120),(R Z7035 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3635⟩,⟨⟨(R u1 Z825 1),(R Z5226 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u53 Z1874 53),Z6301,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2900 120),Z7502,(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3873⟩,⟨⟨Z1088,(R Z5416 u90 90),Z1088,Z1088⟩,⟨(R u120 Z2066 120),Z6485,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R Z3075 u64 64),(R Z7758 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩,Z4380⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z4951 u15 15) u90 90),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1455,Z5831,Z1455,Z1455⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6797,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,Z3441⟩,⟨⟨(R u78 Z629 78),(R Z5107 u86 86),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1735,Z6062,Z1735,Z1735⟩,⟨(R u53 Z2729 53),(R Z7277 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3692⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),Z5267,(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,⟨Z1935,Z6341,Z1935,Z1935⟩,⟨(R u57 Z2920 57),(R Z7626 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4068 u15 15)⟩,⟨⟨Z1153,(R Z5554 u107 107),Z1153,Z1153⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6533,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7796 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,Z4524⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24972 ok24972)
